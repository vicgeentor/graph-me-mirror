module Function.Graph.Constructors where

-- Generating the constructors of the function graph

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _<_; _==_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.List using (_++_; length; reverse)
open import GraphMe.Utils.Misc using (_$_; _×_; _∘_; case_of_)
open import GraphMe.Utils.String using (_++ₛ_; showNat; toSubscript)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)
open import GraphMe.Utils.Reflection

-- Approach:
-- * We make a constructor for each clause of the function.
-- * Everything in the clauses' telescope becomes hidden arguments, except
--   for the graph arguments (the first n values in the telescope).
-- * For each function call in the RHS, we do multiple things:
--   - Add another hidden binder, and
--   - add another constructor index (premise) that represents the
--     function call. The inputs to that call become the arguments
--     to that premise, and the final argument is the newly bound
--     hidden binder.
-- * The final index of the constructor takes the patterns (LHS of
--   clause) as arguments, plus the RHS as final argument, with
--   function calls replaced by the newly bound hidden binders.

-- Collecting information

-- For each function call, we need to know which (already generated) graph
-- corresponds to the call. We store that in a map from function names to
-- graph names, provided by the user when calling `Function.Graph.mkGraph`.
-- This map also contains the function and graph name of the graph that
-- we're currently making.
Graphs : Set
Graphs = Mapₙ Name

-- We collect each function call in the RHS of a clause as a tuple of the name
-- of the function, the arguments of the call, and the number of nested calls
-- it contains.
record Call : Set where
  field
    call    : Name
    args    : List (Arg Term)
    nNested : Nat

-- This returns each function call in the RHS of a clause. Calls are collected
-- in evaluation order, so nested calls first and from left to right.
collectCalls : Term → TC (List Call)
collectCalls rhs = go rhs
  where
    go : Term → TC (List Call)
    goArgs : List (Arg Term) → TC (List Call)

    go (var _ args) = goArgs args
    go (con _ args) = goArgs args
    go (def f args) = do
      call? ← isCall f
      case call? of λ where
        false → goArgs args
        true  → do
          nested ← goArgs args
          pure $ nested ++
            (record { call = f; args = args; nNested = length nested} ∷ [])
    go (agda-sort _) = pure []
    go (lit _)       = pure []
    go unknown       = pure []
    go (lam _ _) =
      error "graph-me: lambdas in the RHS are not supported"
    go (pat-lam _ _) =
      error "graph-me pattern lambdas in the RHS are not supported"
    go (pi _ _) =
      error "graph-me: Π types in the RHS are not supported"
    go (meta _ _) =
      error "graph-me: meta variables in the RHS are not supported"

    goArgs [] = pure []
    goArgs (arg _ t ∷ as) = do
      csInT    ← go     t
      csInArgs ← goArgs as
      pure $ csInT ++ csInArgs

-- These functions replace function calls with variables of which the indices
-- point to the hidden binders that represent the results of the calls in the
-- graph type. They take an offset, which acts as a base from which we calculate
-- on the variable indices, as well as a starting number, that represents the
-- function call that we're currently processing. The former stays constant,
-- while the latter gets increased when we encounter a call.
replaceCalls     : (offset start : Nat) → Term            → TC (Term × Nat)
replaceCallsArgs : (offset start : Nat) → List (Arg Term) → TC (List (Arg Term) × Nat)

replaceCalls offset n (var i args) = do
  args' , n' ← replaceCallsArgs offset n args
  pure $ var i args' , n'
replaceCalls offset n (con c args) = do
  args' , n' ← replaceCallsArgs offset n args
  pure $ con c args' , n'
replaceCalls offset n (def f args) = do
  args' , n' ← replaceCallsArgs offset n args
  call? ← isCall f
  case call? of λ where
    false → pure $ def f args' , n'
    true → do
      assert (n' < offset)
        "graph-me: in `replaceCalls`, the call number exceeds the offset offset"
      pure $ var (offset - n' - 1) [] , suc n'
replaceCalls _ n (lit l) = pure $ lit l , n
replaceCalls _ n unknown = pure $ unknown , n
replaceCalls _ _ (lam _ _) =
  error "graph-me: lambdas in the RHS are not supported"
replaceCalls _ _ (pat-lam _ _) =
  error "graph-me: pattern lambdas in the RHS are not supported"
replaceCalls _ _ (pi _ _) =
  error "graph-me: Π types in the RHS are not supported"
replaceCalls _ _ (meta _ _) =
  error "graph-me: meta variables in the RHS are not supported"
replaceCalls _ _ (agda-sort _) =
  error "graph-me: Agda sorts in the RHS are not supported"

replaceCallsArgs offset n [] = pure $ [] , n
replaceCallsArgs offset n (arg i t ∷ as) = do
  t' , n'   ← replaceCalls offset n t
  as' , n'' ← replaceCallsArgs offset n' as
  pure $ arg i t' ∷ as' , n''

-- Returns the arguments of the given call, augmented in two ways:
-- 1. It weakens all variable indices by the given `offset` argument.
-- 2. It replaces all nested calls with variables, as in `replaceCallsArgs`.
-- This function captures the pattern of to simultaneously weakening and
-- replacing calls, which we need at multiple occasions during graph construction.
reindexCallArgs : (offset n : Nat) → Call → TC (List (Arg Term))
reindexCallArgs offset n (record {call = _; args = args; nNested = nNested}) = do
  assert (nNested < suc n) "reindexCallArgs: more nested calls than earlier calls"
  args' , counter ← replaceCallsArgs offset (n - nNested) (weakenArgs offset args)
  assert (counter == n) "reindexCallArgs: call numbering out of sync"
  pure args'

-- Defining the hidden arguments

-- For each function call, this returns a type for the hidden binder
-- representing the result of that call.
mkBinders : List Call → TC (List Type)
mkBinders calls = go 0 calls
  where
    -- `go` keeps track of how many binders we already added.
    go : Nat → List Call → TC (List Type)
    go _ [] = pure []
    go n (call@(record {call = fName; args = args; nNested = _}) ∷ calls) = do
      ty ← getType fName
      -- In `resType`, only the function output remains, albeit with wrong variable
      -- indices, if it has any.
      resType ← peel ty
      -- We replace the variables in `resType`, by utilizing the arguments of
      -- the call, for which we are defining a hidden binder. These arguments
      -- also contain the implicit arguments, which include variables that might
      -- be mentioned in the return type. By instantiating these arguments in
      -- `resType`, we replace any variables with the correct term/variable.
      -- Before we do that, we first weaken with n to jump over the number
      -- of binders we've processed (n) and replace nested calls.
      args'  ← reindexCallArgs n n call
      binder ← instantiate (reverse (unArgs args')) resType
      rest   ← go (suc n) calls
      pure $ binder ∷ rest

-- Defining the premises --

-- For each function call, this returns a premise that will be used
-- as an index for a constructor.
mkPremises : Graphs → List Call → TC (List Type)
mkPremises graphs calls = go 0 calls
  where
    nCalls = length calls
    -- `go` keeps track of which premise we are at, starting from 0.
    go : Nat → List Call → TC (List Type)
    go _ [] = pure []
    go n (call@(record {call = fName; args = args; nNested = _}) ∷ cs) with lookupₙ fName graphs
    ... | nothing =
      typeError (strErr "graph-me: graph of function " ∷
                        nameErr fName ∷
                        strErr " not found" ∷ [])
    ... | just gName = do
      -- To reach the arguments to the call, the indices in the arguments to
      -- the call need to jump over the new binders, as well as any premises
      -- that are already processed. The nested calls also need to be replaced
      -- with variables pointing to the new binders.
      args' ← reindexCallArgs (nCalls + n) n call
      -- The final argument to the premise is always at index `nCalls - 1`.
      let finalArgs = args' ++ (vArg (var (nCalls - 1) []) ∷ [])
      rest ← go (suc n) cs
      pure $ def gName finalArgs ∷ rest

-- Defining the arguments to the final index of the constructor

-- The resulting term arguments represent all arguments to the final index
-- of a constructor, except for the final argument. The first argument is the
-- number of function calls, required for weakening any De Bruijn indices.
patterns→args : Nat → List (Arg Pattern) → TC (List (Arg Term))
patterns→args nCalls args = goArgs args
  where
    goArgs : List (Arg Pattern) → TC (List (Arg Term))
    goPat : Pattern → TC Term

    goArgs [] = pure []
    goArgs (arg i p ∷ as) = do
      p'  ← goPat p
      as' ← goArgs as
      pure $ arg i p' ∷ as'

    goPat (con c as) = do
      as' ← goArgs as
      pure $ con c as'
    goPat (dot t)    = pure $ weakenTerm (2 * nCalls) t
    goPat (var i)    = pure $ var (i + 2 * nCalls) []
    goPat (lit l)    = pure $ lit l
    goPat (proj _)   = error "graph-me: copatterns are not supported"
    goPat (absurd _) = error "graph-me: absurd patterns are not supported"

-- Returns only the final argument of the final constructor. It replaces
-- function calls with variables of the hidden binders that represent those
-- calls.
mkFinalArg : Nat → Term → TC (Arg Term)
mkFinalArg nCalls rhs = do
  result , _ ← replaceCalls (2 * nCalls) 0 (weakenTerm (2 * nCalls) rhs)
  pure $ vArg result

-- Building the constructor

Constructor : Set
Constructor = Name × Quantity × Type

-- In the following section, each `something→Π` function takes as final
-- argument the remaining type of the Π type we're constructing. This
-- "threading through" of the remainder can clearly be seen when we call these
-- functions in `mkConstructor`.

-- This turns all items in the telescope to hidden, and converts them to
-- abstractions in a Π type. We exclude the arguments to the graph (first
-- argument) by assuming that the first n items in the telescope correspond
-- to the n parameters of the graph type.
tel→Π : Nat → Telescope → Type → TC Type
tel→Π (suc n) (_ ∷ tel) rest = tel→Π n tel rest
tel→Π (suc _) [] rest =
  error "graph-me: number of graph arguments is greater than the length of the clauses' telescope"
tel→Π zero ((s , arg (arg-info _ m) t) ∷ tel) rest = do
  t' ← tel→Π zero tel rest
  pure $ pi (arg (arg-info hidden m) t) (abs s t')
tel→Π zero    [] rest = pure rest

-- This converts the list of new binders representing the result of function
-- calls to abstractions in a Π type.
binders→Π : List Type → Type → TC Type
binders→Π binders rest = go binders 0 rest
  where
    go : List Type → Nat → Type → TC Type
    go (b ∷ bs) n r = do
      bs' ← go bs (suc n) r
      pure $ pi (hArg b) (abs ("res" ++ₛ (toSubscript ∘ showNat) n) bs')
    go [] _ r = pure r

-- This turns each premise into an abstraction in a Π type.
premises→Π : List Type → Type → TC Type
premises→Π (p ∷ ps) rest = do
  ps' ← premises→Π ps rest
  pure $ pi (vArg p) (abs "_" ps')
premises→Π [] rest = pure rest

mkConstructor : Nat → Name → Graphs → Name → Clause → TC Constructor
mkConstructor nArgs gName graphs cName (clause tel ps rhs) = do
  calls        ← collectCalls rhs
  let nCalls   = length calls
  args         ← patterns→args nCalls ps
  finalArg     ← mkFinalArg nCalls rhs
  binders      ← mkBinders calls
  premises     ← mkPremises graphs calls
  withPremises ← premises→Π premises (def gName (args ++ (finalArg ∷ [])))
  withBinders  ← binders→Π binders withPremises
  conType      ← tel→Π nArgs tel withBinders
  pure $ cName , quantity-ω , conType
mkConstructor _ _ _ _ (absurd-clause _ _) =
  error "graph-me: absurd clauses are not supported"

mkConstructors : Nat → Name → Graphs → List Name → Definition → TC (List Constructor)
mkConstructors nArgs gName graphs consNames (function clauses) =
  go consNames clauses
  where
    go : List Name → List Clause → TC (List Constructor)
    go [] [] = pure []
    go (cName ∷ cNames) (c ∷ cs) = do
      cons ← mkConstructor nArgs gName graphs cName c
      rest ← go cNames cs
      pure $ cons ∷ rest
    go _ _ =
      error "graph-me: number of constructor names ≠ number of clauses"
mkConstructors _ _ _ _ _ =
  error "graph-me: input is not a function"

-- This function counts the number of function calls in constructor types
nCallsInCons : List Constructor → TC Nat
nCallsInCons cons = go cons
  where
    go        : List Constructor → TC Nat
    goTerm    : Term             → TC Nat
    goArgs    : List (Arg Term)  → TC Nat
    goClause  : Clause           → TC Nat
    goClauses : List Clause      → TC Nat
    goSort    : Sort             → TC Nat

    go [] = pure 0
    go ((_ , _ , ty) ∷ cs) = do
      n  ← goTerm ty
      n' ← go cs
      pure $ n + n'

    goTerm (var _ args) = goArgs args
    goTerm (con _ args) = goArgs args
    goTerm (def f args) = do
      n' ← goArgs args
      call? ← isCall f
      case call? of λ where
        true  → pure $ suc n'
        false → pure n'
    goTerm (lam _ (abs s t)) = goTerm t
    goTerm (pat-lam cs args) = do
      n₁ ← goClauses cs
      n₂ ← goArgs args
      pure $ n₁ + n₂
    goTerm (pi (arg _ t₁) (abs _ t₂)) = do
      n₁ ← goTerm t₁
      n₂ ← goTerm t₂
      pure $ n₁ + n₂
    goTerm (agda-sort s) = goSort s
    goTerm (lit _) = pure 0
    goTerm (meta _ args) = goArgs args
    goTerm unknown = pure 0

    goArgs [] = pure 0
    goArgs (arg _ t ∷ as) = do
      n  ← goTerm t
      n' ← goArgs as
      pure $ n + n'

    goClause (clause _ _ t) = goTerm t
    goClause (absurd-clause _ _) = pure 0
    goClauses [] = pure 0
    goClauses (c ∷ cs) = do
      n₁ ← goClause c
      n₂ ← goClauses cs
      pure $ n₁ + n₂

    goSort (set t) = goTerm t
    goSort (lit _) = pure 0
    goSort (prop t) = goTerm t
    goSort (propLit _) = pure 0
    goSort (inf _) = pure 0
    goSort unknown = pure 0
