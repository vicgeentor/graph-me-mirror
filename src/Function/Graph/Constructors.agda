module Function.Graph.Constructors where

-- Generating the constructors of the function graph

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _<_)
open import Agda.Builtin.Sigma using (_,_)
open import graph-me-utils.list using (_++_; length; reverse)
open import graph-me-utils.misc using (_$_; _×_; _∘_; case_of_; _==ℕ_)
open import graph-me-utils.string using (_++ₛ_; showNat; toSubscript)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)
open import graph-me-utils.reflection

-- Approach:
-- * We make a constructor for each clause of the function.
-- * Everything in the clauses telescope becomes hidden arguments, except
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
-- of the function the arguments of the call, and the number of nested calls
-- it contains.
Call : Set
Call = Name × List (Arg Term) × Nat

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
      d ← getDefinition f
      case d of λ where
        (function _) → do
          nested ← goArgs args
          pure $ nested ++ ((f , args , length nested) ∷ [])
        _ → goArgs args
    go (agda-sort s) = pure []
    go (lit _)       = pure []
    go unknown       = pure []
    go (lam _ _) =
      error "collectCalls: lambdas in the RHS are not supported"
    go (pat-lam _ _) =
      error "collectCalls: pattern lambdas in the RHS are not supported"
    go (pi _ _) =
      error "collectCalls: Π types in the RHS are not supported"
    go (meta _ _) =
      error "collectCalls: meta variables in the RHS are not supported"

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
replaceCalls     : Nat → Nat → Term            → TC (Term × Nat)
replaceCallsArgs : Nat → Nat → List (Arg Term) → TC (List (Arg Term) × Nat)

replaceCalls base n (var i args) = do
  args' , n' ← replaceCallsArgs base n args
  pure $ var i args' , n'
replaceCalls base n (con c args) = do
  args' , n' ← replaceCallsArgs base n args
  pure $ con c args' , n'
replaceCalls base n (def f args) = do
  d ← getDefinition f
  args' , n' ← replaceCallsArgs base n args
  case d of λ where
    (function _) → do
      assert (n' < base) "replaceCalls: call number exceeds the base offset"
      pure $ var (base - n' - 1) [] , suc n'
    _ → do
      pure $ def f args' , n'
replaceCalls _ n (lit l) = pure $ lit l , n
replaceCalls _ n unknown = pure $ unknown , n
replaceCalls _ _ (lam v t) =
  error "replaceCalls: lambdas in the RHS are not supported"
replaceCalls _ _ (pat-lam cs args) =
  error "replaceCalls: pattern lambdas in the RHS are not supported"
replaceCalls _ _ (pi a b) =
  error "replaceCalls: Π types in the RHS are not supported"
replaceCalls _ _ (meta x x₁) =
  error "replaceCalls: meta variables in the RHS are not supported"
replaceCalls _ _ (agda-sort s) =
  error "replaceCalls: Agda sorts in the RHS are not supported"

replaceCallsArgs base n [] = pure $ [] , n
replaceCallsArgs base n (arg i t ∷ as) = do
  t' , n'   ← replaceCalls base n t
  as' , n'' ← replaceCallsArgs base n' as
  pure $ arg i t' ∷ as' , n''

-- Defining the hidden arguments

-- For each function call, this returns a type for the hidden binder
-- representing the result of that call.
-- TODO: if the type of a binder depends on the result of another function call
-- in the rhs, then then it should point to the other hidden binder representing
-- that call. We could maybe utilize `replaceCalls` here.
mkBinders : List Call → TC (List Type)
mkBinders calls = go 0 calls
  where
    -- `go` keeps track of how many binders we already added.
    go : Nat → List Call → TC (List Type)
    go _ [] = pure []
    go n ((fName , args , nNested) ∷ calls) = do
      ty ← getType fName
      -- In `resType`, only the function output remains, albeit with wrong variable
      -- indices, if it has any. We assume that the function is called with all
      -- required arguments (i.e. we don't support partially applied functions yet).
      resType ← peel (length args) ty
      -- We replace the variables in `resType`, by utilizing the arguments of
      -- the call, for which we are defining a hidden binder. These arguments
      -- also contain the implicit arguments, which include variables that might
      -- be mentioned in the return type. By substituting these arguments,
      -- we replace any variables in `resType` with the correct term/variable.
      binder ← subst (reverse (unArgs args)) resType
      rest   ← go (suc n) calls
      -- Finally, we need all indices in `binder` to jump over the number of binders
      -- we've processed, which is `n`.
      pure $ weakenTerm n binder ∷ rest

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
    go n ((fName , args , nNested) ∷ cs) with lookupₙ fName graphs
    ... | nothing    = error "mkPremises: graph of function not found"
    ... | just gName = do
      assert (n < nCalls) "mkPremises: premise number out of range"
      -- To reach the arguments to the call, the indices in the arguments to
      -- the call need to jump over the new binders, as well as any premises
      -- that are already processed.
      let weakened = weakenArgs (nCalls + n) args
      -- After that, we replace all the nested calls with variables pointing
      -- to the new binders.
      assert (nNested < suc n) "mkPremises: more nested calls than earlier calls"
      args' , counter ← replaceCallsArgs (nCalls + n) (n - nNested) weakened
      assert (counter ==ℕ n) "mkPremises: call numbering out of sync"
      -- The final argument to the premise is always at index `nCalls - 1`.
      let finalArgs = args' ++ (vArg visible (var (nCalls - 1) []) ∷ [])
      rest ← go (suc n) cs
      pure (def gName finalArgs ∷ rest)

-- Defining the arguments to the final index of the constructor

-- The resulting term arguments represent all arguments to the final index
-- of a constructor, except for the final argument. The first argument
-- is the number of recursive calls, required for weakening any De Bruijn
-- indices.
patterns→args : List Call → List (Arg Pattern) → TC (List (Arg Term))
patterns→args calls args = goArgs args
  where
    nCalls = length calls
    goArgs : List (Arg Pattern) → TC (List (Arg Term))
    goPat : Pattern → TC Term

    goArgs [] = pure []
    goArgs (arg i p ∷ as) = do
      p'  ← goPat p
      as' ← goArgs as
      pure $ arg i p' ∷ as'

    goPat (con c as) = goArgs as >>= λ as' → pure $ con c as'
    goPat (dot t)    = pure $ weakenTerm (2 * nCalls) t
    goPat (var i)    = pure $ var (i + 2 * nCalls) []
    goPat (lit l)    = pure $ lit l
    goPat (proj _)   = error "pattern→args: `proj` is not supported"
    goPat (absurd _) = error "pattern→args: `absurd` is not supported"

-- Returns only the final argument of the final constructor. It replaces
-- function calls with variables of the hidden binders that represent those
-- calls.
mkFinalArg : List Call → Term → TC (Arg Term)
mkFinalArg calls rhs = do
  result , _ ← replaceCalls (2 * nCalls) 0 (weakenTerm (2 * nCalls) rhs)
  pure $ vArg visible result
  where
    nCalls = length calls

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
tel→Π zero ((s , arg (arg-info _ m) t) ∷ tel) rest = do
  t' ← tel→Π zero tel rest
  pure $ pi (arg (arg-info hidden m) t) (abs s t')
tel→Π zero    [] rest = pure rest
tel→Π (suc n) (_ ∷ tel) rest = tel→Π n tel rest
tel→Π (suc _) [] rest = error "tel→Π: number of graph arguments is greater than the length of the telecsope"

-- This converts the list of new binders representing the result of function
-- calls to abstractions in a Π type.
binders→Π : List Type → Type → TC Type
binders→Π bs rest = go bs 0 rest
  where
    go : List Type → Nat → Type → TC Type
    go (b ∷ bs) n rest = do
      bs' ← go bs (suc n) rest
      pure $ pi (vArg hidden b) (abs ("res" ++ₛ (toSubscript ∘ showNat) n) bs')
    go [] _ rest = pure rest

-- This turns each premise into an abstraction in a Π type.
premises→Π : List Type → Type → TC Type
premises→Π (p ∷ ps) rest = do
  ps' ← premises→Π ps rest
  pure $ pi (vArg visible p) (abs "_" ps')
premises→Π [] rest = pure rest

mkConstructor : Nat → Name → Graphs → Name → Clause → TC Constructor
mkConstructor nArgs gName graphs cName (clause tel ps rhs) = do
  calls        ← collectCalls rhs
  args         ← patterns→args calls ps
  finalArg     ← mkFinalArg calls rhs
  binders      ← mkBinders calls
  premises     ← mkPremises graphs calls
  withPremises ← premises→Π premises (def gName (args ++ (finalArg ∷ [])))
  withBinders  ← binders→Π binders withPremises
  conType      ← tel→Π nArgs tel withBinders
  pure $ cName , quantity-ω , conType
mkConstructor _ _ _ _ (absurd-clause _ _) =
  error "mkConstructor: absurd clauses are not supported"

mkConstructors : Nat → Name → Graphs → List Name → Definition → TC (List Constructor)
mkConstructors nArgs gName graphs cNames (function clauses) =
  go cNames clauses
  where
    go : List Name → List Clause → TC (List Constructor)
    go [] [] = pure []
    go (cName ∷ cNames) (c ∷ cs) = do
      cons ← mkConstructor nArgs gName graphs cName c
      rest ← go cNames cs
      pure $ cons ∷ rest
    go _ _ =
      error "mkConstructors: number of constructor names ≠ number of clauses"
mkConstructors _ _ _ _ _ =
  error "mkConstructors: input is not a function"

-- This function counts the number of function calls in the RHS of
nCallsInCons : List Constructor → TC Nat
nCallsInCons calls = go calls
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

    goTerm (var i args) = goArgs args
    goTerm (con c args) = goArgs args
    goTerm (def f args) = do
      d  ← getDefinition f
      n' ← goArgs args
      case d of λ where
        (function _) → pure $ suc n'
        _            → pure n'
    goTerm (lam v (abs s t)) = goTerm t
    goTerm (pat-lam cs args) = do
      n₁ ← goClauses cs
      n₂ ← goArgs args
      pure $ n₁ + n₂
    goTerm (pi (arg i t₁) (abs s t₂)) = do
      n₁ ← goTerm t₁
      n₂ ← goTerm t₂
      pure $ n₁ + n₂
    goTerm (agda-sort s) = goSort s
    goTerm (lit l) = pure 0
    goTerm (meta x args) = goArgs args
    goTerm unknown = pure 0

    goArgs [] = pure 0
    goArgs (arg i t ∷ as) = do
      n  ← goTerm t
      n' ← goArgs as
      pure $ n + n'

    goClause (clause tel ps t) = goTerm t
    goClause (absurd-clause tel ps) = pure 0
    goClauses [] = pure 0
    goClauses (c ∷ cs) = do
      n₁ ← goClause c
      n₂ ← goClauses cs
      pure $ n₁ + n₂

    goSort (set t) = goTerm t
    goSort (lit n) = pure 0
    goSort (prop t) = goTerm t
    goSort (propLit n) = pure 0
    goSort (inf n) = pure 0
    goSort unknown = pure 0
