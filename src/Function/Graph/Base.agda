module Function.Graph.Base where

open import Function.Graph.Utils.List
open import Function.Graph.Utils.Miscellaneous
open import Function.Graph.Utils.Reflection

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)
open import Agda.Builtin.Reflection

-----------------------------------------------------------------------
-- Graph type --

-- Approach:
-- * We simply add `→ Set` to the type of the function
-- * When we call `declareData` in `Function.Graph.mkGraph`, we state how many
--   indices in the generated type correspond to arguments of the graph type
-- * As an alternative, one can also use a heuristic to count the number of
--   arguments from the function type

mkGraphType : Type → Type
mkGraphType (pi a (abs s t)) = pi a (abs s (mkGraphType t))
mkGraphType rest = pi (vArg visible rest) (abs "_" (agda-sort (lit 0)))

-- Instead of providing the number of arguments to `mkGraph`,
-- a user can also generate the number of arguments of the graph type.
-- This function does precisely that, with the following heuristic:
-- we treat every leading argument of type `Set ℓ` in the function
-- definition as a parameter of the graph
countArgumentsHeuristic : Type → Nat
countArgumentsHeuristic (pi (arg _ (agda-sort _)) (abs _ t)) =
  suc $ countArgumentsHeuristic t
countArgumentsHeuristic _ = 0

-----------------------------------------------------------------------
-- Graph constructors --

-- Approach:
-- * We make a constructor for each clause of the function
-- * Everything in the clauses telescope becomes hidden arguments, except
--   for the graph arguments (the first n values in the telescope)
-- * For each recursive call, we do multiple things:
--   - Add another hidden argument
--   - Add another constructor index (premise) that represents the
--     recursive call. The inputs to that recursive call become the
--     arguments to that premise, and the final argument is the
--     newly bound hidden variable:
--     * A recursive call looks like `def func-name funcArgs`
--     * Making the premise then looks something like
--       `def graph-name (funcArgs ++ (vArg visible (var i [])))`,
--       for some De Bruijn index `i`
-- * The final index of the constructor takes the patterns (LHS of
--   clause) as arguments, plus the RHS as final argument, with
--   recursive calls replaced by the newly bound hidden arguments

-- Collecting information

-- By looking in the RHS of a clause, this returns each recursive call
-- as a list of list of arguments, where each list of arguments represents
-- the arguments passed to a recursive call. The order of the recursive calls
-- is preserved
collectRecursiveCalls : Name → Term → TC (List (List (Arg Term)))
collectRecursiveCalls fName rhs = go rhs
  where
    go : Term → TC (List (List (Arg Term)))
    goArgs : List (Arg Term) → TC (List (List (Arg Term)))

    go (var _ args) = goArgs args
    go (con _ args) = goArgs args
    go (def f args) with fName ==ₙ f
    ... | false = goArgs args
    ... | true  = do
      [] ← goArgs args
        where _ → error "collectRecursiveCalls: nested recursion is not supported"
      pure (args ∷ [])
    go (agda-sort _) = pure []
    go (lit _)       = pure []
    go unknown       = pure []
    go (lam _ _) =
      error "collectRecursiveCalls: lambdas in the RHS are not supported"
    go (pat-lam _ _) =
      error "collectRecursiveCalls: pattern lambdas in the RHS are not supported"
    go (pi _ _) =
      error "collectRecursiveCalls: π-abstractions in the RHS are not supported"
    go (meta _ _) =
      error "collectRecursiveCalls: meta variables in the RHS are not supported"

    goArgs [] = pure []
    goArgs (arg _ t ∷ as) = do
      csInT    ← go     t
      csInArgs ← goArgs as
      pure $ csInT ++ csInArgs

-- Defining the hidden arguments

-- For each recursive call, this returns a type for the hidden binder
-- representing the result of that recursive call
mkBinders : Name → Type → List (List (Arg Term)) → TC (List Type)
mkBinders fName ty calls = go ty 0 calls
  where
    -- `go` also keeps track of how many binders we already added
    go : Type → Nat → List (List (Arg Term)) → TC (List Type)
    go _ _ [] = pure []
    go t n (args ∷ calls) = do
      -- In `resType`, only the function output remains, albeit with wrong variable
      -- indices, if it has any. We assume that the function is called with all
      -- required arguments (i.e. we don't support partially applied functions yet)
      resType ← peel (length args) t
      -- We replace the variables in `resType`, by utilizing the arguments of
      -- the recursive call, for which we are defining a hidden binder.
      -- These arguments also contain the implicit arguments, which include
      -- variables that might be mentioned in the return type. By substituting
      -- these arguments, we replace any variables in `resType` with the correct
      -- term/variable
      binder  ← subst (reverse (unArgs args)) resType
      rest    ← go t (suc n) calls
      -- Finally, we need all indices in `binder` to jump over the number of binders
      -- we've processed, which is `n`
      pure $ weakenTerm n binder ∷ rest

-- Defining the premises --

-- For each recursive call, this returns a premise that will be used
-- as an index for a constructor
mkPremises : Name → List (List (Arg Term)) → List Type
mkPremises gName calls = go 0 calls
  where
    nRec = length calls
    -- `go` keeps track of which premise we are at, with 0 meaning first
    go : Nat → List (List (Arg Term)) → List Type
    go _ [] = []
    go n (args ∷ calls) =
      -- To reach the arguments to the recursive call, the indices in the
      -- arguments to the recursive call needs to jump over the new binders,
      -- as well as any premises that are already processed in `go`
      let args' = weakenArgs (nRec + n) args
          -- The final argument to the premise is always at index nRec - 1
          finalArgs = args' ++ (vArg visible (var (nRec - 1) []) ∷ [])
      in def gName finalArgs ∷ go (suc n) calls

-- Defining the arguments to the final index of the constructor

-- The resulting term arguments represent all arguments to the final index
-- of a constructor, except for the final argument. The first argument
-- is the number of recursive calls, required for weakening any De Bruijn indices.
patterns→args : Nat → List (Arg Pattern) → TC (List (Arg Term))
pattern→term  : Nat → Pattern → TC Term

patterns→args _    [] = pure []
patterns→args nRec (arg i p ∷ as) = do
  p'  ← pattern→term nRec p
  as' ← patterns→args nRec as
  pure $ arg i p' ∷ as'

pattern→term nRec (con c as) = do
  as' ← patterns→args nRec as
  pure $ con c as'
pattern→term nRec (dot t)    = pure $ weakenTerm (2 * nRec) t
pattern→term nRec (var i)    = pure $ var (i + 2 * nRec) []
pattern→term _    (lit l)    = pure $ lit l
pattern→term _    (proj _)   = error "pattern→term: `proj` is not supported"
pattern→term _    (absurd _) = error "pattern→term: `absurd` is not supported"

-- Makes only the final argument of the final constructor. It replaces
-- recursive calls with variables of the hidden binders that represent the
-- recursive calls
mkFinalArg : Name → Nat → Term → TC (Arg Term)
mkFinalArg fName nRec rhs = do
  result , _ ← go 0 rhs
  pure $ vArg visible result
  where
    -- `go` also keeps track of how many recursive calls we've seen, so
    -- we can calculate the correct De Bruijn index
    go     : Nat → Term → TC (Term × Nat)
    goArgs : Nat → List (Arg Term) → TC ((List (Arg Term)) × Nat)

    -- For a variable, its index needs to jump over the premises and new binders,
    -- which is twice the number of recursive calls
    go nSeen (var i args) = do
      args' , nSeen' ← goArgs nSeen args
      pure $ var (2 * nRec + i) args' , nSeen'
    go nSeen (con c args) = do
      args' , nSeen' ← goArgs nSeen args
      pure $ con c args' , nSeen'
    go nSeen (def f args) with fName ==ₙ f
    -- For now, when we see a non-recursive function call, we keep it in the
    -- type of the graph, instead of adding another premise with the type of
    -- the graph of the called function
    ... | false  = do
      args' , nSeen' ← goArgs nSeen args
      pure $ def f args' , nSeen'
    ... | true   = do
      _ , zero ← goArgs 0 args -- We reset to zero when going into the arguments,
                               -- because we could already have found some recursive calls
                               -- earlier, and `goArgs` would then return `suc n`
        where _ → error "mkFinalArg: nested recursion is not supported"
      -- For a recursive call, we have to make a variable with an index pointing
      -- to the correct new binder. We first jump over the premises and new binders,
      -- and go back to the right binder, depending on how many recursive calls
      -- we've already seen
      pure $ var (2 * nRec - nSeen - 1) [] , suc nSeen
    go nSeen unknown       = pure $ unknown , nSeen
    go nSeen (lit l)       = pure $ lit l , nSeen
    go nSeen (agda-sort s) = pure $ agda-sort s , nSeen
    go _ (lam v t) =
      error "mkFinalArg: lambdas in the RHS are not supported"
    go _ (pat-lam cs args) =
      error "mkFinalArg: pattern lambdas in the RHS are not supported"
    go _ (pi a b) =
      error "mkFinalArg: π-abstractions in the RHS are not supported"
    go _ (meta x x₁) =
      error "mkFinalArg: meta variables in the RHS are not supported"

    goArgs nSeen [] = pure ([] , nSeen)
    goArgs nSeen (arg i t ∷ args) = do
      t'    , nSeen'  ← go     nSeen t
      args' , nSeen'' ← goArgs nSeen' args
      pure $ arg i t' ∷ args' , nSeen''

-- Building the constructor

Constructor : Set
Constructor = Name × Quantity × Type

-- This turns all items in the telescope to hidden, and converts them
-- to π-abstractions. We exclude the arguments to the graph by assuming that
-- the first n items in the telescope correspond to the n parameters of the
-- graph type.
tel→π : Nat -- Number of graph arguments
      → Telescope
      → Type -- The remainder of the graph type
      → TC Type
tel→π zero ((s , arg (arg-info _ m) t) ∷ tel) rest = do
  t' ← tel→π zero tel rest
  pure $ pi (arg (arg-info hidden m) t) (abs s t')
tel→π zero    [] rest = pure rest
tel→π (suc n) (_ ∷ tel) rest = tel→π n tel rest
tel→π (suc _) [] rest = error "tel→π: number of graph arguments is greater than the length of the telecsope"

-- This converts the list of new binders representing the result of
-- recursive calls to π-abstractions
binders→π : List Type → Type → TC Type
binders→π bs rest = go bs 0 rest
  where
    go : List Type → Nat → Type → TC Type
    go (b ∷ bs) n rest = do
      bs' ← go bs (suc n) rest
      pure $ pi (vArg hidden b) (abs ("res-" ++ₛ showNat n) bs')
    go [] _ rest = pure rest

-- Turns each premise into a π-abstraction
premises→π : List Type → Type → TC Type
premises→π (p ∷ ps) rest = do
  ps' ← premises→π ps rest
  pure $ pi (vArg visible p) (abs "_" ps')
premises→π [] rest = pure rest

mkConstructor : Nat → Type → Name → Name → Name → Clause → TC Constructor
mkConstructor nArgs fType gName fName cName (clause tel ps rhs) = do
  recCalls         ← collectRecursiveCalls fName rhs
  let nRec         = length recCalls
  args             ← patterns→args nRec ps
  finalArg         ← mkFinalArg fName nRec rhs
  binders          ← mkBinders fName fType recCalls
  let finalIndex   = def gName $ args ++ (finalArg ∷ [])
      premises     = mkPremises gName recCalls
  withPremises     ← premises→π premises finalIndex
  withBinders      ← binders→π binders  withPremises
  conType          ← tel→π nArgs tel withBinders
  pure $ cName , quantity-ω , conType
mkConstructor _ _ _ _ _ (absurd-clause _ _) =
  error "mkConstructor: absurd clauses are not supported"

mkConstructors : Nat → Type → Name → Name → List Name → Definition → TC (List Constructor)
mkConstructors nArgs fType gName fName cNames (function clauses) =
  go cNames clauses
  where
    go : List Name → List Clause → TC (List Constructor)
    go [] [] = pure []
    go (cName ∷ cNames) (c ∷ cs) = do
      cons ← mkConstructor nArgs fType gName fName cName c
      rest ← go cNames cs
      pure $ cons ∷ rest
    go _ _ =
      error "mkConstructors: number of constructor names ≠ number of clauses"
mkConstructors _ _ _ _ _ _ =
  error "mkConstructors: input is not a function"

macro
  -- Useful macros for inspecting generated function graphs --

  typeOf : Name → Term → TC ⊤
  typeOf name' hole = do
    ty ← getType name'
    unify hole ty

  nCalls : Name → Term → TC ⊤
  nCalls name' hole = do
    data-type _ cons ← getDefinition name'
      where _ → typeError $ strErr "nCalls: "
                          ∷ nameErr name'
                          ∷ strErr " is not a data type" ∷ []
    calls ← countCalls cons
    unify hole $ lit (nat calls)
    where
      countCalls        : List Name       → TC Nat
      countCallsTerm    : Term            → TC Nat
      countCallsArgs    : List (Arg Term) → TC Nat
      countCallsDef     : Definition      → TC Nat
      countCallsClause  : Clause          → TC Nat
      countCallsClauses : List Clause     → TC Nat
      countCallsSort    : Sort            → TC Nat

      countCalls [] = pure 0
      countCalls (c ∷ cs) = do
        ty ← getType c
        n  ← countCallsTerm ty
        n' ← countCalls cs
        pure $ n + n'

      countCallsTerm (var i args) = countCallsArgs args
      countCallsTerm (con c args) = countCallsArgs args
      countCallsTerm (def f args) = do
        d  ← getDefinition f
        n  ← countCallsDef d
        n' ← countCallsArgs args
        pure $ n + n'
      countCallsTerm (lam v (abs s t)) = countCallsTerm t
      countCallsTerm (pat-lam cs args) = do
        n₁ ← countCallsClauses cs
        n₂ ← countCallsArgs args
        pure $ n₁ + n₂
      countCallsTerm (pi (arg i t₁) (abs s t₂)) = do
        n₁ ← countCallsTerm t₁
        n₂ ← countCallsTerm t₂
        pure $ n₁ + n₂
      countCallsTerm (agda-sort s) = countCallsSort s
      countCallsTerm (lit l) = pure 0
      countCallsTerm (meta x args) = countCallsArgs args
      countCallsTerm unknown = pure 0

      countCallsArgs [] = pure 0
      countCallsArgs (arg i t ∷ as) = do
        n  ← countCallsTerm t
        n' ← countCallsArgs as
        pure $ n + n'

      countCallsDef (function _) = pure 1
      countCallsDef _            = pure 0

      countCallsClause (clause tel ps t) = countCallsTerm t
      countCallsClause (absurd-clause tel ps) = pure 0
      countCallsClauses [] = pure 0
      countCallsClauses (c ∷ cs) = do
        n₁ ← countCallsClause c
        n₂ ← countCallsClauses cs
        pure $ n₁ + n₂

      countCallsSort (set t) = countCallsTerm t
      countCallsSort (lit n) = pure 0
      countCallsSort (prop t) = countCallsTerm t
      countCallsSort (propLit n) = pure 0
      countCallsSort (inf n) = pure 0
      countCallsSort unknown = pure 0
