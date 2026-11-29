module GraphMe.Base where

open import GraphMe.Utils

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Int using (pos; primShowInteger)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Unit using (⊤)

-----------------------------------------------------------------------
-- Graph type --

-- Approach:
-- * We simply add `→ Set` to the type of the function
-- * When we call `declareData` in `GraphMe.mkGraph`, we state how many
--   indices in the generated type correspond to arguments of the graph type
-- * As an alternative, one can also use a heuristic to count the number of
--   arguments from the function type

mkGraphType : Type → Type
mkGraphType (pi a (abs s t)) = pi a (abs s (mkGraphType t))
mkGraphType rest = pi (arg' visible rest) (abs "_" (agda-sort (lit 0)))

-- Instead of providing the number of arguments to `mkGraph`,
-- a user can also generate the number of arguments of the graph type.
-- This function does precisely that, with the following heuristic:
-- we treat every leading argument of type `Set ℓ` in the function
-- definition as a paramater of the graph
countArgumentsHeuristic : Type → Nat
countArgumentsHeuristic (pi (arg i (agda-sort s)) (abs x t)) =
  suc (countArgumentsHeuristic t)
countArgumentsHeuristic _ = 0

-----------------------------------------------------------------------
-- Graph constructors --

-- Approach:
-- * We make a constructor for each clause of the function
-- * Everything in the clauses telescope become hidden arguments, except
--   for the graph arguments (the first n values in the telescope)
-- * For each recursive call, we do multiple things:
--   - Add another hidden argument
--   - Add another constructor index (premise) that represents the
--     recursive call. The inputs to that recursive call become the
--     arguments to that premise, and the final argument is the
--     newly bound hidden variable:
--     * A recursive call looks like `def func-name funcArgs`
--     * Making the premise then looks something like
--       `def graph-name (funcArgs ++ (arg' visible (var i []))`,
--       for some De Bruijn index `i`
-- * The final index of the constructor takes the patterns (LHS of
--   clause) as arguments, plus the RHS as final argument, with
--   recursive calls replaced by the newly bound hidden arguments

-- Collecting information

-- By looking in the RHS of a clause, this returns each recursive call
-- as a list of list of arguments, where each list of arguments represents
-- the arguments passed to a recursive call. The order of the recursive calls
-- is preserved. The number of recursive calls is also returned.
collectRecursiveCalls : Name → Term → TC (Σ (List (List (Arg Term))) (λ _ → Nat))
collectRecursiveCalls fName rhs = do
  recCalls ← go rhs
  returnTC (recCalls , length recCalls)
  where
    go : Term → TC (List (List (Arg Term)))
    goArgs : List (Arg Term) → TC (List (List (Arg Term)))

    go (var x args) = goArgs args
    go (con c args) = goArgs args
    go (def f args) with primQNameEquality fName f
    ... | false = goArgs args
    ... | true  = do
      [] ← goArgs args
        where _ → typeError (strErr "collectRecursiveCalls: nested recursion is not supported" ∷ [])
      returnTC (args ∷ [])
    go (agda-sort s) = returnTC []
    go (lit l) = returnTC []
    go unknown = returnTC []
    go _ =
      typeError (strErr "collectRecursiveCalls: lam, pat-lam, and pi in the RHS are not supported" ∷ [])

    goArgs [] = returnTC []
    goArgs (arg i t ∷ as) = do
      csInT    ← go     t
      csInArgs ← goArgs as
      returnTC (csInT ++ csInArgs)

-- Defining the hidden arguments

-- This turns all items in the telescope to hidden, and converts them
-- to abstractions. We exclude the arguments to the graph by assuming that
-- the first n items in the telescope correspond to the n parameters of the
-- graph type. This should be correct, since we already made sure that we
-- have exactly n graph parameters in `mkGraphType`.
telToPi : Nat -- Number of graph arguments
        → Telescope
        → Type -- The remainder of the graph type
        → Type
telToPi (suc n) (_ ∷ tel) rest = telToPi n tel rest
telToPi zero ((s , arg (arg-info _ m) t) ∷ tel) rest =
  pi (arg (arg-info hidden m) t) (abs s (telToPi zero tel rest))
telToPi _ [] rest = rest

mkBinderTypes : Name → List (List (Arg Term)) → TC (List Type)
mkBinderTypes fName [] =  returnTC []
mkBinderTypes fName calls = do
  ty ← getType fName
  go ty 0 calls
  where
    -- `go` also keeps track of how many binders we already added
    go : Type → Nat → List (List (Arg Term)) → TC (List Type)
    go _ _ [] = returnTC []
    go t n (args ∷ calls) = do
      -- In `resType`, only the function output remains,
      -- albeit with wrong variable indices, if it has any
      resType ← removePiPrefix (length args) t
      -- We replace the variables in `resType`, by utilizing the arguments of
      -- the recursive call, for which we are defining a hidden binder.
      -- These arguments also contain the implicit arguments, which include
      -- variables that might be mentioned in the return type. By substituting
      -- these arguments, we replace any variables in `resType` with the correct
      -- term/variable
      binder ← subst (reverse (unArg args)) resType
      rest ← go t (suc n) calls
      -- Finally, we need all indices in `binder` to jump over the number of binders
      -- we've processed, which is `n`
      returnTC (weaken n binder ∷ rest)

bindersToPi : List Type → Type → Type
bindersToPi bs rest = go bs 0 rest
  where
    go : List Type → Nat → Type → Type
    go (b ∷ bs) n rest =
      pi (arg' hidden b)
         (abs (primStringAppend "res-" (primShowInteger (pos n)))
              (go bs (suc n) rest))
    go [] _ rest = rest

-- Defining the premises --

mkPremises : Name → Nat → List (List (Arg Term)) → TC (List Type)
mkPremises gName nRec calls = go 0 calls
  where
    -- `go` keeps track of which premise we are at, with 0 meaning first
    go : Nat → List (List (Arg Term)) → TC (List Type)
    go _ [] =  returnTC []
    go n (args ∷ calls) = do
      ps ← go (suc n) calls
      -- To reach the arguments to the recursive call, the indices in the
      -- arguments to the recursive call needs to jump over the new binders,
      -- as well as any premises that are already processed in `go`
      let args' = weakenArgs (nRec + n) args
          -- The final argument to the premise is always at index nRec - 1
          finalArgs = args' ++ (arg' visible (var (nRec - 1) []) ∷ [])
      returnTC ((def gName finalArgs) ∷ ps)

premisesToPi : List Type → Type → Type
premisesToPi (p ∷ ps) rest = pi (arg' visible p) (abs "_" (premisesToPi ps rest))
premisesToPi [] rest = rest

-- Defining the arguments to the final index of the constructor

-- The resulting term arguments represent all arguments to the final index
-- of a constructor, except for the final argument. The first argument
-- is the number of recursive call, required for weakening any De Bruijn indices.
patArgsToTermArgs : Nat → List (Arg Pattern) → TC (List (Arg Term))
patToTerm : Nat → Pattern → TC Term

patArgsToTermArgs _    [] = returnTC []
patArgsToTermArgs nRec (arg i p ∷ as) = do
  p' ← patToTerm nRec p
  as' ← patArgsToTermArgs nRec as
  returnTC (arg i p' ∷ as')

patToTerm nRec (con c as) = do
  as' ← patArgsToTermArgs nRec as
  returnTC (con c as')
patToTerm _    (dot t) = returnTC t
patToTerm nRec (var i) = returnTC (var (i + 2 * nRec) [])
patToTerm _    (lit l) = returnTC (lit l)
patToTerm _    (proj _) = typeError (strErr "patToTerm: `proj` is not supported" ∷ [])
patToTerm _    (absurd _) = typeError (strErr "patToTerm: `absurd` is not supported" ∷ [])

-- Makes only the final argument of the final constructor. It replaces
-- recursive calls with variables of the hidden binders that represent the
-- recursive calls
mkFinalArg : Name → Nat → Term → TC (Arg Term)
mkFinalArg fName nRec rhs = do
  result , _ ← go 0 rhs
  returnTC (arg' visible result)
  where
    -- `go` also keeps track of how many recursive calls we've seen, so
    -- we can calculate the correct De Bruijn index
    go : Nat → Term → TC (Σ Term (λ _ → Nat))
    goArgs : Nat → List (Arg Term) → TC (Σ (List (Arg Term)) (λ _ → Nat))

    -- For a variable, its index needs to jump over the premises and new binders,
    -- which is twice the number of recursive calls
    go nSeen (var i args) = do
      args' , nSeen' ← goArgs nSeen args
      returnTC (var (2 * nRec + i) args' , nSeen')
    go nSeen (con c args) = do
      args' , nSeen' ← goArgs nSeen args
      returnTC (con c args' , nSeen')
    go nSeen (def f args) with primQNameEquality fName f
    -- For now, when we see a non-recursive function call, we keep it in the
    -- type of the graph, instead of adding another premise with the type of
    -- the graph of the called function
    ... | false  = do
      args' , nSeen' ← goArgs nSeen args
      returnTC (def f args' , nSeen')
    ... | true   = do
      _ , zero ← goArgs 0 args -- We reset to zero when going into the arguments,
                               -- because we could already have found some recursive calls
                               -- earlier, and `goArgs` would then return `suc n`
        where _ → typeError (strErr "mkFinalArg: nested recursion is not supported" ∷ [])
      -- For a recursice call, we have to make a variable with an index pointing
      -- to the correct new binder. We first jump over the premises and new binders,
      -- and go back to the right binder, depending on how many recursive calls
      -- we've already seen
      returnTC (var (2 * nRec - nSeen - 1) [] , suc (nSeen))
    go nSeen unknown      = returnTC (unknown , nSeen)
    go nSeen (lit l)      = returnTC (lit l , nSeen)
    go nSeen (agda-sort s) = returnTC (agda-sort s , nSeen)
    go _     _ =
      typeError (strErr "mkFinalArg: lam, pat-lam, and pi in the RHS are not supported" ∷ [])

    goArgs nSeen [] = returnTC ([] , nSeen)
    goArgs nSeen (arg i t ∷ args) = do
        t'    , nSeen'  ← go     nSeen t
        args' , nSeen'' ← goArgs nSeen' args
        returnTC (arg i t' ∷ args' , nSeen'')

-- Building the constructor

Constructor : Set
Constructor = (Σ Name (λ _ → Σ Quantity (λ _ → Type)))

-- When all these ingredients are collected, wherein De Bruijn indices are
-- already shifted with the final context in mind, a constructor can be made
-- with the `assemble` function
record Ingredients : Set where
  field
    cons       : Name
    graph      : Name
    tele       : Telescope       -- These are converted to hidden args
    nArgs      : Nat             -- Number of graph arguments
    binders    : List Type       -- Types of the fresh binders, one for each resursive call
    premises   : List Type       -- One premise for each recursive call
    finalArgs  : List (Arg Term) -- Arguments for final index, taken from LSH pattern
                                 -- ++ RHS with recursive calls replaced with
                                 -- variables
open Ingredients

cook : Ingredients → Constructor
cook record { cons      = cName
            ; graph     = gName
            ; tele      = tele
            ; nArgs     = nArgs
            ; binders   = binders
            ; premises  = premises
            ; finalArgs = finalArgs
            } = cName , quantity-ω , π
  where
    finalIndex = def gName finalArgs
    withPremises = premisesToPi premises finalIndex
    withBinders = bindersToPi binders  withPremises
    π = telToPi nArgs tele  withBinders

mkConstructor : Nat → Name → Name → Name → Clause → TC Constructor
mkConstructor nArgs gName fName cName (clause tel ps rhs) = do
  recCalls , nRec ← collectRecursiveCalls fName rhs
  args            ← patArgsToTermArgs nRec ps
  finalArg        ← mkFinalArg fName nRec rhs
  binderTypes     ← mkBinderTypes fName recCalls
  premiseTypes    ← mkPremises gName nRec recCalls
  let ingredients = record { cons      = cName
                           ; graph     = gName
                           ; tele      = tel
                           ; nArgs     = nArgs
                           ; binders   = binderTypes
                           ; premises  = premiseTypes
                           ; finalArgs = args ++ (finalArg ∷ [])
                           }
  returnTC (cook ingredients)
mkConstructor _ _ _ _ (absurd-clause _ _) =
  typeError (strErr "mkConstructor: absurd clauses are not supported" ∷ [])

mkConstructors : Nat → Name → Name → List Name → Definition → TC (List Constructor)
mkConstructors nArgs gName fName cNames (function clauses) =
  go cNames clauses
  where
    go : List Name → List Clause → TC (List Constructor)
    go []               []       = returnTC []
    go (cName ∷ cNames) (c ∷ cs) = do
      cons ← mkConstructor nArgs gName fName cName c
      rest ← go cNames cs
      returnTC (cons ∷ rest)
    go _ _ =
      typeError (strErr "mkConstructors: number of constructor names ≠ number of clauses" ∷ [])
mkConstructors _ _ _ _ _ =
  typeError (strErr "mkConstructors: input is not a function" ∷ [])
