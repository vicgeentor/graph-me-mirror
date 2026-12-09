module Function.Graph where

open import Function.Graph.Type using (mkGraphType; countArgumentsHeuristic)
open import Function.Graph.Constructors using (Graphs; mkConstructors)

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)
open import graph-me-utils.misc using (_$_; case_of_)
open import graph-me-utils.reflection using (_>>=_; _>>_)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)

mkGraph : Name → Name → List Name → Nat → Graphs → TC ⊤
mkGraph graphName funcName consNames nArgs graphs = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let graphTy = mkGraphType ty
      graphs  = (funcName , graphName) ∷ graphs
  cons ← mkConstructors nArgs graphName graphs consNames d
  declareData graphName nArgs graphTy
  defineData graphName cons

-- The number of arguments to the graph type can also be inferred,
-- by using a heuristic (see `Function.Graph.Base.countArgumentsHeuristic`)
mkGraph' : Name → Name → List Name → Graphs → TC ⊤
mkGraph' graphName funcName consNames graphs = do
  ty ← getType funcName
  mkGraph graphName funcName consNames (countArgumentsHeuristic ty) graphs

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
        n' ← countCallsArgs args
        case d of λ where
          (function _) → pure $ suc n'
          _            → pure n'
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
