module Function.Graph where

open import Function.Graph.Type using (mkGraphType; countArgumentsHeuristic)
open import Function.Graph.Constructors using (Graphs; mkConstructors; nCallsInCons)

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)
open import graph-me-utils.misc using (_$_; case_of_; _==ℕ_)
open import graph-me-utils.reflection using (_>>=_; _>>_; assert)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)

mkGraph : Name → Name → List Name → Nat → Graphs → TC ⊤
mkGraph graphName funcName consNames nArgs graphs = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let graphTy = mkGraphType ty
      graphs' = (funcName , graphName) ∷ graphs
  cons ← mkConstructors nArgs graphName graphs' consNames d
  declareData graphName nArgs graphTy
  defineData graphName cons
  n    ← nCallsInCons cons
  assert (n ==ℕ 0) "mkGraph: There are function calls in the type of the constructors"

-- The number of arguments to the graph type can also be inferred,
-- by using a heuristic (see `Function.Graph.Base.countArgumentsHeuristic`)
mkGraph' : Name → Name → List Name → Graphs → TC ⊤
mkGraph' graphName funcName consNames graphs = do
  ty ← getType funcName
  mkGraph graphName funcName consNames (countArgumentsHeuristic ty) graphs

macro
  -- Useful macro for inspecting generated function graphs
  typeOf : Name → Term → TC ⊤
  typeOf name' hole = do
    ty ← getType name'
    unify hole ty
