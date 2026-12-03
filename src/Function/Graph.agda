module Function.Graph where

open import Function.Graph.Base
open import Function.Graph.Utils.Reflection

open import Agda.Builtin.List using (List; [])
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit using (⊤)

mkGraph : Name → Name → List Name → Nat → TC ⊤
mkGraph graphName funcName consNames nArgs = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let graphTy = mkGraphType ty
  cons ← mkConstructors nArgs ty graphName funcName consNames d
  declareData graphName nArgs graphTy
  defineData graphName cons

-- The number of arguments to the graph type can also be inferred,
-- by using a heuristic (see `Function.Graph.Base.countArgumentsHeuristic`)
mkGraph' : Name → Name → List Name → TC ⊤
mkGraph' graphName funcName consNames = do
  ty ← getType funcName
  mkGraph graphName funcName consNames (countArgumentsHeuristic ty)

-- re-export some parts of Base
open import Function.Graph.Base public
  using (typeOf; nCalls)
