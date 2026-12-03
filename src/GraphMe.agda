module GraphMe where

open import GraphMe.Base public
open import GraphMe.Utils

open import Agda.Builtin.List using (List; [])
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

mkGraph : Name → Name → List Name → Nat → TC ⊤
mkGraph graphName funcName constructors nArgs = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let graphTy = mkGraphType ty
  cons ← mkConstructors nArgs graphName funcName constructors d
  declareData graphName nArgs graphTy
  defineData graphName cons

-- The number of arguments to the graph type can also be inferred,
-- by using a heuristic (see `GraphMe.Base.countArgumentsHeuristic`)
mkGraph' : Name → Name → List Name → TC ⊤
mkGraph' graphName funcName constructors = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let nArgs   = countArgumentsHeuristic ty
      graphTy = mkGraphType ty
  cons ← mkConstructors nArgs graphName funcName constructors d
  declareData graphName nArgs graphTy
  defineData graphName cons
