module Function.Graph where

open import Function.Graph.Type using (mkGraphType; countArgumentsHeuristic)
open import Function.Graph.Constructors using (mkConstructors; nCallsInCons)

open import Agda.Builtin.List using (List; _∷_)
open import Agda.Builtin.Nat using (Nat; _==_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)
open import GraphMe.Utils.Reflection using (_>>=_; _>>_; assert)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)

-- We expose `Graphs` in the API
open import Function.Graph.Constructors public
  using (Graphs)

record Parts : Set where
  field
    graphName   : Name
    funcName    : Name
    consNames   : List Name
    nArgs       : Nat
    otherGraphs : Graphs

mkGraph : Parts → TC ⊤
mkGraph record { graphName = graphName
               ; funcName = funcName
               ; consNames = consNames
               ; nArgs = nArgs
               ; otherGraphs = otherGraphs} = do
  ty ← getType funcName
  d  ← getDefinition funcName
  let graphTy = mkGraphType ty
      graphs = (funcName , graphName) ∷ otherGraphs
  cons ← mkConstructors nArgs graphName graphs consNames d
  declareData graphName nArgs graphTy
  defineData graphName cons
  n ← nCallsInCons cons
  assert (n == 0) "mkGraph: there are function calls in the type of the constructors"

-- The number of arguments to the graph type can also be inferred,
-- by using a heuristic (see `Function.Graph.Type.countArgumentsHeuristic`)
record Parts' : Set where
  field
    graphName   : Name
    funcName    : Name
    consNames   : List Name
    otherGraphs : Graphs

mkGraph' : Parts' → TC ⊤
mkGraph' record { graphName = graphName
                ; funcName = funcName
                ; consNames = consNames
                ; otherGraphs = otherGraphs} = do
  ty ← getType funcName
  mkGraph record { graphName = graphName
                 ; funcName = funcName
                 ; consNames = consNames
                 ; nArgs = countArgumentsHeuristic ty
                 ; otherGraphs = otherGraphs}

macro
  -- Useful macro for inspecting generated function graphs
  typeOf : Name → Term → TC ⊤
  typeOf n hole = do
    ty ← getType n
    unify hole ty
