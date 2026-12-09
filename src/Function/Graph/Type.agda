module Function.Graph.Type where

-- Generating the type of the function graph

open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Reflection
  using (Type; pi; abs; agda-sort; visible; lit; arg)
open import graph-me-utils.misc using (_$_)
open import graph-me-utils.reflection using (vArg)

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
