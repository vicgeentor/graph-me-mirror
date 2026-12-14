module Function.Graph.Examples.BinaryTree where

data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

data CMP : Set where
  LT EQ GT : CMP

-- cmp : Nat → Nat → CMP
-- cmp x y = case
