module Function.Graph.Examples.InsertWith where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common as Common
open Common.Leq using (_≤ᵇ_; Leq)

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Sigma using (_,_)

-- Instead of using a with-abstraction like
--
-- ```
-- insert : Nat → List Nat → List Nat
-- insert y [] = y ∷ []
-- insert y (x ∷ xs) with y ≤ᵇ x
-- ... | true = y ∷ x ∷ xs
-- ... | false = x ∷ insert y xs
-- ```
--
-- We could instead write a helper function that takes the result
-- of `y ≤ᵇ x` as an argument:

insert : Nat → List Nat → List Nat
insert-helper : Bool → Nat → List Nat → List Nat

insert y [] = y ∷ []
insert y (x ∷ xs) = insert-helper (y ≤ᵇ x) y (x ∷ xs)

-- The first clause is never reached. Is there a better solution for this?
insert-helper _     _ []       = []
insert-helper true  y (x ∷ xs) = y ∷ x ∷ xs
insert-helper false y (x ∷ xs) = x ∷ insert y xs

-- To generate the graph of this version of `insert`, we need to
-- support mutual recursion.
