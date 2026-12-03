module Function.Graph.Utils.Miscellaneous where

-- Miscellaneous helpers

open import Agda.Builtin.Int using (pos; primShowInteger)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ)
open import Agda.Builtin.String using (String; primStringAppend)

_++ₛ_ : String → String → String
s₁ ++ₛ s₂ = primStringAppend s₁ s₂

showNat : Nat → String
showNat n = primShowInteger (pos n)

_×_ : (A B : Set) → Set
A × B = Σ A (λ _ → B)

infixr 2 _×_

infixr -1 _$_
_$_ : ∀ {a b} {A : Set a} {B : A → Set b} → ((x : A) → B x) → ((x : A) → B x)
f $ x = f x

-- re-export _,_
open import Agda.Builtin.Sigma public
  using (_,_)
