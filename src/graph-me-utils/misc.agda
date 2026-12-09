module graph-me-utils.misc where

-- Miscellaneous helpers

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ)

_×_ : (A B : Set) → Set
A × B = Σ A (λ _ → B)

infixr 2 _×_

_$_ : ∀ {a b} {A : Set a} {B : A → Set b} → ((x : A) → B x) → ((x : A) → B x)
f $ x = f x

infixr -1 _$_

_∘_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
f ∘ g = λ x → f (g x)

infixr 9 _∘_

case_of_ : ∀ {a b} {A : Set a} {B : Set b} → A → (A → B) → B
case x of f = f x

infix 0 case_of_

_==ℕ_ : Nat → Nat → Bool
zero ==ℕ zero = true
(suc n) ==ℕ (suc m) = n ==ℕ m
_ ==ℕ _ = false
