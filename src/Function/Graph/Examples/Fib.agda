{-# OPTIONS -v tc.unquote.decl:10 -v tc.unquote.def:10 #-}
module Function.Graph.Examples.Fib where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common
  using (Plus; Plus-sound; Plus-complete)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong₂; trans)

fib : Nat → Nat
fib zero = 0
fib (suc zero) = 1
fib (suc (suc n)) = fib (suc n) + fib n

unquoteDecl data Fib constructor base₀ base₁ step =
  mkGraph record { graphName = Fib
                 ; funcName = quote fib
                 ; consNames = base₀ ∷ base₁ ∷ step ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote _+_ , quote Plus) ∷ []}

_ : typeOf Fib ≡ (Nat → Nat → Set)
_ = refl

_ : typeOf base₀ ≡ Fib 0 0
_ = refl

_ : typeOf base₁ ≡ Fib 1 1
_ = refl

_ : typeOf step ≡ ( {n res₀ res₁ res₂ : Nat}
                  → Fib (suc n) res₀
                  → Fib n res₁
                  → Plus res₀ res₁ res₂
                  → Fib (suc (suc n)) res₂)
_ = refl

-- Correctness

Fib-sound : ∀ {n m} → Fib n m → fib n ≡ m
Fib-sound base₀ = refl
Fib-sound base₁ = refl
Fib-sound (step r₁ r₂ r₊) =
  trans (cong₂ _+_ (Fib-sound r₁) (Fib-sound r₂)) (Plus-sound r₊)

Fib-complete : ∀ {n m} → fib n ≡ m → Fib n m
Fib-complete {n = zero} refl = base₀
Fib-complete {n = suc zero} refl = base₁
Fib-complete {n = suc (suc _)} refl =
  step (Fib-complete refl) (Fib-complete refl) (Plus-complete refl)
