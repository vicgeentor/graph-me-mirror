module GraphMe.Examples.Fib where

open import GraphMe
open import GraphMe.Utils

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Reflection

fib : Nat → Nat
fib zero = 0
fib (suc zero) = 1
fib (suc (suc n)) = fib (suc n) + fib n

unquoteDecl data Fib constructor base-0 base-1 step =
  mkGraph Fib (quote fib) (base-0 ∷ base-1 ∷ step ∷ []) 0

-- For this example, we could also call `mkGraph'`,
-- without specifying the number of arguments
unquoteDecl data Fib' constructor base-0' base-1' step' =
  mkGraph' Fib' (quote fib) (base-0' ∷ base-1' ∷ step' ∷ [])

_ : typeOf Fib ≡ (Nat → Nat → Set)
_ = refl

_ : typeOf base-0 ≡ Fib 0 0
_ = refl

_ : typeOf base-1 ≡ Fib 1 1
_ = refl

-- For now, the call to `_+_` is fine
_ : typeOf step ≡ ( {n res-0 res-1 : Nat}
                  → Fib (suc n) res-0
                  → Fib n res-1
                  → Fib (suc (suc n)) (res-0 + res-1)
                  )
_ = refl

-- Correctness

Fib-sound : {n m : Nat} → Fib n m → fib n ≡ m
Fib-sound base-0 = refl
Fib-sound base-1 = refl
Fib-sound (step r₁ r₂) = cong₂ (_+_) (Fib-sound r₁) (Fib-sound r₂)

Fib-complete : {n m : Nat} → fib n ≡ m → Fib n m
Fib-complete {zero} {m} refl = base-0
Fib-complete {suc zero} {.(fib 1)} refl = base-1
Fib-complete {suc (suc n)} {.(fib (suc (suc n)))} refl =
  step (Fib-complete refl) (Fib-complete refl)
