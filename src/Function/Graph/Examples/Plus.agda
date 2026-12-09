module Function.Graph.Examples.Plus where

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import GraphMe.Utils.Proofs using (cong)

unquoteDecl data Plus constructor base step =
  mkGraph record { graphName = Plus
                 ; funcName = quote _+_
                 ; consNames = base ∷ step ∷ []
                 ; nArgs = 0
                 ; otherGraphs = []}

_ : typeOf Plus ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf base ≡ ({m : Nat} → Plus zero m m)
_ = refl

_ : typeOf step ≡ ({n m l : Nat} → Plus n m l → Plus (suc n) m (suc l))
_ = refl

-- Correctness

Plus-sound : ∀ {n m l} → Plus n m l → n + m ≡ l
Plus-sound base = refl
Plus-sound (step r) = cong suc (Plus-sound r)

Plus-complete : ∀ {n m l} → n + m ≡ l → Plus n m l
Plus-complete {n = zero} refl = base
Plus-complete {n = suc _} refl = step (Plus-complete refl)
