module Function.Graph.Examples.Common where

-- Some graphs of common functions like _+_ and _*_,
-- along with their soundness and completeness proofs.

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong; cong₂; trans)

-- Plus --

unquoteDecl data Plus constructor baseₚ stepₚ =
  mkGraph record { graphName = Plus
                 ; funcName = quote _+_
                 ; consNames = baseₚ ∷ stepₚ ∷ []
                 ; nArgs = 0
                 ; otherGraphs = []}

_ : typeOf Plus ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf baseₚ ≡ ({m : Nat} → Plus zero m m)
_ = refl

_ : typeOf stepₚ ≡ ( {n m l : Nat}
                   → Plus n m l
                   → Plus (suc n) m (suc l))
_ = refl

-- Correctness

Plus-sound : ∀ {n m l} → Plus n m l → n + m ≡ l
Plus-sound baseₚ = refl
Plus-sound (stepₚ r) = cong suc (Plus-sound r)

Plus-complete : ∀ {n m l} → n + m ≡ l → Plus n m l
Plus-complete {n = zero} refl = baseₚ
Plus-complete {n = suc _} refl = stepₚ (Plus-complete refl)

-- Mult --

unquoteDecl data Mult constructor baseₘ stepₘ =
  mkGraph record { graphName = Mult
                 ; funcName = quote _*_
                 ; consNames = baseₘ ∷ stepₘ ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote _+_ , quote Plus) ∷ []}

_ : typeOf Mult ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf baseₘ ≡ ({m : Nat} → Mult zero m zero)
_ = refl

_ : typeOf stepₘ ≡ ( {n m resₘ resₚ : Nat}
                   → Mult n m resₘ
                   → Plus m resₘ resₚ
                   → Mult (suc n) m resₚ)
_ = refl

-- Correctness

Mult-sound : ∀ {n m l} → Mult n m l → n * m ≡ l
Mult-sound baseₘ = refl
Mult-sound (stepₘ m p) =
  trans (cong (_ +_) (Mult-sound m)) (Plus-sound p)

Mult-complete : ∀ {n m l} → n * m ≡ l → Mult n m l
Mult-complete {n = zero} refl = baseₘ
Mult-complete {n = suc n} refl =
  stepₘ (Mult-complete refl) (Plus-complete refl)
