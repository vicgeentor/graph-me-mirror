module Function.Graph.Examples.Ack where

-- An example of nested recursion: the Ackermann function

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import GraphMe.Utils.Proofs using (cong; trans)

ack : Nat → Nat → Nat
ack 0       m       = suc m
ack (suc n) 0       = ack n 1
ack (suc n) (suc m) = ack n (ack (suc n) m)

unquoteDecl data Ack constructor base step₁ step₂ =
  mkGraph record { graphName = Ack
                 ; funcName = quote ack
                 ; consNames = base ∷ step₁ ∷ step₂ ∷ []
                 ; nArgs = 0
                 ; otherGraphs = []}

_ : typeOf Ack ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf base ≡ ({m : Nat} → Ack 0 m (suc m))
_ = refl

_ : typeOf step₁ ≡ ( {n res : Nat}
                   → Ack n 1 res
                   → Ack (suc n) 0 res)
_ = refl

_ : typeOf step₂ ≡ ( {n m inner outer : Nat}
                   → Ack (suc n) m inner
                   → Ack n inner outer
                   → Ack (suc n) (suc m) outer)
_ = refl

-- Correctness

Ack-sound : ∀ {n m res} → Ack n m res → ack n m ≡ res
Ack-sound base = refl
Ack-sound (step₁ r) = Ack-sound r
Ack-sound (step₂ {n = n} inner outer) =
  trans (cong (ack n) (Ack-sound inner)) (Ack-sound outer)

Ack-complete : ∀ {n m res} → ack n m ≡ res → Ack n m res
Ack-complete {n = zero} refl = base
Ack-complete {n = suc n} {m = zero} refl =
  step₁ (Ack-complete refl)
Ack-complete {n = suc n} {m = suc m} refl =
  step₂ (Ack-complete refl) (Ack-complete refl)
