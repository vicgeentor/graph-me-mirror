module Function.Graph.Examples.Insert where

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong₂; trans)

-- If --

infix 0 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if true  then t else e = t
if false then t else e = e

unquoteDecl data If constructor left right =
  mkGraph record { graphName = If
                 ; funcName = quote if_then_else_
                 ; consNames = left ∷ right ∷ []
                 ; nArgs = 1
                 ; otherGraphs = []}

_ : typeOf If ≡ ({A : Set} → Bool → A → A → A → Set)
_ = refl

_ : typeOf left ≡ ({A : Set} {t e : A} → If true t e t)
_ = refl

_ : typeOf right ≡ ({A : Set} {t e : A} → If false t e e)
_ = refl

-- Correctness

If-sound : ∀ {A p} {t e res : A}
         → If p t e res → (if p then t else e) ≡ res
If-sound left = refl
If-sound right = refl

If-complete : ∀ {A p} {t e res : A}
            → (if p then t else e) ≡ res
            → If p t e res
If-complete {p = true} refl = left
If-complete {p = false} refl = right

-- Less than or equal --

infix 4 _≤ᵇ_
_≤ᵇ_ : Nat → Nat → Bool
zero    ≤ᵇ zero    = true
zero    ≤ᵇ suc m   = true
suc n ≤ᵇ zero      = false
(suc n) ≤ᵇ (suc m) = n ≤ᵇ m

unquoteDecl data Leq constructor base₀ baseₛ stop stepₗ =
  mkGraph record { graphName = Leq
                 ; funcName = quote _≤ᵇ_
                 ; consNames = base₀ ∷ baseₛ ∷ stop ∷ stepₗ ∷ []
                 ; nArgs = 0
                 ; otherGraphs = []}

_ : typeOf Leq ≡ (Nat → Nat → Bool → Set)
_ = refl

_ : typeOf base₀ ≡ (Leq zero zero true)
_ = refl

_ : typeOf baseₛ ≡ ({m : Nat} → Leq zero (suc m) true)
_ = refl

_ : typeOf stop ≡ ({n : Nat} → Leq (suc n) zero false)
_ = refl

_ : typeOf stepₗ ≡ ( {m n : Nat} {res : Bool}
                  → Leq m n res → Leq (suc m) (suc n) res)
_ = refl

-- Correctness

Leq-sound : ∀ {n m res} → Leq n m res → (n ≤ᵇ m) ≡ res
Leq-sound base₀ = refl
Leq-sound baseₛ = refl
Leq-sound stop  = refl
Leq-sound (stepₗ r) = Leq-sound r

Leq-complete : ∀ {n m res} → (n ≤ᵇ m) ≡ res → Leq n m res
Leq-complete {n = zero} {m = zero} refl = base₀
Leq-complete {n = zero} {m = suc m} refl = baseₛ
Leq-complete {n = suc n} {m = zero} refl = stop
Leq-complete {n = suc n} {m = suc m} refl = stepₗ (Leq-complete refl)

-- Insert --

insert : Nat → List Nat → List Nat
insert y [] = y ∷ []
insert y (x ∷ xs) = if y ≤ᵇ x then y ∷ x ∷ xs else x ∷ insert y xs

unquoteDecl data Insert constructor base step =
  mkGraph record { graphName = Insert
                 ; funcName = quote insert
                 ; consNames = base ∷ step ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote if_then_else_ , quote If) ∷
                                 (quote _≤ᵇ_ , quote Leq) ∷ []}

_ : typeOf Insert ≡ (Nat → List Nat → List Nat → Set)
_ = refl

_ : typeOf base ≡ ({y : Nat} → Insert y [] (y ∷ []))
_ = refl

_ : typeOf step ≡ ( {y x : Nat} {xs : List Nat} {res-≤ᵇ : Bool} {res-ins res-if : List Nat}
                  → Leq y x res-≤ᵇ
                  → Insert y xs res-ins
                  → If res-≤ᵇ (y ∷ x ∷ xs) (x ∷ res-ins) res-if
                  → Insert y (x ∷ xs) res-if)
_ = refl

-- Correctness

Insert-sound : ∀ {y xs ys} → Insert y xs ys → insert y xs ≡ ys
Insert-sound base = refl
Insert-sound {y = y} {xs = x ∷ xs} (step l r i) =
  trans
    (cong₂
      (λ p ys → if p then y ∷ x ∷ xs else x ∷ ys)
      (Leq-sound l)
      (Insert-sound r))
    (If-sound i)

Insert-complete : ∀ {y xs ys} → insert y xs ≡ ys → Insert y xs ys
Insert-complete {xs = []} refl = base
Insert-complete {xs = _ ∷ _} refl =
  step (Leq-complete refl) (Insert-complete refl) (If-complete refl)
