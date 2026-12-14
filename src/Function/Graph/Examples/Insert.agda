module Function.Graph.Examples.Insert where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common as Common
open Common.If using (if_then_else_; If; If-sound; If-complete)
open Common.Leq using (_≤ᵇ_; Leq; Leq-sound; Leq-complete)

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong₂; trans)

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
