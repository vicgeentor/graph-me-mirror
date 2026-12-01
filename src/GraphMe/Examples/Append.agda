module GraphMe.Examples.Append where

open import GraphMe
open import GraphMe.Utils hiding (_++_)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection

_++_ : {A : Set} (xs ys : List A) → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

unquoteDecl data Append constructor base step =
  mkGraph Append (quote _++_) (base ∷ step ∷ []) 1

-- For this example, we could also call `mkGraph'`,
-- without specifying the number of arguments
unquoteDecl data Append' constructor base' step' =
  mkGraph' Append' (quote _++_) (base' ∷ step' ∷ [])

_ : typeOf Append ≡ ({A : Set} → List A → List A → List A → Set)
_ = refl

_ : typeOf base ≡ ({A : Set} {ys : List A} → Append [] ys ys)
_ = refl

_ : typeOf step ≡ ( {A : Set} {x : A} {xs ys zs : List A}
                  → Append xs ys zs
                  → Append (x ∷ xs) ys (x ∷ zs))
_ = refl

-- Correctness

private
  variable
    A : Set
    xs ys zs : List A

Append-sound : Append xs ys zs → xs ++ ys ≡ zs
Append-sound base = refl
Append-sound (step r) = cong (_ ∷_) (Append-sound r)

Append-complete : xs ++ ys ≡ zs → Append xs ys zs
Append-complete {xs = []} refl = base
Append-complete {xs = x ∷ xs} refl = step (Append-complete refl)
