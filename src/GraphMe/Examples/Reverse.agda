module GraphMe.Examples.Reverse where

open import GraphMe
open import GraphMe.Utils

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Reflection

reverse-acc : {A : Set} (xs acc : List A) → List A
reverse-acc [] acc = acc
reverse-acc (x ∷ xs) acc = reverse-acc xs (x ∷ acc)

unquoteDecl data ReverseAcc constructor base step =
  mkGraph ReverseAcc (quote reverse-acc) (base ∷ step ∷ []) 1

_ : typeOf ReverseAcc ≡ ({A : Set} → List A → List A → List A → Set)
_ = refl

_ : typeOf base ≡ ({A : Set} {ys : List A} → ReverseAcc [] ys ys)
_ = refl

_ : typeOf step ≡ ( {A : Set} {x : A} {xs ys zs : List A}
                  → ReverseAcc xs (x ∷ ys) zs
                  → ReverseAcc (x ∷ xs) ys zs)
_ = refl

-- Correctness

private
  variable
    A : Set
    xs ys zs : List A

ReverseAcc-sound : ReverseAcc xs ys zs → reverse-acc xs ys ≡ zs
ReverseAcc-sound base = refl
ReverseAcc-sound (step r) = ReverseAcc-sound r

ReverseAcc-complete : reverse-acc xs ys ≡ zs → ReverseAcc xs ys zs
ReverseAcc-complete {xs = []} refl = base
ReverseAcc-complete {xs = x ∷ xs} refl = step (ReverseAcc-complete refl)
