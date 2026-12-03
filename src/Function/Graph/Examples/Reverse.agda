{-# OPTIONS -v tc.unquote.decl:10 -v tc.unquote.def:10 #-}
module Function.Graph.Examples.Reverse where

open import Function.Graph
open import Function.Graph.Utils.Proofs

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Reflection

reverseAcc : {A : Set} (xs acc : List A) → List A
reverseAcc [] acc = acc
reverseAcc (x ∷ xs) acc = reverseAcc xs (x ∷ acc)

unquoteDecl data ReverseAcc constructor base step =
  mkGraph ReverseAcc (quote reverseAcc) (base ∷ step ∷ []) 1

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

ReverseAcc-sound : ReverseAcc xs ys zs → reverseAcc xs ys ≡ zs
ReverseAcc-sound base = refl
ReverseAcc-sound (step r) = ReverseAcc-sound r

ReverseAcc-complete : reverseAcc xs ys ≡ zs → ReverseAcc xs ys zs
ReverseAcc-complete {xs = []} refl = base
ReverseAcc-complete {xs = x ∷ xs} refl = step (ReverseAcc-complete refl)

_ : nCalls ReverseAcc ≡ 0
_ = refl
