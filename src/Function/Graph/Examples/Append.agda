{-# OPTIONS -v tc.unquote.decl:10 -v tc.unquote.def:10 #-}
module Function.Graph.Examples.Append where

open import Function.Graph using (mkGraph; typeOf; nCalls)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import graph-me-utils.proofs using (cong)

_++_ : {A : Set} (xs ys : List A) → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

unquoteDecl data Append constructor base step =
  mkGraph Append (quote _++_) (base ∷ step ∷ []) 1 []

_ : typeOf Append ≡ ({A : Set} → List A → List A → List A → Set)
_ = refl

_ : typeOf base ≡ ({A : Set} {ys : List A} → Append [] ys ys)
_ = refl

_ : typeOf step ≡ ( {A : Set} {x : A} {xs ys zs : List A}
                  → Append xs ys zs
                  → Append (x ∷ xs) ys (x ∷ zs))
_ = refl

-- Correctness

Append-sound : ∀ {A} {xs ys zs : List A} → Append xs ys zs → xs ++ ys ≡ zs
Append-sound base = refl
Append-sound (step r) = cong (_ ∷_) (Append-sound r)

Append-complete : ∀ {A} {xs ys zs : List A} → xs ++ ys ≡ zs → Append xs ys zs
Append-complete {xs = []} refl = base
Append-complete {xs = _ ∷ _} refl = step (Append-complete refl)

_ : nCalls Append ≡ 0
_ = refl
