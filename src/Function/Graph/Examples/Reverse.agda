{-# OPTIONS -v tc.unquote.decl:10 -v tc.unquote.def:10 #-}
module Function.Graph.Examples.Reverse where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Append
  using (Append; _++_; Append-sound; Append-complete)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong; trans)

-- Fast reverse with an accumulator --

reverseAcc : {A : Set} (xs acc : List A) → List A
reverseAcc [] acc = acc
reverseAcc (x ∷ xs) acc = reverseAcc xs (x ∷ acc)

unquoteDecl data ReverseAcc constructor baseₐ stepₐ =
  mkGraph record { graphName = ReverseAcc
                 ; funcName = quote reverseAcc
                 ; consNames = baseₐ ∷ stepₐ ∷ []
                 ; nArgs = 1
                 ; otherGraphs = []}

_ : typeOf ReverseAcc ≡ ({A : Set} → List A → List A → List A → Set)
_ = refl

_ : typeOf baseₐ ≡ ({A : Set} {ys : List A} → ReverseAcc [] ys ys)
_ = refl

_ : typeOf stepₐ ≡ ( {A : Set} {x : A} {xs ys zs : List A}
                   → ReverseAcc xs (x ∷ ys) zs
                   → ReverseAcc (x ∷ xs) ys zs)
_ = refl

-- Correctness of `ReverseAcc`

ReverseAcc-sound : ∀ {A} {xs ys zs : List A}
                 → ReverseAcc xs ys zs → reverseAcc xs ys ≡ zs
ReverseAcc-sound baseₐ = refl
ReverseAcc-sound (stepₐ r) = ReverseAcc-sound r

ReverseAcc-complete : ∀ {A} {xs ys zs : List A}
                    → reverseAcc xs ys ≡ zs → ReverseAcc xs ys zs
ReverseAcc-complete {xs = []} refl = baseₐ
ReverseAcc-complete {xs = x ∷ xs} refl = stepₐ (ReverseAcc-complete refl)

-- Slow reverse with many calls to _++_ --

slowReverse : {A : Set} → List A → List A
slowReverse [] = []
slowReverse (x ∷ xs) = slowReverse xs ++ (x ∷ [])

unquoteDecl data SlowReverse constructor baseₛ stepₛ =
  mkGraph record { graphName = SlowReverse
                 ; funcName = quote slowReverse
                 ; consNames = baseₛ ∷ stepₛ ∷ []
                 ; nArgs = 1
                 ; otherGraphs = (quote _++_ , quote Append) ∷ []}

_ : typeOf SlowReverse ≡ ({A : Set} → List A → List A → Set)
_ = refl

_ : typeOf baseₛ ≡ ({_ : Set} → SlowReverse [] [])
_ = refl

_ : typeOf stepₛ ≡ ( {A : Set} {x : A} {xs ys zs : List A}
                   → SlowReverse xs ys
                   → Append ys (x ∷ []) zs
                   → SlowReverse (x ∷ xs) zs)
_ = refl

-- Correctness of `SlowReverse`

SlowReverse-sound : ∀ {A} {xs ys : List A}
                  → SlowReverse xs ys → slowReverse xs ≡ ys
SlowReverse-sound baseₛ = refl
SlowReverse-sound (stepₛ rₛ rₐ) =
  trans (cong (_++ _) (SlowReverse-sound rₛ)) (Append-sound rₐ)

SlowReverse-complete : ∀ {A} {xs ys : List A}
                     → slowReverse xs ≡ ys → SlowReverse xs ys
SlowReverse-complete {xs = []} refl = baseₛ
SlowReverse-complete {xs = _ ∷ _} refl =
  stepₛ (SlowReverse-complete refl) (Append-complete refl)
