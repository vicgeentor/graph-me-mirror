{-# OPTIONS -v tc.unquote.decl:10 -v tc.unquote.def:10 #-}
module Function.Graph.Examples.Plus where

open import Function.Graph
open import Function.Graph.Utils.Proofs

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Reflection

unquoteDecl data Plus constructor base step =
  mkGraph Plus (quote _+_) (base ∷ step ∷ []) 0

_ : typeOf Plus ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf base ≡ ({m : Nat} → Plus zero m m)
_ = refl

_ : typeOf step ≡ ({n m l : Nat} → Plus n m l → Plus (suc n) m (suc l))
_ = refl

-- Correctness

Plus-sound : {n m l : Nat} → Plus n m l → n + m ≡ l
Plus-sound base = refl
Plus-sound (step r) = cong suc (Plus-sound r)

Plus-complete : {n m l : Nat} → n + m ≡ l → Plus n m l
Plus-complete {n = zero} refl = base
Plus-complete {n = suc _} refl = step (Plus-complete refl)

_ : nCalls Plus ≡ 0
_ = refl
