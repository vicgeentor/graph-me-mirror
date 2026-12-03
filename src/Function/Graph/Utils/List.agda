module Function.Graph.Utils.List where

-- List helper functions

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : {A : Set} → List A → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

reverse : {A : Set} → List A → List A
reverse xs = reverse-acc xs []
  where
    reverse-acc : {A : Set} → (xs acc : List A) → List A
    reverse-acc [] acc = acc
    reverse-acc (x ∷ xs) acc = reverse-acc xs (x ∷ acc)

_!!_ : {A : Set} → List A → Nat → Maybe A
[] !! _ = nothing
(x ∷ xs) !! zero = just x
(x ∷ xs) !! (suc n) = xs !! n
