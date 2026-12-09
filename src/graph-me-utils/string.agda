module graph-me-utils.string where

-- String helper functions

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Int using (pos; primShowInteger)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String
  using (String; primStringAppend; primStringToList; primStringFromList)
open import graph-me-utils.list using (map)
open import graph-me-utils.misc using (_∘_)

_++ₛ_ : String → String → String
s₁ ++ₛ s₂ = primStringAppend s₁ s₂

showNat : Nat → String
showNat n = primShowInteger (pos n)

toSubscript : String → String
toSubscript = primStringFromList ∘ map charToSubscript ∘ primStringToList
  where
    charToSubscript : Char → Char
    charToSubscript '0' = '₀'
    charToSubscript '1' = '₁'
    charToSubscript '2' = '₂'
    charToSubscript '3' = '₃'
    charToSubscript '4' = '₄'
    charToSubscript '5' = '₅'
    charToSubscript '6' = '₆'
    charToSubscript '7' = '₇'
    charToSubscript '8' = '₈'
    charToSubscript '9' = '₉'
    charToSubscript 'a' = 'ₐ'
    charToSubscript 'e' = 'ₑ'
    charToSubscript 'h' = 'ₕ'
    charToSubscript 'i' = 'ᵢ'
    charToSubscript 'j' = 'ⱼ'
    charToSubscript 'k' = 'ₖ'
    charToSubscript 'l' = 'ₗ'
    charToSubscript 'm' = 'ₘ'
    charToSubscript 'n' = 'ₙ'
    charToSubscript 'o' = 'ₒ'
    charToSubscript 'p' = 'ₚ'
    charToSubscript 'r' = 'ᵣ'
    charToSubscript 's' = 'ₛ'
    charToSubscript 't' = 'ₜ'
    charToSubscript 'u' = 'ᵤ'
    charToSubscript 'v' = '̬'
    charToSubscript 'x' = 'ₓ'
    charToSubscript '+' = '₊'
    charToSubscript '-' = '₋'
    charToSubscript '=' = '₌'
    charToSubscript '(' = '₍'
    charToSubscript ')' = '₎'
    charToSubscript c   = c
