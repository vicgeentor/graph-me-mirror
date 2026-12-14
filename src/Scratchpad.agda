module Scratchpad where

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module Map where

  map : {A B : Set} → (A → B) → List A → List B
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

  unquoteDecl data Map constructor base step =
    mkGraph record { graphName = Map
                   ; funcName = quote map
                   ; consNames = base ∷ step ∷ []
                   ; nArgs = 2
                   ; otherGraphs = []}

  _ : typeOf Map ≡ ({A B : Set} → (A → B) → List A → List B → Set)
  _ = refl

  _ : typeOf base ≡ ({A B : Set} {f : A → B} → Map f [] [])
  _ = refl

  -- Not what we want yet
  _ : typeOf step ≡ ( {A B : Set} {f : A → B} {x : A} {xs : List A} {res : List B}
                    → Map f xs res
                    → Map f (x ∷ xs) (f x ∷ res))
  _ = refl

module Case where

  infix 0 case_of_
  case_of_ : {A B : Set} → A → (A → B) → B
  case x of f = f x

  unquoteDecl data Case constructor case =
    mkGraph record { graphName = Case
                   ; funcName = quote case_of_
                   ; consNames = case ∷ []
                   ; nArgs = 2
                   ; otherGraphs = []}

  _ : typeOf Case ≡ ({A B : Set} → A → (A → B) → B → Set)
  _ = refl

  -- Not what we want yet
  _ : typeOf case ≡ ({A B : Set} {x : A} {f : A → B} → Case x f (f x))
  _ = refl
