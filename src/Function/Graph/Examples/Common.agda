module Function.Graph.Examples.Common where

-- Some graphs of common functions like _+_ and _*_,
-- along with their soundness and completeness proofs.

open import Function.Graph using (mkGraph; typeOf)

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong; cong₂; trans)

module Plus where

  unquoteDecl data Plus constructor base step =
    mkGraph record { graphName = Plus
                    ; funcName = quote _+_
                    ; consNames = base ∷ step ∷ []
                    ; nArgs = 0
                    ; otherGraphs = []}

  _ : typeOf Plus ≡ (Nat → Nat → Nat → Set)
  _ = refl

  _ : typeOf base ≡ ({m : Nat} → Plus zero m m)
  _ = refl

  _ : typeOf step ≡ ( {n m l : Nat}
                  → Plus n m l
                  → Plus (suc n) m (suc l))
  _ = refl

  -- Correctness

  Plus-sound : ∀ {n m l} → Plus n m l → n + m ≡ l
  Plus-sound base = refl
  Plus-sound (step r) = cong suc (Plus-sound r)

  Plus-complete : ∀ {n m l} → n + m ≡ l → Plus n m l
  Plus-complete {n = zero} refl = base
  Plus-complete {n = suc _} refl = step (Plus-complete refl)

module Mult where

  unquoteDecl data Mult constructor base step =
    mkGraph record { graphName = Mult
                   ; funcName = quote _*_
                   ; consNames = base ∷ step ∷ []
                   ; nArgs = 0
                   ; otherGraphs = (quote _+_ , quote Plus.Plus) ∷ []}

  _ : typeOf Mult ≡ (Nat → Nat → Nat → Set)
  _ = refl

  _ : typeOf base ≡ ({m : Nat} → Mult zero m zero)
  _ = refl

  _ : typeOf step ≡ ( {n m resₘ resₚ : Nat}
                     → Mult n m resₘ
                     → Plus.Plus m resₘ resₚ
                     → Mult (suc n) m resₚ)
  _ = refl

  -- Correctness

  Mult-sound : ∀ {n m l} → Mult n m l → n * m ≡ l
  Mult-sound base = refl
  Mult-sound (step m p) =
    trans (cong (_ +_) (Mult-sound m)) (Plus.Plus-sound p)

  Mult-complete : ∀ {n m l} → n * m ≡ l → Mult n m l
  Mult-complete {n = zero} refl = base
  Mult-complete {n = suc n} refl =
    step (Mult-complete refl) (Plus.Plus-complete refl)

module If where

  infix 0 if_then_else_
  if_then_else_ : {A : Set} → Bool → A → A → A
  if true  then t else e = t
  if false then t else e = e

  unquoteDecl data If constructor left right =
    mkGraph record { graphName = If
                   ; funcName = quote if_then_else_
                   ; consNames = left ∷ right ∷ []
                   ; nArgs = 1
                   ; otherGraphs = []}

  _ : typeOf If ≡ ({A : Set} → Bool → A → A → A → Set)
  _ = refl

  _ : typeOf left ≡ ({A : Set} {t e : A} → If true t e t)
  _ = refl

  _ : typeOf right ≡ ({A : Set} {t e : A} → If false t e e)
  _ = refl

  -- Correctness

  If-sound : ∀ {A p} {t e res : A}
           → If p t e res → (if p then t else e) ≡ res
  If-sound left = refl
  If-sound right = refl

  If-complete : ∀ {A p} {t e res : A}
              → (if p then t else e) ≡ res
              → If p t e res
  If-complete {p = true} refl = left
  If-complete {p = false} refl = right

module Leq where
  -- Less than or equal --

  infix 4 _≤ᵇ_
  _≤ᵇ_ : Nat → Nat → Bool
  zero    ≤ᵇ zero    = true
  zero    ≤ᵇ suc m   = true
  suc n ≤ᵇ zero      = false
  (suc n) ≤ᵇ (suc m) = n ≤ᵇ m

  unquoteDecl data Leq constructor base₀ baseₛ stop step =
    mkGraph record { graphName = Leq
                   ; funcName = quote _≤ᵇ_
                   ; consNames = base₀ ∷ baseₛ ∷ stop ∷ step ∷ []
                   ; nArgs = 0
                   ; otherGraphs = []}

  _ : typeOf Leq ≡ (Nat → Nat → Bool → Set)
  _ = refl

  _ : typeOf base₀ ≡ (Leq zero zero true)
  _ = refl

  _ : typeOf baseₛ ≡ ({m : Nat} → Leq zero (suc m) true)
  _ = refl

  _ : typeOf stop ≡ ({n : Nat} → Leq (suc n) zero false)
  _ = refl

  _ : typeOf step ≡ ( {m n : Nat} {res : Bool}
                    → Leq m n res → Leq (suc m) (suc n) res)
  _ = refl

  -- Correctness

  Leq-sound : ∀ {n m res} → Leq n m res → (n ≤ᵇ m) ≡ res
  Leq-sound base₀ = refl
  Leq-sound baseₛ = refl
  Leq-sound stop  = refl
  Leq-sound (step r) = Leq-sound r

  Leq-complete : ∀ {n m res} → (n ≤ᵇ m) ≡ res → Leq n m res
  Leq-complete {n = zero} {m = zero} refl = base₀
  Leq-complete {n = zero} {m = suc m} refl = baseₛ
  Leq-complete {n = suc n} {m = zero} refl = stop
  Leq-complete {n = suc n} {m = suc m} refl = step (Leq-complete refl)

module Map where
  -- WARNING: graph-me doesn't generate a correct graph for `map` yet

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

  -- Wanted graph:
  data Map' {A B : Set} (F : A → B → Set) : List A → List B → Set where
    base : Map' F [] []
    step : {x : A} {y : B} {xs : List A} {ys : List B}
         → F x y
         → Map' F xs ys
         → Map' F (x ∷ xs) (y ∷ ys)

module Case where
  -- WARNING: graph-me doesn't generate a correct graph for `case_of_` yet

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
