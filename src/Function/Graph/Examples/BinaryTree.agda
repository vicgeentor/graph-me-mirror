module Function.Graph.Examples.BinaryTree where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common as Common
open Common.If using (if_then_else_; If; If-sound; If-complete)
open Common.Leq using (_≤ᵇ_; Leq; Leq-sound; Leq-complete)

open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong₃; trans)

data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

-- Insertion --

insert : Nat → Tree Nat → Tree Nat
insert x leaf = node leaf x leaf
insert x (node l v r) = if x ≤ᵇ v
  then node (insert x l) v r
  else node l v (insert x r)

unquoteDecl data Insert constructor base step =
  mkGraph record { graphName = Insert
                 ; funcName = quote insert
                 ; consNames = base ∷ step ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote if_then_else_ , quote If) ∷
                                 (quote _≤ᵇ_ , quote Leq) ∷ []}

_ : typeOf Insert ≡ (Nat → Tree Nat → Tree Nat → Set)
_ = refl

_ : typeOf base ≡ ({x : Nat} → Insert x leaf (node leaf x leaf))
_ = refl

_ : typeOf step ≡ ( {x : Nat} {l : Tree Nat} {v : Nat} {r : Tree Nat} {res-≤ᵇ : Bool}
                    {res-ins₁ res-ins₂ res-if : Tree Nat}
                  → Leq x v res-≤ᵇ
                  → Insert x l res-ins₁
                  → Insert x r res-ins₂
                  → If res-≤ᵇ (node res-ins₁ v r) (node l v res-ins₂) res-if
                  → Insert x (node l v r) res-if)
_ = refl

-- Correctness

Insert-sound : ∀ {x t res} → Insert x t res → insert x t ≡ res
Insert-sound base = refl
Insert-sound (step {l = l} {v = v} {r = r} leq ins₁ ins₂ if) =
  trans (cong₃ (λ p a b → if p then node a v r else node l v b)
               (Leq-sound leq)
               (Insert-sound ins₁)
               (Insert-sound ins₂))
        (If-sound if)

Insert-complete : ∀ {x t res} → insert x t ≡ res → Insert x t res
Insert-complete {t = leaf} refl = base
Insert-complete {t = node t x t₁} refl =
  step
    (Leq-complete refl)
    (Insert-complete refl)
    (Insert-complete refl)
    (If-complete refl)
