module Function.Graph.Examples.PerfectTree where

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common as Common
open Common.Plus using (Plus)
open Common.Mult using (Mult; Mult-sound; Mult-complete)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Misc using (_×_)
open import GraphMe.Utils.Proofs using (cong; trans)

data PerfectTree (A : Set) : Set where
  leaf : PerfectTree A
  node : PerfectTree (A × A) → PerfectTree A

size : {A : Set} → PerfectTree A → Nat
size leaf = 1
size (node t) = 2 * (size t)

unquoteDecl data Size constructor base step =
  mkGraph record { graphName = Size
                 ; funcName = quote size
                 ; consNames = base ∷ step ∷ []
                 ; nArgs = 1
                 ; otherGraphs = (quote _*_ , quote Mult) ∷ []}

_ : typeOf Size ≡ ({A : Set} → PerfectTree A → Nat → Set)
_ = refl

_ : typeOf base ≡ ({_ : Set} → Size leaf 1)
_ = refl

-- We make the implicit arguments of `Size` explicit to show that the type
-- of `step` is what we expect
_ : typeOf step ≡ ( {A : Set} {t : PerfectTree (A × A)} {resₛ resₘ : Nat}
                  → Size {A × A} t resₛ
                  → Mult 2 resₛ resₘ
                  → Size {A} (node t) resₘ)
_ = refl

-- Correctness

Size-sound : ∀ {A} {t : PerfectTree A} {n : Nat}
              → Size t n → size t ≡ n
Size-sound base = refl
Size-sound (step s m) =
  trans (cong (λ v → v + 1 * v) (Size-sound s)) (Mult-sound m)

Size-complete : ∀ {A} {t : PerfectTree A} {n : Nat}
              → size t ≡ n → Size t n
Size-complete {t = leaf} refl = base
Size-complete {t = node t} refl =
  step (Size-complete refl) (Mult-complete refl)
