module Function.Graph.Examples.SumSquares where

-- An example for showing support of named where-clauses

open import Function.Graph using (mkGraph; typeOf)
open import Function.Graph.Examples.Common as Common
open Common.Plus using (Plus; Plus-sound; Plus-complete)
open Common.Mult using (Mult; Mult-sound; Mult-complete)

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; zero; _+_; _*_)
open import Agda.Builtin.Sigma using (_,_)
open import GraphMe.Utils.Proofs using (cong₂; trans)

sumSquares : Nat → Nat → Nat
sumSquares a b = square a + square b
  module S where
    square : Nat → Nat
    square x = x * x

-- To generate the graph of `sumSquares`, we first have to generate the graph
-- of every local function defined in the where-clause. We have to name the
-- where clause (with `module M where`) to be able to quote it.

unquoteDecl data Square constructor sq =
  mkGraph record { graphName = Square
                 ; funcName = quote S.square
                 ; consNames = sq ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote _*_ , quote Mult) ∷ []}

-- The types of the arguments of the top-level function get
-- prepended to the type of the functions in the where-clause.
-- The first two `Nat`s here correspond to the first two `Nat`s in
-- the type of `sumSquares`, while the other `Nat`s correspond to
-- those in the type of `S.square`.
_ : typeOf Square ≡ (Nat → Nat → Nat → Nat → Set)
_ = refl

-- The argument patterns of the top-level function get included in
-- the constructor types of the graphs of functions in the where-clause,
-- here `a` and `b`.
_ : typeOf sq ≡ ( {a b x res : Nat}
                → Mult x x res
                → Square a b x res)
_ = refl

-- Correctness

Square-sound : ∀ {a b x res} → Square a b x res → S.square a b x ≡ res
Square-sound (sq m) = Mult-sound m

Square-complete : ∀ {a b x res} → S.square a b x ≡ res → Square a b x res
Square-complete {x = zero} refl = sq Mult.base
Square-complete {x = suc x} refl = sq (Mult-complete refl)

-- Now we can safely generate the graph of `sumSquares`

unquoteDecl data SumSquares constructor sumSq =
  mkGraph record { graphName = SumSquares
                 ; funcName = quote sumSquares
                 ; consNames = sumSq ∷ []
                 ; nArgs = 0
                 ; otherGraphs = (quote _+_ , quote Plus) ∷
                                 (quote S.square , quote Square) ∷ []}

_ : typeOf SumSquares ≡ (Nat → Nat → Nat → Set)
_ = refl

_ : typeOf sumSq ≡ ( {a b resₗ resᵣ res₊ : Nat}
                   → Square a b a resₗ
                   → Square a b b resᵣ
                   → Plus resₗ resᵣ res₊
                   → SumSquares a b res₊)
_ = refl

-- Correctness

SumSquares-sound : ∀ {a b res} → SumSquares a b res → sumSquares a b ≡ res
SumSquares-sound (sumSq l r p) =
  trans (cong₂ _+_ (Square-sound l) (Square-sound r)) (Plus-sound p)

SumSquares-complete : ∀ {a b res} → sumSquares a b ≡ res → SumSquares a b res
SumSquares-complete refl =
  sumSq (Square-complete refl) (Square-complete refl) (Plus-complete refl)
