module GraphMe.Utils.Reflection where

-- Reflection helper functions

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit using (⊤; tt)
open import GraphMe.Utils.List using (_++_; _!!_)
open import GraphMe.Utils.Misc using (_$_; _×_; case_of_)

-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)

error : ∀ {a} {A : Set a} → String → TC A
error s = typeError (strErr s ∷ [])

assert : Bool → String → TC ⊤
assert true  _   = pure tt
assert false msg = error msg

-- This allows for do-notation
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC
_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
_>>_ = λ p q → p >>= (λ _ → q)

-- Default argument generator
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

hArg : {A : Set} → A → Arg A
hArg = arg (arg-info hidden (modality relevant quantity-ω))

-- Weakening De Bruijn indices
weakenTerm     : (by : Nat) → Term               → Term
weakenArg      : (by : Nat) → Arg Term           → Arg Term
weakenArgs     : (by : Nat) → List (Arg Term)    → List (Arg Term)
weakenClauses  : (by : Nat) → List Clause        → List Clause
weakenClause   : (by : Nat) → Clause             → Clause
weakenSort     : (by : Nat) → Sort               → Sort
weakenTel      : (by : Nat) → Telescope          → Telescope

weakenTerm by (var i args) = var (i + by) (weakenArgs by args)
weakenTerm by (con c args) = con c (weakenArgs by args)
weakenTerm by (def f args) = def f (weakenArgs by args)
-- TODO: take new binder into account
weakenTerm by (lam v (abs s t)) = lam v (abs s (weakenTerm by t))
weakenTerm by (pat-lam cs args) = pat-lam (weakenClauses by cs) (weakenArgs by args)
-- TODO: take new binder into account
weakenTerm by (pi a (abs s t')) = pi (weakenArg by a) (abs s (weakenTerm by t'))
weakenTerm by (agda-sort s) = agda-sort (weakenSort by s)
weakenTerm by (lit l) = lit l
weakenTerm by (meta x as) = meta x (weakenArgs by as)
weakenTerm by unknown = unknown

weakenArg  by (arg i t) = arg i (weakenTerm by t)
weakenArgs by [] = []
weakenArgs by (a ∷ as) = weakenArg by a ∷ weakenArgs by as

weakenClause  by (clause tel ps t) = clause (weakenTel by tel) ps (weakenTerm by t)
weakenClause  by (absurd-clause tel ps) = absurd-clause (weakenTel by tel) ps
weakenClauses by [] = []
weakenClauses by (c ∷ cs) = weakenClause by c ∷ weakenClauses by cs

weakenSort by (set t) = set (weakenTerm by t)
weakenSort by (lit n) = lit n
weakenSort by (prop t) = prop (weakenTerm by t)
weakenSort by (propLit n) = propLit n
weakenSort by (inf n) = inf n
weakenSort by unknown = unknown

weakenTel by [] = []
weakenTel by ((x , ty) ∷ tel) = (x , weakenArg by ty) ∷ weakenTel by tel

-- Removes the first n binders in a Π type, or fails if there are less than n binders
peel : Nat → Type → TC Type
peel (suc n) (pi _ (abs _ t)) = peel n t
peel zero    rest             = pure rest
peel (suc n) _ = error "peel: there are less than n binders in the Π type"

-- Applies a term to extra arguments. Only terms that can take
-- more arguments are supported
applyTerm : Term → List (Arg Term) → TC Term
applyTerm t             [] = pure t
applyTerm (var i as)    bs = pure $ var i (as ++ bs)
applyTerm (con c as)    bs = pure $ con c (as ++ bs)
applyTerm (def f as)    bs = pure $ def f (as ++ bs)
applyTerm (meta x as)   bs = pure $ meta x (as ++ bs)
applyTerm _             _  =
  error "applyTerm: cannot apply this replacement to arguments"

-- Instantiation: replaces variables in a term, where the index i in the given
-- list replaces variable i in the term
instantiate     : List Term → Term → TC Term
instantiateArgs : List Term → List (Arg Term) → TC (List (Arg Term))
instantiateSort : List Term → Sort → TC Sort

instantiate xs (var i args) with xs !! i
... | nothing = error "instantiate: variable i has no given replacement"
... | just t  = do
  args' ← instantiateArgs xs args
  applyTerm t args'
instantiate xs (con c args) = do
  args' ← instantiateArgs xs args
  pure $ con c args'
instantiate xs (def f args) = do
  args' ← instantiateArgs xs args
  pure $ def f args'
instantiate xs (agda-sort s) = do
  s' ← instantiateSort xs s
  pure $ agda-sort s'
instantiate xs (lit l) = pure $ lit l
instantiate xs unknown = pure unknown
instantiate _ (lam v t) =
  error "instantiate: lambdas are not supported"
instantiate _ (pat-lam cs args) =
  error "instantiate: pattern lambdas are not supported"
instantiate _ (pi a b) =
  error "instantiate: Π types are not supported"
instantiate _ (meta x x₁) =
  error "instantiate: meta variables are not supported"

instantiateArgs xs [] = pure []
instantiateArgs xs (arg i t ∷ args) = do
  t' ← instantiate xs t
  args' ← instantiateArgs xs args
  pure $ arg i t' ∷ args'

instantiateSort xs (set t) = do
  t' ← instantiate xs t
  pure $ set t'
instantiateSort xs (lit n)  = pure $ lit n
instantiateSort xs (prop t) = do
  t' ← instantiate xs t
  pure $ prop t'
instantiateSort xs (propLit n) = pure $ propLit n
instantiateSort xs (inf n)     = pure $ inf n
instantiateSort xs unknown     = pure unknown

unArgs : {A : Set} → List (Arg A) → List A
unArgs [] = []
unArgs (arg i x ∷ args) = x ∷ unArgs args

_==ₙ_ : Name → Name → Bool
n₁ ==ₙ n₂ = primQNameEquality n₁ n₂

Mapₙ : Set → Set
Mapₙ V = List (Name × V)

lookupₙ : {V : Set} → Name → Mapₙ V → Maybe V
lookupₙ k [] = nothing
lookupₙ k ((n , v) ∷ m) with k ==ₙ n
... | true = just v
... | false = lookupₙ k m

isCall : Name → TC Bool
isCall n = do
  d ← getDefinition n
  case d of λ where
    (function _) → pure true
    _            → pure false
