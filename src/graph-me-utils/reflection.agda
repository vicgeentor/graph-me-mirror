module graph-me-utils.reflection where

-- Reflection helper functions

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Unit using (⊤; tt)
open import graph-me-utils.list using (_++_; _!!_)
open import graph-me-utils.misc using (_$_; _×_)


-- Fully imported
open import Agda.Builtin.Reflection renaming (returnTC to pure)

error : {A : Set} → String → TC A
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
vArg : {A : Set} → Visibility → A → Arg A
vArg v = arg (arg-info v (modality relevant quantity-ω))

-- Weakening De Bruijn indices
weakenTerm     : (by : Nat) → Term               → Term
weakenArg      : (by : Nat) → Arg Term           → Arg Term
weakenArgs     : (by : Nat) → List (Arg Term)    → List (Arg Term)
weakenClauses  : (by : Nat) → List Clause        → List Clause
weakenClause   : (by : Nat) → Clause             → Clause
weakenSort     : (by : Nat) → Sort               → Sort
weakenTel      : (by : Nat) → Telescope          → Telescope
weakenPat      : (by : Nat) → Pattern            → Pattern
weakenPats     : (by : Nat) → List (Arg Pattern) → List (Arg Pattern)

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
weakenArgs by [] =  []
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

weakenPat  by (con c ps) = con c (weakenPats by ps)
weakenPat  by (dot t) = dot (weakenTerm by t)
weakenPat  by (var i) = var (i + by)
weakenPat  by (lit l) = lit l
weakenPat  by (proj f) = proj f
weakenPat  by (absurd x) = absurd (x + by)
weakenPats by [] = []
weakenPats by (arg i p ∷ ps) = arg i (weakenPat by p) ∷ weakenPats by ps

-- Removes the first n binders in a Π type, or fails if there are less than n binders
peel : Nat → Type → TC Type
peel (suc n) (pi _ (abs _ t)) = peel n t
peel zero    rest             = pure rest
peel (suc n) _ = error "peel: there are less than n binders in the Π type"

-- Substitution: replaces variables in a term, where the index i in the given
-- list replaces variable i in the term
subst     : List Term → Term → TC Term
substArgs : List Term → List (Arg Term) → TC (List (Arg Term))
substSort : List Term → Sort → TC Sort

-- Applies a term to extra arguments. Only terms that can take
-- more arguments are supported
applyTerm : Term → List (Arg Term) → TC Term
applyTerm t             [] = pure t
applyTerm (var i as)    bs = pure $ var i (as ++ bs)
applyTerm (con c as)    bs = pure $ con c (as ++ bs)
applyTerm (def f as)    bs = pure $ def f (as ++ bs)
applyTerm (meta x as)   bs = pure $ meta x (as ++ bs)
applyTerm _             _  =
  typeError (strErr "applyTerm: cannot apply this replacement to arguments" ∷ [])

subst xs (var i args) with xs !! i
... | nothing = error "subst: variable i has no given replacement"
... | just t  = do
  args' ← substArgs xs args
  applyTerm t args'
subst xs (con c args) = do
  args' ← substArgs xs args
  pure (con c args')
subst xs (def f args) = do
  args' ← substArgs xs args
  pure (def f args')
subst xs (agda-sort s) = do
  s' ← substSort xs s
  pure (agda-sort s')
subst xs (lit l) = pure (lit l)
subst xs unknown = pure unknown
subst _ (lam v t) =
  error "subst: lambdas in the RHS are not supported"
subst _ (pat-lam cs args) =
  error "subst: pattern lambdas in the RHS are not supported"
subst _ (pi a b) =
  error "subst: Π types in the RHS are not supported"
subst _ (meta x x₁) =
  error "subst: meta variables in the RHS are not supported"

substArgs xs [] = pure []
substArgs xs (arg i t ∷ args) = do
  t' ← subst xs t
  args' ← substArgs xs args
  pure (arg i t' ∷ args')

substSort xs (set t) = do
  t' ← subst xs t
  pure (set t')
substSort xs (lit n)  = pure (lit n)
substSort xs (prop t) = do
  t' ← subst xs t
  pure (prop t')
substSort xs (propLit n) = pure (propLit n)
substSort xs (inf n)     = pure (inf n)
substSort xs unknown     = pure unknown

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
