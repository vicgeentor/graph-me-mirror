module Function.Graph.Utils where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _<_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Unit using (⊤)

-- List helpers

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

-- String helpers

_++s_ : String → String → String
s₁ ++s s₂ = primStringAppend s₁ s₂

-- Reflection helpers

-- This allows for do-notation
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC
_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
_>>_ = λ p q → p >>= (λ _ → q)

-- Default argument generator
arg' : {A : Set} → Visibility → A → Arg A
arg' v = arg (arg-info v (modality relevant quantity-ω))

-- Weakening De Bruijn indices
weaken         : (by : Nat) → Term               → Term
weakenTerm     : (by : Nat) → Term               → Term
weakenArg      : (by : Nat) → Arg Term           → Arg Term
weakenArgs     : (by : Nat) → List (Arg Term)    → List (Arg Term)
weakenClauses  : (by : Nat) → List Clause        → List Clause
weakenClause   : (by : Nat) → Clause             → Clause
weakenSort     : (by : Nat) → Sort               → Sort
weakenTel      : (by : Nat) → Telescope          → Telescope
weakenPat      : (by : Nat) → Pattern            → Pattern
weakenPats     : (by : Nat) → List (Arg Pattern) → List (Arg Pattern)

weaken = weakenTerm

weakenTerm by (var i args) = var (i + by) (weakenArgs by args)
weakenTerm by (con c args) = con c (weakenArgs by args)
weakenTerm by (def f args) = def f (weakenArgs by args)
weakenTerm by (lam v (abs s t)) = lam v (abs s (weaken by t))
weakenTerm by (pat-lam cs args) = pat-lam (weakenClauses by cs) (weakenArgs by args)
weakenTerm by (pi a (abs s t')) = pi (weakenArg by a) (abs s (weakenTerm by t'))
weakenTerm by (agda-sort s) = agda-sort (weakenSort by s)
weakenTerm by (lit l) = lit l
weakenTerm by (meta x as) = meta x (weakenArgs by as)
weakenTerm by unknown = unknown

weakenArg  by (arg i t) = arg i (weakenTerm by t)
weakenArgs by [] =  []
weakenArgs by (a ∷ as) = weakenArg by a ∷ weakenArgs by as

weakenClause  by (clause tel ps t) = clause (weakenTel by tel) (weakenPats by ps) (weakenTerm by t)
weakenClause  by (absurd-clause tel ps) = absurd-clause (weakenTel by tel) (weakenPats by ps)
weakenClauses by [] = []
weakenClauses by (c ∷ cs) = weakenClause by c ∷ weakenClauses by cs

weakenSort by (set t) = set (weakenTerm by t)
weakenSort by (lit n) = lit n
weakenSort by (prop t) = prop (weakenTerm by t)
weakenSort by (propLit n) = propLit n
weakenSort by (inf n) = inf n
weakenSort by unknown = unknown

weakenTel by [] = []
weakenTel by ((x , ty) ∷ tel) =  (x , weakenArg by ty) ∷ weakenTel by tel

weakenPat  by (con c ps) = con c (weakenPats by ps)
weakenPat  by (dot t) = dot (weakenTerm by t)
weakenPat  by (var i) = var (i + by)
weakenPat  by (lit l) = lit l
weakenPat  by (proj f) = proj f
weakenPat  by (absurd x) = absurd (x + by)
weakenPats by [] = []
weakenPats by (arg i p ∷ ps) = arg i (weakenPat by p) ∷ weakenPats by ps

-- Removes the first n π binders, or fails if there are less than n binders
peelπ : Nat → Type → TC Type
peelπ (suc n) (pi a (abs s t)) = peelπ n t
peelπ zero    rest             = returnTC rest
peelπ (suc n) _ =
  typeError (strErr "peelπ: there are less than n π binders" ∷ [])

-- Substitution: replaces variables in a term, where the index i in the given
-- list replaces variable i in the term
subst     : List Term → Term → TC Term
substArgs : List Term → List (Arg Term) → TC (List (Arg Term))
substSort : List Term → Sort → TC Sort

subst xs (var i args) with xs !! i
... | nothing = typeError (strErr "subst: variable i has no given replacement" ∷ [])
... | just t  = returnTC t
subst xs (con c args) = do
  args' ← substArgs xs args
  returnTC (con c args')
subst xs (def f args) = do
  args' ← substArgs xs args
  returnTC (def f args')
subst xs (agda-sort s) = do
  s' ← substSort xs s
  returnTC (agda-sort s')
subst xs (lit l) = returnTC (lit l)
subst xs unknown = returnTC unknown
subst _  _ =
  typeError (strErr "subst: lam, pat-lam, meta, and pi are not supported" ∷ [])

substArgs xs [] = returnTC []
substArgs xs (arg i t ∷ args) = do
  t' ← subst xs t
  args' ← substArgs xs args
  returnTC (arg i t' ∷ args')

substSort xs (set t) = do
  t' ← subst xs t
  returnTC (set t')
substSort xs (lit n)  = returnTC (lit n)
substSort xs (prop t) = do
  t' ← subst xs t
  returnTC (prop t')
substSort xs (propLit n) = returnTC (propLit n)
substSort xs (inf n)     = returnTC (inf n)
substSort xs unknown     = returnTC unknown

-- Unwrap argument lists
unArg : {A : Set} → List (Arg A) → List A
unArg [] = []
unArg (arg i x ∷ args) = x ∷ unArg args

_==n_ : Name → Name → Bool
n₁ ==n n₂ = primQNameEquality n₁ n₂

-- Proof helpers

cong : {A B : Set} {x y : A} → (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {A B C : Set} {x y : A} {u v : B}
      → (f : A → B → C) → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

macro
  -- Useful macros for testing --

  typeOf : Name → Term → TC ⊤
  typeOf name' hole = do
    ty ← getType name'
    unify hole ty

  -- The following helpers let us inspect how a term is built up using
  -- constructors of `Agda.Builtin.Reflection.Term` or similar structures
  -- through type errors

  showTypeOf : Name → Term → TC ⊤
  showTypeOf name' _ = do
    ty ← getType name'
    typeError (termErr ty ∷ [])

  showTermOf : Term → Term → TC ⊤
  showTermOf t _ = do
    t' ← quoteTC t
    typeError (termErr t' ∷ [])

  showClausesOf : Name → Term → TC ⊤
  showClausesOf name' _ = do
    function cs ← getDefinition name'
      where _ → typeError (strErr "not a function" ∷ [])
    cs' ← quoteTC cs
    typeError (termErr cs' ∷ [])

  showConstructor : Name → Term → TC ⊤
  showConstructor name' _ = do
    ty ← getType name'
    ty' ← quoteTC ty
    typeError (termErr ty' ∷ [])
