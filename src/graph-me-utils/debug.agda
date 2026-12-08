module graph-me-utils.debug where

-- Useful macros for debugging

open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection
  using ( Name; Term; TC; function; quoteTC
        ; getDefinition; getType
        ; typeError; termErr)
open import Agda.Builtin.Unit using (⊤)
open import graph-me-utils.misc using (_$_)
open import graph-me-utils.reflection using (_>>=_; _>>_; error)

macro
  showTypeOf : Name → Term → TC ⊤
  showTypeOf name' _ = do
    ty ← getType name'
    typeError $ termErr ty ∷ []

  showTermOf : Term → Term → TC ⊤
  showTermOf t _ = do
    t' ← quoteTC t
    typeError $ termErr t' ∷ []

  showClausesOf : Name → Term → TC ⊤
  showClausesOf name' _ = do
    function cs ← getDefinition name'
      where _ → error "showClausesOf: not a function"
    cs' ← quoteTC cs
    typeError $ termErr cs' ∷ []

  showRawTypeOf : Name → Term → TC ⊤
  showRawTypeOf name' _ = do
    ty ← getType name'
    ty' ← quoteTC ty
    typeError $ termErr ty' ∷ []
