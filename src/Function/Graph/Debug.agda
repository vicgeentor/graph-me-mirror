module Function.Graph.Debug where

open import Function.Graph.Utils.Reflection
open import Function.Graph.Utils.Miscellaneous

open import Agda.Builtin.Reflection
open import Agda.Builtin.List using ([]; _∷_)

macro
  -- Useful macros for testing --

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
