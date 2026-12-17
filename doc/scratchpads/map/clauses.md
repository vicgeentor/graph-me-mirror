# Clauses of `map`

## Definition of `map`

```agda
map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
```

## Clause one

```agda
```
