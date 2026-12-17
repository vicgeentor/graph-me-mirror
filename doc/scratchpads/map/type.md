# Type of `map`

## Definition of `map`

```agda
map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
```

## Type of `map`

```agda
pi
(hArg
 (agda-sort (lit 0)))
(abs "A"
 (pi
  (hArg
   (agda-sort (lit 0)))
  (abs "B"
   (pi
    (vArg
     (pi
      (vArg (var 1 []))
      (abs "_" (var 1 []))))
    (abs "_"
     (pi
      (vArg
       (def (quote List)
        (hArg
         (def (quote Agda.Primitive.lzero) [])
         ∷
         vArg (var 2 []) ∷
         [])))
      (abs "_"
       (def (quote List)
        (hArg
         (def (quote Agda.Primitive.lzero) [])
         ∷
         vArg (var 2 []) ∷
         [])))))))))
```
