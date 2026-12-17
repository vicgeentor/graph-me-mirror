# Graph of append: `Map`

## Definition of `Map`

```agda
data Map {A B : Set} (F : A → B → Set) : List A → List B → Set where
  base : Map F [] []
  step : {x : A} {y : B} {xs : List A} {ys : List B}
       → F x y
       → Map F xs ys
       → Map F (x ∷ xs) (y ∷ ys)
```

## Type of `Map`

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
      (abs "_"
       (pi
        (vArg (var 1 []))
        (abs "_" (agda-sort (lit 0)))))))
    (abs "F"
     (pi
      (vArg
       (def (quote List)
        (hArg
         (def (quote Agda.Primitive.lzero) [])
         ∷
         vArg (var 2 []) ∷
         [])))
      (abs "_"
       (pi
        (vArg
         (def (quote List)
          (hArg
           (def (quote Agda.Primitive.lzero) [])
           ∷
           vArg (var 2 []) ∷
           [])))
        (abs "_" (agda-sort (lit 0)))))))))))
```

## `base` constructor of `Map`

```agda
```
