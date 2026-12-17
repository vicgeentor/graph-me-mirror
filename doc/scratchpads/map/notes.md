# Notes for generating the graph of `map`

- For every (parenthesized) function type in the type of a
  function, we need to make a new graph parameter.
- To be able to point to that parameter in the graph
  constructors, we need to know which variable in the RHS of a
  clause corresponds to the graph parameter representing the
  higher-order function.
- We could keep track of how many higher-order arguments exist,
  but we also need to know where it is placed in the order of
  arguments. For `map`, it is the first visible argument:
  ```agda
  map : {A B : Set} → (A → B) → List A → List B
  ```
  while for `case_of_`, it is the second visible argument:
  ```agda
  case_of_ : {A B : Set} → A → (A → B) → B
  ```
