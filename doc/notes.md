# Notes (mainly for myself during development)

## Initial project outline

01. [x] 03-12-2026: Allow for graph generation of `append`
    - Also show soundness and completeness
02. [x] 03-12-2026: Generalize so we can also generate graph of
    `reverse-acc`
    - Also show soundness and completeness
03. [x] 10-12-2026: Be able to generate graph of `slow-reverse`,
    this graph also has a constructor that has the graph of
    `append` as index
    - Also show soundness and completeness
04. [x] 10-12-2026: Be able to generate graph of slow `fib`,
    which has two recursive calls in the RHS
    - Also show soundness and completeness
05. [x] 10-12-2026: Be able to generate graph of `insert`, with
    three constructors
    - Also show soundness and completeness
06. [ ] 17-12-2026: Make some examples for more complex
    algorithms
07. [x] 17-12-2026: Do some research into how
    `with`-abstractions could be handled
08. [x] 17-12-2026: Do some research into how difficult it is to
    do higher order functions
09. [ ] 07-1-2026: Generalize to sets with arbitrary levels
10. [ ] 14-1-2027: Add support for mutual recursion
11. [ ] 28-1-2027: Add support for higher-order functions

Next steps: like cost function generation, soundness and
completeness proof generation, etc.

## TODO

- [x] Make error reporting better
- [ ] Write a function that checks whether the first n clause
  arguments are variables and that they correspond to the first
  n telescope entries. Or do some research into how dot patterns
  and such are represented (if present at all) in telescopes
- [ ] Rewrite (some) traversals with a general traversal
  function (maybe the one in the standard library)
- [x] Test if nested recursion is handled correctly
- [x] Test if where clauses are supported (maybe only through
  local modules)
- [ ] Look into Bove-Capretta predicate generation
- [ ] Support every type of term (lambda, pi, etc.)

## Useful papers

- Bove & Capretta 2005: Modelling general recursion in type
  theory (doi:10.1017/S0960129505004822)
- Bove et al. 2012: Partiality and Recursion in Interactive
  Theorem Provers — An Overview
  (https://inria.hal.science/hal-00691459/document)
- Barthe et al. 2006: Defining and Reasoning About Recursive
  Functions: A Practical Tool for the Coq Proof Assistant
  (https://davidpichardie.github.io/papers/flops06.pdf)
- Sozeau & Mangin 2019: Equations reloaded: high-level
  dependently-typed functional programming and proving in Coq
  (https://dl.acm.org/doi/10.1145/3341690)
- Krauss 2009: Partial and Nested Recursive Function Definitions
  in Higher-order Logic
  (https://link.springer.com/article/10.1007/s10817-009-9157-2)

## with-abstraction

- Agda translates with-abstractions to helper functions that we
  cannot refer to.
- Alternatives (according to
  [the Agda documentation](https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#alternatives-to-with-abstraction))
  - the `case_of_` function in combination with pattern lambdas.
    This requires two things:
    - support for pattern lambdas in the RHS
    - support for higher-order functions, since we need to
      define the graph of the higher-order function `case_of_`.
  - Write the helper function seperately, with the help of
    `C-c C-h`.
