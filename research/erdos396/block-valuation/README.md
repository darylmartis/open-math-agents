These auxiliary lemmas give an exact block recurrence for prime valuations of central binomial coefficients. They do not provide an 18-factor witness for Erdos396.erdos_396.R1.H2.R1.H2.

Let `V_p(x)` be the exponent of prime `p` in `C(2x,x)`, let `B = p^e`, and assume `0 <= r < B`. The checked identity is

```
V_p(B*u+r) = V_p(u) + V_p(r) + (if B <= 2*r then v_p(2*u+1) else 0).
```

The low block may contain internal carries. Its contribution is exactly `V_p(r)`. This permits precomputed block values with an explicit correction when a carry crosses the block boundary. No speedup benchmark or completeness claim for a witness search is made.

The private `factorial_digits` and `central_val` helpers are copied unchanged from NotoriousPyro's note 193383 on the [Left to Solve task](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2). Their original single-digit results and note 193796 were independently audited in note 194672. The added `factorial_block`, `no_block_carry`, and `with_block_carry` proofs generalize those formulas to arbitrary blocks.

Verification used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, as pinned by formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From a checkout with that toolchain and Mathlib cache, run `lake env lean /absolute/path/to/WindowBlocks.lean`. The file prints the axiom dependencies of all three public theorems: only `propext`, `Classical.choice`, and `Quot.sound` occur.

Run `python check.py` for an independent finite arithmetic check using actual `math.comb` integers and repeated prime division. It checks primes 2, 3, 5, 7, 11; exponents 0 through 3; upper blocks 0 through 8; and every valid low block whose resulting endpoint is at most 4000. All 10,697 cases passed. These finite checks supplement the general Lean proofs.
