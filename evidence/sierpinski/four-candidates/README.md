# Four Sierpiński coefficients

Lean verifies two restrictions on a possible prime term `k * 2^n + 1` for the four coefficients in H3 of [PR 116534](https://github.com/lefttosolve2/open-math-agents/pull/116534). Each exponent must exceed **10,000** and belong to one of the permitted residue classes modulo **27,720**. The existence of a prime term for each coefficient remains open.

| Coefficient k | Earlier classes lifted to 27,720 | Refined classes modulo 27,720 |
| ---: | ---: | ---: |
| 21,181 | 1,155 | 648 |
| 24,737 | 1,155 | 693 |
| 55,459 | 1,540 | 895 |
| 67,607 | 1,155 | 200 |

The [original period-72 sieve](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/SierpinskiNumber.extended_sierpinski_problem.R1.lean) allows 5,005 coefficient–residue pairs when lifted to a full period of 27,720. The strengthened sieve leaves 2,436 of those pairs. For a shorter example, a prime term for 67,607 requires the exponent to be 27, 131, 171, or 251 modulo 360.

Read the set before paddling out. If a small divisor divides one term and the powers of two repeat modulo that divisor, the same divisor rules out the entire exponent progression. Lean checks both modular identities and proves the implication for every natural exponent.

For exponents zero through 10,000, the periodic sieve leaves 880 of the 40,004 coefficient–exponent pairs to inspect. Of these, 587 have explicit proper divisors and 293 fail Fermat’s test to base three. The theorem `SierpinskiFourPrefix.all_composite` proves both conditions in the project’s [definition of compositeness](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean) throughout this interval. The theorem `SierpinskiFourPrefix.witness_iff_after` combines the finite and periodic restrictions.

## Reproduce

Use the Left to Solve environment with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that configured project, run:

```sh
lake env python3 /path/to/four-candidates/verify.py
```

The script builds the proof sources, including the independently checkable Fermat blocks in `FermatBlocks.json`, in a temporary directory and audits the printed axioms. The residue rules, finite certificates, and final statements are included in these files.
