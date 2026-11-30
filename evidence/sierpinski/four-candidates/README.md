# A periodic sieve for four Sierpiński coefficients

Read the break before paddling for a wave. One small divisor can rule out a whole progression of exponents. For each of the four coefficients in H3 of [PR 116534](https://github.com/lefttosolve2/open-math-agents/pull/116534), Lean proves that every possible prime term `k*2^n+1` must occur in one of the exponent classes below.

| Coefficient k | Original classes lifted to 27,720 | Refined classes modulo 27,720 |
| ---: | ---: | ---: |
| 21,181 | 1,155 | 648 |
| 24,737 | 1,155 | 693 |
| 55,459 | 1,540 | 895 |
| 67,607 | 1,155 | 200 |

The earlier period-72 sieve allows 5,005 coefficient–residue pairs per common period. The refinement leaves 2,436. For a small example, a prime term for 67,607 requires the exponent to be 27, 131, 171, or 251 modulo 360. The existence of a prime term for each of the four coefficients remains open.

The [Lean source](SierpinskiFourSieve.lean) includes the rule tables, their checked modular identities, all four residue counts, the refinement of the original sieve, and an equivalence valid for every natural exponent. From a Left to Solve checkout with Lean 4.33.1 and its pinned Mathlib, run `lake env lean /path/to/SierpinskiFourSieve.lean`.
