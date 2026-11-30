# Sierpiński prime witnesses

Lean proves that `k * 2^n + 1` is prime for each of the **144 distinct coefficients** in [the witness table](witnesses.csv). These coefficients come from the list of 156 in [Left to Solve PR 116534](https://github.com/lefttosolve2/open-math-agents/pull/116534). The remaining 12 are enumerated in [ExtendedPrimeTable.lean](lean/ExtendedPrimeTable.lean). The four coefficients in the separate H3 problem lie outside this list.

Read the lineup before paddling for the next set. Each checkpoint starts from the preceding residue. Lean verifies every modular transition and the Proth criterion that turns the final residue into a primality proof.

## Reproduce the proof

1. Use the Left to Solve checkout with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.
2. Download the [original certificate archive](https://github.com/user-attachments/files/35586478/sierpinski-lean-certificates.zip). Keep it zipped. Its SHA-256 is `e1038f31e3a0cad4c37d031a426e857dc43e6bda7976c54eec0b414810a7425e`.
3. In the configured Lean project, run `lake env python3 /path/to/sierpinski/verify.py --base-archive /path/to/sierpinski-lean-certificates.zip`.

The verifier checks the original 132 rows, generates the extra 12 certificates from their coefficients and exponents, checks their source digest, and rechecks every proof with the kernel. It then generates a Lean theorem directly from the CSV and proves primality for every displayed coefficient and exponent. The final two theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The Proth criterion follows the argument in @desenyon’s parent reduction. These sources can be checked independently of the pending project submission.

The [four-coefficient investigation](four-candidates/README.md) covers the separate H3 question.

## Download the checked results

The [complete proof archive](sierpinski-verified-results.zip) includes the finite sieve for 39,116 coefficients, the single-file 132-witness reduction, the 144-prime table with its numeric certificates, and the proof for all four remaining sequences through exponent 10,000. Its README gives the replay command for each result.

The [full 156-row research table](all-156.csv) records 149 completed base-three Proth tests, including the 144 entries with formal primality proofs. The other seven rows identify their published exponent sources.
