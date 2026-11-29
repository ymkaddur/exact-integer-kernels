# Reciprocal checks for sparse differences

A source vector is indexed by distinct elements of a field. Its check at an exterior point is the sum of its entries divided by their distinct linear denominators. The encoder can send the same list of checks to several receivers. Each receiver subtracts the checks of its own base vector.

If the support of a nonzero difference has at most r positions, its reciprocal sum has at most r−1 zeros outside that set. Clearing denominators gives a polynomial of degree at most r−1. Evaluation at a pole with a nonzero coefficient proves this polynomial is nonzero. The root-counting lemma is the mechanism in Lemma 4 of Dittmer and Ostrovsky. [Explicit O(1) Tree Code](https://eccc.weizmann.ac.il/report/2026/346/)

The module turns that count into uniqueness in the presence of corrupted checks. For two candidate differences of at most s substitutions each, take the union of their supports and fill missing coefficients with zero. If each candidate agrees with the received list except on at most e exterior points, at least 2s+2e distinct checks force the candidates to agree throughout the union. The conclusion follows by covering the observation set with the agreement set and the two error sets. Masking an unknown support, insertions that shift positions and computing the reference base have independent costs.

A constructive decoder interpolates a proper rational function with monic denominator, locates the poles in the position set and evaluates its residues. Trying all candidate uncorrupted sublists is one finite algorithm. Its runtime depends on the sparsity and channel corruption budgets as well as the source length. The Lean result proves uniqueness. The independent Python example enumerates every vector on four positions over the field of eleven elements having at most two nonzero entries. With six checks the minimum distance is three; three checks admit a collision.

Use the pinned Lean toolchain and Mathlib revision to run `lake build` and `lake env lean scripts/AuditCauchyChecks.lean`. The finite example needs only Python's standard library. Run `python3 scripts/check_cauchy.py` to reproduce it.
