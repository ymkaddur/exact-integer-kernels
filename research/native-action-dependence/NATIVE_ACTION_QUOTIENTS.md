# Exact quotients across native quantization cells

The candidate compresses a family of gate and up actions for fixed IQ1_S or
IQ2_XXS rows. A column's label contains its learned ordinary and exceptional
coefficients for every protected row and the integer accumulator to which
that column contributes. The exceptional Q8_K input is −128, which survives
byte negation as −128. IQ1_S also has a separately accumulated bias driven by
the 16-lane sums. The construction fixes the Q8_K scale and preserves those
sums as well as the per-accumulator integer inputs. The pinned CPU variants
have eight integer accumulators per row and block. A four-lane group is a
sufficient local way to leave all eight unchanged.

## Proof and falsifiers

For integral Q8 lane value $x$, put $o(x)=x$ when $x\ne-128$ and
$o(-128)=0$, then put $e(x)=x-o(x)$. A learned row's integer contribution
has the form $a\,o(x)+b\,e(x)$ with separate coefficients $a,b$.
In a class of equal coefficient pairs, sum (o) and (e) individually.
Distributivity shows these two class sums recover every protected integer
row contribution. Perform the grouping inside the native four-lane groups
and preserve the scales and the IQ1_S bias input. For finite operands, the
same fixed downstream schedule gets identical integer inputs and scales at
each block. The claim is conditional on the schedule, codebook, accumulator
ranges, and rounding environment. No claim is made about a different kernel.

A weaker quotient preserved only the total exact dyadic action. With two
Float32 accumulators, the increment vectors $(1,-2^{24})$ and
$(-2^{24},1)$ have the same exact sum. Adding them to $(2^{24},0)$ and
then reducing gives 0 and 1 respectively. On three models the first 70
changed-packet controls had equal exact dyadic actions, with 39 of 70
bitwise-native equalities. Within one four-lane group, 16 of 16 agreed.
Across groups, 23 of 54 agreed.

The subsequent reservation used original weight rows 48–79 from new experts.
The native Q8_K quantizer independently matched the reference quantizer for
both packets of all 32 interventions. The 8 Qwen, 12 MiniMax and 12 DeepSeek
interventions were all bitwise equal for the protected gate/up outputs.
Qwen used a disjoint archived activation window with an intervened gate/up
path. MiniMax and DeepSeek reused the small authentic operand banks while
changing the learned weight rows. These are regional tests with deliberate
packet changes. In the first four scope choices, all 400 natural successive
comparisons failed to preserve the complete protected action. The scope
choices reuse underlying operand pairs. Neither the regional controls nor the
mathematical proof establish any decode saving.

## Pre-acquisition and support

For a fixed cheap observation, the same online program must succeed in every
world in its observation fiber. The program can contain further paid queries.
The common-success condition is stronger than success for individually
selected worlds or pairs. Three worlds with program sets $\{1,2\}$,
$\{0,2\}$ and $\{0,1\}$ have pairwise compatible sets and no common program.
For a finite set of worlds and fixed pages, every minimal incompatible set
must be split by at least one acquired page. This is sufficient because any
incompatible resulting fiber would contain a minimal incompatible set.
Choosing a minimum-cost fixed read set is therefore a weighted hitting problem
over the sets of pages that split each minimal incompatibility. An adaptive
plan instead pays its first page and the worst remaining branch conditional
on its value. This recurrence prices tests before their responses are known.

For the down action in exact integer arithmetic, an omitted weight
coefficient with admissible values 0 and 1 changes the result if its activation
is nonzero. A 256-lane zero certificate available after gate and up can justify
eliding the associated scalar products. Weight pages can be elided only when
no required bytes share them. Under the native layouts tested, none of 32
post-SwiGLU regional inputs had a zero 256-lane block. Regrouping the same
weight bytes by block helped after an explicit synthetic mask. Adding one lane
activated more pages. The conversion and new storage need their own accounting.

## Reproduction and prior work

The Lean model uses Std and has six declarations, checked with Lean
4.33.1 using one thread, automatic implicit parameters disabled, and warnings
treated as errors. Its axiom audit reports only classical choice,
propositional extensionality, and quotient soundness where required.
`finite_oracles.py --out result.json` uses Python 3.12 and no third-party
library. It checks all 32,768 three-world systems with two binary pages
and supplies an independent policy-enumeration oracle. It includes a
finite side experiment on deterministic word separation with explicit
transition tables. The solver is an exhaustive oracle for the stated
finite domain.

The native schedule follows the pinned GGML source. The success-fiber
language adapts the coverage complex of Zichen Song. Equal-length word
separation takes the deterministic formulation of Demaine, Eisenstat,
Shallit and Wilson. Natural occurrence for wide row banks, affordable
annotations before producer reads, and native end-to-end equivalence remain
open. This package contains scope-level counts and synthetic controls.

- [Pinned GGML x86 quantization kernels](https://github.com/ggml-org/llama.cpp/blob/afe77e18fadc2e673c6a6299495a443e17378ce4/ggml/src/ggml-cpu/arch/x86/quants.c)
- [Foundations of Generative Solvability](https://arxiv.org/html/2611.37024)
- [Remarks on Separating Words](https://erikdemaine.org/papers/WordSep_DFCS2011/)
- [NEXUS experiment exchange](https://github.com/ymkaddur/math-problems/issues/1#issuecomment-7290855342)
