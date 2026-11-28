# Exact communication for translated kernels

On a finite group G and over a finite field K consider the scalar observation
R(c,x,i) = ∑g c(g) x(ig), where i is announced and x is arbitrary.
A message sent before seeing x requires exactly |K|^|G| symbols. After the sender learns x the sharp alphabet size is |K|. The receiver knows x in both models.

For the first lower bound, a spike at ig recovers c(g) from the single protected output. Every pair of distinct coefficient vectors must receive distinct early labels. Sending all coefficients attains the bound. For the late lower bound fix one spike and vary a constant coefficient through the field. Sending the requested scalar attains it. Restricting the input class can change either bound. Obtaining x and evaluating the scalar have separate communication and computation costs.

A single group atom implements a linear equivalence by reindexing. Ordered products of atoms implement group multiplication, also for noncommutative groups. A precomputed index table for an arbitrary group has a storage cost. For cyclic translations arithmetic gives an implicit address rule.

Build with the pinned Lean toolchain and run python scripts/audit_module.py TranslatedKernels. The independent finite check uses a cyclic group of order three over two elements and the noncommutative symmetric group on three letters.
