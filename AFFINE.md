# Affine integer row codes

Each output row stores a source index, integer scale and offset. Index substitution and one integer multiply-add on the offsets compose two codes offline. The composed operator has one gather, one multiplication and one addition per requested output row. At application time this can avoid an entire intermediate vector. A code with repeated source indices still requires an entry per output unless a separate sharing scheme is specified.

The absolute accumulator is bounded by |a| |x| + |b|. A signed w-bit implementation is safe under this symmetric bound only when the bound is at most 2^(w−1)−1. Offline composition also needs sufficient precision for its products. Addition across distinct sources leaves this grammar, witnessed by the sum of two independently variable inputs. All identities use exact integers.
