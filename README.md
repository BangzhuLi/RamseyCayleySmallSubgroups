# Ramsey Cayley graphs and the structure of small subgroups

[Paper](https://hexagonmath.org/2612.06962v1) · [Original release](https://github.com/BangzhuLi/RamseyCayleySmallSubgroups/releases/tag/v1.0.0) · [Source archive](https://github.com/BangzhuLi/RamseyCayleySmallSubgroups/blob/b80e2794cdc1e94cbd3b6662ee332dcbf12aa4a8/Alon-II-Lean-Source.zip)

The [statement file](Challenge.lean) contains the relevant definitions and
all six targets. It depends only on Mathlib. [Solution.lean](Solution.lean)
imports the release proofs through Complete. The registry checks six original results and eight supporting lemmas.
The supporting lemmas are positivity of the tower modulus (`Dpos`), symmetry
of adjacency (`cayleyAdj_symm`), absence of loops (`cayleyAdj_irrefl`),
the nonidentity of differences (`difference_nonidentity`), the tower
instance (`d_ne`), the two independent-colouring domain conditions
(`orbitInverseNe`, `orbitDiffNe`) and inversion within the punctured
subgroup (`prescriptionInverseNe`).
They are proved in both modules. Naming them as theorem targets allows the
kernel to check their proofs without requiring identical proof terms.
The graph, adjacency and modulus definitions are still compared in full.

[AlonIIDefinitions.lean](AlonIIDefinitions.lean) repeats the definitions in
the Mathlib environment of the statement file. It also contains complete
proofs of the eight supporting facts. No solution module imports Challenge.
The six compared results have namespace `AlonII`. Their proof terms in
[Solution.lean](Solution.lean) apply the corresponding `PaperII` results
listed below. For Proposition 1 the original matching receives the same
orbit set, packing condition and maximality proof.

| Source | Release declaration | Proof module |
| --- | --- | --- |
| Theorem 1 | `PaperII.Power.two_primes` | [Power/Unconditional](PaperII/Power/Unconditional.lean) |
| Theorem 2 | `PaperII.IID.independent_bits_real` | [Real](PaperII/Real.lean) |
| Theorem 3 | `PaperII.Families.abelian_iff` | [Closed](PaperII/Closed.lean) |
| Theorem 4 | `PaperII.Families.linear_iff` | [Closed](PaperII/Closed.lean) |
| Corollary 1 | `PaperII.Families.question12_6_graph` | [Graphs](PaperII/Graphs.lean) |
| Proposition 1 | `PaperII.Power.simultaneous_literal` | [Power/Unconditional](PaperII/Power/Unconditional.lean) |

## What the six claims say

Write L = log₂ |G|. For a prime p let sₚ count the p-subgroups of G
whose order is at most L.

1. **Existence.** One absolute constant bounds the largest clique and
   independent set by that constant times L + log₂(s₂s₃), for a suitable
   inversion-invariant colouring of each nontrivial finite group.
2. **Independent sampling.** Suppose there are at most |G|ᵇ subgroups of
   order at most L. Choose one fair bit per nonidentity inversion orbit.
   For sufficiently large fixed integer C depending on b and sufficiently
   large order depending on b and C, a monochromatic set of size at least
   m = C⌊L⌋ occurs with probability at most 4(m+3)2^(−⌊m/8⌋).
3. **Abelian families.** As the orders tend to infinity, a bound by a
   fixed multiple of L holds with high probability exactly when the
   generator rank is O(L/log₂ L). Qilong Li independently obtains the
   sufficient direction.
4. **Linear families.** For GL, SL, PGL and PSL in dimension at least
   two, with orders tending to infinity, the corresponding condition is
   a positive lower limit of log₂ p / log₂ L, where p is the characteristic.
5. **Corollary 1.** The direct product of n cyclic groups of order
   lcm(1,…,2^(2^n)) admits a Cayley graph with both graph numbers bounded
   by one constant times its logarithmic order, for every n ≥ 1.
6. **Proposition 1.** In the matched model, paired inverse orbits receive
   opposite bits. For every allowed maximal matching the stated failure
   estimate controls the original colouring and every allowed recolouring
   on every subgroup of order 2ᵃ3ᵇ simultaneously. See
   `LiteralSuccess` and `simultaneous_literal` for the exact thresholds and
   the sum in the bound.

The independent sampling in Theorems 2–4 and the matched construction use
different sample spaces. Only nonidentity differences determine edges.
Theorem 1 retains the subgroup-count term. This submission does not claim
Alon's conjecture for arbitrary finite groups.

## Reproducing the comparison

Use Lean 4.36.0 and the committed manifest. Run `lake exe cache get`,
then `lake build Challenge Solution`. Load these modules separately.
Six intentional holes belong to Challenge. No such hole is used in the
proofs. The workflow runs the full Palomar preflight. The earlier export
and its 186 named declarations belong to the original release.

The proof uses [EffectiveBGT](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/effective-approximate-groups/lean)
from the pinned revision and includes counting lemmas from the
[earlier symmetric group project](https://github.com/BangzhuLi/RamseySn).
For Theorem 1 and Proposition 1 the formal argument uses growth of simple
sections in place of the paper's appeal to Breuer and Guralnick. The
entropy argument was inspired by O. Khrulev's abstract.

## Authorship and review

Bangzhu Li reports that he has neither checked nor understood any part
of the original work. GPT-6.3 Astra Pro and Codex generated the mathematical
arguments, manuscript and project-specific Lean code. Codex prepared this
port. The original kernel results do not certify this new build or the
translation of the paper into Lean. See [the disclosure](formalization.yaml).

## Attribution and licence

© 2026 Bangzhu Li. The author's Lean code and documentation on this branch
are distributed under [CC BY-NC 4.0](LICENSE). Papers and third-party
dependencies retain their own licences.

The 202 files under [EffectiveBGT/](EffectiveBGT/) are unmodified
Lean sources from A. Gupta’s *The quantitative structure of approximate
groups* at the revision linked above. They are distributed under
[Apache 2.0](LICENSE-EffectiveBGT). They are built inside this Lake
project so the verifier can put their build outputs in the project build
directory. No part of this dependency is imported by Challenge.
