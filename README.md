# Ramsey Cayley graphs and the structure of small subgroups

**Bangzhu Li**

[Read the paper](Alon-II-Expanded.pdf) · [LaTeX source](Alon-II-Expanded.tex) · [Lean source](Alon-II-Lean-Source.zip) · [Full verification archive](https://github.com/BangzhuLi/RamseyCayleySmallSubgroups/releases/download/v1.0.0/Alon-II-Lean.zip)

The paper relates Ramsey bounds for Cayley graphs to counts of small subgroups. It distinguishes the existence of a suitable colouring from the behaviour of independent random bits on inverse orbits. It gives criteria for the independent model on abelian groups and four families of linear groups.

## Checking the proofs

Download **Alon-II-Lean.zip** from [release v1.0.0](https://github.com/BangzhuLi/RamseyCayleySmallSubgroups/releases/tag/v1.0.0). Extract it into a fresh directory. With the official Lean 4.36.0 distribution, Bash, GNU coreutils, gzip and Python 3.12 on Linux, run the following command from the directory containing `verify.sh`.

```sh
bash verify.sh --kernel
```

The joint export includes 186 named declarations and their dependencies. The recorded Lean kernel replay succeeded with only `propext`, `Classical.choice` and `Quot.sound`. The check concerns the precise Lean statements. The formal argument for subgroup generation takes a different route from the written proof, as explained in the paper.

The small zip in this repository contains the source tree, pinned dependencies, licence notices and instructions for rebuilding. The full release adds both kernel exports. See the README in the archive for the source build and the separate check of relative generation.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1 | `PaperII.Power.two_primes` |
| Theorem 2 | `PaperII.IID.independent_bits_real` |
| Theorem 3 | `PaperII.Families.abelian_iff` |
| Theorem 4 | `PaperII.Families.linear_iff` |
| Corollary 1 | `PaperII.Families.question12_6_graph` |
| Proposition 1 | `PaperII.Power.simultaneous_literal` |

## Integrity

The following SHA-256 digest is for the full verification archive.

```text
fbc59782918590f89643ac1cd69baad12b910191fb397761cdcd9dc72599b362  Alon-II-Lean.zip
```

## Provenance

AI systems generated the mathematical arguments, the manuscript and the project-specific Lean proofs. Bangzhu Li reports that he has neither checked nor understood any part of the work. The paper records the use of ChatGPT and Codex, and the verification archives identify the upstream Lean sources.
