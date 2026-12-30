# Separation and covering for extremal Riesz configurations on the sphere

**English** · [简体中文](README.zh-CN.md)

[Paper (PDF)](paper/spherical-riesz-separation-and-covering.pdf) · [LaTeX](paper/spherical-riesz-separation-and-covering.tex) · [Theorem index](docs/statements.md) · [Lean statement](Riesz.lean) · [Verification](docs/verification.md)

For $d\ge 2$, $s>-2$ and $N\ge 2$, suppose that moving any one point of a configuration on the unit sphere cannot improve its energy while the other points stay fixed. Both the minimum distance between distinct labels and the covering radius then have order $N^{-1/d}$. In chordal distance,

$$
c_{d,s}N^{-1/d} \leq \min_{i\ne j}\lVert x_i-x_j\rVert \leq C_{d,s}N^{-1/d},
$$

$$
c_{d,s}N^{-1/d} \leq \max_{x\in S^d}\min_i\lVert x-x_i\rVert \leq C_{d,s}N^{-1/d}.
$$

The constants are independent of the number and arrangement of points. For $s>0$ the objective is to minimize the inverse-power sum, for $s=0$ to minimize logarithmic energy, and for $-2<s<0$ to maximize the sum of distances raised to $-s$. Global optima satisfy the comparison. For $s=-1$ this gives the result for the maximum sum of distances.

## Read the proof

Start with [`RieszCheck.sharp`](Riesz.lean#L22), which states the comparison and the four inequalities explicitly. [`RieszCheck.exists_comparable`](Riesz.lean#L46) proves that such configurations exist. [Theorem 1 in the core development](docs/core.md#c27all_area) treats the sphere with area proportional to the point count, the unit sphere and global minimizers.

| Source | Contents |
| --- | --- |
| [C27Core.lean](https://raw.githubusercontent.com/intern233/spherical-riesz-separation-and-covering/main/C27Core.lean) | The 14 theorems, including fixed tolerances, transport, quadrature, periodic energies and the critical transition |
| [C27AuxLiou.lean](C27AuxLiou.lean) | The weighted inequality and contact rigidity in Lemma 3 and Corollary 4 |
| [C27AuxPeriodBase.lean](C27AuxPeriodBase.lean) and [C27AuxPeriod.lean](C27AuxPeriod.lean) | Periodic cells and the random cube estimates in Lemmas 12 and 13 |
| [Riesz.lean](Riesz.lean) | Library entry point and explicit unit-sphere formulation |
| [Main.lean](Main.lean) | Axiom queries for 1,085 distinct declarations |

The four auxiliary results have separate proofs. In particular, the core proof for low exponents works directly on the sphere, whereas the manuscript passes to a Euclidean contact problem. [Appendix A](paper/spherical-riesz-separation-and-covering.pdf#page=56) and the [statement index](docs/statements.md) explain the correspondence and the scope of the formalization.

## Build and verify

With Git, [Elan](https://github.com/leanprover/elan) and Python 3 installed, run the following commands in a terminal.

```bash
git clone https://github.com/intern233/spherical-riesz-separation-and-covering.git
cd spherical-riesz-separation-and-covering
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify.py
```

Use `lake build Riesz` for the library alone. The verifier builds the library, checks the 1,085 reports and two explicit statements, follows the transitive dependencies, and replays the project declarations in the Lean kernel against Mathlib. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. All project proofs are included here. Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

To typeset the paper, run pdfLaTeX three times on [the standalone source](paper/spherical-riesz-separation-and-covering.tex) in the `paper` directory. The bibliography is included.
