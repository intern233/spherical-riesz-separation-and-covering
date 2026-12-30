# 球面 Riesz 极值构型的分离与覆盖

[English](README.md) · **简体中文**

[英文论文 PDF](paper/spherical-riesz-separation-and-covering.pdf) · [LaTeX 源码](paper/spherical-riesz-separation-and-covering.tex) · [定理索引](docs/statements.md) · [Lean 主命题](Riesz.lean) · [验证记录](docs/verification.md)

固定 $d\ge 2$ 和 $s>-2$。在单位球面 $S^d$ 上取 $N\ge2$ 个点。假设固定其余点后，单独移动任意一点都无法改善能量。此时，以弦长计的最小间距和覆盖半径均为 $N^{-1/d}$ 阶，常数只依赖于 $d,s$。

$$
c_{d,s}N^{-1/d} \leq \min_{i\ne j}\lVert x_i-x_j\rVert \leq C_{d,s}N^{-1/d},
$$

$$
c_{d,s}N^{-1/d} \leq \max_{x\in S^d}\min_i\lVert x-x_i\rVert \leq C_{d,s}N^{-1/d}.
$$

正指数时最小化距离的负幂和，零指数时最小化对数能量，负指数时最大化距离的 $-s$ 次幂和。全局极值构型满足单点比较条件。特别地，$s=-1$ 对应距离和最大化。

## 背景与相关工作

**分离与覆盖。** 当 $d-2\le s<d$ 且 $s>0$ 时，对其余 $N-1$ 个固定点应用[势函数极小点估计的定理 5.2](https://arxiv.org/pdf/2604.14326#page=14)，即可得到本文定理 1 在这一区间内、$N\ge4$ 时的分离下界。对于 $S^2$ 上的对数能量，[定理 2.1、2.2](https://arxiv.org/pdf/2610.41660#page=7) 回顾了椭圆 Fekete 点的计数和覆盖估计，[定理 2.4](https://arxiv.org/pdf/2610.41660#page=7) 和[推论 2.5](https://arxiv.org/pdf/2610.41660#page=8) 给出分离下界。本文定理 1 在精确单点比较条件下，对所有 $s>-2$ 同时给出分离与覆盖估计。

**全局最优能量。** [齐性子流形上的定理 1.4](https://arxiv.org/pdf/2612.00172#page=3) 给出了 $-2<s<d$ 时能量修正项的阶。在维数为 2、8、24 时，[球面](https://github.com/KitaKen1/riesz-energy-spheres)和[外在齐性子流形](https://hexagonmath.org/2612.02884v3)上已有显式晶格公式。当 $s=d=2$ 时已有[构造性上界](https://arxiv.org/abs/2607.08049)。[临界与超奇异能量的定理 1.4](https://hexagonmath.org/2612.02883v2) 在上述三个维数给出了临界情形的次项系数及 $s>d$ 时的主项。

对每个固定的 $-2<s<d$，幂核和对数核的次项渐近式已有 [Lean 证明](https://github.com/lkryvono/RieszEnergy-2d-term/blob/60dcb4a773442a81401b824a044716021fa6bf4b/Showcase.lean#L19-L35)。对 $S^2$ 上的对数能量，[定理 1.1](https://hexagonmath.org/pdf/2612.09942v1#page=1) 给出了线性项之后的 $O(\sqrt{N})$ 余项。

两篇 AIRR 工作论文分别讨论了[固定负指数的次项](https://airr.science/papers/ARR-2026-6S2H145PVK8QN98Y/)和[指数趋于维数时的一阶过渡](https://airr.science/papers/ARR-2026-0NH6SJB09595HA99/)。本文定理 16 给出幂次改进的余项，估计对 $(-2,d)$ 内的任意紧区间一致成立，允许区间跨过零。定理 18 在临界指数附近保留了常数项。[Brauchart–Hardin–Saff 猜想 5](https://arxiv.org/pdf/1202.4037#page=14) 中的有界余项仍超出本文结论的范围。

完整出处见[论文参考文献](paper/spherical-riesz-separation-and-covering.pdf#page=59)。Lean 证明没有将这些文献中的结果作为额外公理。

## 阅读路径

[`RieszCheck.sharp`](Riesz.lean#L22) 展开了单点比较条件和四条不等式。非负指数下，移动到其他点所在位置的代价为正无穷。负指数下，初始位置和试探位置都允许重合。[`RieszCheck.exists_comparable`](Riesz.lean#L46) 证明满足条件的构型存在。[主定理](docs/core.md#c27all_area) 分别给出放大球面、单位球面和全局极值情形的结论。

| 文件 | 内容 |
| --- | --- |
| [C27Core.lean](https://raw.githubusercontent.com/intern233/spherical-riesz-separation-and-covering/main/C27Core.lean) | 14 条定理，涵盖固定容差、输运、求积、周期能量与临界过渡 |
| [C27AuxLiou.lean](C27AuxLiou.lean) | 引理 3 的带权二次型和推论 4 的接触刚性 |
| [C27AuxPeriodBase.lean](C27AuxPeriodBase.lean) 与 [C27AuxPeriod.lean](C27AuxPeriod.lean) | 周期胞以及引理 12、13 的随机立方体截窗估计 |
| [Riesz.lean](Riesz.lean) | 库入口与显式单位球面命题 |
| [Main.lean](Main.lean) | 1,085 个不同声明的公理查询 |

四项辅助结果分别有独立证明。低指数部分的核心 Lean 证明直接在球面上估计振荡，论文则经过欧氏空间的接触问题。[附录 A](paper/spherical-riesz-separation-and-covering.pdf#page=57) 和[定理索引](docs/statements.md) 说明各项结果的对应关系、表述差异和覆盖范围。

## 构建与验证

安装 Git、[Elan](https://github.com/leanprover/elan) 和 Python 3 后执行以下命令。

```bash
git clone https://github.com/intern233/spherical-riesz-separation-and-covering.git
cd spherical-riesz-separation-and-covering
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify.py
```

仅构建证明库可运行 `lake build Riesz`。验证脚本构建证明库，逐条检查 1,085 项原有查询及两项显式命题，追踪传递依赖，并在预载 Mathlib 的新环境中调用 Lean 内核重验。只允许 `propext`、`Classical.choice` 和 `Quot.sound` 三项公理。项目证明源码全部随仓库提供，依赖版本见 [lean-toolchain](lean-toolchain) 和 [lake-manifest.json](lake-manifest.json)。

在 `paper` 目录对[英文稿源文件](paper/spherical-riesz-separation-and-covering.tex) 连续运行三遍 pdfLaTeX 即可生成论文，参考文献已内嵌。
