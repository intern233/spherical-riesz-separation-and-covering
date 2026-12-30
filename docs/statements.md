# From the paper to Lean

[English manuscript](../paper/spherical-riesz-separation-and-covering.pdf) · [Lean entry point](../Riesz.lean) · [Axiom queries](../Main.lean)

Numbers follow the paper, including its three lemmas and corollary. The first column links to the TeX statement. All names in the right column have prefix `C27.`. The links point to declarations in the proof sources. For the large core file, you can also search by declaration name in a local checkout.

| Statement | Result | Principal declarations |
| --- | --- | --- |
| [Theorem 1](../paper/spherical-riesz-separation-and-covering.tex#L87) | Separation and covering | [`all_area`](../C27Core.lean#L13284), [`all_unit`](../C27Core.lean#L13291), [`all_global_unit`](../C27Core.lean#L13296), [`sharp_unit`](../C27Core.lean#L74203), [`optimal_exists`](../C27Core.lean#L24407), [`Optimal.stable`](../C27Core.lean#L60) |
| [Theorem 2](../paper/spherical-riesz-separation-and-covering.tex#L96) | Low exponents | [`low_approx_area`](../C27Core.lean#L13245), [`low_unit_error`](../C27Core.lean#L13695), [`low_delete_lower`](../C27Core.lean#L13561), [`low_fixed_radius`](../C27Core.lean#L13727) |
| [Lemma 3](../paper/spherical-riesz-separation-and-covering.tex#L400) | Weighted quadratic form | [`Aux.Liou.lemma3_weighted_positive`](../C27AuxLiou.lean#L3956) |
| [Corollary 4](../paper/spherical-riesz-separation-and-covering.tex#L433) | Contact rigidity | [`Aux.Liou.corollary4_contact_rigidity`](../C27AuxLiou.lean#L4038) |
| [Theorem 5](../paper/spherical-riesz-separation-and-covering.tex#L480) | Critical and adjacent exponents | [`local_epsilon`](../C27Core.lean#L3451), [`local_area`](../C27Core.lean#L3438), [`log_two`](../C27Core.lean#L3457), [`critical_discrepancy`](../C27Core.lean#L4677) |
| [Theorem 6](../paper/spherical-riesz-separation-and-covering.tex#L656) | Deleted potential and transport | [`high_deleted`](../C27Core.lean#L14080), [`high_log_deleted`](../C27Core.lean#L14200), [`high_transport`](../C27Core.lean#L17092), [`high_discrepancy`](../C27Core.lean#L17419) |
| [Theorem 7](../paper/spherical-riesz-separation-and-covering.tex#L757) | Sobolev quadrature | [`universal_lower`](../C27Core.lean#L18865), [`positive_quadrature`](../C27Core.lean#L19895), [`log_below`](../C27Core.lean#L21196), [`log_above`](../C27Core.lean#L21249), [`Lift.Green.log_stationary_two`](../C27Core.lean#L48689) |
| [Theorem 8](../paper/spherical-riesz-separation-and-covering.tex#L846) | Derivatives and smooth tests | [`Jets.sphere_derivatives`](../C27Core.lean#L73793), [`low_transport`](../C27Core.lean#L17106), [`Jets.estimate`](../C27Core.lean#L72820), [`Jets.estimate_exact`](../C27Core.lean#L72858), [`Jets.estimate_stationary`](../C27Core.lean#L72839) |
| [Theorem 9](../paper/spherical-riesz-separation-and-covering.tex#L1023) | Site potentials and endpoint bounds | [`positive_node_exp_all`](../C27Core.lean#L73894), [`positive_square_all`](../C27Core.lean#L73933), [`Lift.Green.stationary_low_all`](../C27Core.lean#L74125), [`Lift.Green.exact_quadrature`](../C27Core.lean#L47705), [`Lift.Green.exact_low_all`](../C27Core.lean#L74140) |
| [Theorem 10](../paper/spherical-riesz-separation-and-covering.tex#L1161) | Worst cases at fixed tolerance | [Bounds and examples by regime](#theorem-10) |
| [Theorem 11](../paper/spherical-riesz-separation-and-covering.tex#L1503) | Quantitative truncation | [`Period.period_quantitative`](../C27Core.lean#L58629) |
| [Lemma 12](../paper/spherical-riesz-separation-and-covering.tex#L1536) | Short-time crop estimate | [`Aux.Period.lemma12_percross`](../C27AuxPeriod.lean#L746) |
| [Lemma 13](../paper/spherical-riesz-separation-and-covering.tex#L1578) | Longer-time crop estimates | [`Aux.Period.lemma13_perspec`](../C27AuxPeriod.lean#L807) |
| [Theorem 14](../paper/spherical-riesz-separation-and-covering.tex#L1680) | Spherical energy asymptotics | [`Transfer.subcritical`](../C27Core.lean#L72298), [`Transfer.critical`](../C27Core.lean#L72327), [`Transfer.supercritical`](../C27Core.lean#L67527), [`Transfer.critical_unit`](../C27Core.lean#L67709), [`Transfer.convergence`](../C27Core.lean#L72289) |
| [Theorem 15](../paper/spherical-riesz-separation-and-covering.tex#L1885) | Uniform periodic approximation | [`Period.period_signed_uniform`](../C27Core.lean#L58606) |
| [Theorem 16](../paper/spherical-riesz-separation-and-covering.tex#L2039) | Signed and logarithmic kernels | [`Transfer.signed_sphere`](../C27Core.lean#L72305), [`Transfer.signed_unit`](../C27Core.lean#L72312), [`Transfer.signed_minimum`](../C27Core.lean#L72338), [`Transfer.negative_max`](../C27Core.lean#L67886) |
| [Theorem 17](../paper/spherical-riesz-separation-and-covering.tex#L2196) | Regularity of the periodic constant | [`Period.ground_support`](../C27Core.lean#L61536), [`Period.ground_semiconcave`](../C27Core.lean#L61553), [`Period.ground_lipschitz`](../C27Core.lean#L61558), [`Period.ground_sides`](../C27Core.lean#L61563), [`Period.ground_countable`](../C27Core.lean#L61569) |
| [Theorem 18](../paper/spherical-riesz-separation-and-covering.tex#L2348) | Critical transition | [`Transfer.critical_window`](../C27Core.lean#L67499), [`Transfer.critical_bridge`](../C27Core.lean#L67653), [`Transfer.window_unit_sup`](../C27Core.lean#L67752), [`Transfer.coefficient_limit`](../C27Core.lean#L63858) |

## Reading Theorem 1

The code in [Riesz.lean](../Riesz.lean) spells out the hypotheses and all four bounds. The theorem does not assume quantitative separation. For nonnegative exponents the configuration is injective, and a proposed move onto another site costs positive infinity. For negative exponents the initial configuration may have coincident sites and every trial position is allowed. A distance of zero then contributes zero. The constants are chosen before the point count and configuration. The existence result in the same file supplies examples for every allowed dimension, exponent and point count.

The [definitions](../C27Core.lean#L14-L42) use ordered pairs. Moving one point changes two copies of its deleted potential. The predicate `Stable` uses the tolerance once for that potential. In [the area normalization](../C27Core.lean#L2294), take the fixed factor to be the area of the unit sphere. The [positive-exponent comparison](../C27Core.lean#L2381) of Section 6 instead uses the kernel without the factor $1/s$, hence $\epsilon=sD$.

## Theorem 10

The upper bounds apply to every admissible configuration satisfying the comparison. The lower bounds in [`Realizes`](../C27Core.lean#L25093) and [`CapFloor`](../C27Core.lean#L28444) give witnesses for each sufficiently large size, and for caps also for each allowed scale. The witnesses can vary with the quantity being tested. These declarations combine to give the orders of the suprema in the paper.

| Quantity | Declarations |
| --- | --- |
| Transport upper bounds | [`transport`](../C27Core.lean#L16964), [`critical_transport`](../C27Core.lean#L21988), [`unrestricted_transport`](../C27Core.lean#L22022) |
| Cap upper bounds | [`cap_deviation`](../C27Core.lean#L17384), [`high_discrepancy`](../C27Core.lean#L17419), [`critical_discrepancy`](../C27Core.lean#L4677), [`weak_discrepancy`](../C27Core.lean#L22114) |
| Quadrature upper bounds for positive exponents | [`positive_quadrature`](../C27Core.lean#L19895), [`critical_quadrature`](../C27Core.lean#L21592), [`constant_quadrature`](../C27Core.lean#L21451) |
| Quadrature upper bounds for nonpositive exponents | [`negative_long_quadrature`](../C27Core.lean#L20958), [`negative_short_quadrature`](../C27Core.lean#L20968), [`log_below`](../C27Core.lean#L21196), [`log_above`](../C27Core.lean#L21249) |
| Transport and quadrature examples | [`positive_floor`](../C27Core.lean#L25174), [`negative_long_floor`](../C27Core.lean#L25607), [`universal_floor`](../C27Core.lean#L25614), [`edge_floor`](../C27Core.lean#L27511), [`short_floor`](../C27Core.lean#L30631) |
| Cap examples | [`thin_cap_floor`](../C27Core.lean#L32692), [`critical_cap_floor`](../C27Core.lean#L35699), [`large_cap_floor`](../C27Core.lean#L28465) |
| Logarithmic transport loss at $s=d-1$ | [`critical_transport_floor`](../C27Core.lean#L35836) |
| Quadrature with $-1<s<0$ and $\tau=d$ | [`short_critical_floor`](../C27Core.lean#L40236) |
| Logarithmic energy and sufficiently large tolerance | [`log_floor`](../C27Core.lean#L37334) |

For logarithmic energy and $\tau<d$, the universal lower bound already suffices for every positive tolerance. For $\tau\ge d$, the matching logarithmic lower bound is stated for sufficiently large tolerance only. The exact comparison case has different estimates.

## Scope of the correspondence

- The core proof for low exponents controls oscillation directly on the sphere. Lemma 3 and Corollary 4, used in the paper's Euclidean limit argument, have independent proofs in [C27AuxLiou.lean](../C27AuxLiou.lean).
- The Sobolev norm uses the sum of squared norms of the projections onto harmonic degrees. This is the basis formula in the paper by Parseval in each eigenspace. Smooth tests are represented by ambient functions with tangential derivatives.
- [C27AuxPeriodBase.lean](../C27AuxPeriodBase.lean) and [C27AuxPeriod.lean](../C27AuxPeriod.lean) prove Lemmas 12 and 13. The random cube uses a uniform side in $[T,2T]$, a uniform center modulo the period lattice and Haar probability on the orthogonal group. These estimates and the core periodic argument use separate representations of periodic sets.
- The coefficient limit near $s=d$ is only the limit assertion of Conjecture 5 of Brauchart, Hardin and Saff. The bounded remainder in that conjecture is outside the claim.

The index identifies formal results and how to read them. It does not certify every unnumbered observation, every change of model or a line-by-line translation of the prose.
