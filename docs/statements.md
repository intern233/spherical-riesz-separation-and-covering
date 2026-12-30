# From the paper to Lean

[English manuscript](../paper/spherical-riesz-separation-and-covering.pdf) · [Lean entry point](../Riesz.lean) · [Axiom queries](../Main.lean)

Numbers follow the paper, including its three lemmas and corollary. The first column links to the TeX statement. All names in the right column have prefix `C27.`. Core links open the declaration headers with line numbers in the [full proof source](https://raw.githubusercontent.com/intern233/spherical-riesz-separation-and-covering/main/C27Core.lean). The four auxiliary statements link directly to their proofs.

| Statement | Result | Principal declarations |
| --- | --- | --- |
| [Theorem 1](../paper/spherical-riesz-separation-and-covering.tex#L117) | Separation and covering | [`all_area`](core.md#c27all_area), [`all_unit`](core.md#c27all_unit), [`all_global_unit`](core.md#c27all_global_unit), [`sharp_unit`](core.md#c27sharp_unit), [`optimal_exists`](core.md#c27optimal_exists), [`Optimal.stable`](core.md#c27optimalstable) |
| [Theorem 2](../paper/spherical-riesz-separation-and-covering.tex#L126) | Low exponents | [`low_approx_area`](core.md#c27low_approx_area), [`low_unit_error`](core.md#c27low_unit_error), [`low_delete_lower`](core.md#c27low_delete_lower), [`low_fixed_radius`](core.md#c27low_fixed_radius) |
| [Lemma 3](../paper/spherical-riesz-separation-and-covering.tex#L435) | Weighted quadratic form | [`Aux.Liou.lemma3_weighted_positive`](../C27AuxLiou.lean#L3956) |
| [Corollary 4](../paper/spherical-riesz-separation-and-covering.tex#L468) | Contact rigidity | [`Aux.Liou.corollary4_contact_rigidity`](../C27AuxLiou.lean#L4038) |
| [Theorem 5](../paper/spherical-riesz-separation-and-covering.tex#L515) | Critical and adjacent exponents | [`local_epsilon`](core.md#c27local_epsilon), [`local_area`](core.md#c27local_area), [`log_two`](core.md#c27log_two), [`critical_discrepancy`](core.md#c27critical_discrepancy) |
| [Theorem 6](../paper/spherical-riesz-separation-and-covering.tex#L691) | Deleted potential and transport | [`high_deleted`](core.md#c27high_deleted), [`high_log_deleted`](core.md#c27high_log_deleted), [`high_transport`](core.md#c27high_transport), [`high_discrepancy`](core.md#c27high_discrepancy) |
| [Theorem 7](../paper/spherical-riesz-separation-and-covering.tex#L792) | Sobolev quadrature | [`universal_lower`](core.md#c27universal_lower), [`positive_quadrature`](core.md#c27positive_quadrature), [`log_below`](core.md#c27log_below), [`log_above`](core.md#c27log_above), [`Lift.Green.log_stationary_two`](core.md#c27liftgreenlog_stationary_two) |
| [Theorem 8](../paper/spherical-riesz-separation-and-covering.tex#L881) | Derivatives and smooth tests | [`Jets.sphere_derivatives`](core.md#c27jetssphere_derivatives), [`low_transport`](core.md#c27low_transport), [`Jets.estimate`](core.md#c27jetsestimate), [`Jets.estimate_exact`](core.md#c27jetsestimate_exact), [`Jets.estimate_stationary`](core.md#c27jetsestimate_stationary) |
| [Theorem 9](../paper/spherical-riesz-separation-and-covering.tex#L1058) | Site potentials and endpoint bounds | [`positive_node_exp_all`](core.md#c27positive_node_exp_all), [`positive_square_all`](core.md#c27positive_square_all), [`Lift.Green.stationary_low_all`](core.md#c27liftgreenstationary_low_all), [`Lift.Green.stationary_quadrature`](core.md#c27liftgreenstationary_quadrature), [`Lift.Green.exact_quadrature`](core.md#c27liftgreenexact_quadrature), [`Lift.Green.exact_low_all`](core.md#c27liftgreenexact_low_all) |
| [Theorem 10](../paper/spherical-riesz-separation-and-covering.tex#L1196) | Worst cases at fixed tolerance | [Bounds and examples by regime](#theorem-10) |
| [Theorem 11](../paper/spherical-riesz-separation-and-covering.tex#L1542) | Quantitative truncation | [`Period.period_quantitative`](core.md#c27periodperiod_quantitative) |
| [Lemma 12](../paper/spherical-riesz-separation-and-covering.tex#L1575) | Short-time crop estimate | [`Aux.Period.lemma12_percross`](../C27AuxPeriod.lean#L746) |
| [Lemma 13](../paper/spherical-riesz-separation-and-covering.tex#L1617) | Longer-time crop estimates | [`Aux.Period.lemma13_perspec`](../C27AuxPeriod.lean#L807) |
| [Theorem 14](../paper/spherical-riesz-separation-and-covering.tex#L1725) | Spherical energy asymptotics | [`Transfer.subcritical`](core.md#c27transfersubcritical), [`Transfer.critical`](core.md#c27transfercritical), [`Transfer.supercritical`](core.md#c27transfersupercritical), [`Transfer.critical_unit`](core.md#c27transfercritical_unit), [`Transfer.convergence`](core.md#c27transferconvergence) |
| [Theorem 15](../paper/spherical-riesz-separation-and-covering.tex#L1930) | Uniform periodic approximation | [`Period.period_signed_uniform`](core.md#c27periodperiod_signed_uniform) |
| [Theorem 16](../paper/spherical-riesz-separation-and-covering.tex#L2084) | Signed and logarithmic kernels | [`Transfer.signed_sphere`](core.md#c27transfersigned_sphere), [`Transfer.signed_unit`](core.md#c27transfersigned_unit), [`Transfer.signed_minimum`](core.md#c27transfersigned_minimum), [`Transfer.negative_max`](core.md#c27transfernegative_max) |
| [Theorem 17](../paper/spherical-riesz-separation-and-covering.tex#L2241) | Regularity of the periodic constant | [`Period.ground_support`](core.md#c27periodground_support), [`Period.ground_semiconcave`](core.md#c27periodground_semiconcave), [`Period.ground_lipschitz`](core.md#c27periodground_lipschitz), [`Period.ground_sides`](core.md#c27periodground_sides), [`Period.ground_countable`](core.md#c27periodground_countable) |
| [Theorem 18](../paper/spherical-riesz-separation-and-covering.tex#L2393) | Critical transition | [`Transfer.critical_window`](core.md#c27transfercritical_window), [`Transfer.critical_bridge`](core.md#c27transfercritical_bridge), [`Transfer.window_unit_sup`](core.md#c27transferwindow_unit_sup), [`Transfer.coefficient_limit`](core.md#c27transfercoefficient_limit) |

## Reading Theorem 1

The code in [Riesz.lean](../Riesz.lean) spells out the hypotheses and all four bounds. The theorem does not assume quantitative separation. For nonnegative exponents the configuration is injective, and a proposed move onto another site costs positive infinity. For negative exponents the initial configuration may have coincident sites and every trial position is allowed. A distance of zero then contributes zero. The constants are chosen before the point count and configuration. The existence result in the same file supplies examples for every allowed dimension, exponent and point count.

The [definitions](core.md#configurations-and-comparisons) use ordered pairs. Moving one point changes two copies of its deleted potential. The predicate `Stable` uses the tolerance once for that potential. In [the area normalization](core.md#areabound), take the fixed factor to be the area of the unit sphere. The [positive-exponent comparison](core.md#epsilonstable) of Section 6 instead uses the kernel without the factor $1/s$, hence $\epsilon=sD$.

## Theorem 10

The upper bounds apply to every admissible configuration satisfying the comparison. The lower bounds in [`Realizes`](core.md#realizes) and [`CapFloor`](core.md#capfloor) give witnesses for each sufficiently large size, and for caps also for each allowed scale. The witnesses can vary with the quantity being tested. These declarations combine to give the orders of the suprema in the paper.

| Quantity | Declarations |
| --- | --- |
| Transport upper bounds | [`transport`](core.md#c27transport), [`critical_transport`](core.md#c27critical_transport), [`unrestricted_transport`](core.md#c27unrestricted_transport) |
| Cap upper bounds | [`cap_deviation`](core.md#c27cap_deviation), [`high_discrepancy`](core.md#c27high_discrepancy), [`critical_discrepancy`](core.md#c27critical_discrepancy), [`weak_discrepancy`](core.md#c27weak_discrepancy) |
| Quadrature upper bounds for positive exponents | [`positive_quadrature`](core.md#c27positive_quadrature), [`critical_quadrature`](core.md#c27critical_quadrature), [`constant_quadrature`](core.md#c27constant_quadrature) |
| Quadrature upper bounds for nonpositive exponents | [`negative_long_quadrature`](core.md#c27negative_long_quadrature), [`negative_short_quadrature`](core.md#c27negative_short_quadrature), [`log_below`](core.md#c27log_below), [`log_above`](core.md#c27log_above) |
| Transport and quadrature examples | [`positive_floor`](core.md#c27positive_floor), [`negative_long_floor`](core.md#c27negative_long_floor), [`universal_floor`](core.md#c27universal_floor), [`edge_floor`](core.md#c27edge_floor), [`short_floor`](core.md#c27short_floor) |
| Cap examples | [`thin_cap_floor`](core.md#c27thin_cap_floor), [`critical_cap_floor`](core.md#c27critical_cap_floor), [`large_cap_floor`](core.md#c27large_cap_floor) |
| Logarithmic transport loss at $s=d-1$ | [`critical_transport_floor`](core.md#c27critical_transport_floor) |
| Quadrature with $-1<s<0$ and $\tau=d$ | [`short_critical_floor`](core.md#c27short_critical_floor) |
| Logarithmic energy and sufficiently large tolerance | [`log_floor`](core.md#c27log_floor) |

For logarithmic energy and $\tau<d$, the universal lower bound already suffices for every positive tolerance. For $\tau\ge d$, the matching logarithmic lower bound is stated for sufficiently large tolerance only. The exact comparison case has different estimates.

## Scope of the correspondence

- The core proof for low exponents controls oscillation directly on the sphere. Lemma 3 and Corollary 4, used in the paper's Euclidean limit argument, have independent proofs in [C27AuxLiou.lean](../C27AuxLiou.lean).
- The Sobolev norm uses the sum of squared norms of the projections onto harmonic degrees. This is the basis formula in the paper by Parseval in each eigenspace. Smooth tests are represented by ambient functions with tangential derivatives.
- [C27AuxPeriodBase.lean](../C27AuxPeriodBase.lean) and [C27AuxPeriod.lean](../C27AuxPeriod.lean) prove Lemmas 12 and 13. The random cube uses a uniform side in $[T,2T]$, a uniform center modulo the period lattice and Haar probability on the orthogonal group. These estimates and the core periodic argument use separate representations of periodic sets.
- The coefficient limit near $s=d$ is only the limit assertion of Conjecture 5 of Brauchart, Hardin and Saff. The bounded remainder in that conjecture is outside the claim.

The index identifies formal results and how to read them. It does not certify every unnumbered observation, every change of model or a line-by-line translation of the prose.
