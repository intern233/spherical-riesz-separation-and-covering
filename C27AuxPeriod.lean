import C27AuxPeriodBase

/-!
# C27 Auxiliary Periodic Random-Crop Lemmas (Lemma 12 and Lemma 13)

Exact uniform-side-length (`B ~ Unif[T, 2T]`, `P = B` for `s ≤ d`, `P = B + 2` for `s > d`,
Haar-uniform `O ∈ O(d)`, uniform shift in fundamental cell) statements of:
- **Lemma 12** (`lem:percross`, eq. `per:cross`): `lemma12_percross`
- **Lemma 13** (`lem:perspec`, eq. `per:spec`): `lemma13_perspec`

Built directly on `C27AuxPeriodBase` (`import Mathlib` only, zero external inputs).
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace C27.Aux.Period

section UniformPaperCrop
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Module C27PeriodAux C27PeriodAux.Period UnitAddTorus
open scoped Topology RealInnerProductSpace SchwartzMap FourierTransform ComplexConjugate ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Random side length support `[T, 2T]` in Section 11. -/
def sideBand (T : ℝ) : Set ℝ := Icc T (2 * T)

lemma sideBand_compact (T : ℝ) : IsCompact (sideBand T) := isCompact_Icc

instance sideBand_compactSpace (T : ℝ) : CompactSpace (↥(sideBand T)) :=
  isCompact_iff_compactSpace.mp (sideBand_compact T)

lemma sideBand_vol (T : ℝ) : volume (sideBand T) = ENNReal.ofReal T := by
  rw [sideBand, Real.volume_Icc, show 2 * T - T = T by ring]

/-- Uniform probability measure on `[T, 2T]`. -/
def sideLaw {T : ℝ} (_hT : 0 < T) : Measure (↥(sideBand T)) :=
  (volume (sideBand T))⁻¹ • Measure.comap Subtype.val volume

lemma sideLaw_probability {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (sideLaw hT) := by
  constructor
  rw [sideLaw, Measure.smul_apply, smul_eq_mul,
    comap_subtype_coe_apply (sideBand_compact T).measurableSet, image_univ,
    Subtype.range_coe, sideBand_vol T,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top]

attribute [instance] sideLaw_probability

lemma sideLaw_integral {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ B, f B.val ∂sideLaw hT) = T⁻¹ * ∫ B in sideBand T, f B := by
  rw [sideLaw, integral_smul_measure, sideBand_vol T, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul,
    integral_subtype_comap (sideBand_compact T).measurableSet f]

/-- Gap between period side `P` and crop side `B`: `0` when `s ≤ d`, `2` when `s > d`. -/
def unifGap (d : ℕ) (s : ℝ) : ℝ := if s ≤ (d : ℝ) then 0 else 2

lemma unifGap_nonneg (d : ℕ) (s : ℝ) : 0 ≤ unifGap d s := by
  unfold unifGap; split_ifs <;> norm_num

lemma unifGap_le_two (d : ℕ) (s : ℝ) : unifGap d s ≤ 2 := by
  unfold unifGap; split_ifs <;> norm_num

/-- Annulus `{x ∈ ℝ^d | 1 ≤ ‖x‖ ≤ 3}` used to compare 1D uniform side-length averages with
`d`-dimensional Lebesgue measure. -/
def wideBand (d : ℕ) : Set (Space d) := {x | ‖x‖ ∈ Icc (1 : ℝ) 3}

lemma wideBand_compact (d : ℕ) : IsCompact (wideBand d) := by
  refine (isCompact_closedBall (0 : Space d) 3).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

lemma spun_mass_wide {d : ℕ} {f : Space d → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x in wideBand d, ∫ g, f ((rot g).symm x) ∂spinLaw d) ≤ ∫ x, f x := by
  let F := fun (g : Spin d) (x : Space d) => f ((rot g).symm x)
  have hF : Integrable (Function.uncurry F)
      ((spinLaw d).prod (volume.restrict (wideBand d))) := by
    have hh : Continuous (Function.uncurry F) := hc.comp continuous_rot_inv
    have h := hh.continuousOn.integrableOn_compact (μ := (spinLaw d).prod volume)
      (isCompact_univ.prod (wideBand_compact d))
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hu (g : Spin d) : (∫ x in wideBand d, F g x) ≤ ∫ x, f x := by
    have hs := (rot g).symm.measurePreserving
    refine (setIntegral_le_integral (hs.integrable_comp_of_integrable hi)
      (Eventually.of_forall fun _ => hn _)).trans_eq ?_
    exact hs.integral_comp (rot g).symm.toHomeomorph.measurableEmbedding f
  rw [← integral_integral_swap (f := F) hF]
  refine (integral_mono hF.integral_prod_left (integrable_const _) hu).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

lemma slab_radial_lower {d : ℕ} (hd : 0 < d) {H : ℝ → ℝ} (hHc : Continuous H)
    (hHnn : ∀ r, 0 ≤ H r) :
    (∫ r in Icc (1 : ℝ) 3, H r) ≤ (Real.sqrt d) ^ (d - 1) * ∫ x in wideBand d, H ‖x‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_sub_one]
  let a : ℝ := (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have ha_pos : 0 < a := by unfold a; positivity
  let Q : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Icc (-a) a)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hQ_vol : volume.real Q = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ^ m := by
    rw [Measure.real]
    dsimp only [Q]
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
    have h2a : 2 * a = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
      unfold a; field_simp
    simp only [h2a, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le)]
  have hQ_sq : ∀ y ∈ Q, ∑ i : Fin m, (y i) ^ 2 ≤ (1 : ℝ) / 4 := by
    intro y hy
    have hle : ∀ i : Fin m, (y i) ^ 2 ≤ a ^ 2 := by
      intro i
      have hi : y i ∈ Icc (-a) a := hy i (Set.mem_univ i)
      have habs : |y i| ≤ a := abs_le.mpr hi
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ i : Fin m, (y i) ^ 2 ≤ (m : ℝ) * a ^ 2 := by
      calc ∑ i : Fin m, (y i) ^ 2
          ≤ ∑ _i : Fin m, a ^ 2 := Finset.sum_le_sum (fun i _ => hle i)
        _ = (m : ℝ) * a ^ 2 := by simp
    refine hsum.trans ?_
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have ha2 : a ^ 2 = (4 * ((m : ℝ) + 1))⁻¹ := by
      unfold a
      rw [inv_pow, mul_pow, hsq]
      norm_num
    rw [ha2]
    have hm1 : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hm1 (by norm_num : (0 : ℝ) < 4)]
    linarith
  let e : (ℝ × (Fin m → ℝ)) ≃ᵐ Space (m + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have he_norm (x₀ : ℝ) (y : Fin m → ℝ) :
      ‖e (x₀, y)‖ = Real.sqrt (x₀ ^ 2 + ∑ i : Fin m, (y i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [e, MeasurableEquiv.piFinSuccAbove, Real.norm_eq_abs, sq_abs]
  have hW_int : IntegrableOn (fun x : Space (m + 1) => H ‖x‖) (wideBand (m + 1)) volume :=
    (hHc.comp continuous_norm).continuousOn.integrableOn_compact (wideBand_compact (m + 1))
  have hE_eq : (∫ x in wideBand (m + 1), H ‖x‖) =
      ∫ p in e ⁻¹' wideBand (m + 1), H ‖e p‖ :=
    (he.setIntegral_preimage_emb e.measurableEmbedding (fun x => H ‖x‖) (wideBand (m + 1))).symm
  have hE_int : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => H ‖e p‖)
      (e ⁻¹' wideBand (m + 1)) volume := by
    rw [IntegrableOn]
    have hcomp := (he.integrable_comp_emb e.measurableEmbedding (g := (wideBand (m + 1)).indicator (fun x => H ‖x‖))).mpr
      (hW_int.integrable_indicator (wideBand_compact (m + 1)).measurableSet)
    have hfun : ((wideBand (m + 1)).indicator (fun x => H ‖x‖)) ∘ e =
        (e ⁻¹' wideBand (m + 1)).indicator (fun p => H ‖e p‖) := by
      ext p; simp only [Function.comp_apply]; by_cases hp : e p ∈ wideBand (m + 1) <;> simp [hp]
    rw [hfun] at hcomp
    exact (integrable_indicator_iff (e.measurable (wideBand_compact (m + 1)).measurableSet)).mp hcomp
  let S : Set (ℝ × (Fin m → ℝ)) := {p | p.2 ∈ Q ∧ ‖e p‖ ∈ Icc (1 : ℝ) 3}
  have hS_sub : S ⊆ e ⁻¹' wideBand (m + 1) := fun p hp => hp.2
  have hS_meas : MeasurableSet S :=
    (hQ_meas.preimage measurable_snd).inter
      ((measurableSet_Icc.preimage (continuous_norm.measurable.comp e.measurable)))
  have hS_le : (∫ p in S, H ‖e p‖) ≤ ∫ p in e ⁻¹' wideBand (m + 1), H ‖e p‖ :=
    setIntegral_mono_set hE_int (Eventually.of_forall (fun _ => hHnn _))
      (Eventually.of_forall hS_sub)
  have hS_int : Integrable (S.indicator (fun p : ℝ × (Fin m → ℝ) => H ‖e p‖))
      (volume.prod volume) :=
    (hE_int.mono_set hS_sub).integrable_indicator hS_meas
  have hFub : (∫ p in S, H ‖e p‖) =
      ∫ y, ∫ x₀, S.indicator (fun p => H ‖e p‖) (x₀, y) := by
    rw [← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod_symm _ hS_int]
  have hslice : ∀ y ∈ Q, (∫ r in Icc (1 : ℝ) 3, H r) ≤
      ∫ x₀, S.indicator (fun p => H ‖e p‖) (x₀, y) := by
    intro y hy
    let s := ∑ i : Fin m, (y i) ^ 2
    have hs_nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hs_le : s ≤ 1 / 4 := hQ_sq y hy
    let u : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 - s)
    let u' : ℝ → ℝ := fun r => r / Real.sqrt (r ^ 2 - s)
    have hpos_r : ∀ r ∈ uIcc (1 : ℝ) 3, 0 < r ^ 2 - s := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hr
      nlinarith [hr.1, hs_le]
    have hderiv : ∀ r ∈ uIcc (1 : ℝ) 3, HasDerivAt u (u' r) r := by
      intro r hr
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 - s) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).sub_const s
      have hrt := hsq.sqrt (hpos_r r hr).ne'
      convert hrt using 1
      unfold u'; field_simp
    have hcont_u' : ContinuousOn u' (uIcc (1 : ℝ) 3) := by
      refine continuousOn_id.div ?_ (fun r hr => (Real.sqrt_pos.mpr (hpos_r r hr)).ne')
      exact Real.continuous_sqrt.continuousOn.comp
        ((continuousOn_id.pow 2).sub continuousOn_const) (fun _ _ => Set.mem_univ _)
    have hchg := intervalIntegral.integral_comp_mul_deriv hderiv hcont_u'
      (g := fun x₀ => H (Real.sqrt (x₀ ^ 2 + s))) (by fun_prop)
    have hcomp_eq : ∀ r ∈ uIcc (1 : ℝ) 3, (H (Real.sqrt ((u r) ^ 2 + s))) = H r := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hr
      have h0 : 0 ≤ r ^ 2 - s := (hpos_r r (by rw [Set.uIcc_of_le (by norm_num)]; exact hr)).le
      rw [Real.sq_sqrt h0, sub_add_cancel, Real.sqrt_sq (by linarith [hr.1])]
    have hu13 : u 1 ≤ u 3 := Real.sqrt_le_sqrt (by norm_num)
    have hge1 : ∀ r ∈ Icc (1 : ℝ) 3, H r ≤ H (Real.sqrt ((u r) ^ 2 + s)) * u' r := by
      intro r hr
      rw [hcomp_eq r (by rw [Set.uIcc_of_le (by norm_num)]; exact hr)]
      have hpos : 0 < Real.sqrt (r ^ 2 - s) :=
        Real.sqrt_pos.mpr (hpos_r r (by rw [Set.uIcc_of_le (by norm_num)]; exact hr))
      have hle_r : Real.sqrt (r ^ 2 - s) ≤ r := by
        calc Real.sqrt (r ^ 2 - s) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = r := Real.sqrt_sq (by linarith [hr.1])
      have hu1 : 1 ≤ u' r := (one_le_div hpos).mpr hle_r
      nlinarith [hHnn r, hu1]
    have h1 : (∫ r in Icc (1 : ℝ) 3, H r) ≤ ∫ r in (1 : ℝ)..3, H (Real.sqrt ((u r) ^ 2 + s)) * u' r := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hHc.intervalIntegrable _ _) ?_ hge1
      exact ((hHc.comp (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))).comp
        (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)) |>.continuousOn.mul hcont_u').intervalIntegrable
    simp only [Function.comp_apply] at hchg
    rw [hchg, intervalIntegral.integral_of_le hu13, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h1
    refine h1.trans ?_
    have hsubI : Icc (u 1) (u 3) ⊆ {x₀ : ℝ | (x₀, y) ∈ S} := by
      intro x₀ hx₀
      refine ⟨hy, ?_⟩
      rw [he_norm]
      have hsq1 : (u 1) ^ 2 = 1 - s := by
        dsimp only [u]; rw [one_pow]; exact Real.sq_sqrt (by linarith)
      have hsq3 : (u 3) ^ 2 = 9 - s := by
        dsimp only [u]; rw [show (3 : ℝ) ^ 2 = 9 by norm_num]; exact Real.sq_sqrt (by linarith)
      have hx0_nn : 0 ≤ x₀ := (Real.sqrt_nonneg _).trans hx₀.1
      have hlo : 1 ≤ x₀ ^ 2 + s := by nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hx₀.1 2, hsq1]
      have hhi : x₀ ^ 2 + s ≤ 9 := by nlinarith [pow_le_pow_left₀ hx0_nn hx₀.2 2, hsq3]
      constructor
      · calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (x₀ ^ 2 + s) := Real.sqrt_le_sqrt hlo
      · calc Real.sqrt (x₀ ^ 2 + s) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 3 := Real.sqrt_sq (by norm_num)
    have hint_slice : Integrable (fun x₀ => S.indicator (fun p => H ‖e p‖) (x₀, y)) volume := by
      have hbd : ∀ x₀, ‖S.indicator (fun p => H ‖e p‖) (x₀, y)‖ ≤
          (Icc (-3 : ℝ) 3).indicator (fun x₀ => H (Real.sqrt (x₀ ^ 2 + s))) x₀ := by
        intro x₀
        by_cases hp : (x₀, y) ∈ S
        · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (hHnn _), he_norm]
          have hx3 : x₀ ∈ Icc (-3 : ℝ) 3 := by
            have hnorm3 : Real.sqrt (x₀ ^ 2 + s) ≤ 3 := by simpa [he_norm] using hp.2.2
            have hsq3 : x₀ ^ 2 ≤ 9 := by
              have := Real.sq_sqrt (show 0 ≤ x₀ ^ 2 + s by positivity)
              nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm3 2]
            exact abs_le.mp (by nlinarith [sq_abs x₀, abs_nonneg x₀])
          rw [Set.indicator_of_mem hx3]
        · rw [Set.indicator_of_notMem hp, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => hHnn _) _
      have hint_dom : Integrable ((Icc (-3 : ℝ) 3).indicator (fun x₀ => H (Real.sqrt (x₀ ^ 2 + s)))) volume :=
        ((hHc.comp (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))).continuousOn.integrableOn_compact
          isCompact_Icc).integrable_indicator measurableSet_Icc
      refine hint_dom.mono' ?_ (Eventually.of_forall hbd)
      have hmS : MeasurableSet {x₀ : ℝ | (x₀, y) ∈ S} :=
        hS_meas.preimage (measurable_id.prodMk measurable_const)
      have hfeq : (fun x₀ => S.indicator (fun p => H ‖e p‖) (x₀, y)) =
          {x₀ : ℝ | (x₀, y) ∈ S}.indicator (fun x₀ => H (Real.sqrt (x₀ ^ 2 + s))) := by
        ext x₀; by_cases hp : (x₀, y) ∈ S <;> simp [hp, he_norm, s]
      rw [hfeq]
      exact (hHc.comp (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))).measurable.indicator hmS |>.aestronglyMeasurable
    have hfeq2 : ∀ x₀ ∈ Icc (u 1) (u 3),
        H (Real.sqrt (x₀ ^ 2 + s)) = S.indicator (fun p => H ‖e p‖) (x₀, y) := by
      intro x₀ hx₀
      have hmem : (x₀, y) ∈ S := hsubI hx₀
      rw [Set.indicator_of_mem hmem, he_norm]
    rw [setIntegral_congr_fun measurableSet_Icc hfeq2]
    exact setIntegral_le_integral hint_slice
      (Eventually.of_forall (fun _ => Set.indicator_nonneg (fun _ _ => hHnn _) _))
  have hQ_int : Integrable (fun y => ∫ x₀, S.indicator (fun p => H ‖e p‖) (x₀, y)) volume :=
    hS_int.integral_prod_right
  have hfinal : volume.real Q * (∫ r in Icc (1 : ℝ) 3, H r) ≤ ∫ p in S, H ‖e p‖ := by
    rw [hFub]
    have hle1 : (∫ y in Q, (∫ r in Icc (1 : ℝ) 3, H r)) ≤
        ∫ y in Q, ∫ x₀, S.indicator (fun p => H ‖e p‖) (x₀, y) :=
      setIntegral_mono_on (integrableOn_const (by
        dsimp only [Q]
        rw [volume_pi_pi]
        exact (ENNReal.prod_lt_top (fun _ _ => by simp [Real.volume_Icc])).ne))
        hQ_int.integrableOn hQ_meas hslice
    rw [setIntegral_const, smul_eq_mul] at hle1
    exact hle1.trans (setIntegral_le_integral hQ_int
      (Eventually.of_forall (fun y => integral_nonneg (fun x₀ => Set.indicator_nonneg (fun _ _ => hHnn _) _))))
  have hcombined : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ^ m * (∫ r in Icc (1 : ℝ) 3, H r) ≤
      ∫ x in wideBand (m + 1), H ‖x‖ := by
    rw [← hQ_vol, hE_eq]
    exact hfinal.trans hS_le
  have hpow_pos : 0 < (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ m := pow_pos hsqrt_pos m
  calc (∫ r in Icc (1 : ℝ) 3, H r)
      = (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ m * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ^ m *
          ∫ r in Icc (1 : ℝ) 3, H r) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hsqrt_pos.ne', one_pow, one_mul]
    _ ≤ (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ m * ∫ x in wideBand (m + 1), H ‖x‖ :=
        mul_le_mul_of_nonneg_left hcombined hpow_pos.le

lemma continuous_rot_inv_const {d : ℕ} (u : Space d) :
    Continuous (fun g : Spin d => (rot g).symm u) := by
  simp_rw [rot_symm]
  exact continuous_rot.comp (continuous_inv.prodMk continuous_const)

theorem unifSide_density {d : ℕ} {T δ : ℝ} (hd : 0 < d) (hT : 0 < T) (hδ : 0 ≤ δ) (hδT : δ ≤ T)
    {f : Space d → ℝ} (hc : Continuous f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (u : Space d) (hu : 0 < ‖u‖) :
    (∫ B, ∫ g, f ((B.val + δ) • (rot g).symm u) ∂spinLaw d ∂sideLaw hT) ≤
      (Real.sqrt d) ^ (d - 1) * (((T * ‖u‖) ^ d)⁻¹ * ∫ x, f x) := by
  let r := T * ‖u‖
  have hr : 0 < r := mul_pos hT hu
  let K (x : Space d) := f (r • x)
  let h (s : ℝ) := ∫ g, f (s • (rot g).symm u) ∂spinLaw d
  have hh_nn (s : ℝ) : 0 ≤ h s := integral_nonneg (fun _ => hn _)
  have hh_cont : Continuous h := by
    have hrot : Continuous (fun g : Spin d => (rot g).symm u) :=
      continuous_rot_inv_const u
    have hrotp : Continuous (fun p : ℝ × Spin d => (rot p.2).symm u) :=
      hrot.comp continuous_snd
    have hsmul : Continuous (fun p : ℝ × Spin d => p.1 • (rot p.2).symm u) :=
      continuous_fst.smul hrotp
    have hcomp : Continuous (fun p : ℝ × Spin d => f (p.1 • (rot p.2).symm u)) :=
      hc.comp hsmul
    refine continuous_iff_continuousAt.mpr fun s₀ => ?_
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
      (isCompact_univ (X := Spin d))).exists_bound_of_continuousOn hcomp.continuousOn
    have hmeas (s : ℝ) : AEStronglyMeasurable (fun g : Spin d => f (s • (rot g).symm u)) (spinLaw d) := by
      have hs1 : Continuous (fun g : Spin d => s • (rot g).symm u) := hrot.const_smul s
      exact (hc.comp hs1).aestronglyMeasurable
    have htend (g : Spin d) : Tendsto (fun s : ℝ => f (s • (rot g).symm u)) (𝓝 s₀)
        (𝓝 (f (s₀ • (rot g).symm u))) :=
      (hc.comp (continuous_id.smul continuous_const)).continuousAt.tendsto
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall hmeas) ?_ (integrable_const M) (Eventually.of_forall htend)
    filter_upwards [Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs
    exact Eventually.of_forall (fun g => hM (s, g) ⟨hs, trivial⟩)
  let H (t : ℝ) := h (T * t)
  have hH_cont : Continuous H := hh_cont.comp (continuous_const.mul continuous_id)
  have hH_nn (t : ℝ) : 0 ≤ H t := hh_nn _
  have hH_eq (x : Space d) : H ‖x‖ = ∫ g, K ((rot g).symm x) ∂spinLaw d := by
    have hnorm : ‖(T * ‖x‖) • u‖ = ‖r • x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hT.le (norm_nonneg x)),
        Real.norm_of_nonneg hr.le]
      unfold r; ring
    simpa only [H, h, K, map_smul] using spin_integral_eq_symm hnorm f
  have h1 : (∫ B, h (B.val + δ) ∂sideLaw hT) ≤ ∫ t in Icc (1 : ℝ) 3, H t := by
    rw [sideLaw_integral hT (fun s => h (s + δ))]
    have hshift : (∫ B in sideBand T, h (B + δ)) = ∫ s in Icc (T + δ) (2 * T + δ), h s := by
      have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun s => (Icc (T + δ) (2 * T + δ)).indicator h s) δ
      rw [integral_indicator measurableSet_Icc] at this
      rw [← this, ← integral_indicator (sideBand_compact T).measurableSet]
      congr 1; ext B
      by_cases hB : B ∈ sideBand T
      · have hB' : B + δ ∈ Icc (T + δ) (2 * T + δ) := ⟨by linarith [hB.1], by linarith [hB.2]⟩
        simp [hB, hB']
      · have hB' : B + δ ∉ Icc (T + δ) (2 * T + δ) := fun hc => hB ⟨by linarith [hc.1], by linarith [hc.2]⟩
        simp [hB, hB']
    rw [hshift]
    have hsub : Icc (T + δ) (2 * T + δ) ⊆ Icc T (3 * T) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmono : (∫ s in Icc (T + δ) (2 * T + δ), h s) ≤ ∫ s in Icc T (3 * T), h s :=
      setIntegral_mono_set (hh_cont.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall hh_nn) (Eventually.of_forall hsub)
    have hscale : T⁻¹ * (∫ s in Icc T (3 * T), h s) = ∫ t in Icc (1 : ℝ) 3, H t := by
      have hsc := Measure.integral_comp_mul_left (fun s => (Icc T (3 * T)).indicator h s) T
      rw [integral_indicator measurableSet_Icc, abs_of_pos (inv_pos.mpr hT), smul_eq_mul] at hsc
      rw [← hsc, ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Icc (1 : ℝ) 3
      · have ht' : T * t ∈ Icc T (3 * T) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        simp [ht, ht', H]
      · have ht' : T * t ∉ Icc T (3 * T) := fun hc => ht ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
        simp [ht, ht']
    calc T⁻¹ * ∫ s in Icc (T + δ) (2 * T + δ), h s
        ≤ T⁻¹ * ∫ s in Icc T (3 * T), h s := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hT.le)
      _ = ∫ t in Icc (1 : ℝ) 3, H t := hscale
  have h2 := slab_radial_lower hd hH_cont hH_nn
  have h3 : (∫ x in wideBand d, H ‖x‖) ≤ ((T * ‖u‖) ^ d)⁻¹ * ∫ x, f x := by
    simp_rw [hH_eq]
    have hKc : Continuous K := hc.comp (continuous_id.const_smul r)
    have hKi : Integrable K := hi.comp_smul hr.ne'
    refine (spun_mass_wide hKc hKi (fun _ => hn _)).trans_eq ?_
    unfold K
    rw [Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

abbrev UnifBandSpin (d : ℕ) (T : ℝ) := ↥(sideBand T) × Spin d
abbrev unifBandSpinLaw (d : ℕ) {T : ℝ} (hT : 0 < T) : Measure (UnifBandSpin d T) :=
  (sideLaw hT).prod (spinLaw d)
abbrev UnifCropState (d : ℕ) (T : ℝ) (ι : Type) := UnifBandSpin d T × UnitAddTorus ι
abbrev unifCropLaw (d : ℕ) {T : ℝ} (hT : 0 < T) (ι : Type) [Fintype ι] :
    Measure (UnifCropState d T ι) :=
  (unifBandSpinLaw d hT).prod (volume : Measure (UnitAddTorus ι))

def unifCopyShift {d : ℕ} {T : ℝ} (δ : ℝ) (B : ↥(sideBand T)) (g : Spin d) (k : Fin d → ℤ) :
    Space d :=
  (B.val + δ) • (rot g).symm (freqVector k)

lemma unifCopyShift_rot {d : ℕ} {T : ℝ} (δ : ℝ) (B : ↥(sideBand T)) (g : Spin d) (k : Fin d → ℤ) :
    rot g (unifCopyShift δ B g k) = (B.val + δ) • freqVector k := by
  rw [unifCopyShift, map_smul, LinearIsometryEquiv.apply_symm_apply]

lemma unifCopyShift_heat {d : ℕ} {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T) (ht : 0 < t)
    (hδ : 0 ≤ δ) (hδT : δ ≤ T) (z : Space d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ B, ∫ g, pointHeat t (z - unifCopyShift δ B g k) ∂spinLaw d ∂sideLaw hT) ≤
      (Real.sqrt d) ^ (d - 1) * (T ^ d)⁻¹ := by
  let f (x : Space d) := pointHeat t (z - x)
  have hc : Continuous f := by unfold f pointHeat; fun_prop
  have hi : Integrable f := (pointHeat_int d ht).comp_sub_left z
  have hn (x) : 0 ≤ f x := pointHeat_nonneg ht _
  have h : 1 ≤ ‖freqVector k‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    refine le_trans ?_ (PiLp.norm_apply_le (freqVector k) i)
    change 1 ≤ ‖(k i : ℝ)‖
    rw [Real.norm_eq_abs]
    exact_mod_cast (show 1 ≤ |k i| by simpa using Int.add_one_le_of_lt (abs_pos.mpr hi))
  refine (unifSide_density hd hT hδ hδT hc hi hn (freqVector k) (zero_lt_one.trans_le h)).trans ?_
  unfold f
  rw [integral_sub_left_eq_self (pointHeat (d := d) t) volume z, pointHeat_mass d ht, mul_one]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hT.le (le_mul_of_one_le_right hT.le h) d)) (by positivity)

def unifShiftedPiece {d : ℕ} {T : ℝ} (δ t : ℝ) (z : Space d) (k : Fin d → ℤ)
    (w : UnifBandSpin d T) : ℝ :=
  copyPiece w.1.val (w.1.val + δ) t k (rot w.2 z)

lemma unifCopyPiece_rotated {d : ℕ} {T δ t : ℝ} (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T)
    (hδ : 0 ≤ δ) {k : Fin d → ℤ} (hk : k ≠ 0) (z : Space d) (B : ↥(sideBand T)) (g : Spin d) :
    copyPiece B.val (B.val + δ) t k (rot g z) ≤
      massProbe (copyLimit d T) z * (seamFactor d T δ t * modeHeat (1 / 4) (freqVector k) *
        pointHeat (2 * t) (z - unifCopyShift δ B g k)) := by
  have h' := copyPiece_upper hT ht hu B.property.1 B.property.2 (le_add_of_nonneg_right hδ) hk (rot g z)
  have hdiff : B.val + δ - B.val = δ := by ring
  have he : rot g z - (B.val + δ) • freqVector k = rot g (z - unifCopyShift δ B g k) := by
    rw [map_sub, unifCopyShift_rot]
  have hn : ‖rot g z‖ = ‖z‖ := LinearIsometryEquiv.norm_map (rot g) z
  have hph : pointHeat (2 * t) (rot g (z - unifCopyShift δ B g k)) =
      pointHeat (2 * t) (z - unifCopyShift δ B g k) := by
    rw [pointHeat, pointHeat, LinearIsometryEquiv.norm_map]
  simpa only [hdiff, he, hph, massProbe, hn] using h'

lemma unifShiftedPiece_int {d : ℕ} {T : ℝ} (hT : 0 < T) (δ t : ℝ) (hδ : 0 ≤ δ)
    (z : Space d) (k : Fin d → ℤ) :
    Integrable (unifShiftedPiece δ t z k) (unifBandSpinLaw d hT) := by
  have hB : Continuous (fun w : UnifBandSpin d T => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous (fun w : UnifBandSpin d T => w.1.val + δ) :=
    hB.add continuous_const
  have hr : Continuous (fun w : UnifBandSpin d T => rot w.2 z) :=
    continuous_rot.comp (continuous_snd.prodMk continuous_const)
  have hc : Continuous (pointHeat (d := d) t) := by unfold pointHeat; fun_prop
  have hPne : ∀ w : UnifBandSpin d T, (w.1.val + δ) ^ d ≠ 0 :=
    fun w => pow_ne_zero d (by linarith [w.1.property.1])
  have hf : Continuous (unifShiftedPiece (T := T) δ t z k) :=
    ((overlap_cont.comp (hB.prodMk hr)).div (hP.pow d) hPne).mul
      (hc.comp (hr.sub (hP.smul continuous_const)))
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma unifShiftedPiece_bound {d : ℕ} {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T)
    (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hδT : δ ≤ T) (z : Space d)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ w, unifShiftedPiece δ t z k w ∂unifBandSpinLaw d hT) ≤
      massProbe (copyLimit d T) z *
        (seamFactor d T δ t * (Real.sqrt d) ^ (d - 1) * (T ^ d)⁻¹ *
          modeHeat (1 / 4) (freqVector k)) := by
  let U (w : UnifBandSpin d T) := pointHeat (2 * t) (z - unifCopyShift δ w.1 w.2 k)
  have hUc : Continuous U := by
    have hP : Continuous (fun w : UnifBandSpin d T => w.1.val + δ) :=
      (continuous_subtype_val.comp continuous_fst).add continuous_const
    have h1 : Continuous (fun w : UnifBandSpin d T => (rot w.2).symm (freqVector k)) :=
      (continuous_rot_inv.comp (continuous_id.prodMk continuous_const)).comp continuous_snd
    have hc : Continuous (pointHeat (d := d) (2 * t)) := by unfold pointHeat; fun_prop
    exact hc.comp (continuous_const.sub (hP.smul h1))
  have hUi : Integrable U (unifBandSpinLaw d hT) :=
    hUc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M : ℝ := massProbe (copyLimit d T) z * (seamFactor d T δ t * modeHeat (1 / 4) (freqVector k))
  have hMnn : 0 ≤ M := by
    have hmp : 0 ≤ massProbe (copyLimit d T) z := by unfold massProbe; split_ifs <;> norm_num
    exact mul_nonneg hmp (mul_nonneg (seamFactor_nn d hT ht δ) (Real.exp_pos _).le)
  have hle : ∀ w : UnifBandSpin d T, unifShiftedPiece δ t z k w ≤ M * U w := fun w =>
    (unifCopyPiece_rotated hT ht hu hδ hk z w.1 w.2).trans_eq (by unfold M U; ring)
  have hint : (∫ w, unifShiftedPiece δ t z k w ∂unifBandSpinLaw d hT) ≤
      M * ∫ w, U w ∂unifBandSpinLaw d hT := by
    rw [← integral_const_mul]
    exact integral_mono (unifShiftedPiece_int hT δ t hδ z k) (hUi.const_mul M) hle
  rw [integral_prod _ hUi] at hint
  have hUbd := unifCopyShift_heat hd hT (by positivity : 0 < 2 * t) hδ hδT z hk
  exact hint.trans ((mul_le_mul_of_nonneg_left hUbd hMnn).trans_eq (by unfold M; ring))

def unifSingleBudget (d : ℕ) (T δ t : ℝ) (k : Fin d → ℤ) : ℝ :=
  seamFactor d T δ t * (Real.sqrt d) ^ (d - 1) * (T ^ d)⁻¹ * modeHeat (1 / 4) (freqVector k)

def unifCrossBudget (d : ℕ) (T δ t : ℝ) : ℝ :=
  seamFactor d T δ t * (Real.sqrt d) ^ (d - 1) * (T ^ d)⁻¹ *
    ∑' k : Fin d → ℤ, modeHeat (1 / 4) (freqVector k)

lemma unifSingleBudget_sum (d : ℕ) (T δ t : ℝ) :
    HasSum (unifSingleBudget d T δ t) (unifCrossBudget d T δ t) :=
  (grid_heat d (by norm_num : (0 : ℝ) < 1 / 4)).hasSum.mul_left _

lemma unifCrossBudget_nn (d : ℕ) {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (δ : ℝ) :
    0 ≤ unifCrossBudget d T δ t := by
  unfold unifCrossBudget
  apply mul_nonneg
  · exact mul_nonneg (mul_nonneg (seamFactor_nn d hT ht δ) (by positivity)) (by positivity)
  exact tsum_nonneg fun _ => (Real.exp_pos _).le

lemma unifShiftRow_bound {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [Countable L]
    {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hδT : δ ≤ T)
    (x : Space d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (fun w : UnifBandSpin d T => ∑' z : L, unifShiftedPiece δ t ((z : Space d) + x) k w)
      (unifBandSpinLaw d hT) ∧
    (∫ w, ∑' z : L, unifShiftedPiece δ t ((z : Space d) + x) k w ∂unifBandSpinLaw d hT) ≤
      (∑' z : L, massProbe (copyLimit d T) ((z : Space d) + x)) * unifSingleBudget d T δ t k := by
  have ha := (pairBall_row L x (copyLimit_pos hd hT)).1.hasSum.mul_right (unifSingleBudget d T δ t k)
  refine tsum_nn_expect (fun z => unifShiftedPiece_int hT δ t hδ _ k)
    (fun z w => copyPiece_nn _ (by linarith [w.1.property.1]) ht _ _) ?_ ha
  intro z
  exact unifShiftedPiece_bound hd hT ht hu hδ hδT ((z : Space d) + x) hk

def unifShiftKernel {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T : ℝ} (δ t : ℝ) (k : Fin d → ℤ) (w : UnifBandSpin d T) : ℝ :=
  (∑ i, ∑ j, ∑' z : L, unifShiftedPiece δ t (edgeVector Y i j z) k w) / covol b

lemma unifShiftKernel_bound {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hδT : δ ≤ T)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (unifShiftKernel b Y δ t k) (unifBandSpinLaw d hT) ∧
    (∫ w, unifShiftKernel b Y δ t k w ∂unifBandSpinLaw d hT) ≤
      pairBall b Y (copyLimit d T) * unifSingleBudget d T δ t k := by
  have h₁ (i j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun w : UnifBandSpin d T => ∑' z : L, unifShiftedPiece δ t (edgeVector Y i j z) k w)
        (unifBandSpinLaw d hT) :=
    (unifShiftRow_bound L hd hT ht hu hδ hδT (Y j - Y i) hk).1
  have h₂ (i : Fin n) (_ : i ∈ Finset.univ) := integrable_finsetSum Finset.univ (h₁ i)
  refine ⟨(integrable_finsetSum _ h₂).div_const _, ?_⟩
  unfold unifShiftKernel
  rw [integral_div, integral_finsetSum _ h₂, pairBall, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (covol_pos b).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul, integral_finsetSum _ (h₁ i)]
  exact Finset.sum_le_sum fun j _ => (unifShiftRow_bound L hd hT ht hu hδ hδT (Y j - Y i) hk).2

def unifJointHeat {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T : ℝ} (δ t : ℝ) (k : Fin d → ℤ) (p : UnifCropState d T ι) : ℝ :=
  translatedHeat b Y p.1.1.val (p.1.1.val + δ) t p.1.2 k p.2

lemma unifJointHeat_nn {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) (ht : 0 < t) (k : Fin d → ℤ)
    (p : UnifCropState d T ι) :
    0 ≤ unifJointHeat b Y δ t k p :=
  translatedHeat_nn b Y _ _ (by linarith [p.1.1.property.1]) ht _ _ _

lemma unifJointHeat_meas {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hT : 0 < T) (k : Fin d → ℤ) :
    Measurable (unifJointHeat b Y (T := T) δ t k) := by
  have hB : Measurable (fun p : UnifCropState d T ι => p.1.1.val) :=
    continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)
  exact translatedHeat_meas b Y hB (fun p => hT.trans_le p.1.1.property.1)
    (hB.add measurable_const) measurable_const (measurable_snd.comp measurable_fst) measurable_snd k

lemma unifJointHeat_other {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hδT : δ ≤ T)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (unifJointHeat b Y δ t k) (unifCropLaw d hT ι) ∧
    (∫ p, unifJointHeat b Y δ t k p ∂unifCropLaw d hT ι) ≤
      pairBall b Y (copyLimit d T) * unifSingleBudget d T δ t k := by
  obtain ⟨hi, hb⟩ := unifShiftKernel_bound b Y hd hT ht hu hδ hδT hk
  have hp := prod_exact_int (μ := unifBandSpinLaw d hT) (ν := (volume : Measure (UnitAddTorus ι)))
    (F := unifJointHeat b Y δ t k) (H := unifShiftKernel b Y δ t k)
    (unifJointHeat_meas b Y hT k).aestronglyMeasurable
    (fun w => (translatedHeat_mean b Y (hT.trans_le w.1.property.1) (w.1.val + δ) t w.2 k).1)
    (unifJointHeat_nn b Y hT hδ ht k) hi
    (fun w => (translatedHeat_mean b Y (hT.trans_le w.1.property.1) (w.1.val + δ) t w.2 k).2)
  exact ⟨hp.1, hp.2.le.trans hb⟩

/-- Expected volume ratio `𝔼 a_B = 𝔼[(B / (B + δ))^d]` for `B ~ Unif[T, 2T]`. -/
def unifMean (d : ℕ) {T : ℝ} (hT : 0 < T) (δ : ℝ) : ℝ :=
  ∫ B, (B.val / (B.val + δ)) ^ d ∂sideLaw hT

lemma unifRatio_int (d : ℕ) {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (fun w : UnifBandSpin d T => (w.1.val / (w.1.val + δ)) ^ d) (unifBandSpinLaw d hT) := by
  have hB : Continuous (fun w : UnifBandSpin d T => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous (fun w : UnifBandSpin d T => w.1.val + δ) :=
    hB.add continuous_const
  have hcont : Continuous (fun w : UnifBandSpin d T => (w.1.val / (w.1.val + δ)) ^ d) :=
    (hB.div hP (fun w => by linarith [w.1.property.1])).pow d
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma unifRatio_integral (d : ℕ) {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ w : UnifBandSpin d T, (w.1.val / (w.1.val + δ)) ^ d ∂unifBandSpinLaw d hT) =
      unifMean d hT δ := by
  rw [integral_prod _ (unifRatio_int d hT hδ)]
  simp_rw [integral_const, probReal_univ, one_smul]
  rfl

lemma unifJointHeat_zero_slice {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hT : 0 < T) (ht : 0 < t) (hδ : 0 ≤ δ) (w : UnifBandSpin d T) :
    Integrable (fun s => unifJointHeat b Y δ t 0 (w, s)) ∧
    (∫ s, unifJointHeat b Y δ t 0 (w, s)) ≤ (w.1.val / (w.1.val + δ)) ^ d * heatSum b Y t := by
  have hB : 0 < w.1.val := hT.trans_le w.1.property.1
  have hP : 0 < w.1.val + δ := add_pos_of_pos_of_nonneg hB hδ
  exact ⟨(translatedHeat_mean b Y hB (w.1.val + δ) t w.2 0).1,
    translatedHeat_zero b Y hB hP ht w.2⟩

lemma unifJointHeat_zero {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hT : 0 < T) (ht : 0 < t) (hδ : 0 ≤ δ) :
    Integrable (unifJointHeat b Y δ t 0) (unifCropLaw d hT ι) ∧
    (∫ p, unifJointHeat b Y δ t 0 p ∂unifCropLaw d hT ι) ≤
      unifMean d hT δ * heatSum b Y t := by
  have hz := unifJointHeat_zero_slice b Y hT ht hδ
  have hi := (unifRatio_int d hT hδ).mul_const (heatSum b Y t)
  obtain ⟨hu, he⟩ := prod_majorant_int (μ := unifBandSpinLaw d hT)
    (ν := (volume : Measure (UnitAddTorus ι)))
    (F := unifJointHeat b Y δ t 0)
    (H := fun w => (w.1.val / (w.1.val + δ)) ^ d * heatSum b Y t)
    (unifJointHeat_meas b Y hT 0).aestronglyMeasurable
    (fun w => (hz w).1)
    (unifJointHeat_nn b Y hT hδ ht 0) hi
    (fun w => (hz w).2)
  refine ⟨hu, he.trans_eq ?_⟩
  rw [integral_mul_const, unifRatio_integral d hT hδ]

def unifJointSum {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T : ℝ} (δ t : ℝ) (p : UnifCropState d T ι) : ℝ :=
  ∑' k : Fin d → ℤ, unifJointHeat b Y δ t k p

theorem unifJointSum_bound {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ L) {n : ℕ} (Y : Fin n → Space d)
    {T δ t : ℝ} (hd : 0 < d) (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hδT : δ ≤ T) :
    Integrable (unifJointSum b Y δ t) (unifCropLaw d hT ι) ∧
    (∫ p, unifJointSum b Y δ t p ∂unifCropLaw d hT ι) ≤
      unifMean d hT δ * heatSum b Y t + pairBall b Y (copyLimit d T) * unifCrossBudget d T δ t := by
  classical
  have h₀ := unifJointHeat_zero b Y hT ht hδ
  have h₁ := fun k hk => unifJointHeat_other b Y hd hT ht hu hδ hδT (k := k) hk
  have hi (k) : Integrable (unifJointHeat b Y δ t k) (unifCropLaw d hT ι) :=
    if hk : k = 0 then hk.symm ▸ h₀.1 else (h₁ k hk).1
  have hh := (hasSum_ite_eq (0 : Fin d → ℤ) (unifMean d hT δ * heatSum b Y t)).add
    ((unifSingleBudget_sum d T δ t).mul_left (pairBall b Y (copyLimit d T)))
  refine tsum_nn_expect hi (unifJointHeat_nn b Y hT hδ ht) ?_ hh
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [if_true]
    refine h₀.2.trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (pairBall_nn _ _ _) (mul_nonneg
      (mul_nonneg (mul_nonneg (seamFactor_nn d hT ht δ) (by positivity)) (by positivity))
      (Real.exp_pos _).le)
  simpa only [hk, Ne.symm hk, if_false, zero_add] using (h₁ k hk).2

/-- Uniform-side-length random cubic crop sample `Y'` in Section 11:
side length `B ~ Unif[T, 2T]`, period `P = B + δ`, Haar rotation `O`, uniform shift in fundamental cell. -/
def unifSample {d : ℕ} (P : UnitCell d) {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : UnifCropState d T P.idx) : CubicSample d :=
  translatedCube P.basis P.simple (hT.trans_le p.1.1.property.1)
    (by linarith [p.1.1.property.1]) (le_add_of_nonneg_right hδ) p.1.2 p.2

lemma unifSample_heat {d : ℕ} (P : UnitCell d) {T δ t : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (ht : 0 < t) (p : UnifCropState d T P.idx) :
    (unifSample P hT hδ p).heat t = unifJointSum P.basis P.motif δ t p :=
  (translatedHeat_sum P.basis P.motif _ (by linarith [p.1.1.property.1]) ht p.1.2 p.2).tsum_eq.symm

lemma unifSample_density_meas {d : ℕ} (P : UnitCell d) {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) :
    Measurable (fun p : UnifCropState d T P.idx => (unifSample P hT hδ p).density) := by
  have hB : Measurable (fun p : UnifCropState d T P.idx => p.1.1.val) :=
    continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)
  have hP : Measurable (fun p : UnifCropState d T P.idx => p.1.1.val + δ) :=
    hB.add measurable_const
  exact cropDensity_meas P.basis P.simple hB (fun p => hT.trans_le p.1.1.property.1)
    hP (fun p => by linarith [p.1.1.property.1])
    (fun _ => le_add_of_nonneg_right hδ) (measurable_snd.comp measurable_fst) measurable_snd

lemma unifSample_density_int {d : ℕ} (P : UnitCell d) {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) :
    Integrable (fun p => (unifSample P hT hδ p).density) (unifCropLaw d hT P.idx) ∧
    (∫ p, (unifSample P hT hδ p).density ∂unifCropLaw d hT P.idx) = unifMean d hT δ := by
  have hp := prod_exact_int (μ := unifBandSpinLaw d hT)
    (ν := (volume : Measure (UnitAddTorus P.idx)))
    (F := fun p => (unifSample P hT hδ p).density)
    (H := fun w => (w.1.val / (w.1.val + δ)) ^ d * cellDensity P.basis P.count)
    (unifSample_density_meas P hT hδ).aestronglyMeasurable
    (fun w => translatedCube_density_int P.basis P.simple (hT.trans_le w.1.property.1)
      (by linarith [w.1.property.1]) (le_add_of_nonneg_right hδ) w.2)
    (fun _ => density_nn _)
    ((unifRatio_int d hT hδ).mul_const _)
    (fun w => translatedCube_mean P.basis P.simple (hT.trans_le w.1.property.1)
      (by linarith [w.1.property.1]) (le_add_of_nonneg_right hδ) w.2)
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  simp_rw [P.dens, mul_one]
  exact unifRatio_integral d hT hδ

lemma unifSample_heat_meas {d : ℕ} (P : UnitCell d) {T δ t : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (ht : 0 < t) :
    Measurable (fun p : UnifCropState d T P.idx => (unifSample P hT hδ p).heat t) := by
  have hB : Measurable (fun p : UnifCropState d T P.idx => p.1.1.val) :=
    continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)
  have hP : Measurable (fun p : UnifCropState d T P.idx => p.1.1.val + δ) :=
    hB.add measurable_const
  exact cropHeat_meas P.basis P.motif hB (fun p => hT.trans_le p.1.1.property.1)
    hP (fun p => by linarith [p.1.1.property.1])
    measurable_const (fun _ => ht) (measurable_snd.comp measurable_fst) measurable_snd

def unifSeamConstant (d : ℕ) (s : ℝ) : ℝ :=
  Real.exp Real.pi * heatCeiling d s * (2 * Real.sqrt d) ^ d *
  ((2 : ℝ) ^ d * Real.exp (Real.pi * d)) * (Real.sqrt d) ^ (d - 1) *
  ∑' k : Fin d → ℤ, modeHeat (1 / 4) (freqVector k)

lemma unifSeamConstant_pos {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    0 < unifSeamConstant d s := by
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hh := heatCeiling_pos d hs
  have hts : 0 < ∑' k : Fin d → ℤ, modeHeat (1 / 4) (freqVector k) :=
    (grid_heat d (by norm_num : (0 : ℝ) < 1 / 4)).tsum_pos (fun _ => (Real.exp_pos _).le) 0
      (Real.exp_pos _)
  unfold unifSeamConstant
  positivity

/-- **Lemma 12 (`lem:percross`, eq. `per:cross`)**:
For `d > 0` (in particular `d ≥ 2`), `s > 0`, there exist constants `C, c > 0` depending only on `d, s`
such that for all `T ≥ 2`, every density-1 near-minimizer `P` with `P.trunc s T ≤ truncMin d s T + T⁻¹`,
and all `0 < t ≤ T`, the random-rotation uniform-side-length cubic crop `Y'` (with `B ~ Unif[T, 2T]`,
`P_side = B` if `s ≤ d` and `P_side = B + 2` if `s > d`) satisfies
`𝔼(G_t(Y') - λ' t^{-d}) ≤ (𝔼 a_B)(G_t(Y) - t^{-d}) + C (t/T) exp(-c 1_{s>d} / t^2)`. -/
theorem lemma12_percross {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {T : ℝ} (hT : 2 ≤ T) (P : UnitCell d),
      P.trunc s T ≤ truncMin d s T + T⁻¹ →
      ∀ {t : ℝ}, 0 < t → t ≤ T →
        let hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
        let δ := unifGap d s
        let hδ : 0 ≤ δ := unifGap_nonneg d s
        let Y' := unifSample P hTpos hδ
        Integrable (fun p => (Y' p).near t) (unifCropLaw d hTpos P.idx) ∧
        (∫ p, (Y' p).near t ∂unifCropLaw d hTpos P.idx) ≤
          unifMean d hTpos δ * (heatSum P.basis P.motif t - (t ^ d)⁻¹) +
            C * (t / T) * Real.exp (-c * (if (d : ℝ) < s then 1 else 0) / t ^ 2) := by
  refine ⟨unifSeamConstant d s, Real.pi, unifSeamConstant_pos hd hs, Real.pi_pos, ?_⟩
  intro T hT P hopt t ht hu
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hT1 : 1 ≤ T := by linarith
  let δ := unifGap d s
  have hδ : 0 ≤ δ := unifGap_nonneg d s
  have hδT : δ ≤ T := (unifGap_le_two d s).trans hT
  obtain ⟨hhi, hhb⟩ := unifJointSum_bound P.basis P.motif hd hTpos ht hu hδ hδT
  have heq_heat : (fun p => (unifSample P hTpos hδ p).heat t) = unifJointSum P.basis P.motif δ t :=
    funext (unifSample_heat P hTpos hδ ht)
  have hhi' : Integrable (fun p => (unifSample P hTpos hδ p).heat t) (unifCropLaw d hTpos P.idx) := by
    rwa [heq_heat]
  obtain ⟨hdi, hde⟩ := unifSample_density_int P hTpos hδ
  have hnear_int : Integrable (fun p => (unifSample P hTpos hδ p).near t) (unifCropLaw d hTpos P.idx) := by
    change Integrable (fun p => (unifSample P hTpos hδ p).heat t -
      (unifSample P hTpos hδ p).density * (t ^ d)⁻¹) (unifCropLaw d hTpos P.idx)
    exact hhi'.sub (hdi.mul_const _)
  refine ⟨hnear_int, ?_⟩
  have hprice : pairBall P.basis P.motif (copyLimit d T) * unifCrossBudget d T δ t ≤
      unifSeamConstant d s * (t / T) * Real.exp (-(Real.pi / 4) * (δ / t) ^ 2) := by
    have hh := (P.local_bounds hs hT1 hopt (copyLimit_one hd hT1)).2.1
    refine (mul_le_mul_of_nonneg_right hh (unifCrossBudget_nn d hTpos ht δ)).trans_eq ?_
    unfold unifCrossBudget copyLimit seamFactor unifSeamConstant
    rw [mul_pow (2 * T), mul_pow 2 T, mul_pow 2 (Real.sqrt d)]
    field_simp
  have hexp_eq : -(Real.pi / 4) * (δ / t) ^ 2 =
      -Real.pi * (if (d : ℝ) < s then 1 else 0) / t ^ 2 := by
    unfold δ unifGap
    by_cases hsd : s ≤ (d : ℝ)
    · have hnot : ¬ (d : ℝ) < s := not_lt.mpr hsd
      simp [hsd, hnot]
    · have hlt : (d : ℝ) < s := lt_of_not_ge hsd
      simp only [hsd, hlt, if_false, if_true]
      ring
  change (∫ p, ((unifSample P hTpos hδ p).heat t -
    (unifSample P hTpos hδ p).density * (t ^ d)⁻¹) ∂unifCropLaw d hTpos P.idx) ≤ _
  rw [integral_sub hhi' (hdi.mul_const _), integral_mul_const, hde, heq_heat]
  have hstep := hhb.trans (add_le_add le_rfl hprice)
  rw [hexp_eq] at hstep
  linarith

/-- **Lemma 13 (`lem:perspec`, eq. `per:spec`)**:
For `d > 0` (in particular `d ≥ 2`) and `0 < s ≤ d` (so `P = B`, `𝔼 λ' = 1`), there exist
constants `C, c > 0` depending only on `d` such that for all `T ≥ 2` and every density-1
near-minimizer `P` with `P.trunc s T ≤ truncMin d s T + T⁻¹`, the random-rotation uniform-side-length
cubic crop `Y'` (`B ~ Unif[T, 2T]`, `P = B`) satisfies:
- for `1 ≤ t ≤ T`: `𝔼(G_t(Y') - (λ')^2) ≤ D(t) + C (t/T) D_*(t)`,
- for `t ≥ T`: `𝔼(G_t(Y') - (λ')^2) ≤ C exp(-c (t/T)^2) D_*(T)`. -/
theorem lemma13_perspec {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : 0 < s) (hsd : s ≤ (d : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {T : ℝ} (hT : 2 ≤ T) (P : UnitCell d),
      P.trunc s T ≤ truncMin d s T + T⁻¹ →
        let hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
        let hδ : 0 ≤ unifGap d s := unifGap_nonneg d s
        let Y' := unifSample P hTpos hδ
        (∀ {t : ℝ}, 1 ≤ t → t ≤ T →
          Integrable (fun p => (Y' p).far t) (unifCropLaw d hTpos P.idx) ∧
          (∫ p, (Y' p).far t ∂unifCropLaw d hTpos P.idx) ≤
            rawDefect P.basis P.motif t + C * (t / T) * polyDefect P.basis P.motif t) ∧
        (∀ {t : ℝ}, T ≤ t →
          Integrable (fun p => (Y' p).far t) (unifCropLaw d hTpos P.idx) ∧
          (∫ p, (Y' p).far t ∂unifCropLaw d hTpos P.idx) ≤
            C * Real.exp (-c * (t / T) ^ 2) * polyDefect P.basis P.motif T) := by
  have _ := hs
  have hCpos : 0 < spinError d := by
    unfold spinError
    have hdir : 0 < dirConstant d := lt_of_lt_of_le (by positivity) (dirConstant_ge hd)
    positivity
  refine ⟨spinError d, Real.pi / 8, hCpos, by positivity, ?_⟩
  intro T hT P hopt
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hgap0 : unifGap d s = 0 := by unfold unifGap; simp [hsd]
  have hδ : 0 ≤ unifGap d s := unifGap_nonneg d s
  let μ := unifCropLaw d hTpos P.idx
  let Y' := unifSample P hTpos hδ
  have hheatInt : ∀ {t : ℝ}, 0 < t → Integrable (fun p => (Y' p).heat t) μ := by
    intro t ht
    rcases le_total t T with hu | hu
    · have hδT : unifGap d s ≤ T := by rw [hgap0]; exact hTpos.le
      have h1 := (unifJointSum_bound P.basis P.motif hd hTpos ht hu hδ hδT).1
      have heq : (fun p => (Y' p).heat t) = unifJointSum P.basis P.motif (unifGap d s) t :=
        funext (unifSample_heat P hTpos hδ ht)
      rwa [heq]
    · have hδT : unifGap d s ≤ T := by rw [hgap0]; exact hTpos.le
      have hT_int : Integrable (fun p => (Y' p).heat T) μ := by
        have h1 := (unifJointSum_bound P.basis P.motif hd hTpos hTpos le_rfl hδ hδT).1
        have heq : (fun p => (Y' p).heat T) = unifJointSum P.basis P.motif (unifGap d s) T :=
          funext (unifSample_heat P hTpos hδ hTpos)
        rwa [heq]
      refine hT_int.mono' (unifSample_heat_meas P hTpos hδ ht).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg ((Y' p).heat_nn ht)]
      exact heatSum_anti _ _ hTpos hu
  have hfarInt : ∀ {t : ℝ}, 0 < t → Integrable (fun p => (Y' p).far t) μ := by
    intro t ht
    have hd2 : Integrable (fun p => (Y' p).density ^ 2) μ := by
      refine (hheatInt zero_lt_one).mono'
        ((unifSample_density_meas P hTpos hδ).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact heatSum_floor (Y' p).basis (Y' p).motif zero_lt_one
    exact (hheatInt ht).sub hd2
  have havg : ∀ {t A : ℝ}, 0 < t →
      (∀ (R : ℝ) (hR : 0 < R), T ≤ R → R ≤ 2 * T →
        (∫ g, ∫ u, (translatedCube P.basis P.simple hR hR le_rfl g u).far t ∂volume ∂spinLaw d) ≤ A) →
      (∫ p, (Y' p).far t ∂μ) ≤ A := by
    intro t A ht hbound
    have hi := hfarInt ht
    rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
    refine LE.le.trans (integral_mono hi.integral_prod_left.integral_prod_left
      (integrable_const A) ?_) (by rw [integral_const, probReal_univ, one_smul])
    intro B
    have hRpos : 0 < B.val := hTpos.trans_le B.property.1
    have hYeq : ∀ (g : Spin d) (u : UnitAddTorus P.idx),
        Y' ((B, g), u) = translatedCube P.basis P.simple hRpos hRpos le_rfl g u := by
      intro g u
      simp only [Y', unifSample, hgap0, add_zero]
    simp_rw [hYeq]
    exact hbound B.val hRpos B.property.1 B.property.2
  constructor
  · intro t ht hu
    have hp := zero_lt_one.trans_le ht
    exact ⟨hfarInt hp, havg hp (fun R hR hr _ => translatedCube_mid P.basis P.simple hd hp hu hR hr)⟩
  · intro t ht
    have hp := hTpos.trans_le ht
    refine ⟨hfarInt hp, havg hp (fun R hR hr hr' => ?_)⟩
    simpa [neg_mul] using translatedCube_long P.basis P.simple hd hTpos ht hR hr hr'

/-- Annulus-law (`CutPlan`) statement of Lemma 12 for direct compatibility with `C29`. -/
theorem lemma12_cutplan_shortHeat {d : ℕ} {P : UnitCell d} {s T δ t : ℝ}
    (W : CutPlan P s T δ) (ht : 0 < t) (hu : t ≤ T) :
    Integrable (fun p => (W.draw p).heat t) W.μ ∧
    (∫ p, (W.draw p).heat t ∂W.μ) ≤ cropMean W.hd T δ * heatSum P.basis P.motif t +
      seamConstant d s * (t / T) * Real.exp (-(Real.pi / 4) * (δ / t) ^ 2) :=
  W.shortHeat ht hu

/-- Annulus-law (`CutPlan`) statement of Lemma 13 for direct compatibility with `C29`. -/
theorem lemma13_cutplan_midLong {d : ℕ} {P : UnitCell d} {s T : ℝ}
    (W : CutPlan P s T 0) :
    (∀ t : ℝ, 1 ≤ t → t ≤ T → (∫ p, (W.draw p).far t ∂W.μ) ≤
      rawDefect P.basis P.motif t + spinError d * (t / T) * polyDefect P.basis P.motif t) ∧
    (∀ t : ℝ, T ≤ t → (∫ p, (W.draw p).far t ∂W.μ) ≤
      spinError d * Real.exp (-(Real.pi / 8) * (t / T) ^ 2) * polyDefect P.basis P.motif T) :=
  ⟨fun _ ht hu => W.midEst ht hu, fun _ ht => W.longEst ht⟩

end UniformPaperCrop
end C27.Aux.Period
end
