import Mathlib

/-!
# C27 Auxiliary Periodic Random-Crop Lemmas (Lemma 12 and Lemma 13)

Self-contained formalization of:
- **Lemma 12** (`lem:percross`, eq. `per:cross`): random-rotation cubic crop
  short-time heat bound for `0 < t ≤ T`, with side length `B ~ Unif[T, 2T]`, period
  `P = B` (`s ≤ d`) or `P = B + 2` (`s > d`), Haar-uniform rotation `O ∈ O(d)`, and
  center uniform in the fundamental cell of `Λ`.
- **Lemma 13** (`lem:perspec`, eq. `per:spec`): random-rotation cubic crop
  mid-time (`1 ≤ t ≤ T`) and long-time (`t ≥ T`) far-defect bounds for `0 < s ≤ d`.

Pure-Lean random-rotation Fourier/heat infrastructure adapted from the verified `C29` library
(`CRPart001`, `CRPart003`, `CRPart005`–`CRPart007`), extended with exact uniform-side-length
`B ~ Unif[T, 2T]` crop theorems under `C27.Aux.Period` with `import Mathlib` only.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false


/- Adapted from C17, dual audit ca62ea171fc3. The analytic hypotheses are stated for continuous functions with rapid decay. -/
namespace C27PeriodAux
noncomputable section
open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def isInteger (x : ℝ) : Prop := ∃ k : ℤ, (k:ℝ) = x
end
end C27PeriodAux

/-! ## RealPeriod -/

namespace C27PeriodAux.Period
noncomputable section
open scoped SchwartzMap RealInnerProductSpace Topology
open Finset MeasureTheory

variable {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L]

structure Fast (n : ℕ) where
  toFun : Space n → ℂ
  continuous : Continuous toFun
  integrable : Integrable toFun
  decay : ∀ k : ℕ, ∃ C : ℝ, ∀ y, (1+‖y‖)^k * ‖toFun y‖ ≤ C

instance : CoeFun (Fast n) (fun _ => Space n → ℂ) := ⟨Fast.toFun⟩

theorem majorize (f : Fast n) {R : ℝ} (hr : 0 ≤ R) :
    ∃ u : L → ℝ, Summable u ∧ ∀ z : L, ∀ x : Space n, ‖x‖ ≤ R → ‖f (z + x)‖ ≤ u z := by
  classical
  let k := Module.finrank ℤ L + 1
  obtain ⟨C,hC⟩ := f.decay k
  obtain ⟨U,hU⟩ := f.decay 0
  let D := (1+R)^k*C
  let w : L → ℝ := fun z => if z = 0 then U else 0
  refine ⟨fun z => w z + D * ‖z‖⁻¹^k, ?_, ?_⟩
  · have hw : Summable w := by
      exact summable_of_ne_finset_zero (s := {0}) (by intro z hz; simp [w,show z ≠ 0 by simpa using hz])
    exact hw.add ((ZLattice.summable_norm_pow_inv L k (Nat.lt_succ_self _)).mul_left D)
  intro z x hx
  by_cases hz : z = 0
  · simpa [w,hz,k] using hU x
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp only [w, if_neg hz,zero_add,inv_pow,← div_eq_mul_inv]
  rw [le_div_iff₀ (pow_pos hn _),mul_comm]
  have h : ‖z‖ ≤ (1+R)*(1+‖(z:Space n)+x‖) := by
    change ‖(z:Space n)‖ ≤ _
    have hu : ‖(z:Space n)‖ ≤ ‖(z:Space n)+x‖ + ‖x‖ := by
      simpa using norm_sub_le ((z:Space n)+x) x
    nlinarith [norm_nonneg ((z:Space n)+x)]
  calc
    _ ≤ ((1+R)*(1+‖(z:Space n)+x‖))^k * ‖f (z+x)‖ := by gcongr
    _ ≤ D := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

theorem summable (f : Fast n) (x : Space n) :
    Summable (fun z : L => f (z + x)) := by
  obtain ⟨u,hu,h⟩ := majorize L f (norm_nonneg x)
  exact Summable.of_norm_bounded hu (fun z => h z x le_rfl)

def sum (f : Fast n) (x : Space n) := ∑' z : L, f (z+x)

theorem continuous_sum (f : Fast n) : Continuous (sum L f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨u,hu,h⟩ := majorize L f (show 0 ≤ ‖x‖+1 by positivity)
  have hc : ContinuousOn (sum L f) (Metric.ball (0:Space n) (‖x‖+1)) := by
    refine continuousOn_tsum (f := fun z : L => fun y => f (z+y))
      (fun z => (f.continuous.comp (continuous_const.add continuous_id)).continuousOn) hu ?_
    intro z y hy
    exact h z y (le_of_lt (by simpa [Metric.mem_ball] using hy))
  exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]))

omit [DiscreteTopology L] in
theorem shift (f : Fast n) (x : Space n) (z : L) :
    sum L f (z+x) = sum L f x := by
  unfold sum
  convert (Equiv.addRight z).tsum_eq (fun y : L => f (y+x)) using 1
  simp [add_assoc]

end
end C27PeriodAux.Period

/-! ## RealTorus -/

namespace C27PeriodAux.Period
noncomputable section
open Module
open scoped SchwartzMap RealInnerProductSpace Topology

variable {n : ℕ} {L : Submodule ℤ (Space n)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)

def torus : Space n →+ UnitAddTorus ι where
  toFun x i := ((b.ofZLatticeBasis ℝ).repr x i : ℝ)
  map_add' := by intros; ext i; simp
  map_zero' := by ext i; simp

theorem torus_open : IsOpenQuotientMap (torus b) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have ho := IsOpenQuotientMap.piMap (f := fun _ : ι => fun x : ℝ => (x:UnitAddCircle))
    (fun _ => h)
  let e := (b.ofZLatticeBasis ℝ).equivFun.toContinuousLinearEquiv
  exact ho.comp e.toHomeomorph.isOpenQuotientMap

omit [Fintype ι] in
theorem torus_zero (x : Space n) : torus b x = 0 ↔ x ∈ L := by
  conv_rhs => rw [← b.ofZLatticeBasis_span ℝ]
  rw [funext_iff, Basis.mem_span_iff_repr_mem]
  refine forall_congr' fun i => ?_
  change (((b.ofZLatticeBasis ℝ).repr x i : ℝ) : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [Set.mem_range]

omit [Fintype ι] in
theorem torus_add (x : Space n) (z : L) : torus b (z+x) = torus b x := by
  rw [map_add,(torus_zero b z).mpr z.property,zero_add]

def selector (t : UnitAddTorus ι) : Space n := ((torus_open b).surjective t).choose

theorem selector_spec (t : UnitAddTorus ι) : torus b (selector b t) = t :=
  ((torus_open b).surjective t).choose_spec

theorem project (f : Fast n) (x : Space n) :
    sum L f (selector b (torus b x)) = sum L f x := by
  have h : selector b (torus b x) - x ∈ L :=
    (torus_zero b _).mp (by rw [map_sub,selector_spec,sub_self])
  simpa using shift L f x ⟨_,h⟩

def onTorus (f : Fast n) : C(UnitAddTorus ι,ℂ) where
  toFun t := sum L f (selector b t)
  continuous_toFun := by
    rw [←(torus_open b).continuous_comp_iff]
    simpa only [Function.comp_def,project] using continuous_sum L f

theorem onTorus_apply (f : Fast n) (x : Space n) :
    onTorus b f (torus b x) = ∑' z : L, f (z+x) := project b f x

end
end C27PeriodAux.Period

/-! ## RealMean -/

namespace C27PeriodAux.Period
noncomputable section
open Module MeasureTheory
open scoped SchwartzMap RealInnerProductSpace Topology Pointwise ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {L : Submodule ℤ (Space n)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)

local instance vaddInvariant : VAddInvariantMeasure L (Space n) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space n) volume)

def domain := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
def covol : ℝ := volume.real (domain b)

theorem domain_fd : IsAddFundamentalDomain L (domain b) volume :=
  ZLattice.isAddFundamentalDomain b volume

theorem domain_finite : volume (domain b) ≠ ∞ :=
  (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ)).measure_lt_top.ne

theorem covol_pos : 0 < covol b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _) (domain_finite b)

theorem translate_domain (f : C(UnitAddTorus ι,ℂ)) (t : UnitAddTorus ι) :
    ∫ x in domain b, f (torus b x + t) = ∫ x in domain b, f (torus b x) := by
  obtain ⟨z,rfl⟩ := (torus_open b).surjective t
  let g := fun x => f (torus b x)
  have h : ∀ (u : L) (x : Space n), g (u +ᵥ x) = g x :=
    fun u x => congrArg f (torus_add b x u)
  have e := ((domain_fd b).vadd_of_comm z).setIntegral_eq (domain_fd b) h
  change ∫ x in ((z +ᵥ ·) '' domain b), g x = _ at e
  rw [(measurePreserving_vadd z volume).setIntegral_image_emb
    (measurableEmbedding_const_vadd _) _ _] at e
  simpa [g,vadd_eq_add,map_add,add_comm] using e

theorem torus_mean (f : C(UnitAddTorus ι,ℂ)) :
    ∫ x in domain b, f (torus b x) = (covol b:ℂ) * ∫ t, f t := by
  let : IsFiniteMeasure ((volume : Measure (Space n)).restrict (domain b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (domain_finite b)⟩
  have h : Integrable (Function.uncurry fun t x => f (torus b x + t))
      ((volume : Measure (UnitAddTorus ι)).prod (volume.restrict (domain b))) := by
    apply (integrable_const ‖f‖).mono'
    · exact (f.continuous.comp (((torus_open b).continuous.comp continuous_snd).add
        continuous_fst)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _
  have e := integral_integral_swap h
  simp_rw [translate_domain b f,integral_add_left_eq_self] at e
  simpa [covol,smul_eq_mul] using e

theorem unfold_integral (f : Space n → ℂ) (hf : Continuous f) (hi : Integrable f) :
    ∫ x in domain b, ∑' z : L, f (z + x) = ∫ x, f x := by
  let g := fun (z : L) (x : Space n) => f (z+x)
  have hm (z : L) : AEStronglyMeasurable (g z) (volume.restrict (domain b)) :=
    (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have ht : ∑' z : L, ∫⁻ x in domain b, ‖g z x‖ₑ ≠ ∞ := by
    exact ((domain_fd b).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm ▸
      hi.hasFiniteIntegral.ne
  exact (integral_tsum hm ht).trans ((domain_fd b).integral_eq_tsum'' f hi).symm

end
end C27PeriodAux.Period

/-! ## RealCoeff -/

namespace C27PeriodAux.Period
noncomputable section
open Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform RealInnerProductSpace

def e (r : ℝ) := Complex.exp (2*Real.pi*Complex.I*r)

@[simp] theorem e_zero : e 0 = 1 := by simp [e]
@[simp] theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp [e,Complex.norm_exp]
theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e,mul_add,Complex.exp_add]
end
end C27PeriodAux.Period
/-! ## HexIso -/

namespace C27PeriodAux.Iso
noncomputable section
open Module MeasureTheory UnitAddTorus Period
open scoped SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

def Dual (L : Submodule ℤ (Space n)) (J : Space n ≃ₗᵢ[ℝ] Space n) :=
  ∀ v, (∃ u ∈ L, J u = v) ↔ ∀ y ∈ L, isInteger ⟪v,y⟫

variable {L : Submodule ℤ (Space n)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
  {J : Space n ≃ₗᵢ[ℝ] Space n} (h : Dual L J)

def index (u : L) (i : ι) : ℤ :=
  ((h (J (u:Space n))).mp ⟨u,u.property,rfl⟩ (b i) (b i).property).choose

omit [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι] in
theorem index_apply (u : L) (i : ι) :
    (index b h u i : ℝ) = ⟪J (u:Space n),(b i:Space n)⟫ :=
  ((h (J (u:Space n))).mp ⟨u,u.property,rfl⟩ (b i) (b i).property).choose_spec

theorem pairing (u : L) (x : Space n) :
    ⟪J (u:Space n),x⟫ = ∑ i, (index b h u i:ℝ) * (b.ofZLatticeBasis ℝ).repr x i := by
  conv_lhs => rw [←(b.ofZLatticeBasis ℝ).sum_repr x]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,index_apply,mul_comm,b.ofZLatticeBasis_apply ℝ L]

theorem index_bij : Function.Bijective (index b h) := by
  constructor
  · intro u v e
    apply Subtype.ext
    apply J.injective
    apply (InnerProductSpace.toDual ℝ (Space n)).injective
    ext x
    rw [InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,
      pairing b h, pairing b h,e]
  intro k
  let B := b.ofZLatticeBasis ℝ
  let g : Space n →L[ℝ] ℝ :=
    (∑ i, (k i:ℝ) • (B.coord i)).toContinuousLinearMap
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective g
  have e (x : Space n) : ⟪u,x⟫ = ∑ i, (k i:ℝ) * B.repr x i := by
    rw [←InnerProductSpace.toDual_apply_apply,hu]
    simp [g,Basis.coord_apply]
  have hu' : ∃ v ∈ L, J v = u := by
    apply (h u).mpr
    intro x hx
    refine ⟨∑ i, k i * b.repr ⟨x,hx⟩ i,?_⟩
    rw [e,Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul]
    exact congrArg ((k i:ℝ) * ·) (b.ofZLatticeBasis_repr_apply ℝ L ⟨x,hx⟩ i).symm
  obtain ⟨v,hv,rfl⟩ := hu'
  refine ⟨⟨v,hv⟩,?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [index_apply]
  change ⟪J v,(b i:Space n)⟫ = _
  rw [← b.ofZLatticeBasis_apply ℝ L i,e]
  change (∑ j, (k j:ℝ) * B.repr (B i) j) = _
  classical
  simp [Basis.repr_self,Finsupp.single_apply]

theorem character (u : L) (x : Space n) :
    mFourier (index b h u) (torus b x) = e ⟪x,J (u:Space n)⟫ := by
  rw [real_inner_comm,pairing b h,e]
  simp only [mFourier,ContinuousMap.coe_mk,torus,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum]
  push_cast
  simp [Finset.mul_sum,mul_assoc]

theorem character_neg (u : L) (x : Space n) :
    mFourier (-(index b h u)) (torus b x) = e (-⟪x,J (u:Space n)⟫) := by
  apply mul_right_cancel₀ (show mFourier (index b h u) (torus b x) ≠ 0 by
    rw [character]; exact Complex.exp_ne_zero _)
  rw [←mFourier_add,neg_add_cancel,mFourier_zero,character,←e_add,neg_add_cancel,e_zero]
  rfl

theorem coeff (f : Fast n) (u : L) :
    (covol b:ℂ) * mFourierCoeff (onTorus b f) (index b h u) = 𝓕 f.toFun (J u) := by
  let a := mFourier (-(index b h u))
  let g : Space n → ℂ := fun x => a (torus b x) * f x
  have eg (x : Space n) : g x = e (-⟪x,J (u:Space n)⟫) * f x := by
    simp [g,a,character_neg]
  have gc : Continuous g :=
    (a.continuous.comp (torus_open b).continuous).mul f.continuous
  have gi : Integrable g := by
    apply f.integrable.norm.mono' gc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simp [eg]
  have e₁ : (covol b:ℂ) * mFourierCoeff (onTorus b f) (index b h u) =
      ∫ x in domain b, (a * onTorus b f) (torus b x) := (torus_mean b (a * onTorus b f)).symm
  have e₂ (x : Space n) : (a * onTorus b f) (torus b x) = ∑' z : L, g (z+x) := by
    simp only [ContinuousMap.mul_apply,onTorus_apply,g,torus_add,tsum_mul_left]
  rw [e₁]
  simp_rw [e₂]
  rw [unfold_integral b _ gc gi,Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [eg,smul_eq_mul,e]
  push_cast
  congr 2
  ring



include h in
theorem poisson_raw (f : Fast n) (hs : Summable fun u : L => 𝓕 f.toFun (J u)) (x : Space n) :
    (covol b:ℂ) * (∑' z : L, f (z+x)) =
      ∑' u : L, 𝓕 f.toFun (J u) * e ⟪x,J (u:Space n)⟫ := by
  let g := onTorus b f
  let j := Equiv.ofBijective (index b h) (index_bij b h)
  have hc : Summable (mFourierCoeff g) := by
    rw [←j.summable_iff]
    have hn : (covol b:ℂ) ≠ 0 := by exact_mod_cast (covol_pos b).ne'
    refine (hs.div_const (covol b:ℂ)).congr fun u => ?_
    exact (div_eq_iff hn).mpr (by rw [mul_comm]; exact (coeff b h f u).symm)
  have he := (hasSum_mFourier_series_apply_of_summable hc (torus b x)).tsum_eq
  rw [←onTorus_apply b f x,show onTorus b f = g by rfl,←he,←j.tsum_eq]
  simp only [smul_eq_mul]
  rw [←tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [←mul_assoc]
  exact congrArg₂ (· * ·) (coeff b h f u) (character b h u x)

include h in
theorem poisson_zero (f : Fast n) (hs : Summable fun u : L => 𝓕 f.toFun (J u)) :
    (covol b:ℂ) * (∑' z : L, f z) = ∑' u : L, 𝓕 f.toFun (J u) := by
  simpa using poisson_raw b h f hs 0
end
end C27PeriodAux.Iso

/- Lattices and duality adapted from the same audited C17 snapshot. -/

open Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace C27.Aux.Period
section MellinPulse
open MeasureTheory Module C27PeriodAux
open scoped FourierTransform ENNReal
variable {ι : Type} {r : ι → ℝ} {p s t x : ℝ}
def seriesZ (r : ι → ℝ) (s : ℝ) := ∑' i, (r i)^(-s)

def thetaTail (r : ι → ℝ) (t : ℝ) := ∑' i, Real.exp (-(Real.pi*(r i)^2*t))

def mellinZ (p : ℝ) := Real.pi^(-p)*Real.Gamma p

def mellinTerm (r : ι → ℝ) (p t : ℝ) := t^(p-1)*thetaTail r t

lemma mellinZ_pos (hp : 0 < p) : 0 < mellinZ p :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp)

lemma thetaTail_nn (r : ι → ℝ) (t : ℝ) : 0 ≤ thetaTail r t :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

lemma gaussian_mellin {x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t^(p-1)*Real.exp (-(Real.pi*x^2*t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^(p-1)*Real.exp (-(Real.pi*x^2*t))) = mellinZ p*x^(-(2*p)) := by
  have h := mul_pos Real.pi_pos (sq_pos_of_pos hx)
  constructor
  · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := p-1)
      (by linarith) (p := (1:ℝ)) zero_lt_one h
    simpa [neg_mul] using hi
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp h,one_div,
    Real.inv_rpow h.le,Real.mul_rpow Real.pi_pos.le (sq_nonneg x),
    ← Real.rpow_natCast_mul hx.le,Real.rpow_neg hx.le, mellinZ,Real.rpow_neg Real.pi_pos.le]
  push_cast
  rw [mul_inv]
  ring

lemma heat_power {x : ℝ} (hx : 0 < x) (hp : 0 < p) (ht : 0 < t) :
    Real.exp (-(Real.pi*x^2*t)) ≤
      (Real.pi/p)^(-p)*x^(-(2*p))*t^(-p) := by
  let y := Real.pi/p*x^2*t
  have hy : 0 < y := by unfold y;positivity
  have h : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hh := Real.rpow_le_rpow_of_nonpos hy h (neg_nonpos.mpr hp.le)
  rw [Real.rpow_def_of_pos (Real.exp_pos y),Real.log_exp] at hh
  have he : y*(-p) = -(Real.pi*x^2*t) := by unfold y;field_simp
  rw [he,show y = Real.pi/p*x^2*t from rfl,Real.mul_rpow (by positivity) ht.le,
    Real.mul_rpow (by positivity) (sq_nonneg x),← Real.rpow_natCast_mul hx.le] at hh
  push_cast at hh
  rwa [mul_neg] at hh
end MellinPulse
section
open MeasureTheory Module C27PeriodAux
open scoped FourierTransform
variable {d : ℕ} {t : ℝ}
  {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {J : Space d ≃ₗᵢ[ℝ] Space d}
def pulse (d : ℕ) (t : ℝ) (x : Space d) : ℂ :=
  Complex.exp (-((Real.pi*t:ℝ):ℂ)*‖x‖^2)

lemma pulse_real (t : ℝ) (x : Space d) :
    pulse d t x = (Real.exp (-(Real.pi*‖x‖^2*t)) : ℂ) := by
  rw [pulse,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma pulse_decay (d : ℕ) (ht : 0 < t) (k : ℕ) :
    ∃ C : ℝ, ∀ x, (1+‖x‖)^k*‖pulse d t x‖ ≤ C := by
  let p := ((k:ℝ)+1)/2
  have hp : 0 < p := by unfold p;positivity
  let D := (Real.pi/p)^(-p)*t^(-p)
  have hD : 0 < D := by unfold D;positivity
  refine ⟨2^k * max 1 D,?_⟩
  intro x
  rw [pulse_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total ‖x‖ 1 with hx|hx
  · have h₁ : (1+‖x‖)^k ≤ (2:ℝ)^k := by gcongr;linarith
    exact mul_le_mul h₁ ((Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi*‖x‖^2*t := by positivity
      linarith)).trans (le_max_left ..)) (Real.exp_pos _).le (by positivity)
  have hn := zero_lt_one.trans_le hx
  have h₁ : (1+‖x‖)^k ≤ 2^k * ‖x‖^(k+1) := by
    calc
      _ ≤ (2*‖x‖)^k := by gcongr;linarith
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_succ _)) (by positivity)
  have h₂ := heat_power hn hp ht
  rw [show 2*p = (↑(k+1:ℕ):ℝ) by unfold p;push_cast;ring,
    Real.rpow_neg hn.le,Real.rpow_natCast] at h₂
  have h₃ : Real.exp (-(Real.pi*‖x‖^2*t)) ≤ D / ‖x‖^(k+1) := by
    rw [div_eq_mul_inv]
    exact h₂.trans_eq (mul_right_comm ..)
  rw [le_div_iff₀ (by positivity)] at h₃
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans (by
    rw [mul_assoc,mul_comm (‖x‖^(k+1))]
    exact mul_le_mul_of_nonneg_left (h₃.trans (le_max_right ..)) (by positivity))

def fastPulse (d : ℕ) {t : ℝ} (ht : 0 < t) : Period.Fast d where
  toFun := pulse d t
  continuous := by unfold pulse;fun_prop
  integrable := by
    have h : 0 < ((Real.pi*t:ℝ):ℂ).re := mul_pos Real.pi_pos ht
    unfold pulse
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add h 0 (0 : Space d)
  decay := pulse_decay d ht
end
section
open MeasureTheory Module C27PeriodAux
open scoped FourierTransform
variable {d : ℕ} {t : ℝ}
  {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {J : Space d ≃ₗᵢ[ℝ] Space d}
lemma pulse_fourier (ht : 0 < t) (x : Space d) :
    𝓕 (pulse d t) x = (↑(t^(-((d:ℝ)/2))) : ℂ)*pulse d t⁻¹ x := by
  have ht' : 0 < ((Real.pi*t:ℝ):ℂ).re := mul_pos Real.pi_pos ht
  have hz : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hd : finrank ℝ (Space d) = d := by simp [Space]
  unfold pulse
  rw [fourier_gaussian_innerProductSpace ht',hd,Real.rpow_neg_eq_inv_rpow,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [show (Real.pi:ℂ)/(Real.pi*t) = (t:ℂ)⁻¹ by field_simp]
  congr 2
  field_simp

lemma pulse_summable (L : Submodule ℤ (Space d)) [DiscreteTopology L] (ht : 0 < t) :
    Summable fun x : L => pulse d t x := by
  simpa [fastPulse] using Period.summable L (fastPulse d ht) 0

lemma pulse_poisson {κ : Type} [Fintype κ] (b : Basis κ ℤ L)
    (h : C27PeriodAux.Iso.Dual L J) (ht : 0 < t) :
    (Period.covol b:ℂ) * (∑' x : L, pulse d t x) =
      ↑(t^(-((d:ℝ)/2)))*∑' x : L, pulse d t⁻¹ x := by
  let F := fastPulse d ht
  have he (x : L) : 𝓕 F.toFun (J x) =
      (↑(t^(-((d:ℝ)/2))) : ℂ)*pulse d t⁻¹ x := by
    change 𝓕 (pulse d t) (J x) = _
    rw [pulse_fourier ht,pulse_real,pulse_real,J.norm_map]
  have hs : Summable fun x : L => 𝓕 F.toFun (J x) := by
    simp_rw [he]
    exact (pulse_summable L (inv_pos.mpr ht)).mul_left _
  have he' := C27PeriodAux.Iso.poisson_zero b h F hs
  simp_rw [he,tsum_mul_left] at he'
  exact he'
end
section
open MeasureTheory Module C27PeriodAux
open scoped FourierTransform
variable {d : ℕ} {t : ℝ}
  {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {J : Space d ≃ₗᵢ[ℝ] Space d}
def radii (L : Submodule ℤ (Space d)) (x : {z : L // z ≠ 0}) := ‖(x.1:Space d)‖

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma radii_pos (L : Submodule ℤ (Space d)) (x : {z : L // z ≠ 0}) : 0 < radii L x :=
  (norm_pos_iff (E := L)).mpr x.property

lemma pulse_tsum (L : Submodule ℤ (Space d)) [DiscreteTopology L] (ht : 0 < t) :
    (∑' x : L, pulse d t x) = ((thetaTail (radii L) t + 1:ℝ):ℂ) := by
  classical
  rw [(pulse_summable L ht).tsum_eq_add_tsum_ite 0,Complex.ofReal_add,Complex.ofReal_one,add_comm]
  have he : pulse d t ((0:L):Space d) = 1 := by simp [pulse]
  rw [he]
  congr 1
  rw [thetaTail,Complex.ofReal_tsum]
  let f (x : L) := pulse d t x
  have h : (∑' x : L, if x = 0 then 0 else f x) = ∑' z : {x : L // x ≠ 0}, f z := by
    refine Eq.trans ?_ (tsum_subtype {x : L | x ≠ 0} f).symm
    exact tsum_congr (fun x => by by_cases hx : x = 0 <;> simp [indicator,hx])
  refine h.trans (tsum_congr ?_)
  intro x
  exact pulse_real _ _

lemma latticePoisson {κ : Type} [Fintype κ] (b : Basis κ ℤ L)
    (h : C27PeriodAux.Iso.Dual L J) (ht : 0 < t) :
    Period.covol b*(thetaTail (radii L) t + 1) =
      t^(-((d:ℝ)/2))*(thetaTail (radii L) t⁻¹ + 1) := by
  have hh := pulse_poisson b h ht
  rw [pulse_tsum L ht,pulse_tsum L (inv_pos.mpr ht)] at hh
  apply Complex.ofReal_injective
  rwa [Complex.ofReal_mul,Complex.ofReal_mul]

lemma dual_covol {κ : Type} [Fintype κ] (b : Basis κ ℤ L) (h : C27PeriodAux.Iso.Dual L J) :
    Period.covol b = 1 := by
  have hh := latticePoisson b h one_pos
  rw [Real.one_rpow,inv_one] at hh
  exact mul_right_cancel₀ (by linarith [thetaTail_nn (radii L) 1] :
    thetaTail (radii L) 1 + 1 ≠ 0) hh
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
def pairCoords : Space d →ₗ[ℝ] (ι → ℝ) where
  toFun v i := ⟪v,(b i:Space d)⟫
  map_add' v w := by ext i;simp [inner_add_left]
  map_smul' r v := by ext i;simp [real_inner_smul_left]

lemma pairCoords_sum (v x : Space d) :
    ⟪v,x⟫ = ∑ i, pairCoords b v i * (b.ofZLatticeBasis ℝ).repr x i := by
  conv_lhs => rw [←(b.ofZLatticeBasis ℝ).sum_repr x]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,mul_comm,b.ofZLatticeBasis_apply ℝ L]
  rfl

lemma pairCoords_bij : Function.Bijective (pairCoords b) := by
  constructor
  · intro u v h
    apply (InnerProductSpace.toDual ℝ (Space d)).injective
    ext x
    rw [InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,
      pairCoords_sum b u,pairCoords_sum b v,h]
  intro k
  let B := b.ofZLatticeBasis ℝ
  let g : Space d →L[ℝ] ℝ :=
    (∑ i, k i • (B.coord i)).toContinuousLinearMap
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective g
  have e' (x : Space d) : ⟪u,x⟫ = ∑ i, k i * B.repr x i := by
    rw [←InnerProductSpace.toDual_apply_apply,hu]
    simp [g,Basis.coord_apply]
  refine ⟨u,?_⟩
  funext i
  change ⟪u,(b i:Space d)⟫ = _
  rw [← b.ofZLatticeBasis_apply ℝ L i,e']
  change (∑ j, k j * B.repr (B i) j) = _
  classical
  simp [Basis.repr_self,Finsupp.single_apply]

def reciprocalBasis : Basis ι ℝ (Space d) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective (pairCoords b) (pairCoords_bij b))

abbrev reciprocal := Submodule.span ℤ (Set.range (reciprocalBasis b))

lemma reciprocal_repr (v : Space d) (i : ι) :
    (reciprocalBasis b).repr v i = ⟪v,(b i:Space d)⟫ := by
  rw [reciprocalBasis,Basis.ofEquivFun_repr_apply]
  rfl

lemma reciprocal_iff (v : Space d) : v ∈ reciprocal b ↔ ∀ x ∈ L, isInteger ⟪v,x⟫ := by
  rw [reciprocal,Basis.mem_span_iff_repr_mem]
  constructor
  · intro h x hx
    choose k hk using h
    refine ⟨∑ i, k i * b.repr ⟨x,hx⟩ i,?_⟩
    rw [pairCoords_sum b,Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul]
    have he : (k i:ℝ) = pairCoords b v i := by
      rw [← show (reciprocalBasis b).repr v i = pairCoords b v i from reciprocal_repr b v i]
      simpa using hk i
    rw [he]
    exact congrArg (pairCoords b v i * ·) (b.ofZLatticeBasis_repr_apply ℝ L ⟨x,hx⟩ i).symm
  intro h i
  rw [reciprocal_repr]
  obtain ⟨k,hk⟩ := h (b i) (b i).property
  exact ⟨k,by simpa using hk⟩

def modeIndex (u : reciprocal b) (i : ι) : ℤ :=
  ((reciprocal_iff b u).mp u.property (b i) (b i).property).choose

lemma modeIndex_apply (u : reciprocal b) (i : ι) :
    (modeIndex b u i:ℝ) = ⟪(u:Space d),(b i:Space d)⟫ :=
  ((reciprocal_iff b u).mp u.property (b i) (b i).property).choose_spec

lemma modeIndex_bij : Function.Bijective (modeIndex b) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply (pairCoords_bij b).1
    ext i
    change ⟪(u:Space d),(b i:Space d)⟫ = ⟪(v:Space d),(b i:Space d)⟫
    rw [← modeIndex_apply,← modeIndex_apply,h]
  intro k
  obtain ⟨v,hv⟩ := (pairCoords_bij b).2 (fun i => (k i:ℝ))
  have hm : v ∈ reciprocal b := by
    rw [reciprocal,Basis.mem_span_iff_repr_mem]
    intro i
    have he : pairCoords b v i = k i := congrFun hv i
    refine ⟨k i,?_⟩
    rw [reciprocal_repr]
    simpa [pairCoords] using he.symm
  refine ⟨⟨v,hm⟩,?_⟩
  ext i
  apply Int.cast_injective (α := ℝ)
  rw [modeIndex_apply]
  exact congrFun hv i
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
lemma modeSum (u : reciprocal b) (x : Space d) :
    ⟪(u:Space d),x⟫ = ∑ i, (modeIndex b u i:ℝ)*(b.ofZLatticeBasis ℝ).repr x i := by
  simp_rw [modeIndex_apply]
  exact pairCoords_sum b u x

theorem modeCharacter (u : reciprocal b) (x : Space d) :
    mFourier (modeIndex b u) (torus b x) = e ⟪x,(u:Space d)⟫ := by
  rw [real_inner_comm,modeSum b u,e]
  simp only [mFourier,ContinuousMap.coe_mk,torus,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum]
  push_cast
  simp [Finset.mul_sum,mul_assoc]

theorem modeCharacter_neg (u : reciprocal b) (x : Space d) :
    mFourier (-(modeIndex b u)) (torus b x) = e (-⟪x,(u:Space d)⟫) := by
  apply mul_right_cancel₀ (show mFourier (modeIndex b u) (torus b x) ≠ 0 by
    rw [modeCharacter]; exact Complex.exp_ne_zero _)
  rw [←mFourier_add,neg_add_cancel,mFourier_zero,modeCharacter,←e_add,neg_add_cancel,e_zero]
  rfl

theorem modeCoeff (f : Fast d) (u : reciprocal b) :
    (covol b:ℂ) * mFourierCoeff (onTorus b f) (modeIndex b u) = 𝓕 f.toFun (u:Space d) := by
  let a := mFourier (-(modeIndex b u))
  let g : Space d → ℂ := fun x => a (torus b x) * f x
  have eg (x : Space d) : g x = e (-⟪x,(u:Space d)⟫) * f x := by
    simp [g,a,modeCharacter_neg]
  have gc : Continuous g :=
    (a.continuous.comp (torus_open b).continuous).mul f.continuous
  have gi : Integrable g := by
    apply f.integrable.norm.mono' gc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simp [eg]
  have e₁ : (covol b:ℂ) * mFourierCoeff (onTorus b f) (modeIndex b u) =
      ∫ x in domain b, (a * onTorus b f) (torus b x) := (torus_mean b (a * onTorus b f)).symm
  have e₂ (x : Space d) : (a * onTorus b f) (torus b x) = ∑' z : L, g (z+x) := by
    simp only [ContinuousMap.mul_apply,onTorus_apply,g,torus_add,tsum_mul_left]
  rw [e₁]
  simp_rw [e₂]
  rw [unfold_integral b _ gc gi,Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [eg,smul_eq_mul,e]
  push_cast
  congr 2
  ring




theorem period_poisson (f : Fast d) (hs : Summable fun u : reciprocal b => 𝓕 f.toFun (u:Space d)) (x : Space d) :
    (covol b:ℂ) * (∑' z : L, f (z+x)) =
      ∑' u : reciprocal b, 𝓕 f.toFun (u:Space d) * e ⟪x,(u:Space d)⟫ := by
  let g := onTorus b f
  let j := Equiv.ofBijective (modeIndex b) (modeIndex_bij b)
  have hc : Summable (mFourierCoeff g) := by
    rw [←j.summable_iff]
    have hn : (covol b:ℂ) ≠ 0 := by exact_mod_cast (covol_pos b).ne'
    refine (hs.div_const (covol b:ℂ)).congr fun u => ?_
    exact (div_eq_iff hn).mpr (by rw [mul_comm]; exact (modeCoeff b f u).symm)
  have he := (hasSum_mFourier_series_apply_of_summable hc (torus b x)).tsum_eq
  rw [←onTorus_apply b f x,show onTorus b f = g by rfl,←he,←j.tsum_eq]
  simp only [smul_eq_mul]
  rw [←tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [←mul_assoc]
  exact congrArg₂ (· * ·) (modeCoeff b f u) (modeCharacter b u x)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t : ℝ}

def modeHeat (t : ℝ) (u : Space d) := Real.exp (-(Real.pi*‖u‖^2*t^2))

def pointHeat (t : ℝ) (x : Space d) := (t^d)⁻¹*Real.exp (-(Real.pi*‖x‖^2*(t^2)⁻¹))

lemma pointHeat_pulse (t : ℝ) (x : Space d) :
    (pointHeat t x : ℂ) = ((t^d:ℝ):ℂ)⁻¹*pulse d ((t^2)⁻¹) x := by
  rw [pulse_real,pointHeat]
  push_cast
  rfl

lemma pulse_reciprocal (ht : 0 < t) (x : Space d) :
    𝓕 (pulse d ((t^2)⁻¹)) x = (↑(t^d:ℝ):ℂ)*(modeHeat t x : ℂ) := by
  rw [pulse_fourier (by positivity),inv_inv,pulse_real,
    Real.inv_rpow (sq_nonneg t),← Real.rpow_natCast_mul ht.le]
  rw [show (↑(2:ℕ):ℝ)*(-((d:ℝ)/2)) = -(d:ℝ) by push_cast;ring,
    Real.rpow_neg ht.le,Real.rpow_natCast,inv_inv]
  rfl

lemma modeHeat_summable (L : Submodule ℤ (Space d)) [DiscreteTopology L] (ht : 0 < t) :
    Summable fun u : L => modeHeat t (u:Space d) := by
  have h := (pulse_summable L (show 0 < t^2 by positivity)).norm
  simp only [pulse_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h
  exact h

lemma pointHeat_summable (L : Submodule ℤ (Space d)) [DiscreteTopology L] (ht : 0 < t)
    (x : Space d) : Summable fun z : L => pointHeat t ((z:Space d)+x) := by
  have h : Summable fun z : L => pulse d ((t^2)⁻¹) (z+x) :=
    Period.summable L (fastPulse d (by positivity)) x
  have hh := h.norm
  simp only [pulse_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hh
  exact hh.mul_left (t^d)⁻¹

set_option maxHeartbeats 620000 in
lemma pointHeat_poisson (ht : 0 < t) (x : Space d) :
    (covol b:ℂ) * (↑(∑' z : L, pointHeat t ((z:Space d)+x)):ℂ) =
    ∑' u : reciprocal b, (modeHeat t (u:Space d):ℂ)*e ⟪x,(u:Space d)⟫ := by
  let F := fastPulse d (show 0 < (t^2)⁻¹ by positivity)
  have he (u : reciprocal b) : 𝓕 F.toFun (u:Space d) =
      (↑(t^d:ℝ):ℂ)*(modeHeat t (u:Space d) : ℂ) := pulse_reciprocal ht _
  have hs : Summable fun u : reciprocal b => 𝓕 F.toFun (u:Space d) := by
    simp_rw [he]
    have h₁ := pulse_summable (reciprocal b) (show 0 < t^2 by positivity)
    simp only [pulse_real] at h₁
    exact h₁.mul_left _
  have hh := period_poisson b F hs x
  simp_rw [he,mul_assoc] at hh
  rw [tsum_mul_left] at hh
  rw [Complex.ofReal_tsum]
  simp_rw [pointHeat_pulse]
  rw [tsum_mul_left,mul_left_comm]
  change _ * ((covol b:ℂ)*(∑' z : L, F (z+x))) = _
  rw [hh,inv_mul_cancel_left₀ (by exact_mod_cast (pow_pos ht d).ne')]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t : ℝ}

def cellDensity (n : ℕ) := (n:ℝ)/covol b

def cellMode (Y : Fin n → Space d) (u : Space d) :=
  (∑ i, e (-⟪Y i,u⟫))/(covol b:ℂ)

def heatSum (Y : Fin n → Space d) (t : ℝ) :=
  (∑ i, ∑ j, ∑' z : L, pointHeat t ((z:Space d)+(Y j-Y i)))/covol b

def modeTerm (Y : Fin n → Space d) (t : ℝ) (u : reciprocal b) :=
  ‖cellMode b Y (u:Space d)‖^2*modeHeat t (u:Space d)

lemma conj_phase (r : ℝ) : conj (e r) = e (-r) := by
  rw [e,e,← Complex.exp_conj]
  simp [mul_assoc,map_ofNat]

lemma mode_zero (Y : Fin n → Space d) (t : ℝ) :
    modeTerm b Y t 0 = cellDensity b n ^ 2 := by
  have hn : 0 ≤ cellDensity b n := div_nonneg (Nat.cast_nonneg _) (covol_pos b).le
  have he : cellMode b Y 0 = (↑(cellDensity b n):ℂ) := by simp [cellMode,cellDensity]
  simp [modeTerm,modeHeat,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

lemma mode_square (Y : Fin n → Space d) (t : ℝ) (u : reciprocal b) :
    (↑(modeTerm b Y t u):ℂ) =
      (∑ i, ∑ j, (modeHeat t (u:Space d):ℂ)*e ⟪Y j-Y i,(u:Space d)⟫)/(covol b:ℂ)^2 := by
  rw [modeTerm,Complex.ofReal_mul,Complex.sq_norm,
    ← Complex.mul_conj,cellMode,map_div₀,Complex.conj_ofReal,map_sum]
  simp_rw [conj_phase,neg_neg]
  rw [div_mul_div_comm,div_mul_eq_mul_div,← pow_two]
  congr 1
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_left,sub_eq_add_neg,add_comm,e_add,mul_comm]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t : ℝ}

lemma sum_modes {α β : Type} (S : Finset α) {f : α → β → ℂ} {z : α → ℂ}
    (h : ∀ i, HasSum (f i) (z i)) :
    HasSum (fun u => ∑ i ∈ S, f i u) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma modes_pair (ht : 0 < t) (x : Space d) :
    HasSum (fun u : reciprocal b => (modeHeat t (u:Space d):ℂ)*e ⟪x,(u:Space d)⟫)
      ((covol b:ℂ)*(↑(∑' z : L, pointHeat t ((z:Space d)+x)):ℂ)) := by
  rw [pointHeat_poisson b ht x]
  refine Summable.hasSum (.of_norm_bounded (modeHeat_summable (reciprocal b) ht) ?_)
  intro u
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_e,mul_one,
    modeHeat,abs_of_pos (Real.exp_pos _),le_refl]

lemma heat_modes_complex (Y : Fin n → Space d) (ht : 0 < t) :
    HasSum (fun u : reciprocal b => (modeTerm b Y t u:ℂ)) (heatSum b Y t:ℂ) := by
  let F (i j : Fin n) (u : reciprocal b) :=
    (modeHeat t (u:Space d):ℂ)*e ⟪Y j-Y i,(u:Space d)⟫
  let H (i j : Fin n) := ∑' z : L, pointHeat t ((z:Space d)+(Y j-Y i))
  have he (i j) : HasSum (F i j) ((covol b:ℂ)*(H i j:ℂ)) :=
    modes_pair b ht (Y j-Y i)
  have hs := sum_modes Finset.univ (fun i => sum_modes Finset.univ (he i))
  have hv : (covol b:ℂ) ≠ 0 := by exact_mod_cast (covol_pos b).ne'
  simp_rw [mode_square]
  convert hs.div_const ((covol b:ℂ)^2) using 1
  all_goals try rfl
  unfold heatSum
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum,← Finset.mul_sum]
  change (∑ i, ∑ j, (H i j:ℂ))/(covol b:ℂ) = _
  field_simp

theorem heat_modes (Y : Fin n → Space d) (ht : 0 < t) :
    HasSum (modeTerm b Y t) (heatSum b Y t) := by
  have h := (heat_modes_complex b Y ht).map Complex.reCLM Complex.reCLM.continuous
  simpa [Function.comp_def] using h
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t s : ℝ}

lemma pointHeat_nonneg (ht : 0 < t) (x : Space d) : 0 ≤ pointHeat t x := by
  unfold pointHeat
  positivity

lemma modeTerm_nonneg (Y : Fin n → Space d) (t : ℝ) (u : reciprocal b) :
    0 ≤ modeTerm b Y t u := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma modeTerm_anti (Y : Fin n → Space d) (hs : 0 < s) (ht : s ≤ t) (u : reciprocal b) :
    modeTerm b Y t u ≤ modeTerm b Y s u := by
  unfold modeTerm modeHeat
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le ht 2) (by positivity)

theorem heatSum_anti (Y : Fin n → Space d) (hs : 0 < s) (ht : s ≤ t) :
    heatSum b Y t ≤ heatSum b Y s :=
  hasSum_le (modeTerm_anti b Y hs ht) (heat_modes b Y (hs.trans_le ht)) (heat_modes b Y hs)

theorem heatSum_floor (Y : Fin n → Space d) (ht : 0 < t) :
    cellDensity b n ^ 2 ≤ heatSum b Y t := by
  rw [← mode_zero b Y t,← (heat_modes b Y ht).tsum_eq]
  exact (heat_modes b Y ht).summable.le_tsum _ (fun u _ => modeTerm_nonneg b Y t u)

lemma pointHeat_diag (t : ℝ) : pointHeat t (0:Space d) = (t^d)⁻¹ := by simp [pointHeat]

lemma heatRow_floor (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (ht : 0 < t) (i : Fin n) :
    (t^d)⁻¹ ≤ ∑ j, ∑' z : L, pointHeat t ((z:Space d)+(Y j-Y i)) := by
  have hp (j : Fin n) (z : L) : 0 ≤ pointHeat t ((z:Space d)+(Y j-Y i)) :=
    pointHeat_nonneg ht _
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    ∑' z : L, pointHeat t ((z:Space d)+(Y j-Y i))) (fun j _ => tsum_nonneg (hp j))
      (Finset.mem_univ i))
  have h := (pointHeat_summable L ht (Y i-Y i)).le_tsum (0:L) (fun z _ => hp i z)
  simpa only [Submodule.coe_zero,sub_self,zero_add,pointHeat_diag] using h

theorem heatSum_self (Y : Fin n → Space d) (ht : 0 < t) :
    cellDensity b n*(t^d)⁻¹ ≤ heatSum b Y t := by
  rw [heatSum,cellDensity,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (covol_pos b).le
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => heatRow_floor L Y ht i
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s t : ℝ}

def perWeight (d : ℕ) (s t : ℝ) := t^((d:ℝ)-s-1)

lemma per_mellin_change (x : Space d) (s : ℝ) (ht : 0 < t) :
    t^((-2:ℝ)-1) • ((t^(-2:ℝ))^(s/2-1)*Real.exp (-(Real.pi*‖x‖^2*t^(-2:ℝ)))) =
      perWeight d s t*pointHeat t x := by
  rw [smul_eq_mul,← Real.rpow_mul ht.le,← mul_assoc,← Real.rpow_add ht,
    show (-2:ℝ)-1 + -2*(s/2-1) = -s-1 by ring,
    pointHeat,perWeight,← mul_assoc,← Real.rpow_natCast t d,← Real.rpow_neg ht.le,
    ← Real.rpow_add ht,show (d:ℝ)-s-1 + -(d:ℝ) = -s-1 by ring,
    Real.rpow_neg ht.le (2:ℝ),Real.rpow_two]

theorem per_mellin (hs : 0 < s) {x : Space d} (hx : x ≠ 0) :
    IntegrableOn (fun t => perWeight d s t*pointHeat t x) (Ioi 0) ∧
    ‖x‖^(-s) = 2/mellinZ (s/2) * ∫ t in Ioi (0:ℝ), perWeight d s t*pointHeat t x := by
  have hp : 0 < s/2 := by positivity
  let g (t : ℝ) := t^(s/2-1)*Real.exp (-(Real.pi*‖x‖^2*t))
  obtain ⟨hi,he⟩ := gaussian_mellin hp (norm_pos_iff.mpr hx)
  have hm : (-2:ℝ) ≠ 0 := by norm_num
  have hc : (fun t => t^((-2:ℝ)-1) • g (t^(-2:ℝ))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => perWeight d s t*pointHeat t x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact per_mellin_change x s ht
  refine ⟨((integrableOn_Ioi_comp_rpow_iff' g hm).mpr hi).congr hc,?_⟩
  have hh := integral_comp_rpow_Ioi g hm
  simp_rw [mul_smul] at hh
  rw [integral_smul,integral_congr_ae hc,show (∫ t in Ioi (0:ℝ), g t) = _ from he,
    show 2*(s/2) = s by ring,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),smul_eq_mul] at hh
  have hz := mellinZ_pos hp
  field_simp
  linarith only [hh]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ}

theorem heatSum_cont (Y : Fin n → Space d) : ContinuousOn (heatSum b Y) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hr := half_pos ht'
  have hc : ContinuousOn (heatSum b Y) (Ioi (t/2)) := by
    refine ContinuousOn.congr (f := fun s => ∑' u : reciprocal b, modeTerm b Y s u)
      ?_ fun s hs => (heat_modes b Y (hr.trans hs)).tsum_eq.symm
    refine continuousOn_tsum (f := fun u : reciprocal b => fun s => modeTerm b Y s u)
      (fun u => ?_) (heat_modes b Y hr).summable ?_
    · unfold modeTerm modeHeat
      fun_prop
    intro u s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (modeTerm_nonneg b Y s u)]
    exact modeTerm_anti b Y hr (le_of_lt hs) u
  exact (hc.continuousAt (Ioi_mem_nhds (half_lt_self ht'))).continuousWithinAt

def CellSimple (L : Submodule ℤ (Space d)) (Y : Fin n → Space d) :=
  ∀ i j (z : L), (z:Space d)+(Y j-Y i) = 0 → j=i ∧ z=0
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ}

lemma exp_gap {α : Type*} (r : α → ℝ) (h : Summable fun i => Real.exp (-(r i))) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, 0 < r i → c ≤ r i := by
  have hf : {i | r i ≤ 1}.Finite := by
    have hh := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-1)))
    refine (mem_cofinite.mp hh).subset ?_
    intro i hi
    change ¬ Real.exp (-(r i)) < Real.exp (-1)
    rw [Real.exp_lt_exp,neg_lt_neg_iff]
    exact not_lt.mpr hi
  have hh : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i ∈ {i | r i ≤ 1}, 0 < r i → c ≤ r i := by
    refine hf.eventually_all.mpr fun i _ => ?_
    by_cases hi : 0 < r i
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi)] with c hc _
      exact le_of_lt hc
    exact Eventually.of_forall fun _ he => (hi he).elim
  filter_upwards [hh,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with c hc hc' i hi
  exact if hle : r i ≤ 1 then hc i hle hi else (le_of_lt hc').trans (le_of_not_ge hle)

lemma point_gap (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j (z : L), (z:Space d)+(Y j-Y i) ≠ 0 →
      c ≤ Real.pi*‖(z:Space d)+(Y j-Y i)‖^2 := by
  have h : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i j (z : L), (z:Space d)+(Y j-Y i) ≠ 0 →
      c ≤ Real.pi*‖(z:Space d)+(Y j-Y i)‖^2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hs := pointHeat_summable L one_pos (Y j-Y i)
    simp only [pointHeat,one_pow,inv_one,one_mul,mul_one] at hs
    filter_upwards [exp_gap (fun z : L => Real.pi*‖(z:Space d)+(Y j-Y i)‖^2) hs]
      with c hc z hz
    exact hc z (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)))
  exact (Eventually.and (show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0 from self_mem_nhdsWithin) h).exists

lemma mode_gap : ∃ c : ℝ, 0 < c ∧ ∀ u : reciprocal b, u ≠ 0 →
    c ≤ Real.pi*‖(u:Space d)‖^2 := by
  have hs := modeHeat_summable (reciprocal b) one_pos
  simp only [modeHeat,one_pow,mul_one] at hs
  obtain ⟨c,hc,h⟩ := (Eventually.and (show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0 from self_mem_nhdsWithin)
    (exp_gap (fun u : reciprocal b => Real.pi*‖(u:Space d)‖^2) hs)).exists
  exact ⟨c,hc,fun u hu => h u (mul_pos Real.pi_pos (sq_pos_of_pos
    (norm_pos_iff.mpr fun he => hu (Subtype.ext he))))⟩

lemma exp_extract {r c u : ℝ} (hc : 0 < c) (hr : c ≤ r) (hu : 1 ≤ u) :
    Real.exp (-(r*u)) ≤ Real.exp (-(c/2)*u)*Real.exp (-(r/4)) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hc,hr,mul_le_mul_of_nonneg_right hr (le_trans zero_le_one hu),
    mul_le_mul_of_nonneg_left hu hc.le]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t : ℝ}

set_option maxHeartbeats 650000 in
theorem mode_tail (Y : Fin n → Space d) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 1 ≤ t → heatSum b Y t - cellDensity b n ^ 2 ≤
      Real.exp (-a*t^2)*heatSum b Y (1/2) := by
  classical
  obtain ⟨c,hc,h⟩ := mode_gap b
  refine ⟨c/2,half_pos hc,fun t ht => sub_le_iff_le_add.mpr ?_⟩
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hz : HasSum (fun u : reciprocal b => if u = 0 then cellDensity b n^2 else 0)
      (cellDensity b n^2) := hasSum_ite_eq (0:reciprocal b) _
  refine hasSum_le ?_ (heat_modes b Y hp)
    (((heat_modes b Y (show (0:ℝ) < 1/2 by norm_num)).mul_left (Real.exp (-(c/2)*t^2))).add hz)
  intro u
  split_ifs with hu
  · subst u
    rw [mode_zero,mode_zero]
    exact le_add_of_nonneg_left (by positivity)
  rw [add_zero,modeTerm,modeTerm,mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold modeHeat
  rw [show Real.pi*‖(u:Space d)‖^2*((1:ℝ)/2)^2 =
    Real.pi*‖(u:Space d)‖^2/4 by ring]
  exact exp_extract hc (h u hu) (one_le_pow₀ ht)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t c : ℝ}

def pulseFactor (d : ℕ) (a t : ℝ) := (t^d)⁻¹*Real.exp (-a*(t^2)⁻¹)*2^d

lemma point_extract (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c)
    {x : Space d} (hr : c ≤ Real.pi*‖x‖^2) :
    pointHeat t x ≤ pulseFactor d (c/2) t * pointHeat 2 x := by
  have hu : 1 ≤ (t^2)⁻¹ :=
    (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ ht.le ht')
  unfold pointHeat pulseFactor
  refine (mul_le_mul_of_nonneg_left (exp_extract hc hr hu) (by positivity : 0 ≤ (t^d)⁻¹)).trans ?_
  rw [show Real.pi*‖x‖^2*(2^2:ℝ)⁻¹ = Real.pi*‖x‖^2/4 by ring,
    mul_assoc (_*_ : ℝ) (2^d),← mul_assoc (2^d:ℝ),mul_inv_cancel₀ (by positivity),one_mul,mul_assoc]

set_option maxHeartbeats 550000 in
omit [IsZLattice ℝ L] in
lemma point_tail_pair {Y : Fin n → Space d} (hy : CellSimple L Y)
    (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (i j : Fin n)
    (h : ∀ z : L, (z:Space d)+(Y j-Y i) ≠ 0 → c ≤ Real.pi*‖(z:Space d)+(Y j-Y i)‖^2) :
    (∑' z : L, pointHeat t ((z:Space d)+(Y j-Y i))) ≤ pulseFactor d (c/2) t *
      (∑' z : L, pointHeat 2 ((z:Space d)+(Y j-Y i))) + if j = i then (t^d)⁻¹ else 0 := by
  classical
  have hz : HasSum (fun z : L => if z = 0 then (if j=i then (t^d)⁻¹ else 0) else 0)
      (if j=i then (t^d)⁻¹ else 0) := hasSum_ite_eq (0:L) _
  refine hasSum_le ?_ (pointHeat_summable L ht (Y j-Y i)).hasSum
    (((pointHeat_summable L (show (0:ℝ) < 2 by norm_num) (Y j-Y i)).hasSum.mul_left (pulseFactor d (c/2) t)).add hz)
  intro z
  by_cases hs : (z:Space d)+(Y j-Y i) = 0
  · obtain ⟨rfl,rfl⟩ := hy i j z hs
    simp only [hs,pointHeat_diag,if_true]
    exact le_add_of_nonneg_left (by unfold pulseFactor; positivity)
  refine (point_extract ht ht' hc (h z hs)).trans (le_add_of_nonneg_right ?_)
  split_ifs <;> positivity
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ}

theorem point_tail {Y : Fin n → Space d} (hy : CellSimple L Y) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → heatSum b Y t - cellDensity b n*(t^d)⁻¹ ≤
      pulseFactor d a t*heatSum b Y 2 := by
  obtain ⟨c,hc,h⟩ := point_gap L Y
  refine ⟨c/2,half_pos hc,fun t ht ht' => sub_le_iff_le_add.mpr ?_⟩
  unfold heatSum cellDensity
  rw [← mul_div_assoc,div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ (covol_pos b).le
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      point_tail_pair hy ht ht' hc i j (h i j)
  simpa [Finset.sum_add_distrib,← Finset.mul_sum] using he
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {a s : ℝ}

lemma pulseFactor_int (d : ℕ) (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t => perWeight d s t*pulseFactor d a t) (Ioi 0) := by
  let g (t : ℝ) := t^(s/2-1)*Real.exp (-a*t)
  have hi : IntegrableOn g (Ioi 0) := by
    simpa [g] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := s/2-1)
      (by linarith) (p := (1:ℝ)) zero_lt_one ha
  have hm : (-2:ℝ) ≠ 0 := by norm_num
  refine ((((integrableOn_Ioi_comp_rpow_iff' g hm).mpr hi).mul_const ((2:ℝ)^d))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold g perWeight pulseFactor
  rw [smul_eq_mul,← Real.rpow_mul ht'.le,← mul_assoc,← Real.rpow_add ht',
    show (-2:ℝ)-1 + -2*(s/2-1) = -s-1 by ring,← mul_assoc _ _ ((2:ℝ)^d),
    ← mul_assoc _ ((t^d)⁻¹),← Real.rpow_natCast t d,← Real.rpow_neg ht'.le,
    ← Real.rpow_add ht',show (d:ℝ)-s-1 + -(d:ℝ) = -s-1 by ring,
    Real.rpow_neg ht'.le (2:ℝ),Real.rpow_two]

lemma modeFactor_int (d : ℕ) (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t => perWeight d s t*Real.exp (-a*t^2)) (Ioi 1) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (d:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) (p := (2:ℝ)) (by norm_num) ha
  simp only [Real.rpow_two] at hi
  refine Integrable.mono' (hi.mono_set (Ioi_subset_Ioi zero_le_one)) ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (by unfold perWeight;fun_prop (disch := grind))
      measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have hp := zero_lt_one.trans ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold perWeight;positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)) (Real.exp_pos _).le
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t s : ℝ}

def nearCost (Y : Fin n → Space d) (s t : ℝ) :=
  perWeight d s t*(heatSum b Y t-cellDensity b n*(t^d)⁻¹)

def farCost (Y : Fin n → Space d) (s t : ℝ) :=
  perWeight d s t*(heatSum b Y t-cellDensity b n^2)

lemma nearCost_nonneg (Y : Fin n → Space d) (s : ℝ) (ht : 0 < t) :
    0 ≤ nearCost b Y s t :=
  mul_nonneg (by unfold perWeight;positivity) (sub_nonneg.mpr (heatSum_self b Y ht))

lemma farCost_nonneg (Y : Fin n → Space d) (s : ℝ) (ht : 0 < t) :
    0 ≤ farCost b Y s t :=
  mul_nonneg (by unfold perWeight;positivity) (sub_nonneg.mpr (heatSum_floor b Y ht))

lemma perWeight_cont (d : ℕ) (s : ℝ) : ContinuousOn (perWeight d s) (Ioi 0) :=
  continuousOn_id.rpow_const fun _ ht => .inl (ne_of_gt ht)

lemma nearCost_cont (Y : Fin n → Space d) (s : ℝ) : ContinuousOn (nearCost b Y s) (Ioi 0) :=
  (perWeight_cont d s).mul ((heatSum_cont b Y).sub
    (continuousOn_const.mul ((continuousOn_id.pow d).inv₀ fun _ ht => pow_ne_zero _ (ne_of_gt ht))))

lemma farCost_cont (Y : Fin n → Space d) (s : ℝ) : ContinuousOn (farCost b Y s) (Ioi 0) :=
  (perWeight_cont d s).mul ((heatSum_cont b Y).sub continuousOn_const)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s : ℝ}

theorem nearCost_int {Y : Fin n → Space d} (hy : CellSimple L Y) (hs : 0 < s) :
    IntegrableOn (nearCost b Y s) (Ioc 0 1) := by
  obtain ⟨a,ha,h⟩ := point_tail b hy
  refine Integrable.mono' (((pulseFactor_int d hs ha).mono_set Ioc_subset_Ioi_self).mul_const
    (heatSum b Y 2)) ((nearCost_cont b Y s).mono Ioc_subset_Ioi_self
      |>.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp : 0 < t := ht.1
  rw [Real.norm_eq_abs,abs_of_nonneg (nearCost_nonneg b Y s hp),nearCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t hp ht.2) (by unfold perWeight;positivity)

theorem farCost_int (Y : Fin n → Space d) (hs : 0 < s) :
    IntegrableOn (farCost b Y s) (Ioi 1) := by
  obtain ⟨a,ha,h⟩ := mode_tail b Y
  refine Integrable.mono' ((modeFactor_int d hs ha).mul_const (heatSum b Y (1/2)))
    ((farCost_cont b Y s).mono (Ioi_subset_Ioi zero_le_one)
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have hp := zero_lt_one.trans ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (farCost_nonneg b Y s hp),farCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht'.le) (by unfold perWeight;positivity)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s T U : ℝ}

def truncCost (Y : Fin n → Space d) (s T : ℝ) :=
  (∫ t in Ioc 0 1, nearCost b Y s t) + ∫ t in Ioc 1 T, farCost b Y s t

def totalCost (Y : Fin n → Space d) (s : ℝ) :=
  (∫ t in Ioc 0 1, nearCost b Y s t) + ∫ t in Ioi 1, farCost b Y s t

lemma per_far_int (Y : Fin n → Space d) (hs : 0 < s) (T : ℝ) :
    IntegrableOn (farCost b Y s) (Ioc 1 T) :=
  (farCost_int b Y hs).mono_set Ioc_subset_Ioi_self

theorem truncCost_nonneg (Y : Fin n → Space d) (s T : ℝ) :
    0 ≤ truncCost b Y s T := by
  apply add_nonneg
  · exact setIntegral_nonneg measurableSet_Ioc fun _ h => nearCost_nonneg b Y s h.1
  exact setIntegral_nonneg measurableSet_Ioc fun _ h => farCost_nonneg b Y s (zero_lt_one.trans h.1)

theorem truncCost_mono (Y : Fin n → Space d) (hs : 0 < s) (htu : T ≤ U) :
    truncCost b Y s T ≤ truncCost b Y s U := by
  apply add_le_add le_rfl
  refine setIntegral_mono_set (per_far_int b Y hs U) ?_
    (Eventually.of_forall (Ioc_subset_Ioc_right htu))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  exact farCost_nonneg b Y s (zero_lt_one.trans h.1)

theorem truncCost_le (Y : Fin n → Space d) (hs : 0 < s) (T : ℝ) :
    truncCost b Y s T ≤ totalCost b Y s := by
  apply add_le_add le_rfl
  refine setIntegral_mono_set (farCost_int b Y hs) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
  exact farCost_nonneg b Y s (zero_lt_one.trans h)

lemma totalCost_tail (Y : Fin n → Space d) (hs : 0 < s) (hT : 1 ≤ T) :
    totalCost b Y s = truncCost b Y s T + ∫ t in Ioi T, farCost b Y s t := by
  have hd : Disjoint (Ioc 1 T) (Ioi T) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [totalCost,truncCost,← Ioc_union_Ioi_eq_Ioi hT,setIntegral_union hd measurableSet_Ioi
    (per_far_int b Y hs T) ((farCost_int b Y hs).mono_set (Ioi_subset_Ioi hT)),add_assoc]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s T : ℝ}

lemma int_perWeight (d : ℕ) (s T : ℝ) :
    IntegrableOn (perWeight d s) (Ioc 1 T) :=
  ((perWeight_cont d s).mono (fun _ h => zero_lt_one.trans_le h.1)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

omit [Fintype ι] in
lemma nearCost_split (Y : Fin n → Space d) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    nearCost b Y s t = farCost b Y s t + cellDensity b n^2 * perWeight d s t -
      cellDensity b n * perWeight 0 s t := by
  have he : perWeight d s t * (t^d)⁻¹ = perWeight 0 s t := by
    rw [perWeight,perWeight,← Real.rpow_natCast,← Real.rpow_neg ht.le,← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [nearCost,farCost,← he]
  ring

theorem short_cost {Y : Fin n → Space d} (hy : CellSimple L Y) (hs : 0 < s) (hT : 1 ≤ T) :
    IntegrableOn (nearCost b Y s) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, nearCost b Y s t) = truncCost b Y s T +
      cellDensity b n^2 * (∫ t in Ioc 1 T, perWeight d s t) -
      cellDensity b n * (∫ t in Ioc 1 T, perWeight 0 s t) := by
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 T) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂.1
  have hf := per_far_int b Y hs T
  have hl := (int_perWeight d s T).const_mul (cellDensity b n^2)
  have hj := (int_perWeight 0 s T).const_mul (cellDensity b n)
  have he : nearCost b Y s =ᵐ[volume.restrict (Ioc 1 T)] fun t =>
      farCost b Y s t + cellDensity b n^2 * perWeight d s t -
      cellDensity b n * perWeight 0 s t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact nearCost_split b Y s (zero_lt_one.trans ht.1)
  have h₁ := nearCost_int b hy hs
  have h₂ : IntegrableOn (nearCost b Y s) (Ioc 1 T) := ((hf.add hl).sub hj).congr he.symm
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hT]
  refine ⟨h₁.union h₂,?_⟩
  have hsub := integral_sub (hf.integrable.add hl) hj
  simp only [Pi.add_apply] at hsub
  rw [setIntegral_union hd measurableSet_Ioc h₁ h₂,integral_congr_ae he,
    hsub,integral_add hf hl,integral_const_mul,integral_const_mul,truncCost]
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
lemma cube_integer (B : OrthonormalBasis ι ℝ (Space d)) (v : Space d) :
    v ∈ Submodule.span ℤ (Set.range B.toBasis) ↔ ∀ i, isInteger ⟪B i,v⟫ := by
  rw [Basis.mem_span_iff_repr_mem]
  simp [isInteger,Set.mem_range,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

lemma cube_dual (B : OrthonormalBasis ι ℝ (Space d)) :
    C27PeriodAux.Iso.Dual (Submodule.span ℤ (Set.range B.toBasis))
      (LinearIsometryEquiv.refl ℝ (Space d)) := by
  intro v
  change (∃ u ∈ Submodule.span ℤ (Set.range B.toBasis), u = v) ↔ _
  rw [exists_eq_right]
  rw [cube_integer]
  constructor
  · intro hv y hy
    unfold isInteger at hv
    choose k hk using hv
    have hh := (cube_integer B y).mp hy
    unfold isInteger at hh
    choose m hm using hh
    refine ⟨∑ i, k i * m i,?_⟩
    rw [Int.cast_sum,← B.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul,hk,hm,real_inner_comm (B i) v]
  intro h i
  rw [real_inner_comm]
  exact h _ (Submodule.subset_span (Set.mem_range_self (f := B.toBasis) i))

structure UnitCell (d : ℕ) where
  lattice : Submodule ℤ (Space d)
  [discrete : DiscreteTopology lattice]
  [full : IsZLattice ℝ lattice]
  idx : Type
  [fin : Fintype idx]
  basis : Basis idx ℤ lattice
  count : ℕ
  motif : Fin count → Space d
  simple : CellSimple lattice motif
  dens : cellDensity basis count = 1

attribute [instance] UnitCell.discrete UnitCell.full UnitCell.fin

def cubeCell (d : ℕ) : UnitCell d := by
  let B := stdOrthonormalBasis ℝ (Space d)
  let M := Submodule.span ℤ (Set.range B.toBasis)
  let c := Module.Free.chooseBasis ℤ M
  refine ⟨M,_,c,1,fun _ => 0,?_,?_⟩
  · intro i j z hz
    refine ⟨Subsingleton.elim _ _,Subtype.ext ?_⟩
    simpa using hz
  simp [cellDensity,dual_covol c (cube_dual B)]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T U : ℝ}

def UnitCell.trunc (P : UnitCell d) (s T : ℝ) := truncCost P.basis P.motif s T

def UnitCell.total (P : UnitCell d) (s : ℝ) := totalCost P.basis P.motif s

def truncMin (d : ℕ) (s T : ℝ) := ⨅ P : UnitCell d, P.trunc s T

def totalMin (d : ℕ) (s : ℝ) := ⨅ P : UnitCell d, P.total s

lemma truncMin_nonneg (d : ℕ) (s T : ℝ) : 0 ≤ truncMin d s T := by
  have : Nonempty (UnitCell d) := ⟨cubeCell d⟩
  exact le_ciInf fun P => truncCost_nonneg P.basis P.motif s T

lemma truncMin_le (P : UnitCell d) (s T : ℝ) : truncMin d s T ≤ P.trunc s T := by
  unfold truncMin
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact truncCost_nonneg Q.basis Q.motif s T

lemma truncMin_mono (d : ℕ) (hs : 0 < s) (htu : T ≤ U) :
    truncMin d s T ≤ truncMin d s U := by
  have : Nonempty (UnitCell d) := ⟨cubeCell d⟩
  exact le_ciInf fun P => (truncMin_le P s T).trans (truncCost_mono P.basis P.motif hs htu)

theorem truncMin_totalMin (d : ℕ) (hs : 0 < s) (T : ℝ) :
    truncMin d s T ≤ totalMin d s := by
  have : Nonempty (UnitCell d) := ⟨cubeCell d⟩
  exact le_ciInf fun P => (truncMin_le P s T).trans (truncCost_le P.basis P.motif hs T)

lemma totalMin_le (P : UnitCell d) (hs : 0 < s) : totalMin d s ≤ P.total s := by
  unfold totalMin
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact (truncCost_nonneg Q.basis Q.motif s 1).trans (truncCost_le Q.basis Q.motif hs 1)

lemma truncMin_approx (d : ℕ) (s : ℝ) (ht : 0 < T) :
    ∃ P : UnitCell d, P.trunc s T < truncMin d s T + T⁻¹ := by
  have : Nonempty (UnitCell d) := ⟨cubeCell d⟩
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (inv_pos.mpr ht))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Pointwise
variable {n : ℕ} {a : ℝ}

def shrinkMap (d : ℕ) (ha : 0 < a) : Space d ≃L[ℝ] Space d where
  toFun x := a⁻¹ • x
  invFun x := a • x
  left_inv x := smul_inv_smul₀ ha.ne' x
  right_inv x := inv_smul_smul₀ ha.ne' x
  map_add' x y := smul_add _ _ _
  map_smul' r x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev scaleGrid (L : Submodule ℤ (Space d)) (ha : 0 < a) :=
  ZLattice.comap ℝ L (shrinkMap d ha).toLinearMap

def scaleBasis (ha : 0 < a) : Basis ι ℤ (scaleGrid L ha) :=
  b.ofZLatticeComap ℝ L (shrinkMap d ha).toLinearEquiv

def scaleMotif (a : ℝ) (Y : Fin n → Space d) := fun i => a • Y i

omit [Fintype ι] in
lemma scale_domain (ha : 0 < a) : domain (scaleBasis b ha) = a • domain b := by
  rw [domain,scaleBasis,Basis.ofZLatticeBasis_comap,← ZSpan.map_fundamentalDomain]
  rfl

omit [Fintype ι] in
lemma scale_covol (ha : 0 < a) : covol (scaleBasis b ha) = a^d*covol b := by
  rw [covol,measureReal_def,scale_domain,Measure.addHaar_smul_of_nonneg _ ha.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [finrank_euclideanSpace_fin,covol,measureReal_def]

lemma scale_density (n : ℕ) (ha : 0 < a) :
    cellDensity (scaleBasis b ha) n = cellDensity b n / a^d := by
  rw [cellDensity,scale_covol,cellDensity]
  have hv := covol_pos b
  field_simp

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma CellSimple.scale {Y : Fin n → Space d} (hy : CellSimple L Y) (ha : 0 < a) :
    CellSimple (scaleGrid L ha) (scaleMotif a Y) := by
  intro i j z hz
  let u : L := ⟨a⁻¹ • (z:Space d),z.property⟩
  have hh := congrArg (fun v : Space d => a⁻¹ • v) hz
  simp only [scaleMotif,← smul_sub,smul_add,inv_smul_smul₀ ha.ne',smul_zero] at hh
  obtain ⟨hj,_⟩ := hy i j u hh
  subst j
  refine ⟨rfl,Subtype.ext ?_⟩
  simpa using hz
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {a t : ℝ}

lemma pointHeat_scale (ha : 0 < a) (t : ℝ) (x : Space d) :
    pointHeat (a*t) (a • x) = (a^d)⁻¹*pointHeat t x := by
  rw [pointHeat,pointHeat,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,mul_pow,mul_pow,
    mul_inv,mul_inv,mul_assoc ((a^d)⁻¹)]
  have he : Real.pi * (a^2*‖x‖^2) * ((a^2)⁻¹*(t^2)⁻¹) = Real.pi * ‖x‖^2 * (t^2)⁻¹ := by
    rw [← mul_assoc, mul_assoc Real.pi, mul_assoc (a^2),mul_comm (‖x‖^2),
      ← mul_assoc (a^2),mul_inv_cancel₀ (by positivity),one_mul]
  rw [he]

lemma cellHeat_scale (L : Submodule ℤ (Space d)) (ha : 0 < a) (t : ℝ) (x : Space d) :
    (∑' z : scaleGrid L ha, pointHeat (a*t) ((z:Space d)+a • x)) =
      (a^d)⁻¹*(∑' z : L, pointHeat t ((z:Space d)+x)) := by
  let D := ZLattice.comap_equiv ℝ L (shrinkMap d ha).toLinearEquiv
  rw [← D.toEquiv.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun z => ?_
  change pointHeat (a*t) (a • (z:Space d)+a • x) = _
  rw [← smul_add,pointHeat_scale ha]

theorem heatSum_scale (Y : Fin n → Space d) (ha : 0 < a) (t : ℝ) :
    heatSum b Y t = (a^d)^2*heatSum (scaleBasis b ha) (scaleMotif a Y) (a*t) := by
  unfold heatSum scaleMotif
  rw [scale_covol]
  simp_rw [← smul_sub,cellHeat_scale L ha,← Finset.mul_sum]
  have hv := covol_pos b
  field_simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {a s : ℝ}

def unitStretch (d : ℕ) (r : ℝ) := r^(1/(d:ℝ))

def unitPower (d : ℕ) (s r : ℝ) := r^(1+s/(d:ℝ))

lemma cellDensity_pos (hn : 0 < n) : 0 < cellDensity b n :=
  div_pos (by positivity) (covol_pos b)

lemma unitStretch_pow (hd : 0 < d) {r : ℝ} (hr : 0 < r) : unitStretch d r ^ d = r := by
  have hd' : 0 < (d:ℝ) := by positivity
  rw [unitStretch,← Real.rpow_mul_natCast hr.le,one_div,inv_mul_cancel₀ hd'.ne',Real.rpow_one]

lemma unitPower_pow (hd : 0 < d) (s : ℝ) (ha : 0 < a) :
    unitPower d s (a^d) = a^((d:ℝ)+s) := by
  have hd' : 0 < (d:ℝ) := by positivity
  rw [unitPower,← Real.rpow_natCast_mul ha.le,show (d:ℝ)*(1+s/d) = d+s by rw [mul_add,mul_one,mul_div_cancel₀ _ hd'.ne']]

lemma unitPower_weight (hd : 0 < d) (s : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    perWeight d s t * (a^d)^2 = unitPower d s (a^d)*a*perWeight d s (a*t) := by
  have he : a^((d:ℝ)+s)*a*a^((d:ℝ)-s-1) = (a^d)^2 := by
    rw [← Real.rpow_add_one ha.ne',← Real.rpow_add ha,
      show (d:ℝ)+s+1+(d-s-1) = d*(2:ℝ) by ring,Real.rpow_mul ha.le,
      Real.rpow_natCast,Real.rpow_two]
  rw [perWeight,perWeight,unitPower_pow hd s ha,Real.mul_rpow ha.le ht.le,← he]
  ring

def unitRescale {Y : Fin n → Space d} (hy : CellSimple L Y) (ha : 0 < a)
    (hp : a^d = cellDensity b n) : UnitCell d := by
  refine ⟨scaleGrid L ha,ι,scaleBasis b ha,n,scaleMotif a Y,hy.scale ha,?_⟩
  rw [scale_density,← hp,div_self (pow_pos ha _).ne']
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {a t : ℝ}

lemma nearCost_scale {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (s : ℝ) (ha : 0 < a) (hp : a^d = cellDensity b n) (ht : 0 < t) :
    let P := unitRescale b hy ha hp
    nearCost b Y s t = unitPower d s (cellDensity b n)*a*nearCost P.basis P.motif s (a*t) := by
  let P := unitRescale b hy ha hp
  have he : heatSum b Y t = (a^d)^2*heatSum P.basis P.motif (a*t) :=
    heatSum_scale b Y ha t
  have hs : cellDensity b n*(t^d)⁻¹ = (a^d)^2*(cellDensity P.basis P.count*((a*t)^d)⁻¹) := by
    rw [P.dens,← hp,mul_pow,mul_inv]
    field_simp
  change nearCost b Y s t = unitPower d s (cellDensity b n)*a*nearCost P.basis P.motif s (a*t)
  rw [nearCost,nearCost,he,hs,← mul_sub,← mul_assoc,unitPower_weight hd s ha ht,← hp]
  ring

lemma farCost_scale {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (s : ℝ) (ha : 0 < a) (hp : a^d = cellDensity b n) (ht : 0 < t) :
    let P := unitRescale b hy ha hp
    farCost b Y s t = unitPower d s (cellDensity b n)*a*farCost P.basis P.motif s (a*t) := by
  let P := unitRescale b hy ha hp
  have he : heatSum b Y t = (a^d)^2*heatSum P.basis P.motif (a*t) :=
    heatSum_scale b Y ha t
  change farCost b Y s t = unitPower d s (cellDensity b n)*a*farCost P.basis P.motif s (a*t)
  rw [farCost,farCost,he,P.dens,← hp,one_pow,← mul_assoc (unitPower d s (a^d)*a),
    ← unitPower_weight hd s ha ht]
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {a T : ℝ}

lemma nearCost_scale_int {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (s : ℝ) (ha : 0 < a) (hp : a^d = cellDensity b n) (hT : 0 < T) :
    let P := unitRescale b hy ha hp
    (∫ t in Ioc 0 T, nearCost b Y s t) = unitPower d s (cellDensity b n) *
      ∫ t in Ioc 0 (a*T), nearCost P.basis P.motif s t := by
  let P := unitRescale b hy ha hp
  let F := nearCost P.basis P.motif s
  have he : nearCost b Y s =ᵐ[volume.restrict (Ioc 0 T)] fun t =>
      unitPower d s (cellDensity b n)*a*F (a*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact nearCost_scale b hy hd s ha hp ht.1
  change _ = unitPower d s (cellDensity b n) * ∫ t in Ioc 0 (a*T), F t
  rw [integral_congr_ae he,integral_const_mul,← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_comp_mul_left F ha.ne',mul_zero,
    intervalIntegral.integral_of_le (mul_pos ha hT).le,smul_eq_mul]
  field_simp

lemma farCost_scale_int {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (s : ℝ) (ha : 0 < a) (hp : a^d = cellDensity b n) (hT : 0 < T) :
    let P := unitRescale b hy ha hp
    (∫ t in Ioi T, farCost b Y s t) = unitPower d s (cellDensity b n) *
      ∫ t in Ioi (a*T), farCost P.basis P.motif s t := by
  let P := unitRescale b hy ha hp
  let F := farCost P.basis P.motif s
  have he : farCost b Y s =ᵐ[volume.restrict (Ioi T)] fun t =>
      unitPower d s (cellDensity b n)*a*F (a*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact farCost_scale b hy hd s ha hp (hT.trans ht)
  change _ = unitPower d s (cellDensity b n) * ∫ t in Ioi (a*T), F t
  rw [integral_congr_ae he,integral_const_mul,integral_comp_mul_left_Ioi F T ha,smul_eq_mul]
  field_simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {a T : ℝ}

def weightPrim (k : ℕ) (s a : ℝ) := ∫ t in (1:ℝ)..a, perWeight k s t

def scaleBias (d : ℕ) (s a : ℝ) :=
  unitPower d s (a^d) * (weightPrim d s a - weightPrim 0 s a)

lemma interval_perWeight (k : ℕ) (s : ℝ) (ha : 0 < a) (hT : 0 < T) :
    IntervalIntegrable (perWeight k s) volume a T :=
  intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt ha hT))

lemma scaleBias_nonneg (d : ℕ) (s : ℝ) (ha : 0 < a) :
    0 ≤ scaleBias d s a := by
  apply mul_nonneg (by unfold unitPower;positivity)
  apply sub_nonneg.mpr
  unfold weightPrim
  rcases le_total 1 a with h|h
  · refine intervalIntegral.integral_mono_on h (interval_perWeight 0 s one_pos ha)
      (interval_perWeight d s one_pos ha) fun t ht => ?_
    exact Real.rpow_le_rpow_of_exponent_le ht.1 (by simp)
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm a 1,
    neg_le_neg_iff]
  refine intervalIntegral.integral_mono_on h (interval_perWeight d s ha one_pos)
    (interval_perWeight 0 s ha one_pos) fun t ht => ?_
  exact Real.rpow_le_rpow_of_exponent_ge (ha.trans_le ht.1) ht.2 (by simp)

lemma unitPower_weight_aux (hd : 0 < d) (s : ℝ) (k : ℕ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    a^d*a^k*perWeight k s t = unitPower d s (a^d)*a*perWeight k s (a*t) := by
  have he : a^((d:ℝ)+s)*a*a^((k:ℝ)-s-1) = a^d*a^k := by
    rw [← Real.rpow_add_one ha.ne',← Real.rpow_add ha,
      show (d:ℝ)+s+1+(k-s-1) = d+(k:ℝ) by ring,Real.rpow_add ha,
      Real.rpow_natCast,Real.rpow_natCast]
  rw [perWeight,perWeight,unitPower_pow hd s ha,Real.mul_rpow ha.le ht.le,← he]
  ring

lemma scale_prim (hd : 0 < d) (s : ℝ) (k : ℕ) (ha : 0 < a) (hT : 1 ≤ T) (hat : 1 ≤ a*T) :
    unitPower d s (a^d) * (∫ t in Ioc 1 (a*T), perWeight k s t) =
      unitPower d s (a^d) * weightPrim k s a + a^d*a^k*(∫ t in Ioc 1 T, perWeight k s t) := by
  have hat' := zero_lt_one.trans_le hat
  have he : (fun t => a^d*a^k*perWeight k s t) =ᵐ[volume.restrict (Ioc 1 T)] fun t =>
      unitPower d s (a^d)*a*perWeight k s (a*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact unitPower_weight_aux hd s k ha (zero_lt_one.trans ht.1)
  rw [← integral_const_mul (a^d*a^k),integral_congr_ae he,integral_const_mul,
    ← intervalIntegral.integral_of_le hat,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_mul_left (perWeight k s) ha.ne',mul_one,smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (interval_perWeight k s one_pos ha)
      (interval_perWeight k s ha hat'),weightPrim]
  field_simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s a T : ℝ}

theorem truncCost_scale {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (hs : 0 < s) (ha : 0 < a) (hp : a^d = cellDensity b n) (hT : 1 ≤ T) (hat : 1 ≤ a*T) :
    let P := unitRescale b hy ha hp
    truncCost b Y s T = unitPower d s (cellDensity b n)*P.trunc s (a*T) + scaleBias d s a := by
  let P := unitRescale b hy ha hp
  have he : (∫ t in Ioc 0 T, nearCost b Y s t) = unitPower d s (cellDensity b n) *
      ∫ t in Ioc 0 (a*T), nearCost P.basis P.motif s t :=
    nearCost_scale_int b hy hd s ha hp (zero_lt_one.trans_le hT)
  rw [(short_cost b hy hs hT).2,(short_cost P.basis P.simple hs hat).2,P.dens,← hp,
    one_pow,one_mul,one_mul] at he
  have hd' := scale_prim hd s d ha hT hat
  have hz := scale_prim hd s 0 ha hT hat
  rw [pow_zero,mul_one] at hz
  change truncCost b Y s T = unitPower d s (cellDensity b n)*truncCost P.basis P.motif s (a*T) +
    scaleBias d s a
  rw [← hp,scaleBias]
  linarith only [he,hd',hz]

lemma unit_cut (ha : 0 < a) : ∃ T : ℝ, 1 ≤ T ∧ 1 ≤ a*T := by
  refine ⟨max 1 a⁻¹,le_max_left _ _,?_⟩
  exact (mul_inv_cancel₀ ha.ne').symm.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)

theorem totalCost_scale {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (hs : 0 < s) (ha : 0 < a) (hp : a^d = cellDensity b n) :
    let P := unitRescale b hy ha hp
    totalCost b Y s = unitPower d s (cellDensity b n)*P.total s + scaleBias d s a := by
  let P := unitRescale b hy ha hp
  obtain ⟨T,hT,hat⟩ := unit_cut ha
  have he : truncCost b Y s T =
      unitPower d s (cellDensity b n)*truncCost P.basis P.motif s (a*T) + scaleBias d s a :=
    truncCost_scale b hy hd hs ha hp hT hat
  have hf : (∫ t in Ioi T, farCost b Y s t) = unitPower d s (cellDensity b n) *
      ∫ t in Ioi (a*T), farCost P.basis P.motif s t :=
    farCost_scale_int b hy hd s ha hp (zero_lt_one.trans_le hT)
  change totalCost b Y s = unitPower d s (cellDensity b n)*totalCost P.basis P.motif s +
    scaleBias d s a
  rw [totalCost_tail b Y hs hT,totalCost_tail P.basis P.motif hs hat,he,hf]
  ring

theorem totalCost_lower {Y : Fin n → Space d} (hy : CellSimple L Y) (hd : 0 < d)
    (hs : 0 < s) :
    totalMin d s * unitPower d s (cellDensity b n) ≤ totalCost b Y s := by
  by_cases hn : 0 < n
  · have hr := cellDensity_pos b hn
    have ha : 0 < unitStretch d (cellDensity b n) := by unfold unitStretch;positivity
    have hp := unitStretch_pow hd hr
    let P := unitRescale b hy ha hp
    have he : totalCost b Y s =
        unitPower d s (cellDensity b n)*P.total s + scaleBias d s (unitStretch d (cellDensity b n)) :=
      totalCost_scale b hy hd hs ha hp
    rw [he,mul_comm]
    exact (mul_le_mul_of_nonneg_left (totalMin_le P hs) (by unfold unitPower;positivity)).trans
      (le_add_of_nonneg_right (scaleBias_nonneg d s ha))
  have hd' : 0 < (d:ℝ) := by positivity
  have hz : cellDensity b n = 0 := by simp [cellDensity,Nat.eq_zero_of_not_pos hn]
  rw [hz,unitPower,Real.zero_rpow (by positivity : 1+s/(d:ℝ) ≠ 0),mul_zero]
  exact (truncCost_nonneg b Y s 1).trans (truncCost_le b Y hs 1)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {a : ℝ}

lemma weightPrim_critical (d : ℕ) (ha : 0 < a) :
    weightPrim d d a = Real.log a := by
  simp only [weightPrim,perWeight,sub_self,zero_sub,Real.rpow_neg_one,
    integral_inv_of_pos one_pos ha,div_one]

lemma weightPrim_zero (hd : 0 < d) (ha : 0 < a) :
    weightPrim 0 d a = (1-(a^d)⁻¹)/(d:ℝ) := by
  have hd' : 0 < (d:ℝ) := by positivity
  unfold weightPrim perWeight
  rw [Nat.cast_zero,zero_sub,integral_rpow (Or.inr ⟨by linarith,notMem_uIcc_of_lt one_pos ha⟩),
    sub_add_cancel,Real.one_rpow,Real.rpow_neg ha.le,Real.rpow_natCast]
  ring

theorem scaleBias_critical (hd : 0 < d) (ha : 0 < a) :
    scaleBias d d a = ((a^d)^2*Real.log (a^d)+a^d-(a^d)^2)/d := by
  have hd' : 0 < (d:ℝ) := by positivity
  rw [scaleBias,weightPrim_critical d ha,weightPrim_zero hd ha,unitPower,
    div_self hd'.ne',show (1:ℝ)+1=2 by norm_num,Real.rpow_two,Real.log_pow]
  have hp := pow_pos ha d
  field_simp
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T : ℝ}

def weightBand (d : ℕ) (s : ℝ) := ∫ t in Ioc (1/2:ℝ) 1, perWeight d s t

def heatCeiling (d : ℕ) (s : ℝ) := 2^d+(totalMin d s + 1)/weightBand d s

lemma weightBand_pos (d : ℕ) (s : ℝ) : 0 < weightBand d s := by
  have h : (0:ℝ) < 1/2 := by norm_num
  have h' : (1:ℝ)/2 < 1 := by norm_num
  rw [weightBand,← intervalIntegral.integral_of_le h'.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (interval_perWeight d s h one_pos)
    (fun _ ht => Real.rpow_pos_of_pos (h.trans ht.1) _) h'

lemma UnitCell.heat_one_lower (P : UnitCell d) (hs : 0 < s) (T : ℝ) :
    (heatSum P.basis P.motif 1 - 2^d) * weightBand d s ≤ P.trunc s T := by
  let F := nearCost P.basis P.motif s
  let I := Ioc (1/2:ℝ) 1
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hsub : I ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left hh.le
  have hi : IntegrableOn F (Ioc 0 1) := nearCost_int P.basis P.simple hs
  have hw : IntegrableOn (perWeight d s) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)).mp
      (interval_perWeight d s hh one_pos)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact nearCost_nonneg _ _ _ ht.1
  have hf : 0 ≤ ∫ t in Ioc 1 T, farCost P.basis P.motif s t :=
    setIntegral_nonneg measurableSet_Ioc fun _ h => farCost_nonneg _ _ _ (zero_lt_one.trans h.1)
  refine le_trans ?_ ((setIntegral_mono_set hi hp (Eventually.of_forall hsub)).trans
    (le_add_of_nonneg_right hf))
  rw [weightBand,← integral_const_mul]
  refine setIntegral_mono_on (hw.const_mul _) (hi.mono_set hsub) measurableSet_Ioc fun t ht => ?_
  have ht' := hh.trans ht.1
  have h₁ : (t^d)⁻¹ ≤ 2^d := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ ht' (by norm_num)]; simpa [one_div] using ht.1.le) _
  have h₂ := heatSum_anti P.basis P.motif ht' ht.2
  dsimp only [F,nearCost]
  rw [P.dens,one_mul,mul_comm (_-_) (perWeight _ _ _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub h₂ h₁) (by unfold perWeight;positivity)

theorem UnitCell.heat_one (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T)
    (h : P.trunc s T ≤ truncMin d s T + T⁻¹) :
    heatSum P.basis P.motif 1 ≤ heatCeiling d s := by
  rw [heatCeiling,← sub_le_iff_le_add',le_div_iff₀ (weightBand_pos d s)]
  exact (P.heat_one_lower hs T).trans (h.trans (add_le_add (truncMin_totalMin d hs T)
    (inv_le_one_of_one_le₀ ht)))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {u : ℝ}

lemma pointHeat_small (hu : 1 ≤ u) (x : Space d) :
    pointHeat u⁻¹ x ≤ u^d*pointHeat 1 x := by
  have hp := zero_lt_one.trans_le hu
  simp only [pointHeat,one_pow,inv_one,mul_one,one_mul,inv_pow,inv_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le d)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)

lemma heatSum_small (Y : Fin n → Space d) (hu : 1 ≤ u) :
    heatSum b Y u⁻¹ ≤ u^d*heatSum b Y 1 := by
  have hp := zero_lt_one.trans_le hu
  rw [heatSum,heatSum,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (covol_pos b).le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact hasSum_le (fun _ => pointHeat_small hu _) (pointHeat_summable L (inv_pos.mpr hp) _).hasSum
    ((pointHeat_summable L one_pos _).hasSum.mul_left _)

def massProbe (u : ℝ) (x : Space d) : ℝ := if ‖x‖ ≤ u then 1 else 0

lemma massProbe_nonneg (u : ℝ) (x : Space d) : 0 ≤ massProbe u x := by
  unfold massProbe
  split_ifs <;> norm_num

lemma pointHeat_ball (hu : 0 < u) (x : Space d) :
    massProbe u x ≤ Real.exp Real.pi*u^d*pointHeat u x := by
  unfold massProbe
  split_ifs with hx
  · have he : Real.pi*‖x‖^2*(u^2)⁻¹ ≤ Real.pi := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) Real.pi_pos.le
    rw [pointHeat,mul_assoc (Real.exp _),← mul_assoc (u^d),mul_inv_cancel₀ (by positivity),one_mul,
      ← Real.exp_add,Real.one_le_exp_iff]
    linarith
  exact mul_nonneg (by positivity) (pointHeat_nonneg hu _)

lemma modeHeat_ball (hu : 0 < u) (x : Space d) :
    massProbe u x ≤ Real.exp Real.pi*modeHeat u⁻¹ x := by
  unfold massProbe modeHeat
  split_ifs with hx
  · rw [← Real.exp_add,Real.one_le_exp_iff,inv_pow,← div_eq_mul_inv,← sub_eq_add_neg,sub_nonneg,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) Real.pi_pos.le
  positivity
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {u s T : ℝ}

def pairBall (Y : Fin n → Space d) (u : ℝ) :=
  (∑ i, ∑ j, ∑' z : L, massProbe u ((z:Space d)+(Y j-Y i)))/covol b

def spectralBall (Y : Fin n → Space d) (u : ℝ) :=
  ∑' w : reciprocal b, ‖cellMode b Y (w:Space d)‖^2 * massProbe u (w:Space d)

lemma pairBall_row (L : Submodule ℤ (Space d)) [DiscreteTopology L] (x : Space d) (hu : 0 < u) :
    Summable (fun z : L => massProbe u ((z:Space d)+x)) ∧
    (∑' z : L, massProbe u ((z:Space d)+x)) ≤
      Real.exp Real.pi*u^d*(∑' z : L, pointHeat u ((z:Space d)+x)) := by
  have h := (pointHeat_summable L hu x).hasSum.mul_left (Real.exp Real.pi*u^d)
  have hs : Summable (fun z : L => massProbe u ((z:Space d)+x)) :=
    .of_nonneg_of_le (fun _ => massProbe_nonneg _ _) (fun _ => pointHeat_ball hu _) h.summable
  exact ⟨hs,hasSum_le (fun _ => pointHeat_ball hu _) hs.hasSum h⟩

lemma pairBall_heat (Y : Fin n → Space d) (hu : 0 < u) :
    pairBall b Y u ≤ Real.exp Real.pi*u^d*heatSum b Y u := by
  rw [pairBall,heatSum,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (covol_pos b).le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (pairBall_row L (Y j-Y i) hu).2

lemma spectralBall_heat (Y : Fin n → Space d) (hu : 0 < u) :
    Summable (fun w : reciprocal b => ‖cellMode b Y (w:Space d)‖^2 * massProbe u (w:Space d)) ∧
    spectralBall b Y u ≤ Real.exp Real.pi*heatSum b Y u⁻¹ := by
  have h := (heat_modes b Y (inv_pos.mpr hu)).mul_left (Real.exp Real.pi)
  have he (w : reciprocal b) : ‖cellMode b Y (w:Space d)‖^2 * massProbe u (w:Space d) ≤
      Real.exp Real.pi*modeTerm b Y u⁻¹ w := by
    rw [modeTerm,mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (modeHeat_ball hu _) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (sq_nonneg _) (massProbe_nonneg _ _)) he h.summable
  exact ⟨hs,hasSum_le he hs.hasSum h⟩

theorem UnitCell.local_bounds (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T)
    (h : P.trunc s T ≤ truncMin d s T + T⁻¹) (hu : 1 ≤ u) :
    heatSum P.basis P.motif 1 ≤ heatCeiling d s ∧
    pairBall P.basis P.motif u ≤ Real.exp Real.pi*heatCeiling d s*u^d ∧
    spectralBall P.basis P.motif u ≤ Real.exp Real.pi*heatCeiling d s*u^d := by
  have hp := zero_lt_one.trans_le hu
  have h₁ := P.heat_one hs ht h
  refine ⟨h₁,(pairBall_heat P.basis P.motif hp).trans ?_,
    (spectralBall_heat P.basis P.motif hp).2.trans ?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((heatSum_anti P.basis P.motif one_pos hu).trans h₁)
        (Real.exp_pos _).le) (pow_nonneg hp.le _)
  rw [mul_assoc,mul_comm (heatCeiling d s)]
  exact mul_le_mul_of_nonneg_left ((heatSum_small P.basis P.motif hu).trans
    (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp.le _))) (Real.exp_pos _).le
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T : ℝ}

lemma totalMin_nonneg (d : ℕ) (hs : 0 < s) : 0 ≤ totalMin d s :=
  (truncMin_nonneg d s 1).trans (truncMin_totalMin d hs 1)

lemma heatCeiling_pos (d : ℕ) (hs : 0 < s) : 0 < heatCeiling d s := by
  have hw := weightBand_pos d s
  have hb := totalMin_nonneg d hs
  unfold heatCeiling
  positivity

theorem UnitCell.super_tail (P : UnitCell d) (hs : (d:ℝ) < s) (ht : 1 ≤ T)
    (h : P.trunc s T ≤ truncMin d s T + T⁻¹) :
    P.total s - P.trunc s T ≤ heatCeiling d s/(s-d)*T^(-(s-d)) := by
  have hp : 0 < s := (Nat.cast_nonneg d).trans_lt hs
  have ht' := zero_lt_one.trans_le ht
  have ha : (d:ℝ)-s-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt ha ht').const_mul (heatCeiling d s)
  have hh : (∫ t in Ioi T, farCost P.basis P.motif s t) ≤
      ∫ t in Ioi T, heatCeiling d s * t^((d:ℝ)-s-1) := by
    refine setIntegral_mono_on ((farCost_int P.basis P.motif hp).mono_set (Ioi_subset_Ioi ht))
      hi measurableSet_Ioi ?_
    intro t hmem
    have ht₁ : T < t := hmem
    have ht₂ := ht'.trans ht₁
    rw [farCost,perWeight,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht₂.le _)
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((heatSum_anti P.basis P.motif one_pos (ht.trans ht₁.le)).trans (P.heat_one hp ht h))
  rw [UnitCell.total,UnitCell.trunc,totalCost_tail P.basis P.motif hp ht,add_sub_cancel_left]
  rw [integral_const_mul,integral_Ioi_rpow_of_lt ha ht',sub_add_cancel] at hh
  refine hh.trans_eq ?_
  rw [show (d:ℝ)-s = -(s-d) by ring,neg_div_neg_eq]
  ring

theorem truncMin_super (hs : (d:ℝ) < s) (ht : 1 ≤ T) :
    0 ≤ totalMin d s - truncMin d s T ∧ totalMin d s - truncMin d s T ≤
      heatCeiling d s/(s-d)*T^(-(s-d)) := by
  have hp : 0 < s := (Nat.cast_nonneg d).trans_lt hs
  refine ⟨sub_nonneg.mpr (truncMin_totalMin d hp T),?_⟩
  by_contra! h
  let δ := totalMin d s - truncMin d s T - heatCeiling d s/(s-d)*T^(-(s-d))
  have hδ : 0 < δ := sub_pos.mpr h
  have ht' := zero_lt_one.trans_le ht
  have : Nonempty (UnitCell d) := ⟨cubeCell d⟩
  have he : ∃ P : UnitCell d, P.trunc s T < truncMin d s T + min δ T⁻¹ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨P,hP⟩ := he
  have hP₁ := hP.trans_le (add_le_add le_rfl (min_le_left _ _))
  have hP₂ := hP.trans_le (add_le_add le_rfl (min_le_right _ _))
  have hu := P.super_tail hs ht hP₂.le
  unfold δ at hP₁
  linarith only [hP₁,hu,totalMin_le P hp]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T : ℝ}

def perDefect (d : ℕ) (s t : ℝ) := totalMin d s - truncMin d s t

def UnitCell.cumulative (P : UnitCell d) (s u : ℝ) :=
  (∫ t in Ioc 0 1, nearCost P.basis P.motif s t) +
    ∫ t in (1:ℝ)..u, farCost P.basis P.motif s t

def UnitCell.moment (P : UnitCell d) (s T : ℝ) :=
  ∫ t in Ioc 1 T, t * farCost P.basis P.motif s t

lemma perDefect_nn (d : ℕ) (hs : 0 < s) (T : ℝ) : 0 ≤ perDefect d s T :=
  sub_nonneg.mpr (truncMin_totalMin d hs T)

lemma perDefect_le (d : ℕ) (s T : ℝ) : perDefect d s T ≤ totalMin d s :=
  sub_le_self _ (truncMin_nonneg d s T)

lemma perDefect_anti (d : ℕ) (hs : 0 < s) : Antitone (perDefect d s) :=
  fun _ _ h => sub_le_sub_left (truncMin_mono d hs h) _

lemma UnitCell.cumulative_eq (P : UnitCell d) (s : ℝ) (ht : 1 ≤ T) :
    P.cumulative s T = P.trunc s T := by
  rw [UnitCell.cumulative,intervalIntegral.integral_of_le ht]
  rfl

lemma UnitCell.cumulative_deriv (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T) :
    HasDerivAt (P.cumulative s) (farCost P.basis P.motif s T) T := by
  have hh := farCost_cont P.basis P.motif s
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (per_far_int P.basis P.motif hs T)
  have hp := zero_lt_one.trans_le ht
  exact (intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hh T hp)
    (hh.continuousAt (Ioi_mem_nhds hp))).const_add _
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T : ℝ}

theorem UnitCell.moment_eq (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T) :
    P.moment s T = T*P.trunc s T - P.trunc s 1 - ∫ t in Ioc 1 T, P.trunc s t := by
  have hv (x) (hx : x ∈ uIcc (1:ℝ) T) : HasDerivWithinAt (P.cumulative s)
      (farCost P.basis P.motif s x) (uIcc 1 T) x := by
    rw [uIcc_of_le ht] at hx
    exact (P.cumulative_deriv hs hx.1).hasDerivWithinAt
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mpr (per_far_int P.basis P.motif hs T)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun x : ℝ => x) (u' := fun _ => 1) (fun x _ => (hasDerivAt_id' x).hasDerivWithinAt)
    hv intervalIntegrable_const hi
  have hc : P.cumulative s =ᵐ[volume.restrict (Ioc 1 T)] P.trunc s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact P.cumulative_eq s ht'.1.le
  simp only [one_mul,intervalIntegral.integral_of_le ht] at he
  rw [P.cumulative_eq s ht,P.cumulative_eq s le_rfl,integral_congr_ae hc] at he
  exact he

lemma UnitCell.moment_le (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T) :
    P.moment s T ≤ T*P.trunc s T - (T-1)*totalMin d s +
      ∫ t in Ioc 1 T, perDefect d s t := by
  have hm : Monotone (P.trunc s) := fun _ _ h => truncCost_mono P.basis P.motif hs h
  have hn : Monotone (truncMin d s) := fun _ _ h => truncMin_mono d hs h
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hn.intervalIntegrable
  have he := setIntegral_mono_on hi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hm.intervalIntegrable)
    measurableSet_Ioc (fun t _ => truncMin_le P s t)
  have hc : IntegrableOn (fun _ => totalMin d s) (Ioc 1 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp intervalIntegrable_const
  rw [P.moment_eq hs ht]
  unfold perDefect
  rw [integral_sub hc hi,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht]
  have hp : 0 ≤ P.trunc s 1 := truncCost_nonneg _ _ _ _
  linarith only [hp,he]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {p M u T : ℝ} {f : ℝ → ℝ}

lemma per_scaled_bound (ht : 1 ≤ T) :
    T^p*f T ≤ M ↔ f T ≤ M*T^(-p) := by
  have h := zero_lt_one.trans_le ht
  rw [Real.rpow_neg h.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]

lemma per_power_int (hp : p < 1) (ht : 1 ≤ T) :
    IntegrableOn (fun t : ℝ => t^(-p)) (Ioc 1 T) ∧
    (∫ t in Ioc 1 T, t^(-p)) ≤ T^(1-p)/(1-p) := by
  have ha : -1 < -p := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t^(-p)) volume 1 T :=
    intervalIntegral.intervalIntegrable_rpow' ha
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le ht,integral_rpow (Or.inl ha),Real.one_rpow,
    show -p+1 = 1-p by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hp.le)

lemma per_envelope (hf : Antitone f) (hp : p < 1) (ht : 1 ≤ T) (hm : 0 ≤ M)
    (h : ∀ x ∈ Icc 1 T, x^p*f x ≤ M) :
    (∫ t in Ioc 1 T, f t) ≤ M * (T^(1-p)/(1-p)) := by
  obtain ⟨hi,he⟩ := per_power_int hp ht
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hf.intervalIntegrable
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hm)
  rw [← integral_const_mul]
  exact setIntegral_mono_on hh (hi.const_mul M) measurableSet_Ioc
    fun x hx => (per_scaled_bound (f := f) (p := p) hx.1.le).mp (h x (Ioc_subset_Icc_self hx))

lemma per_envelope_step {q K : ℝ} (hp' : p < 1) (hq : 0 ≤ q) (hk : 0 ≤ K)
    (hf : Antitone f) (ht : 1 ≤ T) (hm : 0 ≤ M) (h : ∀ x ∈ Icc 1 T, x^p*f x ≤ M)
    (hineq : T*f T ≤ q*(∫ t in Ioc 1 T, f t)+K) :
    T^p*f T ≤ q/(1-p)*M + K := by
  have hT := zero_lt_one.trans_le ht
  have h₁ : 1 ≤ T^(1-p) := Real.one_le_rpow ht (sub_nonneg.mpr hp'.le)
  have h₂ : T^(1-p)*T^p = T := by rw [← Real.rpow_add hT,sub_add_cancel,Real.rpow_one]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hT (1-p))
  rw [← mul_assoc,h₂]
  have hI := mul_le_mul_of_nonneg_left (per_envelope hf hp' ht hm h) hq
  have hK := le_mul_of_one_le_left hk h₁
  exact hineq.trans ((add_le_add hI hK).trans_eq (by ring))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {p M q K B T : ℝ} {f : ℝ → ℝ}

lemma per_scaled_sup (hp : 0 < p) (ht : 1 ≤ T)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ Icc 1 T, x^p*f x ≤ M) ∧
      ∀ V : ℝ, (∀ x ∈ Icc 1 T, x^p*f x ≤ V) → M ≤ V := by
  let S := Icc (1:ℝ) T
  have hm : 1 ∈ S := ⟨le_rfl,ht⟩
  have : Nonempty S := ⟨⟨1,hm⟩⟩
  let H (x : S) := (x:ℝ)^p*f x
  have hh : BddAbove (Set.range H) := by
    refine ⟨T^p*B,?_⟩
    rintro _ ⟨x,rfl⟩
    have hx := zero_lt_one.trans_le x.property.1
    exact mul_le_mul (Real.rpow_le_rpow hx.le x.property.2 hp.le) (hb x)
      (hn x) (Real.rpow_nonneg (hx.le.trans x.property.2) _)
  have hu (x) (hx : x ∈ S) : x^p*f x ≤ ⨆ y : S, H y := le_ciSup hh ⟨x,hx⟩
  refine ⟨⨆ y : S, H y,?_,hu,fun V hV => ciSup_le fun y => hV y y.property⟩
  exact (mul_nonneg (Real.rpow_nonneg zero_le_one _) (hn 1)).trans (hu 1 hm)

theorem per_decay (hq : 0 ≤ q) (hq' : q < 1) (hk : 0 ≤ K)
    (hf : Antitone f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ B)
    (hineq : ∀ T : ℝ, 2 ≤ T → T*f T ≤ q*(∫ t in Ioc 1 T, f t)+K) :
    ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T → f T ≤ C*T^(-p) := by
  let p := (1-q)/2
  have hp : 0 < p := by unfold p;linarith
  have hp' : p < 1 := by unfold p;linarith
  have hr : 0 ≤ q/(1-p) := div_nonneg hq (sub_nonneg.mpr hp'.le)
  have hr' : 0 < 1-q/(1-p) := by
    rw [sub_pos,div_lt_iff₀ (sub_pos.mpr hp')]
    unfold p
    linarith
  have hB := (hn 1).trans (hb 1)
  let D := K+(2:ℝ)^p*B+1
  have hD : 0 < D := by unfold D;positivity
  refine ⟨p,D/(1-q/(1-p)),hp,hp',div_pos hD hr',fun T ht => ?_⟩
  obtain ⟨M,hm,hu,hv⟩ := per_scaled_sup hp ht hn hb
  have he : M ≤ q/(1-p)*M+D := by
    apply hv
    intro x hx
    rcases le_total 2 x with h|h
    · have h₀ := per_envelope_step hp' hq hk hf hx.1 hm
        (fun u hu' => hu u ⟨hu'.1,hu'.2.trans hx.2⟩) (hineq x h)
      exact h₀.trans (add_le_add le_rfl (by unfold D; exact
        (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)))
    have hx' := zero_lt_one.trans_le hx.1
    have he' := mul_le_mul (Real.rpow_le_rpow hx'.le h hp.le) (hb x) (hn x)
      (Real.rpow_nonneg (by norm_num) p)
    refine he'.trans ?_
    unfold D
    linarith only [mul_nonneg hr hm,hk]
  exact (per_scaled_bound (f := f) (p := p) ht).mp ((hu T ⟨ht,le_rfl⟩).trans ((le_div_iff₀ hr').mpr
    (by linarith only [he])))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T A C : ℝ}

lemma UnitCell.moment_upper (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T)
    (he : P.trunc s T ≤ truncMin d s T + T⁻¹) :
    P.moment s T ≤ 1+totalMin d s-T*perDefect d s T+(∫ t in Ioc 1 T, perDefect d s t) := by
  have hp := zero_lt_one.trans_le ht
  have hh := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_add,mul_inv_cancel₀ hp.ne'] at hh
  refine (P.moment_le hs ht).trans ?_
  unfold perDefect
  linarith only [hh]

lemma UnitCell.gronwall (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T) (hc : 0 ≤ C)
    (he : P.trunc s T ≤ truncMin d s T + T⁻¹)
    (h : totalMin d s ≤ P.trunc s T + A/T + C/T*P.moment s T) :
    T*perDefect d s T ≤ C/(1+C)*(∫ t in Ioc 1 T, perDefect d s t) +
      (1+A+C*(1+totalMin d s))/(1+C) := by
  have hp := zero_lt_one.trans_le ht
  have hh := mul_le_mul_of_nonneg_left h hp.le
  have h₁ := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_add,mul_inv_cancel₀ hp.ne'] at h₁
  rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne',← mul_assoc T (C/T),mul_div_cancel₀ _ hp.ne'] at hh
  have h₂ := mul_le_mul_of_nonneg_left (P.moment_upper hs ht he) hc
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ (by positivity)]
  unfold perDefect at *
  linarith only [hh,h₁,h₂]

theorem per_rate (hs : 0 < s) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ T : ℝ, 2 ≤ T → ∃ P : UnitCell d, P.trunc s T ≤ truncMin d s T + T⁻¹ ∧
      totalMin d s ≤ P.trunc s T + A/T + C/T*P.moment s T) :
    ∃ p R : ℝ, 0 < p ∧ p < 1 ∧ 0 < R ∧ ∀ T : ℝ, 1 ≤ T → perDefect d s T ≤ R*T^(-p) := by
  have hq : C/(1+C) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have hb := totalMin_nonneg d hs
  have hk : 0 ≤ (1+A+C*(1+totalMin d s))/(1+C) := by positivity
  refine per_decay (by positivity) hq hk (perDefect_anti d hs)
    (perDefect_nn d hs) (perDefect_le d s) ?_
  intro T ht
  obtain ⟨P,hP,he⟩ := h T ht
  exact P.gronwall hs (by linarith) hc hP he
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p T A C R : ℝ}

lemma per_integral_rate (hs : 0 < s) (hp : p < 1) (hr : 0 < R)
    (h : ∀ x : ℝ, 1 ≤ x → perDefect d s x ≤ R*x^(-p)) (ht : 1 ≤ T) :
    (∫ t in Ioc 1 T, perDefect d s t) ≤ R*(T^(1-p)/(1-p)) :=
  per_envelope (perDefect_anti d hs) hp ht hr.le
    (fun x hx => (per_scaled_bound (f := perDefect d s) (p := p) hx.1).mpr (h x hx.1))

lemma UnitCell.moment_rate (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T)
    (he : P.trunc s T ≤ truncMin d s T + T⁻¹) (hp : p < 1) (hr : 0 < R)
    (h : ∀ x : ℝ, 1 ≤ x → perDefect d s x ≤ R*x^(-p)) :
    P.moment s T ≤ (1+totalMin d s+R/(1-p))*T^(1-p) := by
  have h₀ := zero_lt_one.trans_le ht
  have hb := totalMin_nonneg d hs
  have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ 1+totalMin d s)
    (Real.one_le_rpow ht (sub_nonneg.mpr hp.le))
  have h₂ := mul_nonneg h₀.le (perDefect_nn d hs T)
  have h₃ := per_integral_rate hs hp hr h ht
  refine (P.moment_upper hs ht he).trans ?_
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at h₃
  linarith only [h₁,h₂,h₃]

lemma UnitCell.budget_rate (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T)
    (he : P.trunc s T ≤ truncMin d s T + T⁻¹) (hp : p < 1) (hr : 0 < R)
    (h : ∀ x : ℝ, 1 ≤ x → perDefect d s x ≤ R*x^(-p)) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    P.trunc s T + A/T + C/T*P.moment s T ≤ totalMin d s +
      (1+A+C*(1+totalMin d s+R/(1-p)))*T^(-p) := by
  have h₀ := zero_lt_one.trans_le ht
  have h₁ := mul_le_mul_of_nonneg_left (P.moment_rate hs ht he hp hr h)
    (div_nonneg hc h₀.le)
  have h₂ : T⁻¹ ≤ T^(-p) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h₃ : C/T*((1+totalMin d s+R/(1-p))*T^(1-p)) =
      C*(1+totalMin d s+R/(1-p))*T^(-p) := by
    rw [Real.rpow_sub h₀,Real.rpow_one,Real.rpow_neg h₀.le]
    field_simp
  rw [h₃] at h₁
  rw [div_eq_mul_inv A]
  linarith only [he,truncMin_totalMin d hs T,h₁,h₂,mul_le_mul_of_nonneg_left h₂ ha]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s a r : ℝ}

def cubicGrid (L : Submodule ℤ (Space d)) (r : ℝ) :=
  ∃ B : OrthonormalBasis (Fin d) ℝ (Space d), ∀ x,
    x ∈ L ↔ ∀ i, ∃ k : ℤ, ⟪B i,x⟫ = r*(k:ℝ)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma cubicGrid.scale (h : cubicGrid L r) (ha : 0 < a) :
    cubicGrid (scaleGrid L ha) (a*r) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun x => ?_⟩
  change (a⁻¹ • x ∈ L) ↔ _
  rw [hB]
  refine forall_congr' fun i => exists_congr fun k => ?_
  rw [real_inner_smul_right,← div_eq_inv_mul,div_eq_iff ha.ne',mul_comm (r*_ : ℝ) a,mul_assoc a]

structure CubicSample (d : ℕ) where
  lattice : Submodule ℤ (Space d)
  [discrete : DiscreteTopology lattice]
  [full : IsZLattice ℝ lattice]
  idx : Type
  [fin : Fintype idx]
  basis : Basis idx ℤ lattice
  count : ℕ
  motif : Fin count → Space d
  simple : CellSimple lattice motif
  side : ℝ
  cubic : cubicGrid lattice side

attribute [instance] CubicSample.discrete CubicSample.full CubicSample.fin

def CubicSample.density (P : CubicSample d) := cellDensity P.basis P.count

def CubicSample.energy (P : CubicSample d) (s : ℝ) := totalCost P.basis P.motif s

def tangentCost (d : ℕ) (s r : ℝ) :=
  totalMin d s * (1+(1+s/(d:ℝ))*(r-1))

lemma tangentCost_le (d : ℕ) (hs : 0 < s) (hr : 0 ≤ r) :
    tangentCost d s r ≤ totalMin d s * unitPower d s r := by
  have he := one_add_mul_self_le_rpow_one_add (s := r-1) (by linarith)
    (show (1:ℝ) ≤ 1+s/d from le_add_of_nonneg_right (by positivity))
  rw [show 1+(r-1) = r by ring] at he
  exact mul_le_mul_of_nonneg_left he (totalMin_nonneg d hs)

lemma CubicSample.energy_lower (P : CubicSample d) (hd : 0 < d) (hs : 0 < s) :
    tangentCost d s P.density ≤ P.energy s :=
  (tangentCost_le d hs (div_nonneg (Nat.cast_nonneg P.count) (covol_pos P.basis).le)).trans
    (totalCost_lower P.basis P.simple hd hs)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B ε : ℝ}

lemma per_select_density {ρ D : Ω → ℝ} (hb : 0 < B) (he : 0 < ε)
    (hi : Integrable ρ μ) (hj : Integrable (fun x => (ρ x)^2) μ) (hk : Integrable D μ)
    (hn : ∀ x, 0 ≤ D x) (h₁ : 1/2 ≤ ∫ x, ρ x ∂μ)
    (h₂ : (∫ x, (ρ x)^2 ∂μ) ≤ B) (h₃ : (∫ x, D x ∂μ) ≤ ε) :
    ∃ x, 1/8 ≤ ρ x ∧ ρ x ≤ 8*B ∧ D x ≤ 64*B*ε := by
  by_contra! hh
  have h (x) : ρ x ≤ 1/8 + (ρ x)^2 / (8*B) + D x / (8*ε) := by
    have ha : 0 ≤ (ρ x)^2 / (8*B) := by positivity
    have hd := div_nonneg (hn x) (by positivity : 0 ≤ 8*ε)
    rcases le_total (ρ x) (1/8) with hx|hx
    · linarith
    rcases le_total (ρ x) (8*B) with hy|hy
    · have hz : 8*B ≤ D x/(8*ε) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hh x hx hy]
      linarith
    have hz : ρ x ≤ (ρ x)^2/(8*B) := by
      rw [le_div_iff₀ (by positivity),pow_two]
      exact mul_le_mul_of_nonneg_left hy (by linarith)
    linarith
  have h₄ := integrable_const (μ := μ) ((1:ℝ)/8)
  have h₅ := hj.div_const (8*B)
  have h₆ := hk.div_const (8*ε)
  have hg : (∫ x, ρ x ∂μ) ≤ ∫ x, 1/8 + (ρ x)^2 / (8*B) + D x / (8*ε) ∂μ :=
    integral_mono hi ((h₄.add h₅).add h₆) h
  have hl : Integrable (fun x => 1/8+(ρ x)^2/(8*B)) μ := h₄.add h₅
  have hsum := integral_add hl h₆
  rw [hsum,integral_add h₄ h₅,integral_const,
    probReal_univ,one_smul,integral_div,integral_div] at hg
  have hb' : (∫ x, (ρ x)^2 ∂μ)/(8*B) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he' : (∫ x, D x ∂μ)/(8*ε) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [h₁,hg,hb',he']
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s B ε : ℝ}

lemma per_tangent_int {ρ : Ω → ℝ} (d : ℕ) (s : ℝ) (hi : Integrable ρ μ) :
    Integrable (fun x => tangentCost d s (ρ x)) μ ∧
    (∫ x, tangentCost d s (ρ x) ∂μ) = tangentCost d s (∫ x, ρ x ∂μ) := by
  let A := 1+s/(d:ℝ)
  have h₁ := integrable_const (μ := μ) (1:ℝ)
  have h₂ : Integrable (fun x => ρ x-1) μ := hi.sub h₁
  have h₃ := h₂.const_mul A
  have h₄ : Integrable (fun x => 1+A*(ρ x-1)) μ := h₁.add h₃
  refine ⟨h₄.const_mul _,?_⟩
  unfold A at h₃
  unfold tangentCost
  rw [integral_const_mul,integral_add h₁ h₃,integral_const_mul,integral_sub hi h₁,
    integral_const,probReal_univ,one_smul]

theorem per_cut_select (Y : Ω → CubicSample d) (hd : 0 < d) (hs : 0 < s)
    (hb : 0 < B) (he : 0 < ε)
    (hi : Integrable (fun x => (Y x).density) μ)
    (hj : Integrable (fun x => (Y x).density^2) μ)
    (hk : Integrable (fun x => (Y x).energy s) μ)
    (h₁ : 1/2 ≤ ∫ x, (Y x).density ∂μ)
    (h₂ : (∫ x, (Y x).density^2 ∂μ) ≤ B)
    (h₃ : (∫ x, (Y x).energy s ∂μ) ≤ tangentCost d s (∫ x, (Y x).density ∂μ) + ε) :
    ∃ x, 1/8 ≤ (Y x).density ∧ (Y x).density ≤ 8*B ∧
      (Y x).energy s - totalMin d s * unitPower d s (Y x).density ≤ 64*B*ε := by
  obtain ⟨h₄,h₅⟩ := per_tangent_int d s hi
  let D (x : Ω) := (Y x).energy s - tangentCost d s (Y x).density
  have h₆ : Integrable D μ := hk.sub h₄
  have h₇ : ∀ x, 0 ≤ D x := fun x => sub_nonneg.mpr ((Y x).energy_lower hd hs)
  have h₈ : (∫ x, D x ∂μ) ≤ ε := by
    unfold D
    rw [integral_sub hk h₄,h₅]
    linarith only [h₃]
  obtain ⟨x,hx,hx',hx''⟩ := per_select_density hb he hi hj h₆ h₇ h₁ h₂ h₈
  refine ⟨x,hx,hx',?_⟩
  exact (sub_le_sub_left (tangentCost_le d hs (by linarith : 0 ≤ (Y x).density)) _).trans hx''
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s B ε T : ℝ}

def CubicNear (d : ℕ) (s B T ε : ℝ) :=
  ∃ (P : UnitCell d) (r : ℝ), cubicGrid P.lattice r ∧
    unitStretch d (1/8)*T ≤ r ∧ r ≤ 3*unitStretch d (8*B)*T ∧
    P.total s ≤ totalMin d s + 64*B*ε / unitPower d s (1/8)

lemma CubicSample.normalize (Y : CubicSample d) (hd : 0 < d) (hs : 0 < s)
    (hb : 0 < B) (he : 0 < ε) (ht : 0 < T) (hT : T ≤ Y.side) (hT' : Y.side ≤ 3*T)
    (hx : 1/8 ≤ Y.density) (hx' : Y.density ≤ 8*B)
    (hx'' : Y.energy s - totalMin d s * unitPower d s Y.density ≤ 64*B*ε) :
    CubicNear d s B T ε := by
  have hY : 0 < Y.density := by linarith
  let a := unitStretch d Y.density
  have h₁ : unitStretch d (1/8) ≤ a :=
    Real.rpow_le_rpow (by norm_num) hx (by positivity)
  have h₂ : a ≤ unitStretch d (8*B) := Real.rpow_le_rpow hY.le hx' (by positivity)
  have ha : 0 < a := by unfold a unitStretch;positivity
  have hp : a^d = cellDensity Y.basis Y.count := unitStretch_pow hd hY
  let P := unitRescale Y.basis Y.simple ha hp
  refine ⟨P,a*Y.side,Y.cubic.scale ha,mul_le_mul h₁ hT ht.le ha.le,?_,?_⟩
  · have hu : 0 ≤ unitStretch d (8*B) := by unfold unitStretch;positivity
    exact (mul_le_mul h₂ hT' (ht.le.trans hT) hu).trans_eq (by ring)
  have hreal : Y.energy s = unitPower d s Y.density*P.total s + scaleBias d s a :=
    totalCost_scale Y.basis Y.simple hd hs ha hp
  have hsmall : 0 < unitPower d s (1/8) := by unfold unitPower;positivity
  have hmono : unitPower d s (1/8) ≤ unitPower d s Y.density :=
    Real.rpow_le_rpow (by norm_num) hx (by positivity)
  have hu : P.total s - totalMin d s ≤ 64*B*ε/unitPower d s Y.density := by
    rw [le_div_iff₀ (hsmall.trans_le hmono)]
    linarith only [hreal,hx'',scaleBias_nonneg d s ha]
  rw [← sub_le_iff_le_add']
  exact hu.trans (div_le_div_of_nonneg_left (by positivity) hsmall hmono)

theorem per_cubic_near {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → CubicSample d) (hd : 0 < d) (hs : 0 < s)
    (hb : 0 < B) (he : 0 < ε) (ht : 0 < T)
    (hT : ∀ x, T ≤ (Y x).side ∧ (Y x).side ≤ 3*T)
    (hi : Integrable (fun x => (Y x).density) μ)
    (hj : Integrable (fun x => (Y x).density^2) μ)
    (hk : Integrable (fun x => (Y x).energy s) μ)
    (h₁ : 1/2 ≤ ∫ x, (Y x).density ∂μ)
    (h₂ : (∫ x, (Y x).density^2 ∂μ) ≤ B)
    (h₃ : (∫ x, (Y x).energy s ∂μ) ≤ tangentCost d s (∫ x, (Y x).density ∂μ) + ε) :
    CubicNear d s B T ε := by
  obtain ⟨x,hx,hx',hx''⟩ := per_cut_select Y hd hs hb he hi hj hk h₁ h₂ h₃
  exact (Y x).normalize hd hs hb he ht (hT x).1 (hT x).2 hx hx' hx''
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {u : ℝ}

def pairMeasure (Y : Fin n → Space d) : Measure (Space d) :=
  ENNReal.ofReal (covol b)⁻¹ • Measure.sum (fun i => Measure.sum (fun j =>
    Measure.sum fun z : L => Measure.dirac ((z:Space d)+(Y j-Y i))))

lemma pairMeasure_int (Y : Fin n → Space d) {f : Space d → ℝ}
    (hs : ∀ i j, Summable fun z : L => f ((z:Space d)+(Y j-Y i))) :
    Integrable f (pairMeasure b Y) ∧
    (∫ x, f x ∂pairMeasure b Y) =
      (∑ i, ∑ j, ∑' z : L, f ((z:Space d)+(Y j-Y i)))/covol b := by
  let R (i j : Fin n) := Measure.sum fun z : L => Measure.dirac ((z:Space d)+(Y j-Y i))
  have h₁ (i j) : Integrable f (R i j) := by
    refine integrable_sum_measure (fun _ => integrable_dirac (by simp)) ?_
    simp only [integral_dirac]
    exact (hs i j).norm
  have h₂ (i) : Integrable f (Measure.sum (R i)) :=
    integrable_sum_measure (h₁ i) (hasSum_fintype _).summable
  have h₃ : Integrable f (Measure.sum fun i => Measure.sum (R i)) :=
    integrable_sum_measure h₂ (hasSum_fintype _).summable
  refine ⟨h₃.smul_measure ENNReal.ofReal_ne_top,?_⟩
  change (∫ x, f x ∂(ENNReal.ofReal (covol b)⁻¹ •
    Measure.sum fun i => Measure.sum (R i))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (covol_pos b).le),
    smul_eq_mul,integral_sum_measure h₃,tsum_fintype,mul_comm,← div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_measure (h₂ i),tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_measure (h₁ i j)]
  simp only [integral_dirac]

theorem heatSum_integral (Y : Fin n → Space d) (hu : 0 < u) :
    Integrable (pointHeat u) (pairMeasure b Y) ∧
    (∫ x, pointHeat u x ∂pairMeasure b Y) = heatSum b Y u :=
  pairMeasure_int b Y fun i j => pointHeat_summable L hu (Y j-Y i)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {u : ℝ}

lemma pair_mass (Y : Fin n → Space d) {S : Set (Space d)} (hs : MeasurableSet S)
    {N : Fin n → Fin n → ℝ} (h : ∀ i j, HasSum (fun z : L =>
      S.indicator (fun _ => (1:ℝ)) ((z:Space d)+(Y j-Y i))) (N i j)) :
    pairMeasure b Y S = ENNReal.ofReal ((∑ i, ∑ j, N i j)/covol b) := by
  obtain ⟨hi,he⟩ := pairMeasure_int b Y (f := S.indicator (fun _ => (1:ℝ)))
    (fun i j => (h i j).summable)
  have hu := (integrable_indicator_iff hs).mp hi
  have hv : pairMeasure b Y S < ⊤ := by simpa using hu
  have hh (i j) := (h i j).tsum_eq
  simp_rw [hh] at he
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_one,measureReal_def] at he
  rw [← he,ENNReal.ofReal_toReal hv.ne]

theorem pair_closedBall (Y : Fin n → Space d) (hu : 0 < u) :
    pairMeasure b Y (Metric.closedBall 0 u) = ENNReal.ofReal (pairBall b Y u) := by
  unfold pairBall
  refine pair_mass b Y measurableSet_closedBall ?_
  intro i j
  have he : (Metric.closedBall (0:Space d) u).indicator (fun _ => (1:ℝ)) = massProbe u := by
    ext x
    simp [Set.indicator,Metric.mem_closedBall,massProbe]
  rw [he]
  exact (pairBall_row L (Y j-Y i) hu).1.hasSum

theorem pair_origin {Y : Fin n → Space d} (hy : CellSimple L Y) :
    pairMeasure b Y {0} = ENNReal.ofReal (cellDensity b n) := by
  classical
  have hh (i j : Fin n) : HasSum (fun z : L =>
      ({0} : Set (Space d)).indicator (fun _ => (1:ℝ)) ((z:Space d)+(Y j-Y i)))
      (if j=i then 1 else 0) := by
    refine (hasSum_ite_eq (0:L) (if j=i then (1:ℝ) else 0)).congr_fun ?_
    intro z
    by_cases he : (z:Space d)+(Y j-Y i) = 0
    · obtain ⟨rfl,rfl⟩ := hy i j z he
      simp
    rw [Set.indicator_of_notMem (show (z:Space d)+(Y j-Y i) ∉ ({0}:Set (Space d)) from he)]
    by_cases hz : z = 0
    · have hj : j ≠ i := by
        rintro rfl
        simp [hz] at he
      simp [hz,hj]
    simp [hz]
  simpa [cellDensity] using pair_mass b Y (measurableSet_singleton 0) hh
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t u : ℝ}

def rawDefect (Y : Fin n → Space d) (t : ℝ) := heatSum b Y t - cellDensity b n ^ 2

def scaledDefect (Y : Fin n → Space d) (t : ℝ) := t^d * rawDefect b Y t

def massDefect (Y : Fin n → Space d) (t : ℝ) := ∫ u in (0:ℝ)..t, scaledDefect b Y u

def avgDefect (Y : Fin n → Space d) (t : ℝ) := (t^(d+1))⁻¹ * massDefect b Y t

lemma rawDefect_pos (Y : Fin n → Space d) (ht : 0 < t) : 0 ≤ rawDefect b Y t :=
  sub_nonneg.mpr (heatSum_floor b Y ht)

lemma scaledDefect_pos (Y : Fin n → Space d) (ht : 0 < t) : 0 ≤ scaledDefect b Y t :=
  mul_nonneg (pow_nonneg ht.le d) (rawDefect_pos b Y ht)

lemma scaledDefect_cont (Y : Fin n → Space d) : ContinuousOn (scaledDefect b Y) (Ioi 0) :=
  (continuousOn_id.pow d).mul ((heatSum_cont b Y).sub continuousOn_const)

lemma scaledDefect_one (Y : Fin n → Space d) (ht : 0 < t) (h : t ≤ 1) :
    scaledDefect b Y t ≤ heatSum b Y 1 := by
  have hh := heatSum_small b Y ((one_le_inv₀ ht).mpr h)
  rw [inv_inv,inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos ht d),mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (pow_nonneg ht.le d)).trans hh

lemma scaledDefect_int (Y : Fin n → Space d) (ht : 0 < t) :
    IntervalIntegrable (scaledDefect b Y) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hm : IntegrableOn (fun _ => heatSum b Y 1) (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  have h₁ : IntegrableOn (scaledDefect b Y) (Ioc 0 1) := by
    refine Integrable.mono' hm
      (((scaledDefect_cont b Y).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (scaledDefect_pos b Y hx.1)]
    exact scaledDefect_one b Y hx.1 hx.2
  rcases le_total t 1 with h|h
  · exact h₁.mono_set (Ioc_subset_Ioc_right h)
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one h]
  have hc : ContinuousOn (scaledDefect b Y) (Icc 1 t) :=
    (scaledDefect_cont b Y).mono fun _ hx => zero_lt_one.trans_le hx.1
  exact h₁.union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

lemma massDefect_deriv (Y : Fin n → Space d) (ht : 0 < t) :
    HasDerivAt (massDefect b Y) (scaledDefect b Y t) t := by
  have hc := scaledDefect_cont b Y
  exact intervalIntegral.integral_hasDerivAt_right (scaledDefect_int b Y ht)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc t ht)
    (hc.continuousAt (Ioi_mem_nhds ht))

lemma massDefect_nn (Y : Fin n → Space d) (ht : 0 < t) :
    0 ≤ massDefect b Y t := by
  rw [massDefect,intervalIntegral.integral_of_le ht.le]
  exact setIntegral_nonneg measurableSet_Ioc fun _ h => scaledDefect_pos b Y h.1

lemma massDefect_one (Y : Fin n → Space d) :
    massDefect b Y 1 ≤ heatSum b Y 1 := by
  rw [massDefect,intervalIntegral.integral_of_le zero_le_one]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (scaledDefect_int b Y one_pos)
  have hh : IntegrableOn (fun _ => heatSum b Y 1) (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  refine le_trans (setIntegral_mono_on hi hh measurableSet_Ioc
    (fun _ hx => scaledDefect_one b Y hx.1 hx.2)) ?_
  simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t u : ℝ}

lemma avgDefect_cont (Y : Fin n → Space d) : ContinuousOn (avgDefect b Y) (Ioi 0) := by
  have hm : ContinuousOn (massDefect b Y) (Ioi 0) :=
    fun _ ht => (massDefect_deriv b Y ht).continuousAt.continuousWithinAt
  exact ((continuousOn_id.pow _).inv₀ fun _ ht => pow_ne_zero _ (ne_of_gt ht)).mul hm

def avgIntegrand (Y : Fin n → Space d) (t u : ℝ) := u^d * rawDefect b Y (t*u)

lemma avg_repr (Y : Fin n → Space d) (ht : 0 < t) :
    IntegrableOn (avgIntegrand b Y t) (Ioc 0 1) ∧
    (∫ u in Ioc 0 1, avgIntegrand b Y t u) = avgDefect b Y t := by
  have he : avgIntegrand b Y t = fun u => (t^d)⁻¹*scaledDefect b Y (t*u) := by
    ext u
    rw [avgIntegrand,scaledDefect,mul_pow,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_pos ht d).ne']
    simp
  rw [he]
  constructor
  · have hi : IntervalIntegrable (fun u => scaledDefect b Y (t*u)) volume 0 1 := by
      simpa only [zero_div,div_self ht.ne'] using
        (scaledDefect_int b Y ht).comp_mul_left (c := t)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul _
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (scaledDefect b Y) ht.ne',smul_eq_mul,
    mul_zero,mul_one,avgDefect,massDefect,pow_succ,mul_inv,mul_assoc]

lemma avgDefect_anti (Y : Fin n → Space d) (hu : 0 < u) (ht : u ≤ t) :
    avgDefect b Y t ≤ avgDefect b Y u := by
  obtain ⟨hi,he⟩ := avg_repr b Y (hu.trans_le ht)
  obtain ⟨hj,hf⟩ := avg_repr b Y hu
  rw [← he,← hf]
  refine setIntegral_mono_on hi hj measurableSet_Ioc fun x hx => ?_
  have hp : 0 < x := hx.1
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (heatSum_anti b Y (mul_pos hu hp) (mul_le_mul_of_nonneg_right ht hp.le)) le_rfl) (pow_nonneg hp.le d)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s t T : ℝ}

def avgMoment (Y : Fin n → Space d) (s T : ℝ) :=
  ∫ t in Ioc 1 T, t^((d:ℝ)-s)*avgDefect b Y t

lemma avgMoment_int (Y : Fin n → Space d) (s T : ℝ) :
    IntegrableOn (fun t => t^((d:ℝ)-s)*avgDefect b Y t) (Ioc 1 T) := by
  have hh : ContinuousOn (fun t => t^((d:ℝ)-s)*avgDefect b Y t) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht => .inl (ne_of_gt ht)).mul (avgDefect_cont b Y)
  exact (hh.mono (fun _ hx => zero_lt_one.trans_le hx.1)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

omit [Fintype ι] in
lemma avgMoment_eq (Y : Fin n → Space d) (s T : ℝ) :
    avgMoment b Y s T = ∫ t in Ioc 1 T, t^(-s-1)*massDefect b Y t := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := zero_lt_one.trans ht.1
  rw [avgDefect,← mul_assoc,← Real.rpow_natCast t (d+1),← Real.rpow_neg ht'.le,
    ← Real.rpow_add ht']
  congr 2
  push_cast
  ring

omit [Fintype ι] in
lemma rawMoment_eq (Y : Fin n → Space d) (s T : ℝ) :
    (∫ t in Ioc 1 T, t^(-s)*scaledDefect b Y t) =
      ∫ t in Ioc 1 T, t*farCost b Y s t := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := zero_lt_one.trans ht.1
  rw [scaledDefect,rawDefect,farCost,perWeight,← mul_assoc,← mul_assoc,
    ← Real.rpow_natCast t d,← Real.rpow_add ht',mul_comm t,← Real.rpow_add_one ht'.ne']
  congr 2
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s T : ℝ}

theorem avg_integral_identity (Y : Fin n → Space d) (s : ℝ) (ht : 1 ≤ T) :
    s*avgMoment b Y s T = massDefect b Y 1 - T^(-s)*massDefect b Y T +
      ∫ t in Ioc 1 T, t*farCost b Y s t := by
  have hu (x) (hx : x ∈ uIcc (1:ℝ) T) : HasDerivWithinAt (fun z : ℝ => z^(-s))
      (-s*x^(-s-1)) (uIcc 1 T) x := by
    rw [uIcc_of_le ht] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hx.1).ne')).hasDerivWithinAt
  have hv (x) (hx : x ∈ uIcc (1:ℝ) T) : HasDerivWithinAt (massDefect b Y)
      (scaledDefect b Y x) (uIcc 1 T) x := by
    rw [uIcc_of_le ht] at hx
    exact (massDefect_deriv b Y (zero_lt_one.trans_le hx.1)).hasDerivWithinAt
  have hi : IntervalIntegrable (fun x : ℝ => x^(-s-1)) volume 1 T :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt one_pos
      (zero_lt_one.trans_le ht)))
  have hj : IntervalIntegrable (scaledDefect b Y) volume 1 T :=
    (scaledDefect_int b Y one_pos).symm.trans (scaledDefect_int b Y (zero_lt_one.trans_le ht))
  have hk : IntervalIntegrable (fun x : ℝ => -s*x^(-s-1)) volume 1 T := hi.const_mul _
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu hv hk hj
  simp only [intervalIntegral.integral_of_le ht,Real.one_rpow,one_mul,mul_assoc (-s)] at he
  rw [integral_const_mul,← avgMoment_eq,rawMoment_eq] at he
  linarith

lemma UnitCell.avg_bound (P : UnitCell d) (hs : 0 < s) (ht : 1 ≤ T) :
    avgMoment P.basis P.motif s T ≤
      (heatSum P.basis P.motif 1 + P.moment s T)/s := by
  have hp := zero_lt_one.trans_le ht
  rw [le_div_iff₀ hs,mul_comm,avg_integral_identity P.basis P.motif s ht]
  exact add_le_add ((sub_le_self _ (mul_nonneg (Real.rpow_nonneg hp.le _)
    (massDefect_nn P.basis P.motif hp))).trans (massDefect_one P.basis P.motif)) le_rfl
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s T : ℝ}

lemma avgDefect_nn (Y : Fin n → Space d) {t : ℝ} (ht : 0 < t) :
    0 ≤ avgDefect b Y t := mul_nonneg (by positivity) (massDefect_nn b Y ht)

lemma avg_endpoint (Y : Fin n → Space d) (hs : s ≤ d) (ht : 2 ≤ T) :
    T^((d:ℝ)-s)*avgDefect b Y T ≤
      (2*(2:ℝ)^((d:ℝ)-s))/T*avgMoment b Y s T := by
  let F (t : ℝ) := t^((d:ℝ)-s)*avgDefect b Y t
  let c := (T/2)^((d:ℝ)-s)*avgDefect b Y T
  have hp : 0 < T := by linarith
  have ha : 1 ≤ T/2 := by linarith
  have hb : T/2 ≤ T := by linarith
  have hi : IntegrableOn F (Ioc 1 T) := avgMoment_int b Y s T
  have hh : Ioc (T/2) T ⊆ Ioc 1 T := Ioc_subset_Ioc_left ha
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 1 T)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := zero_lt_one.trans hx.1
    exact mul_nonneg (Real.rpow_nonneg hx'.le _) (avgDefect_nn b Y hx')
  have hl : (∫ _ in Ioc (T/2) T, c) ≤ avgMoment b Y s T := by
    have hc : IntegrableOn (fun _ => c) (Ioc (T/2) T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp intervalIntegrable_const
    refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall hh))
    refine setIntegral_mono_on hc (hi.mono_set hh) measurableSet_Ioc fun x hx => ?_
    have hx' := (half_pos hp).trans hx.1
    exact mul_le_mul (Real.rpow_le_rpow (half_pos hp).le hx.1.le (sub_nonneg.mpr hs))
      (avgDefect_anti b Y hx' hx.2) (avgDefect_nn b Y hp) (Real.rpow_nonneg hx'.le _)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hb,show T-T/2 = T/2 by ring] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  unfold c
  rw [Real.div_rpow hp.le (by norm_num)]
  exact le_of_eq (by field_simp)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Classical
variable {n : ℕ} {t : ℝ}

def polyMode (Y : Fin n → Space d) (t : ℝ) (w : reciprocal b) :=
  if w = 0 then 0 else ‖cellMode b Y (w:Space d)‖^2 * ((1+t*‖(w:Space d)‖)^(d+1))⁻¹

def polyDefect (Y : Fin n → Space d) (t : ℝ) := ∑' w : reciprocal b, polyMode b Y t w

def residualMode (Y : Fin n → Space d) (t : ℝ) (w : reciprocal b) :=
  if w = 0 then 0 else modeTerm b Y t w

lemma residualMode_sum (Y : Fin n → Space d) (ht : 0 < t) :
    HasSum (residualMode b Y t) (rawDefect b Y t) := by
  classical
  refine ((heat_modes b Y ht).sub (hasSum_ite_eq (0:reciprocal b) (cellDensity b n^2))).congr_fun ?_
  intro w
  by_cases hw : w = 0
  · subst w
    simp [residualMode,mode_zero]
  simp [residualMode,hw]

lemma polyMode_nn (Y : Fin n → Space d) (ht : 0 < t) (w : reciprocal b) :
    0 ≤ polyMode b Y t w := by
  unfold polyMode
  split_ifs <;> positivity

lemma residualMode_nn (Y : Fin n → Space d) (t : ℝ) (w : reciprocal b) :
    0 ≤ residualMode b Y t w := by
  unfold residualMode
  split_ifs
  · exact le_rfl
  exact modeTerm_nonneg b Y _ _

lemma residualMode_cont (Y : Fin n → Space d) (w : reciprocal b) :
    Continuous (fun t : ℝ => residualMode b Y t w) := by
  by_cases hw : w = 0
  · simp [residualMode,hw]
    exact continuous_const
  simp only [residualMode,if_neg hw,modeTerm,modeHeat]
  fun_prop
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t : ℝ}

lemma mode_avg_ball (x : Space d) (ht : 0 < t) :
    ((1+t*‖x‖)^(d+1))⁻¹ ≤ Real.exp Real.pi * ((d:ℝ)+1) *
      ∫ u in Ioc (0:ℝ) 1, u^d*modeHeat (t*u) x := by
  let a := (1+t*‖x‖)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hc : Continuous (fun u : ℝ => u^d*modeHeat (t*u) x) := by unfold modeHeat;fun_prop
  have hi : IntegrableOn (fun u : ℝ => u^d*modeHeat (t*u) x) (Ioc 0 1) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun u : ℝ => Real.exp (-Real.pi)*u^d) (Ioc 0 a) :=
    (continuous_const.mul (continuous_id.pow d)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun u => u^d*modeHeat (t*u) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (pow_nonneg hu.1.le d) (Real.exp_pos _).le
  have hsub : Ioc 0 a ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ha'
  have hl : (∫ u in Ioc 0 a, Real.exp (-Real.pi)*u^d) ≤
      ∫ u in Ioc (0:ℝ) 1, u^d*modeHeat (t*u) x := by
    refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall hsub))
    refine setIntegral_mono_on hj (hi.mono_set hsub) measurableSet_Ioc fun u hu => ?_
    have hu' : 0 < u := hu.1
    have he : t*‖x‖*u ≤ 1 := by
      have hz := mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 1+t*‖x‖)
      rw [show (1+t*‖x‖)*a = 1 from mul_inv_cancel₀ (by positivity)] at hz
      linarith
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu'.le d)
    rw [modeHeat,Real.exp_le_exp,neg_le_neg_iff,
      show Real.pi*‖x‖^2*(t*u)^2 = Real.pi*(t*‖x‖*u)^2 by ring]
    exact mul_le_of_le_one_right Real.pi_pos.le (pow_le_one₀ (by positivity) he)
  rw [integral_const_mul,← intervalIntegral.integral_of_le ha.le,integral_pow,
    zero_pow (by omega : d+1 ≠ 0),sub_zero] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [Real.exp_neg,show ((1+t*‖x‖)^(d+1))⁻¹ = a^(d+1) from (inv_pow _ _).symm]
  exact le_of_eq (by field_simp)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {t : ℝ}

def oneMode (Y : Fin n → Space d) (t : ℝ) (w : reciprocal b) (u : ℝ) :=
  u^d*residualMode b Y (t*u) w

lemma oneMode_int (Y : Fin n → Space d) (t : ℝ) (w : reciprocal b) :
    IntegrableOn (oneMode b Y t w) (Ioc 0 1) := by
  have hc : Continuous (oneMode b Y t w) :=
    (continuous_id.pow d).mul ((residualMode_cont b Y w).comp (continuous_const.mul continuous_id))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma polyMode_le (Y : Fin n → Space d) (ht : 0 < t) (w : reciprocal b) :
    polyMode b Y t w ≤ Real.exp Real.pi * ((d:ℝ)+1) *
      ∫ u in Ioc 0 1, oneMode b Y t w u := by
  by_cases hw : w = 0
  · simp [polyMode,oneMode,residualMode,hw]
  have he : oneMode b Y t w = fun u =>
      ‖cellMode b Y (w:Space d)‖^2*(u^d*modeHeat (t*u) (w:Space d)) := by
    ext u
    rw [oneMode,residualMode,if_neg hw,modeTerm,mul_left_comm]
  rw [polyMode,if_neg hw,he,integral_const_mul,mul_left_comm (Real.exp _*_)]
  exact mul_le_mul_of_nonneg_left (mode_avg_ball _ ht) (sq_nonneg _)

lemma sum_oneMode (Y : Fin n → Space d) (ht : 0 < t) (S : Finset (reciprocal b)) :
    (∑ w ∈ S, ∫ u in Ioc 0 1, oneMode b Y t w u) ≤ avgDefect b Y t := by
  obtain ⟨hi,he⟩ := avg_repr b Y ht
  have hh (w) (_ : w ∈ S) := (oneMode_int b Y t w).integrable
  rw [← he,← integral_finsetSum S hh]
  refine setIntegral_mono_on (integrable_finsetSum _ hh) hi measurableSet_Ioc fun x hx => ?_
  have hx' : 0 < x := hx.1
  have hm := residualMode_sum b Y (mul_pos ht hx')
  simp only [oneMode,avgIntegrand,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx'.le d)
  rw [← hm.tsum_eq]
  exact hm.summable.sum_le_tsum _ fun w _ => residualMode_nn b Y _ w

theorem polyDefect_le (Y : Fin n → Space d) (ht : 0 < t) :
    Summable (polyMode b Y t) ∧ polyDefect b Y t ≤
      Real.exp Real.pi * ((d:ℝ)+1)*avgDefect b Y t := by
  have h (S : Finset (reciprocal b)) : (∑ w ∈ S, polyMode b Y t w) ≤
      Real.exp Real.pi * ((d:ℝ)+1)*avgDefect b Y t := by
    refine (Finset.sum_le_sum (fun w _ => polyMode_le b Y ht w)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_oneMode b Y ht S) (by positivity)
  exact ⟨summable_of_sum_le (polyMode_nn b Y ht) h,Real.tsum_le_of_sum_le (polyMode_nn b Y ht) h⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s T : ℝ}

def polyMoment (Y : Fin n → Space d) (s T : ℝ) :=
  ∫ t in Ioc 1 T, t^((d:ℝ)-s)*polyDefect b Y t

lemma polyMode_anti (Y : Fin n → Space d) {u t : ℝ} (hu : 0 < u) (ht : u ≤ t)
    (w : reciprocal b) : polyMode b Y t w ≤ polyMode b Y u w := by
  unfold polyMode
  split_ifs
  · exact le_rfl
  have hp := hu.trans_le ht
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (d+1))) (sq_nonneg _)

lemma polyMoment_int (Y : Fin n → Space d) (s T : ℝ) :
    IntegrableOn (fun t => t^((d:ℝ)-s)*polyDefect b Y t) (Ioc 1 T) := by
  have hh : ContinuousOn (polyDefect b Y) (Icc 1 T) := by
    refine continuousOn_tsum (f := fun w : reciprocal b => fun t => polyMode b Y t w)
      (fun w => ?_) (polyDefect_le b Y one_pos).1 ?_
    · unfold polyMode
      split_ifs
      · exact continuousOn_const
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro x hx
      have hx' := zero_lt_one.trans_le hx.1
      positivity
    intro w x hx
    have hx' := zero_lt_one.trans_le hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg (polyMode_nn b Y hx' w)]
    exact polyMode_anti b Y one_pos hx.1 _
  have hw : ContinuousOn (fun x => x^((d:ℝ)-s)) (Icc (1:ℝ) T) :=
    continuousOn_id.rpow_const fun _ hx => .inl (zero_lt_one.trans_le hx.1).ne'
  exact (hw.mul hh).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma polyMoment_avg (Y : Fin n → Space d) (s T : ℝ) :
    polyMoment b Y s T ≤ Real.exp Real.pi*((d:ℝ)+1)*avgMoment b Y s T := by
  rw [polyMoment,avgMoment,← integral_const_mul]
  refine setIntegral_mono_on (polyMoment_int b Y s T) ((avgMoment_int b Y s T).const_mul _)
    measurableSet_Ioc fun x hx => ?_
  have hx' := zero_lt_one.trans hx.1
  rw [mul_left_comm (Real.exp Real.pi*_)]
  exact mul_le_mul_of_nonneg_left (polyDefect_le b Y hx').2 (Real.rpow_nonneg hx'.le _)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T : ℝ}

def polyFactor (d : ℕ) (s : ℝ) :=
  Real.exp Real.pi*((d:ℝ)+1) * (1+2*(2:ℝ)^((d:ℝ)-s))/s

def UnitCell.polyPenalty (P : UnitCell d) (s T : ℝ) :=
  polyMoment P.basis P.motif s T / T + T^((d:ℝ)-s)*polyDefect P.basis P.motif T

lemma polyFactor_pos (d : ℕ) (hs : 0 < s) : 0 < polyFactor d s := by
  unfold polyFactor
  positivity

theorem UnitCell.penalty_bound (P : UnitCell d) (hs : 0 < s) (hu : s ≤ d)
    (ht : 2 ≤ T) :
    P.polyPenalty s T ≤ polyFactor d s / T * (heatSum P.basis P.motif 1 + P.moment s T) := by
  let K := Real.exp Real.pi*((d:ℝ)+1)
  let H := 2*(2:ℝ)^((d:ℝ)-s)
  let V := avgMoment P.basis P.motif s T
  have hp : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  have hk : 0 < K := by unfold K;positivity
  have hh : 0 < H := by unfold H;positivity
  have he : T^((d:ℝ)-s)*polyDefect P.basis P.motif T ≤ K*(H/T*V) := by
    refine le_trans (mul_le_mul_of_nonneg_left (polyDefect_le P.basis P.motif hp).2
      (Real.rpow_nonneg hp.le ((d:ℝ)-s))) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (avg_endpoint P.basis P.motif hu ht) hk.le
  have h₁ : P.polyPenalty s T ≤ K*V/T + K*(H/T*V) :=
    add_le_add (div_le_div_of_nonneg_right (polyMoment_avg _ _ _ _) hp.le) he
  have h₂ := mul_le_mul_of_nonneg_left (P.avg_bound hs ht') (by positivity : 0 ≤ K*(1+H)/T)
  change _ ≤ K*(1+H)/s/T*(heatSum P.basis P.motif 1 + P.moment s T)
  refine h₁.trans ?_
  change K*(1+H)/T * V ≤ _ at h₂
  exact le_trans (le_of_eq (by ring : K*V/T + K*(H/T*V) = K*(1+H)/T*V))
    (h₂.trans_eq (by ring))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T B ε : ℝ}

structure CubicLaw (d : ℕ) (s T B : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  Y : Ω → CubicSample d
  sides : ∀ x, T ≤ (Y x).side ∧ (Y x).side ≤ 3*T
  i₁ : Integrable (fun x => (Y x).density) μ
  i₂ : Integrable (fun x => (Y x).density^2) μ
  ie : Integrable (fun x => (Y x).energy s) μ
  m₁ : 1/2 ≤ ∫ x, (Y x).density ∂μ
  m₂ : (∫ x, (Y x).density^2 ∂μ) ≤ B

attribute [instance] CubicLaw.space CubicLaw.prob

def CubicLaw.mean (W : CubicLaw d s T B) := ∫ x, (W.Y x).density ∂W.μ

def CubicLaw.cost (W : CubicLaw d s T B) := ∫ x, (W.Y x).energy s ∂W.μ

lemma CubicLaw.lower (W : CubicLaw d s T B) (hd : 0 < d) (hs : 0 < s) :
    tangentCost d s W.mean ≤ W.cost := by
  obtain ⟨hi,he⟩ := per_tangent_int d s W.i₁
  rw [CubicLaw.mean,← he]
  exact integral_mono hi W.ie fun x => (W.Y x).energy_lower hd hs

lemma CubicLaw.lower_one (W : CubicLaw d s T B) (hd : 0 < d) (hs : 0 < s)
    (hm : W.mean = 1) : totalMin d s ≤ W.cost := by
  simpa [hm,tangentCost] using W.lower hd hs

lemma CubicLaw.select (W : CubicLaw d s T B) (hd : 0 < d) (hs : 0 < s) (hb : 0 < B)
    (he : 0 < ε) (ht : 0 < T) (h : W.cost ≤ tangentCost d s W.mean + ε) :
    CubicNear d s B T ε :=
  per_cubic_near W.Y hd hs hb he ht W.sides W.i₁ W.i₂ W.ie W.m₁ W.m₂ h

def SubcriticalCut (d : ℕ) (s A C B : ℝ) :=
  ∀ T : ℝ, 2 ≤ T → ∀ P : UnitCell d, P.trunc s T ≤ truncMin d s T + T⁻¹ →
    ∃ W : CubicLaw d s T B, W.mean = 1 ∧ W.cost ≤ P.trunc s T + A/T + C*P.polyPenalty s T
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s A B C : ℝ}

lemma SubcriticalCut.reduced (h : SubcriticalCut d s A C B) (hs : 0 < s)
    (hu : s ≤ d) (hc : 0 ≤ C) {T : ℝ} (ht : 2 ≤ T) :
    ∃ (P : UnitCell d) (W : CubicLaw d s T B), W.mean = 1 ∧
      P.trunc s T ≤ truncMin d s T + T⁻¹ ∧
      W.cost ≤ P.trunc s T + (A+C*polyFactor d s*heatCeiling d s)/T +
        C*polyFactor d s/T*P.moment s T := by
  have hp : 0 < T := by linarith
  obtain ⟨P,hP⟩ := truncMin_approx d s hp
  obtain ⟨W,hw,hw'⟩ := h T ht P hP.le
  refine ⟨P,W,hw,hP.le,hw'.trans ?_⟩
  have h₁ := P.heat_one hs (by linarith : 1 ≤ T) hP.le
  have h₂ := polyFactor_pos d hs
  have h₃ := mul_le_mul_of_nonneg_left ((P.penalty_bound hs hu ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ (le_refl (P.moment s T))) (by positivity))) hc
  exact le_trans (add_le_add le_rfl h₃) (le_of_eq (by ring))

def PerTruncation (d : ℕ) (s : ℝ) :=
  ∃ p C B : ℝ, 0 < p ∧ 0 < C ∧ 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
    (0 ≤ perDefect d s T ∧ perDefect d s T ≤ C*T^(-p)) ∧ CubicNear d s B T (C*T^(-p))

theorem SubcriticalCut.rate (h : SubcriticalCut d s A C B) (hd : 0 < d) (hs : 0 < s)
    (hu : s ≤ d) (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : 0 < B) :
    PerTruncation d s := by
  let A' := A+C*polyFactor d s*heatCeiling d s
  let C' := C*polyFactor d s
  have h₁ := heatCeiling_pos d hs
  have h₂ := polyFactor_pos d hs
  have ha' : 0 ≤ A' := by unfold A';positivity
  have hc' : 0 ≤ C' := by unfold C';positivity
  have hl : ∀ T : ℝ, 2 ≤ T → ∃ P : UnitCell d, P.trunc s T ≤ truncMin d s T + T⁻¹ ∧
      totalMin d s ≤ P.trunc s T + A'/T + C'/T*P.moment s T := by
    intro T ht
    obtain ⟨P,W,hw,hP,hW⟩ := h.reduced hs hu hc ht
    exact ⟨P,hP,(W.lower_one hd hs hw).trans hW⟩
  obtain ⟨p,R,hp,hp',hr,he⟩ := per_rate hs ha' hc' hl
  let D := 1+A'+C'*(1+totalMin d s+R/(1-p))
  have hz := totalMin_nonneg d hs
  have hv := sub_pos.mpr hp'
  have hD : 0 < D := by unfold D;positivity
  refine ⟨p,max R D,B,hp,lt_max_of_lt_left hr,hb,fun T ht => ?_⟩
  have hT : 0 < T := by linarith
  have hT' : 1 ≤ T := by linarith
  have hm := Real.rpow_pos_of_pos hT (-p)
  refine ⟨⟨perDefect_nn d hs T,(he T hT').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le)⟩,?_⟩
  obtain ⟨P,W,hw,hP,hW⟩ := h.reduced hs hu hc ht
  apply W.select hd hs hb (by positivity) hT
  have hh : tangentCost d s W.mean = totalMin d s := by simp [hw,tangentCost]
  rw [hh]
  exact hW.trans ((P.budget_rate hs hT' hP hp' hr he ha' hc').trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le)))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p B T U ε : ℝ}

lemma CubicNear.enlarge (h : CubicNear d s B U (ε*U^(-p))) (hd : 0 < d)
    (hb : 0 < B) (he : 0 < ε) (hp : 0 < p) (ht : 1 ≤ T) (hu : T ≤ U)
    {M : ℝ} (hm : 1 ≤ M) (hmu : U ≤ M*T) :
    CubicNear d s (B*M^d) T (ε*T^(-p)) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hm' := zero_lt_one.trans_le hm
  have ht' := zero_lt_one.trans_le ht
  have hu' := ht'.trans_le hu
  obtain ⟨P,r,hr,h₁,h₂,h₃⟩ := h
  have hs₁ : 0 < unitStretch d (1/8) := by unfold unitStretch;positivity
  have hs₂ : 0 < unitStretch d (8*B) := by unfold unitStretch;positivity
  refine ⟨P,r,hr,(mul_le_mul_of_nonneg_left hu hs₁.le).trans h₁,h₂.trans ?_,h₃.trans ?_⟩
  · have hscale : unitStretch d (8*(B*M^d)) = unitStretch d (8*B)*M := by
      rw [unitStretch,← mul_assoc,Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul hm'.le,one_div,mul_inv_cancel₀ hd'.ne',Real.rpow_one,unitStretch,one_div]
    rw [hscale]
    exact (mul_le_mul_of_nonneg_left hmu (by positivity : 0 ≤ 3*unitStretch d (8*B))).trans_eq
      (by ring)
  have hh : B ≤ B*M^d := le_mul_of_one_le_right hb.le (one_le_pow₀ hm)
  have hx : U^(-p) ≤ T^(-p) := by
    rw [Real.rpow_neg hu'.le,Real.rpow_neg ht'.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow ht'.le hu hp.le)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by unfold unitPower;positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left hx he.le) (by positivity) (by positivity)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p B T A C M : ℝ}

def SupercriticalCut (d : ℕ) (s p A C B M : ℝ) :=
  ∀ T : ℝ, M ≤ T → ∃ W : CubicLaw d s T B,
    1-C/T ≤ W.mean ∧ W.cost ≤ truncMin d s T + A*T^(-p)

lemma super_aux (hs : 0 < s) (hp' : p ≤ 1) (hc : 0 ≤ C)
    (ht : 1 ≤ T) (W : CubicLaw d s T B)
    (hm : 1-C/T ≤ W.mean) (hw : W.cost ≤ truncMin d s T + A*T^(-p)) :
    W.cost ≤ tangentCost d s W.mean +
      (A+totalMin d s*((1+s/d)*C))*T^(-p) := by
  have hT := zero_lt_one.trans_le ht
  have hb := totalMin_nonneg d hs
  have h₁ : T⁻¹ ≤ T^(-p) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h₂ : -(C*T^(-p)) ≤ W.mean-1 := by
    rw [div_eq_mul_inv] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left h₁ hc]
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 1+s/d)) hb
  unfold tangentCost
  linarith only [truncMin_totalMin d hs T,hw,h₃]

theorem SupercriticalCut.rate (h : SupercriticalCut d s p A C B M)
    (hd : 0 < d) (hs : (d:ℝ) < s) (hp : 0 < p) (hp' : p ≤ 1) (hp'' : p ≤ s-d)
    (ha : 0 < A) (hc : 0 ≤ C) (hb : 0 < B) (hm : 2 ≤ M) :
    PerTruncation d s := by
  have hs' : 0 < s := (Nat.cast_nonneg d).trans_lt hs
  have hh := heatCeiling_pos d hs'
  have hv := totalMin_nonneg d hs'
  have hm' : 1 ≤ M := by linarith
  have hm₀ := zero_lt_one.trans_le hm'
  let R := max (heatCeiling d s/(s-d)) (A+totalMin d s*((1+s/d)*C))
  have hr : 0 < R := lt_max_of_lt_right (add_pos_of_pos_of_nonneg ha (by positivity))
  refine ⟨p,R,B*M^d,hp,hr,by positivity,fun T ht => ?_⟩
  have ht' : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  refine ⟨⟨perDefect_nn d hs' T,(truncMin_super hs ht').2.trans ?_⟩,?_⟩
  · exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le ht' (neg_le_neg hp'')) (by positivity) hr.le
  let U := max M T
  have hu : M ≤ U := le_max_left _ _
  have hut : T ≤ U := le_max_right _ _
  have hU : U ≤ M*T := max_le (le_mul_of_one_le_right hm₀.le ht')
    (le_mul_of_one_le_left ht₀.le hm')
  obtain ⟨W,h₁,h₂⟩ := h U hu
  have hu₀ := ht₀.trans_le hut
  have hw := super_aux hs' hp' hc (ht'.trans hut) W h₁ h₂
  have he : W.cost ≤ tangentCost d s W.mean + R*U^(-p) :=
    hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact (W.select hd hs' hb (by positivity) hu₀ he).enlarge hd hb hr hp ht' hut hm' hU
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T B : ℝ}

def CubicSample.near (P : CubicSample d) (t : ℝ) :=
  heatSum P.basis P.motif t-P.density*(t^d)⁻¹

def CubicSample.far (P : CubicSample d) (t : ℝ) :=
  rawDefect P.basis P.motif t

def CubicLaw.near (W : CubicLaw d s T B) (t : ℝ) :=
  ∫ x, (W.Y x).near t ∂W.μ

def CubicLaw.far (W : CubicLaw d s T B) (t : ℝ) :=
  ∫ x, (W.Y x).far t ∂W.μ

def CubicLaw.nearField (W : CubicLaw d s T B) (x : W.Ω) (t : ℝ) :=
  perWeight d s t*(W.Y x).near t

def CubicLaw.farField (W : CubicLaw d s T B) (x : W.Ω) (t : ℝ) :=
  perWeight d s t*(W.Y x).far t

structure CubicLaw.Regular (W : CubicLaw d s T B) : Prop where
  near : AEStronglyMeasurable (Function.uncurry W.nearField)
    (W.μ.prod (volume.restrict (Ioc 0 1)))
  far : AEStronglyMeasurable (Function.uncurry W.farField)
    (W.μ.prod (volume.restrict (Ioi 1)))

lemma CubicLaw.integrable (W : CubicLaw d s T B) (hs : 0 < s) (hw : W.Regular) :
    Integrable (Function.uncurry W.nearField) (W.μ.prod (volume.restrict (Ioc 0 1))) ∧
    Integrable (Function.uncurry W.farField) (W.μ.prod (volume.restrict (Ioi 1))) := by
  have hi (x) : IntegrableOn (W.nearField x) (Ioc 0 1) :=
    nearCost_int (W.Y x).basis (W.Y x).simple hs
  have hj (x) : IntegrableOn (W.farField x) (Ioi 1) :=
    farCost_int (W.Y x).basis (W.Y x).motif hs
  have he (x) : (∫ t in Ioc 0 1, ‖W.nearField x t‖) +
      (∫ t in Ioi 1, ‖W.farField x t‖) = (W.Y x).energy s := by
    change _ = (∫ t in Ioc 0 1, W.nearField x t) + ∫ t in Ioi 1, W.farField x t
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.norm_of_nonneg (nearCost_nonneg (W.Y x).basis (W.Y x).motif s ht.1)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.norm_of_nonneg (farCost_nonneg (W.Y x).basis (W.Y x).motif s (zero_lt_one.trans ht))
  constructor
  · refine (integrable_prod_iff hw.near).mpr ⟨Eventually.of_forall hi,?_⟩
    refine W.ie.mono' hw.near.norm.integral_prod_right' ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),← he x]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => norm_nonneg _))
  refine (integrable_prod_iff hw.far).mpr ⟨Eventually.of_forall hj,?_⟩
  refine W.ie.mono' hw.far.norm.integral_prod_right' ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),← he x]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => norm_nonneg _))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s T B : ℝ}

lemma CubicLaw.split (W : CubicLaw d s T B) (hs : 0 < s) (hw : W.Regular)
    (ht : 1 ≤ T) :
    IntegrableOn (fun t => perWeight d s t*W.near t) (Ioc 0 1) ∧
    IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1) ∧
    W.cost = (∫ t in Ioc 0 1, perWeight d s t*W.near t) +
      (∫ t in Ioc 1 T, perWeight d s t*W.far t) +
      ∫ t in Ioi T, perWeight d s t*W.far t := by
  obtain ⟨hi,hj⟩ := W.integrable hs hw
  have h₁ (t : ℝ) : (∫ x, W.nearField x t ∂W.μ) = perWeight d s t*W.near t :=
    integral_const_mul _ _
  have h₂ (t : ℝ) : (∫ x, W.farField x t ∂W.μ) = perWeight d s t*W.far t :=
    integral_const_mul _ _
  have hu : IntegrableOn (fun t => perWeight d s t*W.near t) (Ioc 0 1) :=
    hi.integral_prod_right.congr (Eventually.of_forall h₁)
  have hv : IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1) :=
    hj.integral_prod_right.congr (Eventually.of_forall h₂)
  refine ⟨hu,hv,?_⟩
  have hd : Disjoint (Ioc 1 T) (Ioi T) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  change (∫ x, (∫ t in Ioc 0 1, W.nearField x t) + (∫ t in Ioi 1, W.farField x t) ∂W.μ) = _
  have ha : Integrable (fun x => ∫ t in Ioc 0 1, W.nearField x t) W.μ := hi.integral_prod_left
  have hb : Integrable (fun x => ∫ t in Ioi 1, W.farField x t) W.μ := hj.integral_prod_left
  rw [integral_add ha hb,integral_integral_swap (f := W.nearField) hi,
    integral_integral_swap (f := W.farField) hj]
  simp_rw [h₁,h₂]
  rw [← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union hd measurableSet_Ioi
    (hv.mono_set Ioc_subset_Ioi_self) (hv.mono_set (Ioi_subset_Ioi ht)),add_assoc]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s c T C B : ℝ}

def shortLoss (d : ℕ) (s c t : ℝ) :=
  perWeight d s t * (t*Real.exp (-c*(t^2)⁻¹))

def shortConstant (d : ℕ) (s c : ℝ) := ∫ t in Ioc 0 1, shortLoss d s c t

lemma shortLoss_int (hs : 0 < s) (hc : (s ≤ d ∧ c = 0) ∨ 0 < c) :
    IntegrableOn (shortLoss d s c) (Ioc 0 1) := by
  have hh : ContinuousOn (shortLoss d s c) (Ioi 0) := by
    refine (perWeight_cont d s).mul (continuousOn_id.mul (ContinuousOn.rexp ?_))
    exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun _ ht => pow_ne_zero _ (ne_of_gt ht))
  have hm : AEStronglyMeasurable (shortLoss d s c) (volume.restrict (Ioc 0 1)) :=
    (hh.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  rcases hc with ⟨hu,rfl⟩|hc
  · have ht : IntegrableOn (fun _ => (1:ℝ)) (Ioc (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
    refine Integrable.mono' ht hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hx
    have hp : 0 < t := hx.1
    simp only [shortLoss,perWeight,neg_zero,zero_mul,Real.exp_zero,mul_one,
      ← Real.rpow_add_one hp.ne',sub_add_cancel,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_one hp.le hx.2 (sub_nonneg.mpr hu)
  refine Integrable.mono' ((pulseFactor_int 0 hs hc).mono_set Ioc_subset_Ioi_self) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hx
  have hp : 0 < t := hx.1
  simp only [shortLoss,perWeight,pulseFactor,pow_zero,inv_one,one_mul,mul_one,
    Nat.cast_zero,zero_sub,← mul_assoc,← Real.rpow_add_one hp.ne',sub_add_cancel]
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hp hx.2
    (by linarith [Nat.cast_nonneg (α := ℝ) d])) (Real.exp_pos _).le

lemma shortConstant_nn (d : ℕ) (s c : ℝ) : 0 ≤ shortConstant d s c := by
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  have hp : 0 < t := ht.1
  unfold shortLoss perWeight
  positivity

def NearEstimate (P : UnitCell d) (W : CubicLaw d s T B) (C c : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → W.near t ≤
    heatSum P.basis P.motif t - (t^d)⁻¹ + C*(t/T)*Real.exp (-c*(t^2)⁻¹)

lemma NearEstimate.integral {P : UnitCell d} {W : CubicLaw d s T B} (h : NearEstimate P W C c)
    (hs : 0 < s) (hc : (s ≤ d ∧ c = 0) ∨ 0 < c)
    (hi : IntegrableOn (fun t => perWeight d s t*W.near t) (Ioc 0 1)) :
    (∫ t in Ioc 0 1, perWeight d s t*W.near t) ≤
      (∫ t in Ioc 0 1, nearCost P.basis P.motif s t) + C*shortConstant d s c/T := by
  have h₁ := nearCost_int P.basis P.simple hs
  have h₂ := (shortLoss_int hs hc).const_mul (C/T)
  rw [shortConstant,← div_mul_eq_mul_div,← integral_const_mul,← integral_add h₁ h₂]
  refine setIntegral_mono_on hi (h₁.add h₂) measurableSet_Ioc fun t ht => ?_
  have hp : 0 < t := ht.1
  refine le_trans (mul_le_mul_of_nonneg_left (h t hp ht.2)
    (by unfold perWeight;positivity : 0 ≤ perWeight d s t)) ?_
  rw [nearCost,P.dens,one_mul,shortLoss]
  exact le_of_eq (by ring)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s c T C B : ℝ}

def MidEstimate (P : UnitCell d) (W : CubicLaw d s T B) (C : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → t ≤ T → W.far t ≤
    rawDefect P.basis P.motif t + C*(t/T)*polyDefect P.basis P.motif t

def LongEstimate (P : UnitCell d) (W : CubicLaw d s T B) (C c : ℝ) :=
  ∀ t : ℝ, T ≤ t → W.far t ≤ C*Real.exp (-c*(t/T)^2)*polyDefect P.basis P.motif T

lemma MidEstimate.integral {P : UnitCell d} {W : CubicLaw d s T B} (h : MidEstimate P W C)
    (hs : 0 < s) (hi : IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1)) :
    (∫ t in Ioc 1 T, perWeight d s t*W.far t) ≤
      (∫ t in Ioc 1 T, farCost P.basis P.motif s t) + C/T*polyMoment P.basis P.motif s T := by
  have h₁ := per_far_int P.basis P.motif hs T
  have h₂ := (polyMoment_int P.basis P.motif s T).const_mul (C/T)
  rw [polyMoment,← integral_const_mul,← integral_add h₁ h₂]
  refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (h₁.add h₂) measurableSet_Ioc
    fun t ht => ?_
  have hp := zero_lt_one.trans ht.1
  refine le_trans (mul_le_mul_of_nonneg_left (h t ht.1.le ht.2)
    (by unfold perWeight;positivity : 0 ≤ perWeight d s t)) ?_
  rw [farCost,rawDefect,perWeight,Real.rpow_sub_one hp.ne']
  exact le_of_eq (by field_simp)

def longConstant (d : ℕ) (s c : ℝ) := ∫ t in Ioi 1, perWeight d s t*Real.exp (-c*t^2)

lemma longConstant_nn (d : ℕ) (s c : ℝ) : 0 ≤ longConstant d s c := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have hp := zero_lt_one.trans (show 1 < t from ht)
  unfold perWeight
  positivity

lemma period_long_scale (d : ℕ) (s c : ℝ) (ht : 0 < T) :
    (∫ t in Ioi T, perWeight d s t*Real.exp (-c*(t/T)^2)) =
      T^((d:ℝ)-s)*longConstant d s c := by
  let F (t : ℝ) := perWeight d s t*Real.exp (-c*(t/T)^2)
  have he : (fun x => F (T*x)) =ᵐ[volume.restrict (Ioi 1)] fun x =>
      T^((d:ℝ)-s-1)*(perWeight d s x*Real.exp (-c*x^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp := zero_lt_one.trans (show 1 < x from hx)
    dsimp only [F,perWeight]
    rw [Real.mul_rpow ht.le hp.le,mul_div_cancel_left₀ _ ht.ne',mul_assoc]
  have hh := integral_comp_mul_left_Ioi' F 1 ht
  rw [mul_one,integral_congr_ae he,smul_eq_mul,integral_const_mul,
    ← mul_assoc,mul_comm T,← Real.rpow_add_one ht.ne',sub_add_cancel] at hh
  exact hh.symm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {n : ℕ} {s c T C B : ℝ}

lemma period_long_scaled_int (d : ℕ) (hs : 0 < s) (hc : 0 < c) (ht : 1 ≤ T) :
    IntegrableOn (fun t => perWeight d s t*Real.exp (-c*(t/T)^2)) (Ioi T) := by
  have hp := zero_lt_one.trans_le ht
  refine ((modeFactor_int d hs (by positivity : 0 < c/T^2)).mono_set (Ioi_subset_Ioi ht)).congr ?_
  filter_upwards with t
  rw [div_pow]
  congr 2
  ring

lemma LongEstimate.integral {P : UnitCell d} {W : CubicLaw d s T B} (h : LongEstimate P W C c)
    (hs : 0 < s) (hc : 0 < c) (ht : 1 ≤ T)
    (hi : IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1)) :
    (∫ t in Ioi T, perWeight d s t*W.far t) ≤
      C*longConstant d s c*(T^((d:ℝ)-s)*polyDefect P.basis P.motif T) := by
  have hp := zero_lt_one.trans_le ht
  have hu := (period_long_scaled_int d hs hc ht).const_mul (C*polyDefect P.basis P.motif T)
  refine le_trans (setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi ht)) hu
    measurableSet_Ioi ?_) ?_
  · intro t ht'
    have h₁ : T < t := ht'
    have h₂ := hp.trans h₁
    refine le_trans (mul_le_mul_of_nonneg_left (h t h₁.le)
      (by unfold perWeight;positivity : 0 ≤ perWeight d s t)) ?_
    exact le_of_eq (by ring)
  rw [integral_const_mul,period_long_scale d s c hp]
  exact le_of_eq (by ring)

lemma polyMoment_nn (Y : Fin n → Space d) (s T : ℝ) :
    0 ≤ polyMoment b Y s T := by
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  have hp := zero_lt_one.trans ht.1
  exact mul_nonneg (Real.rpow_nonneg hp.le _) (tsum_nonneg (polyMode_nn b Y hp))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s c T A C B : ℝ}

lemma CubicLaw.subcritical_bound (W : CubicLaw d s T B) (P : UnitCell d)
    (hs : 0 < s) (hu : s ≤ d) (hc : 0 < c) (ht : 1 ≤ T)
    (hC : 0 ≤ C) (hw : W.Regular) (h₁ : NearEstimate P W A 0)
    (h₂ : MidEstimate P W C) (h₃ : LongEstimate P W C c) :
    W.cost ≤ P.trunc s T + A*shortConstant d s 0/T +
      (C+C*longConstant d s c)*P.polyPenalty s T := by
  obtain ⟨hi,hj,he⟩ := W.split hs hw ht
  have hp := zero_lt_one.trans_le ht
  have hx := h₁.integral hs (.inl ⟨hu,rfl⟩) hi
  have hy := h₂.integral hs hj
  have hz := h₃.integral hs hc ht hj
  have hm := polyMoment_nn P.basis P.motif s T
  have hn : 0 ≤ polyDefect P.basis P.motif T := tsum_nonneg (polyMode_nn _ _ hp)
  have hk := longConstant_nn d s c
  rw [he,UnitCell.trunc,truncCost,UnitCell.polyPenalty]
  refine (add_le_add (add_le_add hx hy) hz).trans ?_
  have hh : 0 ≤ C*longConstant d s c*(polyMoment P.basis P.motif s T/T) := by positivity
  have hl : 0 ≤ C*(T^((d:ℝ)-s)*polyDefect P.basis P.motif T) := by positivity
  refine le_trans (le_add_of_nonneg_right (add_nonneg hh hl)) ?_
  exact le_of_eq (by ring)

def SpectralInput (d : ℕ) (s A C c B : ℝ) :=
  ∀ T : ℝ, 2 ≤ T → ∀ P : UnitCell d, P.trunc s T ≤ truncMin d s T + T⁻¹ →
    ∃ W : CubicLaw d s T B, W.Regular ∧ W.mean = 1 ∧ NearEstimate P W A 0 ∧
      MidEstimate P W C ∧ LongEstimate P W C c

theorem SpectralInput.rate (h : SpectralInput d s A C c B) (hd : 0 < d) (hs : 0 < s)
    (hu : s ≤ d) (ha : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 < c) (hb : 0 < B) :
    PerTruncation d s := by
  have hl := longConstant_nn d s c
  have hm := shortConstant_nn d s 0
  have h' : SubcriticalCut d s (A*shortConstant d s 0) (C+C*longConstant d s c) B := by
    intro T ht P hP
    obtain ⟨W,hw,hW,h₁,h₂,h₃⟩ := h T ht P hP
    exact ⟨W,hW,W.subcritical_bound P hs hu hc (by linarith) hC hw h₁ h₂ h₃⟩
  exact h'.rate hd hs hu (by positivity) (by positivity) hb
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p T C B : ℝ}

def HyperEstimate (P : UnitCell d) (W : CubicLaw d s T B) (C : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → t ≤ T → W.far t ≤ rawDefect P.basis P.motif t + C*(t/T)

lemma hyper_loss (d : ℕ) (s : ℝ) (hp : p ≤ 1)
    (ht : 1 ≤ T) {t : ℝ} (h : t ∈ Ioc 1 T) :
    perWeight d s t*(t/T) ≤ T^(-p)*t^((d:ℝ)-s+p-1) := by
  have ht' := zero_lt_one.trans_le ht
  have hh := zero_lt_one.trans h.1
  have hx : t/T ≤ (t/T)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hh ht')
      ((div_le_one ht').mpr h.2) hp
  refine (mul_le_mul_of_nonneg_left hx (by unfold perWeight;positivity :
    0 ≤ perWeight d s t)).trans_eq ?_
  rw [perWeight,Real.div_rpow hh.le ht'.le,Real.rpow_neg ht'.le,
    ← mul_div_assoc,← Real.rpow_add hh,show (d:ℝ)-s-1+p = d-s+p-1 by ring,div_eq_inv_mul]

lemma HyperEstimate.integral {P : UnitCell d} {W : CubicLaw d s T B} (h : HyperEstimate P W C)
    (hs : (d:ℝ) < s) (hp : p ≤ 1) (hp' : p < s-d) (hc : 0 ≤ C) (ht : 1 ≤ T)
    (hi : IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1)) :
    (∫ t in Ioc 1 T, perWeight d s t*W.far t) ≤
      (∫ t in Ioc 1 T, farCost P.basis P.motif s t) + C/(s-d-p)*T^(-p) := by
  have hs' := (Nat.cast_nonneg d).trans_lt hs
  have ht' := zero_lt_one.trans_le ht
  have ha : (d:ℝ)-s+p-1 < -1 := by linarith
  have h₁ := per_far_int P.basis P.motif hs' T
  have h₂ := (integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul (C*T^(-p))
  let G (t : ℝ) := C*T^(-p)*t^((d:ℝ)-s+p-1)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := zero_lt_one.trans (show 1 < t from ht)
    unfold G
    positivity
  have he : (∫ t in Ioc 1 T, G t) ≤ C/(s-d-p)*T^(-p) := by
    refine le_trans (setIntegral_mono_set h₂ hn (Eventually.of_forall Ioc_subset_Ioi_self)) ?_
    rw [integral_const_mul,integral_Ioi_rpow_of_lt ha one_pos,sub_add_cancel,Real.one_rpow,
      show (d:ℝ)-s+p = -(s-d-p) by ring,neg_div_neg_eq]
    exact le_of_eq (by ring)
  have hj : IntegrableOn G (Ioc 1 T) := h₂.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← integral_add h₁ hj]
  refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (h₁.add hj) measurableSet_Ioc
    fun t hx => ?_
  have hh := zero_lt_one.trans hx.1
  refine le_trans (mul_le_mul_of_nonneg_left (h t hx.1.le hx.2)
    (by unfold perWeight;positivity : 0 ≤ perWeight d s t)) ?_
  rw [mul_add,farCost,rawDefect]
  refine add_le_add le_rfl ?_
  unfold G
  rw [mul_left_comm,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hyper_loss d s hp ht hx) hc
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p T C B : ℝ}

def CubicLaw.Decays (W : CubicLaw d s T B) :=
  ∀ t : ℝ, T ≤ t → W.far t ≤ W.far T

lemma CubicLaw.decays (W : CubicLaw d s T B) (ht : 0 < T)
    (hi : Integrable (fun x => (W.Y x).far T) W.μ) : W.Decays := by
  intro t h
  have hm (x) : (W.Y x).far t ≤ (W.Y x).far T :=
    sub_le_sub (heatSum_anti (W.Y x).basis (W.Y x).motif ht h) le_rfl
  by_cases hh : Integrable (fun x => (W.Y x).far t) W.μ
  · exact integral_mono hh hi hm
  rw [CubicLaw.far,integral_undef hh]
  exact integral_nonneg fun x => rawDefect_pos (W.Y x).basis (W.Y x).motif ht

lemma HyperEstimate.tail {P : UnitCell d} {W : CubicLaw d s T B} (h : HyperEstimate P W C)
    (hs : (d:ℝ) < s) (hp : p ≤ s-d) (hc : 0 ≤ C) (ht : 1 ≤ T)
    (hP : P.trunc s T ≤ truncMin d s T + T⁻¹) (hw : W.Decays)
    (hi : IntegrableOn (fun t => perWeight d s t*W.far t) (Ioi 1)) :
    (∫ t in Ioi T, perWeight d s t*W.far t) ≤
      (heatCeiling d s+C)/(s-d)*T^(-p) := by
  have hs' := (Nat.cast_nonneg d).trans_lt hs
  have ht' := zero_lt_one.trans_le ht
  have h₁ := h T ht le_rfl
  rw [div_self ht'.ne',mul_one] at h₁
  have h₂ : W.far T ≤ heatCeiling d s+C :=
    h₁.trans (add_le_add ((sub_le_self _ (sq_nonneg _)).trans
      ((heatSum_anti P.basis P.motif one_pos ht).trans (P.heat_one hs' ht hP))) le_rfl)
  have ha : (d:ℝ)-s-1 < -1 := by linarith
  have hh := (integrableOn_Ioi_rpow_of_lt ha ht').const_mul (heatCeiling d s+C)
  refine le_trans (setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi ht)) hh measurableSet_Ioi ?_) ?_
  · intro t hm
    have hmem : T < t := hm
    have ht₀ := ht'.trans hmem
    rw [perWeight,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hw t hmem.le).trans h₂) (Real.rpow_nonneg ht₀.le _)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt ha ht',sub_add_cancel,
    show (d:ℝ)-s = -(s-d) by ring,neg_div_neg_eq]
  have hh' := heatCeiling_pos d hs'
  have hd := sub_pos.mpr hs
  refine le_trans (le_of_eq (by ring :
    (heatCeiling d s+C)*(T^(-(s-d))/(s-d)) =
      (heatCeiling d s+C)/(s-d)*T^(-(s-d)))) ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hp)) (by positivity)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s p T A C B c M : ℝ}

def hyperConstant (d : ℕ) (s p A C c : ℝ) :=
  1+A*shortConstant d s c+C/(s-d-p)+(heatCeiling d s+C)/(s-d)

lemma hyperConstant_pos (hs : (d:ℝ) < s) (hp : p < s-d) (ha : 0 ≤ A) (hc : 0 ≤ C) (c : ℝ) :
    0 < hyperConstant d s p A C c := by
  have h₁ := shortConstant_nn d s c
  have h₂ := heatCeiling_pos d ((Nat.cast_nonneg d).trans_lt hs)
  have h₃ := sub_pos.mpr hp
  have h₄ := sub_pos.mpr hs
  unfold hyperConstant
  positivity

lemma CubicLaw.super_bound (W : CubicLaw d s T B) (P : UnitCell d)
    (hs : (d:ℝ) < s) (hp : p ≤ 1) (hp' : p < s-d) (hc : 0 < c) (ht : 1 ≤ T)
    (ha : 0 ≤ A) (hC : 0 ≤ C) (hP : P.trunc s T ≤ truncMin d s T + T⁻¹)
    (hw : W.Regular) (hdec : W.Decays) (h₁ : NearEstimate P W A c) (h₂ : HyperEstimate P W C) :
    W.cost ≤ truncMin d s T + hyperConstant d s p A C c*T^(-p) := by
  have hs' := (Nat.cast_nonneg d).trans_lt hs
  obtain ⟨hi,hj,he⟩ := W.split hs' hw ht
  have hx := h₁.integral hs' (.inr hc) hi
  have hy := h₂.integral hs hp hp' hC ht hj
  have hz := h₂.tail hs hp'.le hC ht hP hdec hj
  have hT : T⁻¹ ≤ T^(-p) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hp)
  have h₃ := mul_le_mul_of_nonneg_left hT (mul_nonneg ha (shortConstant_nn d s c))
  rw [div_eq_mul_inv (A*shortConstant d s c)] at hx
  rw [UnitCell.trunc,truncCost] at hP
  rw [he,hyperConstant]
  linarith only [hx,hy,hz,h₃,hP,hT]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {s A C B c M : ℝ}

def HyperInput (d : ℕ) (s A C c B M : ℝ) :=
  ∀ T : ℝ, M ≤ T → ∀ P : UnitCell d, P.trunc s T ≤ truncMin d s T + T⁻¹ →
    ∃ W : CubicLaw d s T B, W.Regular ∧ W.Decays ∧ 1-C/T ≤ W.mean ∧
      NearEstimate P W A c ∧ HyperEstimate P W C

theorem HyperInput.rate (h : HyperInput d s A C c B M) (hd : 0 < d) (hs : (d:ℝ) < s)
    (ha : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 < c) (hb : 0 < B) (hm : 2 ≤ M) :
    PerTruncation d s := by
  let p := min 1 (s-d)/2
  have hp : 0 < p := by have := sub_pos.mpr hs;unfold p;positivity
  have hp' : p ≤ 1 := by unfold p;linarith [min_le_left (1:ℝ) (s-d)]
  have hp'' : p < s-d := by unfold p;linarith [min_le_right (1:ℝ) (s-d)]
  have h' : SupercriticalCut d s p (hyperConstant d s p A C c) C B M := by
    intro T ht
    have ht' : 1 ≤ T := by linarith
    obtain ⟨P,hP⟩ := truncMin_approx d s (zero_lt_one.trans_le ht')
    obtain ⟨W,hw,hdec,hW,h₁,h₂⟩ := h T ht P hP.le
    exact ⟨W,hW,W.super_bound P hs hp' hp'' hc ht' ha hC hP.le hw hdec h₁ h₂⟩
  exact h'.rate hd hs hp hp' hp''.le (hyperConstant_pos hs hp'' ha hC c) hC hb hm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
def sincCard (x : ℝ) := Real.sinc (Real.pi*x)

lemma sinc_exp (u : ℝ) :
    (∫ x in (-(1/2):ℝ)..(1/2:ℝ), e (u*x)) = (sincCard u : ℂ) := by
  by_cases hu : u = 0
  · subst u
    simp [sincCard]
    norm_num
  let r := Real.pi*u
  have hr : r ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
  let F (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
  have he : (fun x => e (u*x)) = fun x => F (2*r*x) := by
    funext x
    unfold F e r
    push_cast
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_mul_left F (by positivity : 2*r ≠ 0),
    show 2*r*(-(1/2)) = -r by ring,show 2*r*(1/2) = r by ring]
  unfold F
  rw [integral_exp_mul_I_eq_sinc,Complex.real_smul]
  change _ = (Real.sinc r : ℂ)
  push_cast
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

lemma sinc_fourier (u : ℝ) (k : ℤ) :
    fourierCoeffOn (by norm_num : (-(1/2):ℝ) < 1/2) (fun x => e (u*x)) k =
      (sincCard (u-k) : ℂ) := by
  rw [fourierCoeffOn_eq_integral,show (1:ℝ)/2- -(1/2) = 1 by norm_num,
    div_one,one_smul,← sinc_exp]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply,smul_eq_mul,e,e,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem sinc_mass (u : ℝ) : HasSum (fun k : ℤ => sincCard (u-k)^2) 1 := by
  let h : (-(1/2):ℝ) < 1/2 := by norm_num
  have hi : MemLp (fun x : ℝ => e (u*x)) 2 (volume.restrict (Ioc (-(1/2)) (1/2))) := by
    have hc : Continuous (fun x : ℝ => e (u*x)) := by unfold e;fun_prop
    exact MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun _ => (norm_e _).le)
  have he := hasSum_sq_fourierCoeffOn h hi
  simp only [sinc_fourier,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_e,one_pow,
    intervalIntegral.integral_const,smul_eq_mul] at he
  norm_num at he
  exact he
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
def sincHeat (x : ℝ) := Real.exp (-(Real.pi*x^2))

def sincSlope (x : ℝ) := -(2*Real.pi*x)*sincHeat x

def sincCurv (x : ℝ) := (4*Real.pi^2*x^2-2*Real.pi)*sincHeat x

lemma sincHeat_pos (x : ℝ) : 0 < sincHeat x := Real.exp_pos _

lemma sincHeat_deriv (x : ℝ) : HasDerivAt sincHeat (sincSlope x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul Real.pi).neg.exp
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply,Pi.pow_apply,sincSlope,sincHeat]
  ring

lemma sincSlope_deriv (x : ℝ) : HasDerivAt sincSlope (sincCurv x) x := by
  have h := ((hasDerivAt_id' x).const_mul (2*Real.pi)).neg.mul (sincHeat_deriv x)
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply,sincSlope,sincCurv]
  ring

lemma sincHeat_bound (x : ℝ) : (1+x^2)^2*sincHeat x ≤ 1 := by
  rw [sincHeat,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  have hh : 1+x^2 ≤ Real.exp (x^2) := by simpa [add_comm] using Real.add_one_le_exp (x^2)
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [pow_two,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x),sq_nonneg x]

lemma sincHeat_basic (x : ℝ) : (1+x^2)*sincHeat x ≤ 1 := by
  refine le_trans ?_ (sincHeat_bound x)
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg x,sq_nonneg (x^2)]) (sincHeat_pos x).le

lemma sincSlope_bound (x : ℝ) : (1+x^2)*|sincSlope x| ≤ 8 := by
  have h : |-(2*Real.pi*x)| ≤ 8*(1+x^2) := by
    rw [abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    have hx : |x| ≤ 1+x^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
    exact mul_le_mul (by linarith [Real.pi_lt_four]) hx (abs_nonneg _) (by norm_num)
  rw [sincSlope,abs_mul,abs_of_pos (sincHeat_pos x)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sincHeat_pos x).le)
    (by positivity : 0 ≤ 1+x^2)).trans ?_
  have hh := sincHeat_bound x
  linarith only [hh]

lemma sincCurv_bound (x : ℝ) : (1+x^2)*|sincCurv x| ≤ 72 := by
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  have h : |4*Real.pi^2*x^2-2*Real.pi| ≤ 72*(1+x^2) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_lt_four,Real.pi_pos,sq_nonneg x,
      mul_le_mul_of_nonneg_right hp (sq_nonneg x),sq_nonneg (Real.pi*x)]
  rw [sincCurv,abs_mul,abs_of_pos (sincHeat_pos x)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sincHeat_pos x).le)
    (by positivity : 0 ≤ 1+x^2)).trans ?_
  linarith only [sincHeat_bound x]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
lemma sinc_mvt {f g : ℝ → ℝ} (h : ∀ z, HasDerivAt f (g z) z) (x y : ℝ) :
    ∃ z, |z-x| ≤ |y-x| ∧ f y - f x = g z*(y-x) := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
      (fun t _ => (h t).continuousAt.continuousWithinAt) fun t _ => h t
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    refine ⟨z,?_,he.symm⟩
    rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr hxy)]
    exact sub_le_sub hz.2.le le_rfl
  · subst y
    exact ⟨x,le_rfl,by ring⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun t _ => (h t).continuousAt.continuousWithinAt) fun t _ => h t
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  refine ⟨z,?_,by linarith only [he]⟩
  rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr hxy)]
  linarith [hz.1]

lemma sinc_taylor (x y : ℝ) (h : |y-x| ≤ 2) :
    (1+x^2)*|sincHeat y-sincHeat x-sincSlope x*(y-x)| ≤ 720*(y-x)^2 := by
  let f (z : ℝ) := sincHeat z - sincSlope x*z
  have hd (z : ℝ) : HasDerivAt f (sincSlope z-sincSlope x) z := by
    simpa [f] using! (sincHeat_deriv z).sub ((hasDerivAt_id' z).const_mul (sincSlope x))
  obtain ⟨u,hu,he⟩ := sinc_mvt hd x y
  obtain ⟨z,hz,he'⟩ := sinc_mvt sincSlope_deriv x u
  have hb : 1+x^2 ≤ 10*(1+z^2) := by
    have h₀ : (z-x)^2 ≤ 4 := by
      have hu' := (hz.trans hu).trans h
      nlinarith [sq_abs (z-x),abs_nonneg (z-x)]
    nlinarith only [h₀,sq_nonneg z,sq_nonneg (x-2*z)]
  have hw : (1+x^2)*|sincCurv z| ≤ 720 := by
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (sincCurv z)),sincCurv_bound z]
  have hc : sincHeat y-sincHeat x-sincSlope x*(y-x) = sincCurv z*(u-x)*(y-x) := by
    dsimp only [f] at he
    rw [he'] at he
    linarith only [he]
  rw [hc,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hw hu (abs_nonneg _) (by norm_num))
    (abs_nonneg _)).trans_eq ?_
  rw [mul_assoc,← pow_two,sq_abs]

lemma sinc_far (x y : ℝ) :
    (1+x^2)*|sincHeat y-sincHeat x| ≤ 3+2*(y-x)^2*sincHeat y := by
  have hx := sincHeat_pos x
  have hy := sincHeat_pos y
  have h₁ : |sincHeat y-sincHeat x| ≤ sincHeat y + sincHeat x := by
    rw [abs_le]
    constructor <;> linarith
  have h₂ : 1+x^2 ≤ 2*(1+y^2)+2*(y-x)^2 := by nlinarith [sq_nonneg (x-2*y)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+x^2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ hy.le,sincHeat_basic x,sincHeat_basic y]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
def sincMass (x : ℝ) := (Real.sin (Real.pi*x)/Real.pi)^2

lemma sincMass_nn (x : ℝ) : 0 ≤ sincMass x := sq_nonneg _

lemma sincMass_le (x : ℝ) : sincMass x ≤ 1 := by
  rw [sincMass,← sq_abs]
  refine pow_le_one₀ (abs_nonneg _) ?_
  rw [abs_div,abs_of_pos Real.pi_pos,div_le_one Real.pi_pos]
  exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])

lemma sincMass_shift (x : ℝ) (k : ℤ) : sincMass (x-k) = sincMass x := by
  have he : |(-1:ℝ)^k| = 1 := by rw [abs_zpow,abs_neg,abs_one,one_zpow]
  rw [sincMass,sincMass,mul_sub,mul_comm Real.pi (k:ℝ),Real.sin_sub_int_mul_pi,
    ← sq_abs,← sq_abs (Real.sin (Real.pi*x)/Real.pi),abs_div,abs_div,abs_mul,he,one_mul]

lemma sincCard_sq (x : ℝ) : sincCard x ^ 2 * x^2 = sincMass x := by
  by_cases hx : x = 0
  · simp [hx,sincMass]
  rw [sincCard,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx),sincMass]
  have hp := Real.pi_pos
  field_simp

lemma sincCard_sq_le (x : ℝ) : sincCard x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

lemma sincCard_at_int (k : ℤ) (hk : k ≠ 0) : sincCard k = 0 := by
  rw [sincCard,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hk)),
    mul_comm,Real.sin_int_mul_pi,zero_div]

lemma sincCard_shift_bound {r : ℝ} (hr : |r| ≤ 1/2) {k : ℤ} (hk : 1 ≤ |(k:ℝ)|) :
    sincCard (r-k)^2 ≤ 4/(k:ℝ)^2 := by
  have h₁ : |(k:ℝ)| ≤ 2*|r-k| := by
    have h := abs_sub_abs_le_abs_sub (k:ℝ) r
    rw [abs_sub_comm (k:ℝ) r] at h
    linarith
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,mul_pow,sq_abs] at h₂
  rw [le_div_iff₀ (by nlinarith [sq_abs (k:ℝ)])]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (sincCard (r-k)))
  linarith only [h₃,sincCard_sq (r-k),sincMass_le (r-k)]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
lemma sinc_first_moment {r : ℝ} (hr : |r| ≤ 1/2) {k : ℤ} (hk : 1 ≤ (k:ℝ)) :
    |sincCard (r-k)^2*((k:ℝ)-r) + sincCard (r-(-k:ℤ))^2*(((-k:ℤ):ℝ)-r)| ≤
      4/(k:ℝ)^2 := by
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  have hp : 0 < (k:ℝ)-r := by linarith
  have hn : 0 < (k:ℝ)+r := by linarith
  have hk' : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  have he (j : ℤ) (hj : (j:ℝ) ≠ r) :
      sincCard (r-j)^2*((j:ℝ)-r) = sincMass r/((j:ℝ)-r) := by
    rw [eq_div_iff (sub_ne_zero.mpr hj),mul_assoc,← pow_two,← neg_sq ((j:ℝ)-r),
      neg_sub,sincCard_sq,sincMass_shift]
  have hh : ((-k:ℤ):ℝ) ≠ r := by push_cast;linarith
  rw [he k (ne_of_gt (sub_pos.mp hp)),he (-k) hh,Int.cast_neg]
  have ha : sincMass r/((k:ℝ)-r)+sincMass r/(-(k:ℝ)-r) =
      sincMass r*(2*r)/(((k:ℝ)-r)*(k+r)) := by
    rw [show -(k:ℝ)-r = -(k+r) by ring,div_neg_eq_neg_div]
    field_simp
    ring
  rw [ha,abs_div,abs_mul,abs_of_nonneg (sincMass_nn r),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (mul_pos hp hn)]
  have h₁ := mul_le_mul (sincMass_le r) (show 2*|r| ≤ 1 by linarith)
    (by positivity) zero_le_one
  rw [one_mul] at h₁
  rw [div_le_div_iff₀ (mul_pos hp hn) (sq_pos_of_pos hk')]
  have h₂ := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs] at h₂
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (k:ℝ))]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r v : ℝ}

def sincNode (r x v : ℝ) (k : ℤ) := x+v*((k:ℝ)-r)

def sincDelta (r x v : ℝ) (k : ℤ) :=
  (1+x^2)*sincCard (r-k)^2*(sincHeat (sincNode r x v k)-sincHeat x)

def sincLinear (r x v : ℝ) (k : ℤ) :=
  (1+x^2)*sincSlope x*v*(sincCard (r-k)^2*((k:ℝ)-r))

lemma sincNode_eq (r x v : ℝ) (k : ℤ) :
    sincNode r x v k-x = v*((k:ℝ)-r) := by simp [sincNode]

lemma sincNode_sq (r x v : ℝ) (k : ℤ) :
    sincCard (r-k)^2*(sincNode r x v k-x)^2 ≤ v^2 := by
  rw [sincNode_eq,mul_pow,mul_left_comm,← neg_sq ((k:ℝ)-r),neg_sub,sincCard_sq]
  exact mul_le_of_le_one_right (sq_nonneg _) (sincMass_le _)

lemma sincDelta_close (x : ℝ) (hr : |r| ≤ 1/2) (hv : 0 < v) (hv' : v ≤ 1)
    {k : ℤ} (hk : v*|(k:ℝ)| ≤ 1) :
    |sincDelta r x v k - sincLinear r x v k| ≤ 720*v^2 := by
  let y := sincNode r x v k
  have h : |y-x| ≤ 2 := by
    rw [show y-x = v*((k:ℝ)-r) from sincNode_eq _ _ _ _,abs_mul,abs_of_pos hv]
    have h₁ := mul_le_mul_of_nonneg_left (abs_sub (k:ℝ) r) hv.le
    nlinarith only [hk,h₁,mul_le_mul_of_nonneg_left hr hv.le,hv']
  have he : sincDelta r x v k - sincLinear r x v k =
      sincCard (r-k)^2*((1+x^2)*(sincHeat y-sincHeat x-sincSlope x*(y-x))) := by
    unfold sincDelta sincLinear
    rw [show y-x = v*((k:ℝ)-r) from sincNode_eq _ _ _ _]
    dsimp only [y]
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 1+x^2)]
  refine (mul_le_mul_of_nonneg_left (sinc_taylor x y h) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sincNode_sq r x v k) (by norm_num)

lemma sincDelta_far (x r v : ℝ) {k : ℤ} (hr : |r| ≤ 1/2) (hk : 1 ≤ |(k:ℝ)|) :
    |sincDelta r x v k| ≤ 12/(k:ℝ)^2 + 2*v^2*sincHeat (sincNode r x v k) := by
  let y := sincNode r x v k
  rw [sincDelta,mul_comm (1+x^2),mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,
    abs_of_pos (by positivity : 0 < 1+x^2)]
  refine (mul_le_mul_of_nonneg_left (sinc_far x y) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (sincCard_shift_bound hr hk) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by ring)
  have hh := mul_le_mul_of_nonneg_right (sincNode_sq r x v k) (sincHeat_pos y).le
  dsimp only [y] at *
  linarith only [hh]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r v : ℝ}

lemma sinc_center (x : ℝ) (hr : |r| ≤ 1/2) (hv : 0 < v) (hv' : v ≤ 1) :
    |sincDelta r x v 0| ≤ 728*v := by
  have hh := sincDelta_close x hr hv hv' (k := 0) (by simp)
  have hl : |sincLinear r x v 0| ≤ 8*v := by
    rw [sincLinear,Int.cast_zero,sub_zero,zero_sub]
    simp only [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1+x^2),
      abs_of_pos hv,abs_of_nonneg (sq_nonneg (sincCard r))]
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_)
      (mul_le_mul_of_nonneg_right (sincSlope_bound x) hv.le)
    exact mul_le_one₀ (sincCard_sq_le r) (abs_nonneg r) (by linarith)
  have hu := abs_sub_le (sincDelta r x v 0) (sincLinear r x v 0) 0
  simp only [sub_zero] at hu
  nlinarith only [hu,hl,hh,mul_le_mul_of_nonneg_left hv' hv.le]

lemma sinc_pair_close (x : ℝ) (hr : |r| ≤ 1/2) (hv : 0 < v) (hv' : v ≤ 1)
    {k : ℤ} (hk : 1 ≤ (k:ℝ)) (hs : v*(k:ℝ) ≤ 1) :
    |sincDelta r x v k + sincDelta r x v (-k)| ≤ 1440*v^2+32*v/(k:ℝ)^2 := by
  have hk' := zero_lt_one.trans_le hk
  have h₁ := sincDelta_close x hr hv hv' (k := k) (by rw [abs_of_pos hk'];exact hs)
  have h₂ := sincDelta_close x hr hv hv' (k := -k)
    (by rw [Int.cast_neg,abs_neg,abs_of_pos hk'];exact hs)
  have hl : |sincLinear r x v k + sincLinear r x v (-k)| ≤ 32*v/(k:ℝ)^2 := by
    rw [sincLinear,sincLinear,← mul_add,abs_mul,abs_mul,abs_mul,abs_of_pos hv,
      abs_of_pos (by positivity : 0 < 1+x^2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (sincSlope_bound x) hv.le)
      (sinc_first_moment hr hk) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show sincDelta r x v k + sincDelta r x v (-k) =
      ((sincDelta r x v k - sincLinear r x v k) + (sincDelta r x v (-k) - sincLinear r x v (-k))) +
        (sincLinear r x v k + sincLinear r x v (-k)) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)) hl)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r v x : ℝ}

def sincMajor (v x : ℝ) := v^2 / (1+v*x)^2

lemma sincMajor_nn (v x : ℝ) : 0 ≤ sincMajor v x := by unfold sincMajor;positivity

lemma sincMajor_close (hv : 0 < v) (hx : 0 < x) (h : v*x ≤ 1) :
    v^2 ≤ 4*sincMajor v x := by
  have hh : (1+v*x)^2 ≤ 4 := by nlinarith [mul_pos hv hx]
  rw [sincMajor,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma sincMajor_far (hv : 0 < v) (hx : 0 < x) (h : 1 ≤ v*x) :
    1/x^2 ≤ 4*sincMajor v x := by
  have hh : (1+v*x)^2 ≤ 4*(v*x)^2 := by nlinarith
  rw [sincMajor,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rwa [mul_pow,← mul_assoc] at hh

lemma sinc_pair (x : ℝ) (hr : |r| ≤ 1/2) (hv : 0 < v) (hv' : v ≤ 1)
    {k : ℤ} (hk : 1 ≤ (k:ℝ)) :
    |sincDelta r x v k + sincDelta r x v (-k)| ≤
      5760*sincMajor v k + 128*v*sincMajor 1 k +
        2*(v^2*sincHeat (sincNode r x v k)+v^2*sincHeat (sincNode r x v (-k))) := by
  have hk' := zero_lt_one.trans_le hk
  have hj := sincMajor_far one_pos hk' (by simpa using hk)
  have ha := sincHeat_pos (sincNode r x v k)
  have hb := sincHeat_pos (sincNode r x v (-k))
  rcases le_total (v*k) 1 with h|h
  · refine (sinc_pair_close x hr hv hv' hk h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    have hm := sincMajor_close hv hk' h
    have hl := mul_le_mul_of_nonneg_left hj hv.le
    rw [div_eq_mul_inv (32*v)]
    rw [one_div] at hl
    linarith only [hm,hl]
  have h₁ := sincDelta_far x r v (k := k) hr (by rw [abs_of_pos hk'];exact hk)
  have h₂ := sincDelta_far x r v (k := -k) hr
    (by rw [Int.cast_neg,abs_neg,abs_of_pos hk'];exact hk)
  rw [Int.cast_neg,neg_sq] at h₂
  have hm := sincMajor_far hv hk' h
  have hp := mul_nonneg hv.le (sincMajor_nn 1 k)
  refine ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_
  rw [one_div] at hm
  rw [div_eq_mul_inv 12]
  linarith only [hm,hp,sincMajor_nn v k]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

def sincSequence (v : ℝ) (n : ℕ) := sincMajor v ((n:ℝ)+1)

lemma sincSequence_bound (hv : 0 < v) (n : ℕ) :
    ∑ j ∈ Finset.range n, sincSequence v j ≤ v - v/(1+v*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h₁ : 0 < 1+v*(n:ℝ) := by positivity
    have h₂ : 0 < 1+v*((n:ℝ)+1) := by positivity
    have hh : sincSequence v n ≤ v/(1+v*n)-v/(1+v*((n:ℝ)+1)) := by
      have he : v/(1+v*n)-v/(1+v*((n:ℝ)+1)) =
          v^2/((1+v*n)*(1+v*((n:ℝ)+1))) := by
        field_simp
        ring
      rw [he,sincSequence,sincMajor,pow_two (1+v*((n:ℝ)+1))]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h₁ h₂)
        (mul_le_mul_of_nonneg_right (by linarith) h₂.le)
    linarith only [ih,hh]

lemma sincSequence_sum (hv : 0 < v) :
    Summable (sincSequence v) ∧ ∑' j : ℕ, sincSequence v j ≤ v := by
  have h (n : ℕ) : ∑ j ∈ Finset.range n, sincSequence v j ≤ v :=
    (sincSequence_bound hv n).trans (sub_le_self _ (by positivity))
  have hh (n : ℕ) : 0 ≤ sincSequence v n := sincMajor_nn _ _
  exact ⟨summable_of_sum_range_le hh h,Real.tsum_le_of_sum_range_le hh h⟩

def sincGaussian (v : ℝ) (k : ℤ) := v^2*sincHeat (v*k)

lemma sincGaussian_nn (v : ℝ) (k : ℤ) : 0 ≤ sincGaussian v k :=
  mul_nonneg (sq_nonneg _) (sincHeat_pos _).le

lemma sincGaussian_bound (hv : 0 < v) (n : ℕ) :
    sincGaussian v ((n:ℤ)+1) ≤ 2*sincSequence v n := by
  rw [sincGaussian,sincSequence,sincMajor,← mul_div_assoc,le_div_iff₀ (by positivity)]
  push_cast
  let y := v*((n:ℝ)+1)
  have he : sincHeat y*(1+y)^2 ≤ 2 := by
    have hp := sincHeat_pos y
    have hu : (1+y)^2 ≤ 2*(1+y^2) := by nlinarith [sq_nonneg (y-1)]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,sincHeat_basic y]
  rw [mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma sincGaussian_sum (hv : 0 < v) (hv' : v ≤ 1) :
    Summable (sincGaussian v) ∧ ∑' k : ℤ, sincGaussian v k ≤ 5*v := by
  obtain ⟨hi,he⟩ := sincSequence_sum hv
  let F (n : ℕ) := sincGaussian v ((n:ℤ)+1)
  have hn : Summable F := .of_nonneg_of_le (fun _ => sincGaussian_nn _ _)
    (sincGaussian_bound hv) (hi.mul_left 2)
  have hh : (∑' n : ℕ, F n) ≤ 2*v :=
    (hasSum_le (sincGaussian_bound hv) hn.hasSum (hi.hasSum.mul_left 2)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hm : HasSum (fun n : ℕ => sincGaussian v (-((n:ℤ)+1))) (∑' n : ℕ, F n) := by
    refine hn.hasSum.congr_fun fun n => ?_
    simp only [F,sincGaussian,sincHeat,Int.cast_neg,mul_neg,neg_sq]
  have hs := HasSum.of_add_one_of_neg_add_one (f := sincGaussian v) hn.hasSum hm
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq,show sincGaussian v 0 = v^2 by simp [sincGaussian,sincHeat]]
  nlinarith only [hh,mul_le_mul_of_nonneg_left hv' hv.le]

def pairedTail (F : ℤ → ℝ) (n : ℕ) := F (n+1)+F (-(n+1))

lemma pairedTail_sum {F : ℤ → ℝ} {a : ℝ} (h : HasSum F a) :
    HasSum (pairedTail F) (a-F 0) := by
  have hh := (hasSum_nat_add_iff' 1).mpr h.nat_add_neg
  simp only [Finset.sum_range_one,Nat.cast_zero,neg_zero,Nat.cast_add,Nat.cast_one] at hh
  rw [show a + F 0 - (F 0 + F 0) = a-F 0 by ring] at hh
  exact hh

lemma sincGaussian_pair (hv : 0 < v) (hv' : v ≤ 1) (m : ℤ) :
    Summable (pairedTail fun k => sincGaussian v (m+k)) ∧
      ∑' n, pairedTail (fun k => sincGaussian v (m+k)) n ≤ 5*v := by
  obtain ⟨hs,he⟩ := sincGaussian_sum hv hv'
  have hh : HasSum (fun k => sincGaussian v (m+k)) (∑' k, sincGaussian v k) :=
    (Equiv.addLeft m).hasSum_iff.mpr hs.hasSum
  have hu := pairedTail_sum hh
  exact ⟨hu.summable,hu.tsum_eq.le.trans ((sub_le_self _ (sincGaussian_nn _ _)).trans he)⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

def sincPiece (u v : ℝ) (k : ℤ) := sincHeat (v*k)*sincCard (u-k)^2

def sincResponse (u v : ℝ) := ∑' k, sincPiece u v k

lemma sincPiece_nn (u v : ℝ) (k : ℤ) : 0 ≤ sincPiece u v k :=
  mul_nonneg (sincHeat_pos _).le (sq_nonneg _)

lemma sincPiece_sum (u v : ℝ) : HasSum (sincPiece u v) (sincResponse u v) := by
  refine Summable.hasSum (.of_nonneg_of_le (sincPiece_nn u v) ?_ (sinc_mass u).summable)
  intro k
  unfold sincPiece
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [sincHeat,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma sincDelta_sum (u v : ℝ) (m : ℤ) :
    HasSum (sincDelta (u-m) (v*u) v) ((1+(v*u)^2)*(sincResponse u v-sincHeat (v*u))) := by
  have h := ((sincPiece_sum u v).sub ((sinc_mass u).mul_left (sincHeat (v*u)))).mul_left (1+(v*u)^2)
  rw [mul_one] at h
  refine ((Equiv.addLeft m).hasSum_iff.mpr h).congr_fun ?_
  intro k
  have hz : sincNode (u-m) (v*u) v k = v*(↑(m+k):ℝ) := by
    unfold sincNode
    push_cast
    ring
  change sincDelta (u-m) (v*u) v k = (1+(v*u)^2)*(sincPiece u v (m+k)-
    sincHeat (v*u)*sincCard (u-↑(m+k:ℤ))^2)
  rw [sincDelta,hz,sincPiece]
  rw [show u-(m:ℝ)-k = u-↑(m+k:ℤ) by push_cast;ring]
  ring

lemma sincDelta_pair (u : ℝ) {m : ℤ} (hr : |u-m| ≤ 1/2) (hv : 0 < v) (hv' : v ≤ 1) (j : ℕ) :
    |pairedTail (sincDelta (u-m) (v*u) v) j| ≤
      5760*sincSequence v j + 128*v*sincSequence 1 j +
        2*pairedTail (fun k => sincGaussian v (m+k)) j := by
  have hh := sinc_pair (v*u) hr hv hv' (k := (j:ℤ)+1) (by push_cast;linarith)
  have hz (k : ℤ) : v^2*sincHeat (sincNode (u-m) (v*u) v k) = sincGaussian v (m+k) := by
    rw [sincGaussian,sincNode]
    push_cast
    congr 2
    ring
  simp only [hz,Int.cast_add,Int.cast_one,Int.cast_natCast] at hh
  exact hh
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

theorem sinc_one (u : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    |sincResponse u v-sincHeat (v*u)| ≤ 6626*v/(1+v^2*u^2) := by
  let m := round u
  have hr : |u-m| ≤ 1/2 := abs_sub_round u
  let F := sincDelta (u-m) (v*u) v
  obtain ⟨hi,he⟩ := sincSequence_sum hv
  obtain ⟨hj,hf⟩ := sincSequence_sum one_pos
  obtain ⟨hk,hg⟩ := sincGaussian_pair hv hv' m
  have hs := pairedTail_sum (sincDelta_sum u v m)
  have hm := ((hi.hasSum.mul_left 5760).add (hj.hasSum.mul_left (128*v))).add
    (hk.hasSum.mul_left 2)
  have h := hasSum_le (sincDelta_pair u hr hv hv') hs.summable.abs.hasSum hm
  have hu := norm_tsum_le_tsum_norm hs.summable.norm
  simp only [Real.norm_eq_abs,hs.tsum_eq] at hu
  have h₀ := sinc_center (v*u) hr hv hv'
  have hh := abs_sub_le ((1+(v*u)^2)*(sincResponse u v-sincHeat (v*u))) (F 0) 0
  simp only [sub_zero] at hh
  rw [le_div_iff₀ (by positivity),mul_comm,← mul_pow,← abs_of_pos (by positivity :
    0 < 1+(v*u)^2),← abs_mul]
  change |(1+(v*u)^2)*(sincResponse u v-sincHeat (v*u))| ≤ 6626*v
  dsimp only [F] at hh
  linarith only [hh,h₀,hu,h,he,hg,mul_le_mul_of_nonneg_left hf hv.le]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma sincResponse_nn (u v : ℝ) : 0 ≤ sincResponse u v := tsum_nonneg (sincPiece_nn u v)

lemma sincResponse_zero (v : ℝ) : sincResponse 0 v = 1 := by
  rw [sincResponse,tsum_eq_single (0:ℤ)]
  · simp [sincPiece,sincHeat,sincCard]
  intro k hk
  rw [sincPiece,zero_sub,← Int.cast_neg,sincCard_at_int _ (neg_ne_zero.mpr hk)]
  simp

lemma sincResponse_scaled (u : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    |sincResponse u v*(1+(v*u)^2)-sincHeat (v*u)*(1+(v*u)^2)| ≤ 6626*v ∧
      |sincHeat (v*u)*(1+(v*u)^2)| ≤ 1 ∧ |sincResponse u v*(1+(v*u)^2)| ≤ 6627 := by
  let W := 1+(v*u)^2
  have hw : 0 < W := by unfold W;positivity
  have h₁ : |sincResponse u v*W-sincHeat (v*u)*W| ≤ 6626*v := by
    rw [← sub_mul,abs_mul,abs_of_pos hw,← le_div_iff₀ hw]
    unfold W
    rw [mul_pow]
    exact sinc_one u hv hv'
  have h₂ : |sincHeat (v*u)*W| ≤ 1 := by
    rw [abs_of_pos (mul_pos (sincHeat_pos _) hw),mul_comm]
    exact sincHeat_basic _
  refine ⟨h₁,h₂,?_⟩
  have h₃ := abs_sub_le (sincResponse u v*W) (sincHeat (v*u)*W) 0
  simp only [sub_zero] at h₃
  change |sincResponse u v*W| ≤ 6627
  linarith
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma sinc_prod_aux {α : Type*} (S : Finset α) (F G : α → ℝ)
    (hv : 0 < v) (h : ∀ i, |F i-G i| ≤ 6626*v ∧ |G i| ≤ 1 ∧ |F i| ≤ 6627) :
    |(∏ i ∈ S, F i)-(∏ i ∈ S, G i)| ≤ 13254^S.card*v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hv.le]
  | @insert i S hi ih =>
    have hg : |∏ j ∈ S, G j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => (h j).2.1
    have h₁ := abs_sub_le (F i * ∏ j ∈ S, F j) (F i * ∏ j ∈ S, G j) (G i * ∏ j ∈ S, G j)
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul] at h₁
    have h₂ := mul_le_mul (h i).2.2 ih (abs_nonneg _) (by norm_num)
    have h₃ := mul_le_mul (h i).1 hg (abs_nonneg _) (by positivity)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have h₄ := le_mul_of_one_le_left hv.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 13254) (n := S.card))
    linarith only [h₁,h₂,h₃,h₄,hv]

theorem sinc_product {α : Type*} (S : Finset α) (u : α → ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    |(∏ i ∈ S, sincResponse (u i) v)-(∏ i ∈ S, sincHeat (v*u i))| ≤
      13254^S.card*v*∏ i ∈ S, (1+(v*u i)^2)⁻¹ := by
  have hh := sinc_prod_aux S (fun i => sincResponse (u i) v*(1+(v*u i)^2))
    (fun i => sincHeat (v*u i)*(1+(v*u i)^2)) hv (fun i => sincResponse_scaled _ hv hv')
  have hw : 0 < ∏ i ∈ S, (1+(v*u i)^2) := Finset.prod_pos fun _ _ => by positivity
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← sub_mul,abs_mul,abs_of_pos hw] at hh
  rw [Finset.prod_inv_distrib,← div_eq_mul_inv,le_div_iff₀ hw]
  exact hh
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma series_pair_product {α β : Type*} {f : α → ℝ} {g : β → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun z : α × β => f z.1*g z.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g) hf.summable.norm hg.summable.norm)

lemma series_fin_product (f : Fin d → ℤ → ℝ) (a : Fin d → ℝ)
    (hs : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun k : Fin d → ℤ => ∏ i, f i (k i)) (∏ i, a i) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let E := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    have h := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hs i.succ)
    have hh := series_pair_product (hs 0) h
    rw [Fin.prod_univ_succ]
    apply E.hasSum_iff.mp
    refine hh.congr_fun fun k => ?_
    simp [E,Fin.prod_univ_succ]

def freqVector (k : Fin d → ℤ) : Space d := WithLp.toLp 2 (fun i => (k i:ℝ))

def sincWindow (u : Space d) (k : Fin d → ℤ) :=
  ∏ i, sincCard (u i-k i)^2

def sincBox (v : ℝ) (u : Space d) := ∏ i, sincResponse (u i) v

def dirWeight (v : ℝ) (u : Space d) := ∏ i, (1+(v*u i)^2)⁻¹

lemma sinc_grid_sum (u : Space d) :
    HasSum (sincWindow u) 1 := by
  simpa using! series_fin_product (fun i k => sincCard (u i-k)^2)
    (fun _ => 1) (fun i => sinc_mass (u i))

lemma sincHeat_prod (u : Space d) (v : ℝ) :
    (∏ i, sincHeat (v*u i)) = modeHeat v u := by
  have he : ‖u‖^2 = ∑ i, (u i)^2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq u
  unfold sincHeat modeHeat
  rw [← Real.exp_sum,he]
  congr 1
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sincBox_sum (u : Space d) (v : ℝ) :
    HasSum (fun k : Fin d → ℤ => modeHeat v (freqVector k)*sincWindow u k) (sincBox v u) := by
  refine (series_fin_product (fun i => sincPiece (u i) v) (fun i => sincResponse (u i) v)
    (fun i => sincPiece_sum (u i) v)).congr_fun ?_
  intro k
  rw [← sincHeat_prod,sincWindow,← Finset.prod_mul_distrib]
  rfl

theorem sincBox_error (u : Space d) (hv : 0 < v) (hv' : v ≤ 1) :
    |sincBox v u-modeHeat v u| ≤ 13254^d*v*dirWeight v u := by
  rw [sincBox,← sincHeat_prod,dirWeight]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    sinc_product Finset.univ (fun i => u i) hv hv'

lemma sincBox_zero (d : ℕ) (v : ℝ) : sincBox v (0:Space d) = 1 := by
  simp [sincBox,sincResponse_zero]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma sincWindow_nn (u : Space d) (k : Fin d → ℤ) : 0 ≤ sincWindow u k :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma dirWeight_nn (v : ℝ) (u : Space d) : 0 ≤ dirWeight v u :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma freqVector_sq (k : Fin d → ℤ) (hk : k ≠ 0) : 1 ≤ ‖freqVector k‖^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have hj : (1:ℤ) ≤ (k i)^2 := by
    have : 0 < (k i)^2 := sq_pos_of_ne_zero hi
    omega
  have he : ‖freqVector k‖^2 = ∑ i, ((k i:ℤ):ℝ)^2 := by
    simpa [Real.norm_eq_abs,freqVector] using EuclideanSpace.norm_sq_eq (freqVector k)
  rw [he]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((k i:ℤ):ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact_mod_cast hj

lemma modeHeat_large (hv : 1/2 ≤ v) (k : Fin d → ℤ) (hk : k ≠ 0) :
    modeHeat v (freqVector k) ≤
      Real.exp (-(Real.pi/2)*v^2)*modeHeat (1/4) (freqVector k) := by
  have hs := freqVector_sq k hk
  have hv' : 1/4 ≤ v^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ v^2-1/16)
  rw [modeHeat,modeHeat,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hv' Real.pi_pos.le,Real.pi_pos]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {v : ℝ}

lemma sincResponse_quarter (x : ℝ) :
    sincResponse x (1/4) ≤ (6627*16)*(1+(1*x)^2)⁻¹ := by
  have hh := (sincResponse_scaled x (by norm_num : (0:ℝ) < 1/4) (by norm_num)).2.2
  have h₁ := (le_abs_self _).trans hh
  have h₂ : 1+(1*x)^2 ≤ 16*(1+((1:ℝ)/4*x)^2) := by nlinarith
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sincResponse_nn x (1/4))]

lemma sincBox_quarter (u : Space d) :
    sincBox (1/4) u ≤ (6627*16)^d * dirWeight 1 u := by
  have hh := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => sincResponse_nn (u i) (1/4)) (fun i _ => sincResponse_quarter (u i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh

open scoped Classical

def nonzeroPiece (u : Space d) (v : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else modeHeat v (freqVector k)*sincWindow u k

def boxTail (v : ℝ) (u : Space d) := ∑' k, nonzeroPiece u v k

lemma boxTail_zero (d : ℕ) (v : ℝ) : boxTail v (0:Space d) = 0 := by
  rw [boxTail]
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro k
  by_cases hk : k = 0
  · simp [nonzeroPiece,hk]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have h : sincWindow 0 k = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change sincCard (0-(k i:ℝ))^2 = 0
    rw [zero_sub,← Int.cast_neg,sincCard_at_int _ (neg_ne_zero.mpr hi)]
    norm_num
  simp [nonzeroPiece,h]

theorem boxTail_large (u : Space d) (hv : 1/2 ≤ v) :
    Summable (nonzeroPiece u v) ∧
    boxTail v u ≤ Real.exp (-(Real.pi/2)*v^2)*((6627*16)^d * dirWeight 1 u) := by
  have h := (sincBox_sum u (1/4)).mul_left (Real.exp (-(Real.pi/2)*v^2))
  have hn (k : Fin d → ℤ) : 0 ≤ nonzeroPiece u v k := by
    unfold nonzeroPiece
    split_ifs
    · exact le_rfl
    exact mul_nonneg (Real.exp_pos _).le (sincWindow_nn u k)
  have he (k : Fin d → ℤ) : nonzeroPiece u v k ≤ Real.exp (-(Real.pi/2)*v^2)*
      (modeHeat (1/4) (freqVector k)*sincWindow u k) := by
    rw [nonzeroPiece,← mul_assoc]
    split_ifs with hk
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (sincWindow_nn _ _)
    exact mul_le_mul_of_nonneg_right (modeHeat_large hv k hk) (sincWindow_nn _ _)
  have hs := Summable.of_nonneg_of_le hn he h.summable
  exact ⟨hs,(hasSum_le he hs.hasSum h).trans
    (mul_le_mul_of_nonneg_left (sincBox_quarter u) (Real.exp_pos _).le)⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open TopologicalSpace Submodule

abbrev Spin (d : ℕ) := unitary (Space d →L[ℝ] Space d)

lemma spin_adjoint (d : ℕ) : ContinuousStar (Space d →L[ℝ] Space d) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space d) (F := Space d)).continuous⟩

attribute [instance] spin_adjoint

lemma spin_compact (d : ℕ) : CompactSpace (Spin d) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Space d →L[ℝ] Space d) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact u.opNorm_le_bound (by norm_num) (fun x =>
    le_of_eq (by rw [← show (⟨u,hu⟩ : Spin d).val = u from rfl,Unitary.norm_map,one_mul]))

attribute [instance] spin_compact

def spinDomain (d : ℕ) : PositiveCompacts (Spin d) := ⟨⟨univ,isCompact_univ⟩,by simp⟩

abbrev spinLaw (d : ℕ) := Measure.haarMeasure (spinDomain d)

lemma spin_probability (d : ℕ) : IsProbabilityMeasure (spinLaw d) :=
  ⟨Measure.haarMeasure_self (K₀ := spinDomain d)⟩

attribute [instance] spin_probability

lemma spin_right (d : ℕ) : Measure.IsMulRightInvariant (spinLaw d) := by
  constructor
  intro g
  symm
  apply (Measure.haarMeasure_eq_iff (spinDomain d) _).mpr
  change (spinLaw d).map (· * g) univ = 1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

attribute [instance] spin_right

def rot (g : Spin d) : Space d ≃ₗᵢ[ℝ] Space d := Unitary.linearIsometryEquiv g

lemma rot_act (g h : Spin d) (x : Space d) : rot (g*h) x = rot g (rot h x) := rfl

lemma rot_symm (g : Spin d) : (rot g).symm = rot g⁻¹ := by
  ext x : 1
  apply (rot g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← rot_act,mul_inv_cancel]
  rfl

lemma rot_transitive {x y : Space d} (h : ‖x‖ = ‖y‖) :
    ∃ g : Spin d, rot g x = y := by
  let e := Submodule.reflection (ℝ ∙ (x-y))ᗮ
  refine ⟨Unitary.linearIsometryEquiv.symm e,?_⟩
  rw [rot,MulEquiv.apply_symm_apply]
  exact Submodule.reflection_sub h

lemma continuous_rot : Continuous (fun z : Spin d × Space d => rot z.1 z.2) := by
  change Continuous (fun z : Spin d × Space d => (z.1 : Space d →L[ℝ] Space d) z.2)
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

lemma spin_integral_eq {x y : Space d} (h : ‖x‖ = ‖y‖) (f : Space d → ℝ) :
    (∫ g, f (rot g x) ∂spinLaw d) = ∫ g, f (rot g y) ∂spinLaw d := by
  obtain ⟨u,rfl⟩ := rot_transitive h
  simp_rw [← rot_act]
  exact (integral_mul_right_eq_self (μ := spinLaw d) (fun g => f (rot g x)) u).symm

lemma spin_integral_eq_symm {x y : Space d} (h : ‖x‖ = ‖y‖) (f : Space d → ℝ) :
    (∫ g, f ((rot g).symm x) ∂spinLaw d) = ∫ g, f ((rot g).symm y) ∂spinLaw d := by
  obtain ⟨u,rfl⟩ := rot_transitive h
  have eq (g : Spin d) : g⁻¹ * u = (u⁻¹ * g)⁻¹ := by simp
  simp_rw [rot_symm,← rot_act,eq]
  exact (integral_mul_left_eq_self (μ := spinLaw d) (fun g => f (rot g⁻¹ x)) u⁻¹).symm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r t : ℝ}

lemma dirWeight_le (r : ℝ) (u : Space d) : dirWeight r u ≤ 1 := by
  exact Finset.prod_le_one (fun _ _ => by positivity)
    (fun _ _ => inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))

lemma dirWeight_anti (u : Space d) (hr : 0 ≤ r) (ht : r ≤ t) :
    dirWeight t u ≤ dirWeight r u := by
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro i _
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  simp only [mul_pow]
  gcongr

lemma dirWeight_smul (u : Space d) (r t : ℝ) : dirWeight r (t • u) = dirWeight (r*t) u := by
  simp [dirWeight,mul_assoc]

lemma continuous_dirWeight (r : ℝ) : Continuous (dirWeight (d := d) r) := by
  unfold dirWeight
  apply continuous_finsetProd
  intro i _
  exact Continuous.inv₀ (by fun_prop) (fun x => ne_of_gt (by positivity))

def cauchyAxis (i j : Fin d) (r x : ℝ) : ℝ :=
  if j = i then (1+x^2)⁻¹ else r*(1+(r*x)^2)⁻¹

def cauchyBox (i : Fin d) (r : ℝ) (x : Space d) := ∏ j, cauchyAxis i j r (x j)

lemma cauchyAxis_nn (i j : Fin d) (hr : 0 < r) (x : ℝ) : 0 ≤ cauchyAxis i j r x := by
  unfold cauchyAxis
  split_ifs <;> positivity

lemma cauchyAxis_int (i j : Fin d) (hr : 0 < r) : Integrable (cauchyAxis i j r) := by
  by_cases h : j = i
  · rw [show cauchyAxis i j r = fun x => (1+x^2)⁻¹ by ext; simp [cauchyAxis,h]]
    exact integrable_inv_one_add_sq
  rw [show cauchyAxis i j r = fun x => r*(1+(r*x)^2)⁻¹ by ext; simp [cauchyAxis,h]]
  exact (integrable_inv_one_add_sq.comp_mul_left' hr.ne').const_mul r

lemma cauchyAxis_mass (i j : Fin d) (hr : 0 < r) :
    (∫ x, cauchyAxis i j r x) = Real.pi := by
  by_cases h : j = i
  · simpa only [cauchyAxis,h,if_true] using! integral_univ_inv_one_add_sq
  simp only [cauchyAxis,h,if_false]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y : ℝ => (1+y^2)⁻¹) r,
    abs_of_pos (inv_pos.mpr hr),smul_eq_mul,integral_univ_inv_one_add_sq,
    ← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

lemma cauchyBox_int (i : Fin d) (hr : 0 < r) : Integrable (cauchyBox i r) := by
  have h : Integrable (fun y : Fin d → ℝ => ∏ j, cauchyAxis i j r (y j)) :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun j => cauchyAxis i j r) (fun j => cauchyAxis_int i j hr)
  exact (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable h

lemma cauchyBox_mass (i : Fin d) (hr : 0 < r) :
    (∫ x, cauchyBox i r x) = Real.pi^d := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ => ∏ j, cauchyAxis i j r (y j))
  exact h.trans ((integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
    (fun j => cauchyAxis i j r)).trans (by simp [cauchyAxis_mass _ _ hr]))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r : ℝ}

lemma dirWeight_cauchy (i : Fin d) (hr : 0 < r) {x : Space d} (hx : ‖x‖ ≤ 1) :
    r^(d+1)*(x i)^2*dirWeight r x ≤ 2*cauchyBox i r x := by
  let F (j : Fin d) := r*(1+(r*x j)^2)⁻¹
  have he : r^d*dirWeight r x = ∏ j, F j := by
    simp [F,dirWeight,Finset.prod_mul_distrib]
  have hE : cauchyBox i r x = (1+(x i)^2)⁻¹ * ∏ j ∈ Finset.univ.erase i, F j := by
    unfold cauchyBox
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [cauchyAxis]
    exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  have hx' := (PiLp.norm_apply_le x i).trans hx
  rw [Real.norm_eq_abs] at hx'
  have hu : (x i)^2 ≤ 1 := by nlinarith [sq_abs (x i),abs_nonneg (x i)]
  have hl : r * (x i)^2 * F i ≤ 2 * (1+(x i)^2)⁻¹ := by
    calc
      _ = (r*x i)^2 / (1+(r*x i)^2) := by unfold F; rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      _ ≤ _ := by rw [← div_eq_mul_inv]; exact (one_le_div (by positivity)).2 (by linarith)
  calc
    _ = r * (x i)^2 * (r^d * dirWeight r x) := by ring
    _ ≤ _ := by
      rw [he,← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),hE,
        ← mul_assoc _ (F i),← mul_assoc 2]
      exact mul_le_mul_of_nonneg_right hl (Finset.prod_nonneg (fun j _ => by unfold F; positivity))

def unitDisc (d : ℕ) := Metric.closedBall (0:Space d) 1

lemma unitDisc_compact (d : ℕ) : IsCompact (unitDisc d) := isCompact_closedBall _ _

lemma unitDisc_mem (x : Space d) : x ∈ unitDisc d ↔ ‖x‖ ≤ 1 := by
  simp [unitDisc,Metric.mem_closedBall]

lemma dirWeight_cauchy_sum (hr : 0 < r) {x : Space d} (hx : x ∈ unitDisc d) :
    r^(d+1) * (‖x‖^2*dirWeight r x) ≤ ∑ i : Fin d, 2*cauchyBox i r x := by
  have he : ‖x‖^2 = ∑ j, (x j)^2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq x
  rw [he,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => dirWeight_cauchy i hr ((unitDisc_mem x).1 hx)

lemma dirWeight_integral_bound (d : ℕ) (hr : 0 < r) :
    r^(d+1)*(∫ x in unitDisc d, ‖x‖^2 * dirWeight r x) ≤ d*(2*Real.pi^d) := by
  have ha (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun x => 2*cauchyBox i r x) :=
    (cauchyBox_int i hr).const_mul 2
  have hc : Continuous (fun x : Space d => r^(d+1)*(‖x‖^2*dirWeight r x)) :=
    continuous_const.mul ((continuous_id.norm.pow 2).mul (continuous_dirWeight r))
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hc.continuousOn.integrableOn_compact (unitDisc_compact d))
    (integrable_finsetSum _ ha).integrableOn (unitDisc_compact d).measurableSet
    (fun _ hx => dirWeight_cauchy_sum hr hx)).trans ?_
  have hn : 0 ≤ᵐ[volume] (fun x : Space d => ∑ i : Fin d, 2*cauchyBox i r x) := by
    refine Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (by norm_num) (Finset.prod_nonneg (fun j _ => cauchyAxis_nn _ _ hr _))
  refine (setIntegral_le_integral (integrable_finsetSum _ ha) hn).trans_eq ?_
  rw [integral_finsetSum _ ha]
  simp only [integral_const_mul,cauchyBox_mass _ hr,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r : ℝ}

def discMoment (d : ℕ) := ∫ x in unitDisc d, ‖x‖^2

lemma discMoment_pos (hd : 0 < d) : 0 < discMoment d := by
  have hi : IntegrableOn (fun x : Space d => ‖x‖^2) (unitDisc d) :=
    (continuous_id.norm.pow 2).continuousOn.integrableOn_compact (unitDisc_compact d)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg ‖x‖) hi).mpr
  have ho : IsOpen {x : Space d | ‖x‖ ∈ Ioo (0:ℝ) 1} := isOpen_Ioo.preimage continuous_norm
  have hp : {x : Space d | ‖x‖ ∈ Ioo (0:ℝ) 1}.Nonempty := by
    refine ⟨PiLp.single 2 (β := fun _ : Fin d => ℝ) ⟨0,hd⟩ (1/2:ℝ),?_⟩
    simp only [mem_ofPred_eq,mem_Ioo,PiLp.norm_single,Real.norm_eq_abs]
    norm_num
  refine (ho.measure_pos volume hp).trans_le (measure_mono ?_)
  exact fun x hx => ⟨pow_ne_zero 2 hx.1.ne',(unitDisc_mem x).2 hx.2.le⟩

lemma spin_int {f : Space d → ℝ} (hf : Continuous f) (x : Space d) :
    Integrable (fun g => f (rot g x)) (spinLaw d) := by
  have hc : Continuous (fun g => f (rot g x)) :=
    hf.comp (continuous_rot.comp (continuous_id.prodMk continuous_const))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma spin_radial_mean {f : Space d → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => ∫ g, f (rot g x) ∂spinLaw d) (unitDisc d) ∧
    (∫ x in unitDisc d, ∫ g, f (rot g x) ∂spinLaw d) = ∫ x in unitDisc d, f x := by
  let F (g : Spin d) (x : Space d) := f (rot g x)
  have hi : Integrable (Function.uncurry F) ((spinLaw d).prod (volume.restrict (unitDisc d))) := by
    have hc : Continuous (Function.uncurry F) := hf.comp continuous_rot
    have hv := hc.continuousOn.integrableOn_compact (μ := (spinLaw d).prod volume)
      (isCompact_univ.prod (unitDisc_compact d))
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hv
  have he (g : Spin d) : (∫ x in unitDisc d, F g x) = ∫ x in unitDisc d, f x := by
    have he' : (rot g) ⁻¹' unitDisc d = unitDisc d := by
      ext x
      simp only [mem_preimage,unitDisc_mem,LinearIsometryEquiv.norm_map]
    have h := (rot g).measurePreserving.setIntegral_preimage_emb
      (rot g).toHomeomorph.measurableEmbedding f (unitDisc d)
    rw [he'] at h
    exact h
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := F) hi]
  simp_rw [he]
  simp

def dirMean (r : ℝ) (u : Space d) := ∫ g, dirWeight r (rot g u) ∂spinLaw d

lemma dirMean_nn (r : ℝ) (u : Space d) : 0 ≤ dirMean r u :=
  integral_nonneg fun _ => dirWeight_nn _ _

lemma dirMean_le (r : ℝ) (u : Space d) : dirMean r u ≤ 1 := by
  refine (integral_mono (spin_int (continuous_dirWeight r) u) (integrable_const 1)
    (fun _ => dirWeight_le _ _)).trans_eq ?_
  simp

lemma dirMean_smul (r t : ℝ) (u : Space d) : dirMean r (t • u) = dirMean (r*t) u := by
  simp only [dirMean,map_smul,dirWeight_smul]

lemma dirMean_anti {r t : ℝ} (u : Space d) (hr : 0 ≤ r) (ht : r ≤ t) :
    dirMean t u ≤ dirMean r u :=
  integral_mono (spin_int (continuous_dirWeight t) u) (spin_int (continuous_dirWeight r) u)
    (fun _ => dirWeight_anti _ hr ht)

lemma dirMean_radial {u : Space d} (hu : ‖u‖ = 1) (hr : 0 < r) :
    discMoment d*dirMean r u ≤ ∫ x in unitDisc d, ‖x‖^2*dirWeight r x := by
  let f := fun x : Space d => ‖x‖^2*dirWeight r x
  have hf : Continuous f := (continuous_id.norm.pow 2).mul (continuous_dirWeight r)
  obtain ⟨hi,hj⟩ := spin_radial_mean hf
  rw [discMoment,← integral_mul_const]
  refine le_trans ?_ hj.le
  refine setIntegral_mono_on (((continuous_id.norm.pow 2).continuousOn.integrableOn_compact
    (unitDisc_compact d)).mul_const _) hi (unitDisc_compact d).measurableSet ?_
  intro x hx
  have he : ‖x‖ = ‖‖x‖ • u‖ := by rw [norm_smul,hu,Real.norm_of_nonneg (norm_nonneg _),mul_one]
  rw [spin_integral_eq he f]
  unfold f
  simp_rw [LinearIsometryEquiv.norm_map,← he,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  change dirMean r u ≤ dirMean r (‖x‖ • u)
  rw [dirMean_smul]
  exact dirMean_anti _ (by positivity) (mul_le_of_le_one_right hr.le ((unitDisc_mem x).1 hx))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {r t : ℝ}

def dirConstant (d : ℕ) := 2^(d+1) * (1 + d*(2*Real.pi^d)/discMoment d)

lemma dirConstant_ge (hd : 0 < d) : (2:ℝ)^(d+1) ≤ dirConstant d := by
  have hh := discMoment_pos hd
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

lemma dirConstant_nn (hd : 0 < d) : 0 ≤ dirConstant d :=
  le_trans (by positivity) (dirConstant_ge hd)

lemma dirMean_unit (hd : 0 < d) {u : Space d} (hu : ‖u‖ = 1) (hr : 0 < r) :
    (1+r)^(d+1) * dirMean r u ≤ dirConstant d := by
  rcases le_total r 1 with h|h
  · refine le_trans ?_ (dirConstant_ge hd)
    exact (mul_le_of_le_one_right (by positivity) (dirMean_le r u)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hj : r^(d+1) * dirMean r u ≤ d*(2*Real.pi^d)/discMoment d := by
    apply (le_div_iff₀ (discMoment_pos hd)).mpr
    rw [mul_assoc,mul_comm (dirMean r u)]
    exact (mul_le_mul_of_nonneg_left (dirMean_radial hu hr) (by positivity)).trans
      (dirWeight_integral_bound d hr)
  have h₁ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+r)
    (by linarith : 1+r ≤ 2*r) (d+1)
  refine (mul_le_mul_of_nonneg_right h₁ (dirMean_nn _ _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj.trans (le_add_of_nonneg_left (by norm_num))) (by positivity)

theorem direction_bound (hd : 0 < d) (u : Space d) (ht : 0 < t) :
    dirMean t u ≤ dirConstant d * ((1+t*‖u‖)^(d+1))⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  by_cases hu : u = 0
  · have hle : (1:ℝ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
    simpa only [hu,norm_zero,mul_zero,add_zero,one_pow,one_mul] using!
      (dirMean_le t u).trans (hle.trans (dirConstant_ge hd))
  have hp := norm_pos_iff.mpr hu
  let x := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have he : dirMean (t*‖u‖) x = dirMean t u := by
    rw [← dirMean_smul,show x = ‖u‖⁻¹ • u from rfl,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [← he]
  exact dirMean_unit hd hx (by positivity)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
lemma tsum_nn_expect {Ω κ : Type} [MeasurableSpace Ω] [Countable κ] {μ : Measure Ω}
    {F : κ → Ω → ℝ} {p : κ → ℝ} {A : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hn : ∀ i x, 0 ≤ F i x)
    (hp : ∀ i, (∫ x, F i x ∂μ) ≤ p i) (ha : HasSum p A) :
    Integrable (fun x => ∑' i, F i x) μ ∧ (∫ x, ∑' i, F i x ∂μ) ≤ A := by
  have hz (i : κ) : 0 ≤ ∫ x, F i x ∂μ := integral_nonneg (hn i)
  have hs := Summable.of_nonneg_of_le hz hp ha.summable
  have h := hasSum_integral_of_summable_integral_norm hi (by
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    exact hs)
  refine ⟨?_,hasSum_le hp h ha⟩
  by_contra hbad
  rw [integral_undef hbad] at h
  have hzero (i : κ) : F i =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (hn i) (hi i)).mp
    exact le_antisymm ((hs.le_tsum i (fun j _ => hz j)).trans_eq h.tsum_eq) (hz i)
  apply hbad
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [ae_all_iff.mpr hzero] with x hx
  have hh (i : κ) : F i x = 0 := hx i
  simp [hh]

lemma nonzeroPiece_nn (u : Space d) (v : ℝ) (k : Fin d → ℤ) : 0 ≤ nonzeroPiece u v k := by
  rw [nonzeroPiece]
  split_ifs
  · exact le_rfl
  exact mul_nonneg (Real.exp_pos _).le (sincWindow_nn u k)

lemma boxTail_basic (u : Space d) (v : ℝ) : Summable (nonzeroPiece u v) ∧
    0 ≤ boxTail v u ∧ boxTail v u ≤ sincBox v u := by
  have hh (k : Fin d → ℤ) : nonzeroPiece u v k ≤ modeHeat v (freqVector k)*sincWindow u k := by
    rw [nonzeroPiece]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (sincWindow_nn u k)
    exact le_rfl
  have hs := Summable.of_nonneg_of_le (nonzeroPiece_nn u v) hh (sincBox_sum u v).summable
  exact ⟨hs,tsum_nonneg (nonzeroPiece_nn u v),hasSum_le hh hs.hasSum (sincBox_sum u v)⟩

lemma boxTail_le_one (u : Space d) (v : ℝ) : boxTail v u ≤ 1 := by
  have h (k : Fin d → ℤ) : modeHeat v (freqVector k)*sincWindow u k ≤ sincWindow u k :=
    mul_le_of_le_one_left (sincWindow_nn u k) (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))
  exact (boxTail_basic u v).2.2.trans (hasSum_le h (sincBox_sum u v) (sinc_grid_sum u))

lemma continuous_sincWindow (k : Fin d → ℤ) : Continuous (fun u => sincWindow u k) := by
  apply continuous_finsetProd
  intro i _
  exact (Real.continuous_sinc.comp (continuous_const.mul
    ((EuclideanSpace.proj i).continuous.sub continuous_const))).pow 2

lemma boxTail_measurable (v : ℝ) : Measurable (fun u : Space d => boxTail v u) := by
  unfold boxTail
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp only [nonzeroPiece,hk,if_true]
    exact measurable_const
  simp only [nonzeroPiece,hk,if_false]
  exact measurable_const.mul (continuous_sincWindow k).measurable
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t T R : ℝ}

def angularTail (t R : ℝ) (u : Space d) (g : Spin d) := boxTail (t/R) (R • rot g u)

lemma angularTail_zero (t R : ℝ) (g : Spin d) : angularTail t R 0 g = 0 := by
  rw [angularTail,map_zero,smul_zero,boxTail_zero]

lemma angularTail_int (t R : ℝ) (u : Space d) : Integrable (angularTail t R u) (spinLaw d) := by
  have hc : Continuous (fun g => rot g u) :=
    continuous_rot.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable (angularTail t R u) :=
    (boxTail_measurable (t/R)).comp (hc.const_smul R).measurable
  exact (integrable_const (1:ℝ)).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (boxTail_basic _ _).2.1)
    (Eventually.of_forall fun _ => boxTail_le_one _ _)

lemma modeHeat_scaled (t : ℝ) (hr : 0 < R) (u : Space d) (g : Spin d) :
    modeHeat (t/R) (R • rot g u) = modeHeat t u := by
  unfold modeHeat
  rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map]
  congr 1
  field_simp

def spinError (d : ℕ) := (13254^d+(6627*16)^d)*dirConstant d

lemma spinError_nn (hd : 0 < d) : 0 ≤ spinError d :=
  mul_nonneg (by positivity) (dirConstant_nn hd)

lemma angularTail_mid (hd : 0 < d) (ht : 0 < t) (hT : t ≤ T) (hr : T ≤ R) (u : Space d) :
    (∫ g, angularTail t R u g ∂spinLaw d) ≤
      modeHeat t u + spinError d*(t/T)*((1+t*‖u‖)^(d+1))⁻¹ := by
  have hp := ht.trans_le hT
  have h := hp.trans_le hr
  have hi := spin_int (continuous_dirWeight t) u
  have h₁ (g : Spin d) : angularTail t R u g ≤ modeHeat t u +
      13254^d*(t/R)*dirWeight t (rot g u) := by
    have h' := sincBox_error (R • rot g u) (div_pos ht h)
      ((div_le_one h).mpr (hT.trans hr))
    rw [modeHeat_scaled t h,dirWeight_smul,div_mul_cancel₀ _ h.ne'] at h'
    refine (boxTail_basic _ _).2.2.trans ?_
    linarith only [(le_abs_self _).trans h']
  refine (integral_mono (angularTail_int t R u)
    ((integrable_const _).add (hi.const_mul _)) h₁).trans ?_
  rw [integral_add' (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (direction_bound hd u ht) (by positivity)).trans ?_
  rw [← mul_assoc,spinError,mul_right_comm ((13254:ℝ)^d)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (dirConstant_nn hd)) (div_le_div_of_nonneg_left ht.le hp hr)
      (by positivity) (spinError_nn hd)) (by positivity)

lemma angularTail_long (hd : 0 < d) (hT : 0 < T) (ht : T ≤ t)
    (hr : T ≤ R) (hr' : R ≤ 2*T) (u : Space d) :
    (∫ g, angularTail t R u g ∂spinLaw d) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*((1+T*‖u‖)^(d+1))⁻¹ := by
  have hp := hT.trans_le hr
  have hq := hT.trans_le ht
  have hv : 1/2 ≤ t/R := (le_div_iff₀ hp).2 (by linarith)
  have he : Real.exp (-(Real.pi/2)*(t/R)^2) ≤ Real.exp (-(Real.pi/8)*(t/T)^2) := by
    have h : t/T/2 ≤ t/R := by rw [div_div,mul_comm T]; exact div_le_div_of_nonneg_left hq.le hp hr'
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h 2) Real.pi_pos.le]
  have hi := spin_int (continuous_dirWeight T) u
  have h₁ (g : Spin d) : angularTail t R u g ≤ Real.exp (-(Real.pi/8)*(t/T)^2)*
      ((6627*16)^d * dirWeight T (rot g u)) := by
    have h := (boxTail_large (R • rot g u) hv).2
    rw [dirWeight_smul,one_mul] at h
    exact h.trans (mul_le_mul he (mul_le_mul_of_nonneg_left (dirWeight_anti _ hT.le hr)
      (by positivity)) (mul_nonneg (by positivity) (dirWeight_nn _ _)) (Real.exp_pos _).le)
  refine (integral_mono (angularTail_int t R u) ((hi.const_mul _).const_mul _) h₁).trans ?_
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (direction_bound hd u hT)
    (by positivity)) (by positivity)).trans ?_
  have hh : (6627*16)^d*dirConstant d ≤ spinError d :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (dirConstant_nn hd)
  rw [← mul_assoc ((6627*16:ℝ)^d),← mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t R T : ℝ} {n : ℕ}

def spinMode (Y : Fin n → Space d) (t R : ℝ) (w : reciprocal b) (g : Spin d) :=
  ‖cellMode b Y (w:Space d)‖^2*angularTail t R (w:Space d) g

def spinCost (Y : Fin n → Space d) (t R : ℝ) (g : Spin d) := ∑' w, spinMode b Y t R w g

lemma spinMode_int (Y : Fin n → Space d) (t R : ℝ) (w : reciprocal b) :
    Integrable (spinMode b Y t R w) (spinLaw d) :=
  (angularTail_int t R (w:Space d)).const_mul _

lemma spinMode_nn (Y : Fin n → Space d) (t R : ℝ) (w : reciprocal b) (g : Spin d) :
    0 ≤ spinMode b Y t R w g :=
  mul_nonneg (sq_nonneg _) (boxTail_basic _ _).2.1

lemma spinMode_mid (Y : Fin n → Space d) (hd : 0 < d) (ht : 0 < t)
    (hT : t ≤ T) (hr : T ≤ R) (w : reciprocal b) :
    (∫ g, spinMode b Y t R w g ∂spinLaw d) ≤
      residualMode b Y t w + spinError d*(t/T)*polyMode b Y t w := by
  rw [residualMode,polyMode]
  by_cases h : w = 0
  · simp [spinMode,h,angularTail_zero]
  rw [if_neg h,if_neg h,modeTerm]
  unfold spinMode
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (angularTail_mid hd ht hT hr _) (sq_nonneg _)).trans_eq ?_
  ring

lemma spinMode_long (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : T ≤ t) (hr : T ≤ R) (hr' : R ≤ 2*T) (w : reciprocal b) :
    (∫ g, spinMode b Y t R w g ∂spinLaw d) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*polyMode b Y T w := by
  rw [polyMode]
  by_cases h : w = 0
  · simp [spinMode,h,angularTail_zero]
  rw [if_neg h]
  unfold spinMode
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (angularTail_long hd hT ht hr hr' _) (sq_nonneg _)).trans_eq ?_
  ring

theorem spinCost_mid (Y : Fin n → Space d) (hd : 0 < d) (ht : 0 < t)
    (hT : t ≤ T) (hr : T ≤ R) :
    Integrable (spinCost b Y t R) (spinLaw d) ∧
    (∫ g, spinCost b Y t R g ∂spinLaw d) ≤
      rawDefect b Y t + spinError d*(t/T)*polyDefect b Y t := by
  have h := (residualMode_sum b Y ht).add
    ((polyDefect_le b Y ht).1.hasSum.mul_left (spinError d*(t/T)))
  exact tsum_nn_expect (spinMode_int b Y t R) (spinMode_nn b Y t R)
    (spinMode_mid b Y hd ht hT hr) h

theorem spinCost_long (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : T ≤ t) (hr : T ≤ R) (hr' : R ≤ 2*T) :
    Integrable (spinCost b Y t R) (spinLaw d) ∧
    (∫ g, spinCost b Y t R g ∂spinLaw d) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*polyDefect b Y T := by
  have h := (polyDefect_le b Y hT).1.hasSum.mul_left (spinError d*Real.exp (-(Real.pi/8)*(t/T)^2))
  exact tsum_nn_expect (spinMode_int b Y t R) (spinMode_nn b Y t R)
    (spinMode_long b Y hd hT ht hr hr') h
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
def torusLift (x : UnitAddTorus ι) : Space d :=
  (b.ofZLatticeBasis ℝ).equivFun.symm
    (fun i => ((AddCircle.measurableEquivIco (1:ℝ) 0 (x i)):ℝ))

lemma torusLift_coord (x : UnitAddTorus ι) (i : ι) :
    (b.ofZLatticeBasis ℝ).repr (torusLift b x) i =
    ((AddCircle.measurableEquivIco (1:ℝ) 0 (x i)):ℝ) := by
  unfold torusLift
  rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]

lemma torusLift_spec (x : UnitAddTorus ι) : torus b (torusLift b x) = x := by
  funext i
  change ((b.ofZLatticeBasis ℝ).repr (torusLift b x) i : UnitAddCircle) = x i
  rw [torusLift_coord]
  exact AddCircle.coe_equivIco

lemma torusLift_mem (x : UnitAddTorus ι) : torusLift b x ∈ domain b := by
  intro i
  rw [torusLift_coord]
  simpa using (AddCircle.measurableEquivIco (1:ℝ) 0 (x i)).property

lemma torusLift_measurable : Measurable (torusLift b) := by
  unfold torusLift
  exact (b.ofZLatticeBasis ℝ).equivFun.symm.continuous_of_finiteDimensional.measurable.comp
    (measurable_pi_lambda _ (fun i => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1:ℝ) 0).measurable.comp (measurable_pi_apply i))))

lemma torusLift_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ t, ‖torusLift b t‖ ≤ R := by
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded
    (b.ofZLatticeBasis ℝ)).exists_norm_le
  exact ⟨max R 0,le_max_right _ _,fun t => (hR _ (torusLift_mem b t)).trans (le_max_left _ _)⟩

lemma torusLift_sub (x : Space d) :
    ∃ z : L, torusLift b (torus b x) = (z:Space d)+x := by
  have h : torusLift b (torus b x)-x ∈ L := by
    rw [← torus_zero b,map_sub,torusLift_spec,sub_self]
  exact ⟨⟨_,h⟩,(sub_add_cancel _ _).symm⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
theorem shift_domain_meas (f : UnitAddTorus ι → ℂ) (t : UnitAddTorus ι) :
    ∫ x in domain b, f (torus b x + t) = ∫ x in domain b, f (torus b x) := by
  obtain ⟨z,rfl⟩ := (torus_open b).surjective t
  let g := fun x => f (torus b x)
  have h : ∀ (u : L) (x : Space d), g (u +ᵥ x) = g x :=
    fun u x => congrArg f (torus_add b x u)
  have e := ((domain_fd b).vadd_of_comm z).setIntegral_eq (domain_fd b) h
  change ∫ x in ((z +ᵥ ·) '' domain b), g x = _ at e
  rw [(measurePreserving_vadd z volume).setIntegral_image_emb
    (measurableEmbedding_const_vadd _) _ _] at e
  simpa [g,vadd_eq_add,map_add,add_comm] using e

theorem torus_mean_meas (f : UnitAddTorus ι → ℂ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x in domain b, f (torus b x) = (covol b:ℂ) * ∫ t, f t := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (domain b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (domain_finite b)⟩
  have h : Integrable (Function.uncurry fun t x => f (torus b x + t))
      ((volume : Measure (UnitAddTorus ι)).prod (volume.restrict (domain b))) := by
    apply (integrable_const C).mono'
    · exact (hf.comp (((torus_open b).continuous.comp continuous_snd).add
        continuous_fst).measurable).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => hC _
  have e := integral_integral_swap h
  simp_rw [shift_domain_meas b f,integral_add_left_eq_self] at e
  simpa [covol,smul_eq_mul] using e

theorem unfold_meas (f : Space d → ℂ) (hf : Measurable f) (hi : Integrable f) :
    ∫ x in domain b, ∑' z : L, f (z + x) = ∫ x, f x := by
  let g := fun (z : L) (x : Space d) => f (z+x)
  have hm (z : L) : AEStronglyMeasurable (g z) (volume.restrict (domain b)) :=
    (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have ht : ∑' z : L, ∫⁻ x in domain b, ‖g z x‖ₑ ≠ ∞ := by
    exact ((domain_fd b).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm ▸
      hi.hasFiniteIntegral.ne
  exact (integral_tsum hm ht).trans ((domain_fd b).integral_eq_tsum'' f hi).symm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
lemma latticeBall_finite (L : Submodule ℤ (Space d)) [DiscreteTopology L] (R : ℝ) :
    {z : L | ‖(z:Space d)‖ ≤ R}.Finite := by
  have hs := modeHeat_summable L one_pos
  have hh := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-(Real.pi*R^2))))
  refine (mem_cofinite.mp hh).subset ?_
  intro i hi
  change ¬ modeHeat 1 (i:Space d) < _
  rw [modeHeat,one_pow,mul_one,Real.exp_lt_exp,neg_lt_neg_iff,not_lt]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) Real.pi_pos.le

structure BoxFunction (f : Space d → ℂ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  radius : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0

variable {f : Space d → ℂ}

lemma BoxFunction.int (hf : BoxFunction f) : Integrable f := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨R,hR⟩ := hf.radius
  have hi : IntegrableOn f (Metric.closedBall 0 R) :=
    Integrable.mono' (integrableOn_const (C := C) (isCompact_closedBall (0:Space d) R).measure_lt_top.ne)
      hf.meas.aestronglyMeasurable (Eventually.of_forall hC)
  refine hi.integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  apply hR
  simpa [Metric.mem_closedBall] using hx

lemma BoxFunction.active (hf : BoxFunction f) (L : Submodule ℤ (Space d))
    [DiscreteTopology L] (A : ℝ) :
    ∃ S : Finset L, ∀ z ∉ S, ∀ x : Space d, ‖x‖ ≤ A → f (z+x) = 0 := by
  classical
  obtain ⟨R,hR⟩ := hf.radius
  refine ⟨(latticeBall_finite L (R+A)).toFinset,?_⟩
  intro z hz x hx
  simp only [Finite.mem_toFinset,mem_ofPred_eq,not_le] at hz
  have hh : ‖(z:Space d)‖ ≤ ‖(z:Space d)+x‖+‖x‖ := by
    simpa using norm_sub_le ((z:Space d)+x) x
  exact hR _ (by linarith)

lemma BoxFunction.sums (hf : BoxFunction f) (L : Submodule ℤ (Space d))
    [DiscreteTopology L] (x : Space d) : Summable fun z : L => f (z+x) := by
  obtain ⟨S,hS⟩ := hf.active L ‖x‖
  exact summable_of_ne_finset_zero (s := S) fun z hz => hS z hz x le_rfl

def foldWindow (f : Space d → ℂ) (t : UnitAddTorus ι) :=
  ∑' z : L, f (z+torusLift b t)

lemma foldWindow_apply (f : Space d → ℂ) (x : Space d) :
    foldWindow b f (torus b x) = ∑' z : L, f (z+x) := by
  obtain ⟨u,hu⟩ := torusLift_sub b x
  rw [foldWindow,hu]
  convert (Equiv.addRight u).tsum_eq (fun y : L => f (y+x)) using 1
  simp [add_assoc]

lemma foldWindow_meas (hf : BoxFunction f) : Measurable (foldWindow b f) := by
  unfold foldWindow
  apply Measurable.tsum
  intro z
  exact hf.meas.comp (measurable_const.add (torusLift_measurable b))

lemma foldWindow_bound (hf : BoxFunction f) :
    ∃ C : ℝ, ∀ t, ‖foldWindow b f t‖ ≤ C := by
  obtain ⟨A,_,hA⟩ := torusLift_bound b
  obtain ⟨S,hS⟩ := hf.active L A
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨∑ _z ∈ S, C, fun t => ?_⟩
  rw [foldWindow,tsum_eq_sum (s := S) (fun z hz => hS z hz _ (hA t))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hC _)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {f : Space d → ℂ} {n : ℕ}

def windowFT (f : Space d → ℂ) (u : Space d) := ∫ x, e (-⟪x,u⟫)*f x

lemma BoxFunction.mod_int (hf : BoxFunction f) (u : Space d) :
    Integrable (fun x => e (-⟪x,u⟫)*f x) := by
  have hc : Continuous (fun x => e (-⟪x,u⟫)) := by unfold e; fun_prop
  exact hf.int.norm.mono' (hc.measurable.mul hf.meas).aestronglyMeasurable
    (Eventually.of_forall fun x => by simp)

lemma foldWindow_coeff (hf : BoxFunction f) (u : reciprocal b) :
    (covol b:ℂ) * mFourierCoeff (foldWindow b f) (modeIndex b u) = windowFT f u := by
  let a := mFourier (-(modeIndex b u))
  let g : Space d → ℂ := fun x => a (torus b x) * f x
  have eg (x : Space d) : g x = e (-⟪x,(u:Space d)⟫) * f x := by
    simp [g,a,modeCharacter_neg]
  have gm : Measurable g :=
    (a.continuous.comp (torus_open b).continuous).measurable.mul hf.meas
  have gi : Integrable g := by
    rw [funext eg]
    exact hf.mod_int _
  obtain ⟨C,hC⟩ := foldWindow_bound b hf
  let F := fun t => a t * foldWindow b f t
  have hF : Measurable F := a.continuous.measurable.mul (foldWindow_meas b hf)
  have hB (t) : ‖F t‖ ≤ C := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((a.norm_coe_le_norm t).trans_eq
      mFourier_norm)).trans (hC t)
  have e₁ : (covol b:ℂ) * mFourierCoeff (foldWindow b f) (modeIndex b u) =
      ∫ x in domain b, F (torus b x) := (torus_mean_meas b F hF hB).symm
  have e₂ (x : Space d) : F (torus b x) = ∑' z : L, g (z+x) := by
    simp only [F,foldWindow_apply,g,torus_add,tsum_mul_left]
  rw [e₁]
  simp_rw [e₂]
  rw [unfold_meas b _ gm gi,funext eg]
  rfl

def shiftCloud (Y : Fin n → Space d) (f : Space d → ℂ) (x : Space d) :=
  ∑ i, f (x-Y i)

lemma BoxFunction.shiftCloud (hf : BoxFunction f) (Y : Fin n → Space d) :
    BoxFunction (shiftCloud Y f) := by
  constructor
  · unfold C27.Aux.Period.shiftCloud
    exact Finset.measurable_fun_sum _ fun _ _ => hf.meas.comp (measurable_id.sub measurable_const)
  · obtain ⟨C,hC⟩ := hf.bound
    exact ⟨∑ _i : Fin n, C,fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hC _)⟩
  obtain ⟨R,hR⟩ := hf.radius
  refine ⟨R + ∑ i, ‖Y i‖,fun x hx => Finset.sum_eq_zero fun i _ => hR _ ?_⟩
  have h₁ : ‖Y i‖ ≤ ∑ j, ‖Y j‖ :=
    Finset.single_le_sum (f := fun j => ‖Y j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h₂ : ‖x‖ ≤ ‖x-Y i‖+‖Y i‖ := by simpa using norm_add_le (x-Y i) (Y i)
  linarith

lemma shiftCloud_FT (hf : BoxFunction f) (Y : Fin n → Space d) (u : Space d) :
    windowFT (shiftCloud Y f) u = (∑ i, e (-⟪Y i,u⟫))*windowFT f u := by
  have he (i : Fin n) (x : Space d) :
      e (-⟪x,u⟫)*f (x-Y i) = e (-⟪Y i,u⟫)*(e (-⟪x-Y i,u⟫)*f (x-Y i)) := by
    rw [← mul_assoc,← e_add,inner_sub_left]
    congr 2
    ring
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => e (-⟪x,u⟫)*f (x-Y i)) := by
    simp_rw [he]
    exact ((hf.mod_int u).comp_sub_right (Y i)).const_mul _
  unfold windowFT shiftCloud
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [he]
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => e (-⟪x,u⟫)*f x)]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {f : Space d → ℂ} {n : ℕ}

def cloudWindow (Y : Fin n → Space d) (f : Space d → ℂ) :=
  foldWindow b (shiftCloud Y f)

lemma cloudWindow_coeff (hf : BoxFunction f) (Y : Fin n → Space d) (w : reciprocal b) :
    mFourierCoeff (cloudWindow b Y f) (modeIndex b w) =
      cellMode b Y (w:Space d)*windowFT f (w:Space d) := by
  apply mul_left_cancel₀ (show (covol b:ℂ) ≠ 0 by exact_mod_cast (covol_pos b).ne')
  rw [cloudWindow,foldWindow_coeff b (hf.shiftCloud Y),shiftCloud_FT hf,cellMode,
    ← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (covol_pos b).ne')]

lemma cloudWindow_mean (hf : BoxFunction f) (Y : Fin n → Space d) :
    (∫ t, cloudWindow b Y f t) = (cellDensity b n:ℂ) * ∫ x, f x := by
  have h : modeIndex b 0 = 0 := by
    funext i
    apply Int.cast_injective (α := ℝ)
    simp [modeIndex_apply]
  simpa [h,mFourierCoeff,mFourier_zero,cellMode,windowFT,cellDensity] using
    cloudWindow_coeff b hf Y 0

lemma cloudWindow_L2 (hf : BoxFunction f) (Y : Fin n → Space d) :
    MemLp (cloudWindow b Y f) 2 volume := by
  obtain ⟨C,hC⟩ := foldWindow_bound b (hf.shiftCloud Y)
  exact MemLp.of_bound (foldWindow_meas b (hf.shiftCloud Y)).aestronglyMeasurable C
    (Eventually.of_forall hC)

lemma torusParseval (F : UnitAddTorus ι → ℂ) (hF : MemLp F 2 volume) :
    HasSum (fun j => ‖mFourierCoeff F j‖^2) (∫ t, ‖F t‖^2) := by
  let G := hF.toLp F
  have he : (G : UnitAddTorus ι → ℂ) =ᵐ[volume] F := hF.coeFn_toLp
  have hi : (∫ t, ‖G t‖^2) = ∫ t, ‖F t‖^2 := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  rw [← hi]
  refine (hasSum_sq_mFourierCoeff G).congr_fun fun j => ?_
  have hh : mFourierCoeff G j = mFourierCoeff F j := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  rw [hh]

theorem cloudWindow_parseval (hf : BoxFunction f) (Y : Fin n → Space d) :
    HasSum (fun w : reciprocal b => ‖cellMode b Y (w:Space d)‖^2 *
      ‖windowFT f (w:Space d)‖^2) (∫ t, ‖cloudWindow b Y f t‖^2) := by
  let a := Equiv.ofBijective (modeIndex b) (modeIndex_bij b)
  have h := torusParseval (cloudWindow b Y f) (cloudWindow_L2 b hf Y)
  refine (a.hasSum_iff.mpr h).congr_fun fun w => ?_
  change _ = ‖mFourierCoeff (cloudWindow b Y f) (modeIndex b w)‖^2
  rw [cloudWindow_coeff b hf Y,norm_mul,mul_pow]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
def basicInterval : Set ℝ := Ioc (-(1/2)) (1/2)

def basicCube (d : ℕ) : Set (Space d) := {x | ∀ i, x i ∈ basicInterval}

def boxCharacter (a : ℝ) (x : ℝ) := basicInterval.indicator (fun t => e (a*t)) x

def cubeCharacter (v : Space d) := (basicCube d).indicator (fun x => e ⟪x,v⟫)

lemma basicCube_meas (d : ℕ) : MeasurableSet (basicCube d) := by
  unfold basicCube
  rw [ofPred_forall]
  exact MeasurableSet.iInter (fun i => (EuclideanSpace.proj i).continuous.measurable measurableSet_Ioc)

lemma basicCube_norm {x : Space d} (hx : x ∈ basicCube d) : ‖x‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  have he : ‖x‖^2 = ∑ i, (x i)^2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq x
  rw [he]
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hx i
      unfold basicInterval at hi
      rw [mem_Ioc] at hi
      nlinarith [hi.1,hi.2]
    _ = _ := by simp

lemma boxCharacter_mass (a : ℝ) : (∫ x, boxCharacter a x) = (sincCard a:ℂ) := by
  rw [← sinc_exp,intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
  exact integral_indicator measurableSet_Ioc

lemma cubeCharacter_eq (v x : Space d) :
    cubeCharacter v x = ∏ i, boxCharacter (v i) (x i) := by
  classical
  by_cases hx : x ∈ basicCube d
  · rw [cubeCharacter,indicator_of_mem hx]
    have hi (i : Fin d) : boxCharacter (v i) (x i) = e (v i*x i) :=
      indicator_of_mem (hx i) _
    simp_rw [hi]
    unfold e
    rw [← Complex.exp_sum,PiLp.inner_apply]
    simp [Finset.mul_sum,mul_comm]
  rw [cubeCharacter,indicator_of_notMem hx]
  change ¬ ∀ i, x i ∈ basicInterval at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

lemma cubeCharacter_mass (v : Space d) :
    (∫ x, cubeCharacter v x) = ∏ i, (sincCard (v i):ℂ) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ => ∏ i, boxCharacter (v i) (y i))
  simp_rw [cubeCharacter_eq]
  exact h.trans ((integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
    (fun j => boxCharacter (v j))).trans (by simp_rw [boxCharacter_mass]))

lemma cubeCharacter_meas (v : Space d) : Measurable (cubeCharacter v) :=
  Measurable.indicator (by unfold e; fun_prop) (basicCube_meas d)

lemma cubeCharacter_bound (v x : Space d) : ‖cubeCharacter v x‖ ≤ 1 := by
  by_cases h : x ∈ basicCube d
  · rw [cubeCharacter,indicator_of_mem h,norm_e]
  rw [cubeCharacter,indicator_of_notMem h,norm_zero]
  exact zero_le_one
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {R : ℝ}

def cropAxis (R : ℝ) (g : Spin d) (x : Space d) : Space d := R⁻¹ • rot g x

def cropWindow (R : ℝ) (g : Spin d) (k : Fin d → ℤ) (x : Space d) :=
  cubeCharacter (freqVector k) (cropAxis R g x)

lemma cropAxis_cont (R : ℝ) (g : Spin d) : Continuous (cropAxis R g) :=
  (rot g).continuous.const_smul R⁻¹

lemma cropAxis_radius (hR : 0 < R) (g : Spin d) {x : Space d}
    (hx : cropAxis R g x ∈ basicCube d) : ‖x‖ ≤ R * Real.sqrt d := by
  have h := basicCube_norm hx
  rw [cropAxis,norm_smul,Real.norm_of_nonneg (by positivity),LinearIsometryEquiv.norm_map,
    inv_mul_le_iff₀ hR] at h
  exact h

lemma cropWindow_box (hR : 0 < R) (g : Spin d) (k : Fin d → ℤ) :
    BoxFunction (cropWindow R g k) := by
  refine ⟨(cubeCharacter_meas _).comp (cropAxis_cont R g).measurable,
    ⟨1,fun x => cubeCharacter_bound _ _⟩, R * Real.sqrt d, ?_⟩
  intro x hx
  have hs : cropAxis R g x ∉ basicCube d := fun h => hx.not_ge (cropAxis_radius hR g h)
  rw [cropWindow,cubeCharacter,indicator_of_notMem hs]

lemma cropAxis_integral (hR : 0 < R) (g : Spin d) (f : Space d → ℂ) :
    (∫ x, f (cropAxis R g x)) = (R:ℂ)^d * ∫ x, f x := by
  have h := (rot g).measurePreserving.integral_comp (rot g).toHomeomorph.measurableEmbedding
    (fun x => f (R⁻¹ • x))
  refine h.trans ?_
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hR.le,finrank_euclideanSpace_fin,
    Complex.real_smul,Complex.ofReal_pow]

lemma cropAxis_inner (hR : 0 < R) (g : Spin d) (x u : Space d) :
    ⟪cropAxis R g x, R • rot g u⟫ = ⟪x,u⟫ := by
  rw [cropAxis,real_inner_smul_left,real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map,inv_mul_cancel_left₀ hR.ne']

lemma cropWindow_phase (hR : 0 < R) (g : Spin d) (k : Fin d → ℤ) (x u : Space d) :
    e (-⟪x,u⟫)*cropWindow R g k x =
      cubeCharacter (freqVector k - R • rot g u) (cropAxis R g x) := by
  by_cases hx : cropAxis R g x ∈ basicCube d
  · rw [cropWindow,cubeCharacter,cubeCharacter,indicator_of_mem hx,indicator_of_mem hx,← e_add,
      inner_sub_right,cropAxis_inner hR,sub_eq_add_neg,add_comm]
  simp [cropWindow,cubeCharacter,hx]

lemma cropWindow_FT (hR : 0 < R) (g : Spin d) (k : Fin d → ℤ) (u : Space d) :
    windowFT (cropWindow R g k) u =
      (R:ℂ)^d * ∏ i, (sincCard ((R • rot g u) i-k i):ℂ) := by
  unfold windowFT
  simp_rw [cropWindow_phase hR]
  rw [cropAxis_integral hR,cubeCharacter_mass]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change (sincCard (k i-(R • rot g u) i):ℂ) = _
  rw [← neg_sub,sincCard,mul_neg,Real.sinc_neg]
  rfl

lemma cropWindow_power (hR : 0 < R) (g : Spin d) (k : Fin d → ℤ) (u : Space d) :
    ‖windowFT (cropWindow R g k) u‖^2 = (R^d)^2 * sincWindow (R • rot g u) k := by
  rw [cropWindow_FT hR,norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hR,norm_prod,← Finset.prod_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,sincWindow]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {R : ℝ}

def cropCoeff (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (k : Fin d → ℤ)
    (s : UnitAddTorus ι) := cloudWindow b Y (cropWindow R g k) s / (R:ℂ)^d

def cutPower (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (k : Fin d → ℤ) :=
  ∫ s, ‖cropCoeff b Y R g k s‖^2

lemma cropCoeff_meas (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d) (k : Fin d → ℤ) :
    Measurable (cropCoeff b Y R g k) :=
  (foldWindow_meas b ((cropWindow_box hR g k).shiftCloud Y)).div_const _

lemma cropCoeff_mean (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d) :
    (∫ s, cropCoeff b Y R g 0 s) = (cellDensity b n:ℂ) := by
  have h : windowFT (cropWindow R g 0) 0 = (R:ℂ)^d := by
    rw [cropWindow_FT hR]
    simp [sincCard]
  simp only [windowFT,inner_zero_right,neg_zero,e_zero,one_mul] at h
  unfold cropCoeff
  rw [integral_div,cloudWindow_mean b (cropWindow_box hR g _) Y,h,
    mul_div_cancel_right₀ _ (by exact_mod_cast (pow_pos hR d).ne')]

lemma cropCoeff_le (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d)
    (k : Fin d → ℤ) (s : UnitAddTorus ι) :
    ‖cropCoeff b Y R g k s‖ ≤ ‖cropCoeff b Y R g 0 s‖ := by
  have hf := cropWindow_box hR g k
  have hh := cropWindow_box hR g 0
  let x := torusLift b s
  let p (z : L) (j : Fin d → ℤ) (i : Fin n) := cropWindow R g j ((z:Space d)+x-Y i)
  have he (z : L) (i : Fin n) : (↑‖p z k i‖:ℂ) = p z 0 i := by
    by_cases hx : cropAxis R g ((z:Space d)+x-Y i) ∈ basicCube d
    · have hz : freqVector (0 : Fin d → ℤ) = 0 := by
        ext i
        change ((0:ℤ):ℝ) = 0
        simp
      simp [p,cropWindow,cubeCharacter,hx,hz]
    simp [p,cropWindow,cubeCharacter,hx]
  have hp (z : L) : ‖shiftCloud Y (cropWindow R g k) ((z:Space d)+x)‖ ≤
      ‖shiftCloud Y (cropWindow R g 0) ((z:Space d)+x)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    change ∑ i, ‖p z k i‖ = ‖∑ i, p z 0 i‖
    simp_rw [← he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  have he' (z : L) : (↑‖shiftCloud Y (cropWindow R g 0) ((z:Space d)+x)‖:ℂ) =
      shiftCloud Y (cropWindow R g 0) ((z:Space d)+x) := by
    change (↑‖∑ i, p z 0 i‖:ℂ) = ∑ i, p z 0 i
    simp_rw [← he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  have h₁ := (hf.shiftCloud Y).sums L x
  have h₂ := (hh.shiftCloud Y).sums L x
  rw [cropCoeff,cropCoeff,norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_tsum_le_tsum_norm h₁.norm).trans ((h₁.norm.tsum_le_tsum hp h₂.norm).trans_eq ?_)
  let F (z : L) := shiftCloud Y (cropWindow R g 0) ((z:Space d)+x)
  change ∑' z, ‖F z‖ = ‖∑' z, F z‖
  have hF : ((∑' z, ‖F z‖ : ℝ):ℂ) = ∑' z, F z := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr he'
  rw [← hF,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {R : ℝ}

theorem cropCoeff_parseval (Y : Fin n → Space d) (hR : 0 < R)
    (g : Spin d) (k : Fin d → ℤ) :
    HasSum (fun w : reciprocal b =>
      ‖cellMode b Y (w:Space d)‖^2 * sincWindow (R • rot g (w:Space d)) k)
      (cutPower b Y R g k) := by
  have h := (cloudWindow_parseval b (cropWindow_box hR g k) Y).div_const ((R^d)^2)
  unfold cutPower cropCoeff
  simp_rw [norm_div,div_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  rw [integral_div]
  refine h.congr_fun fun w => ?_
  rw [cropWindow_power hR]
  field_simp

lemma cutPower_int (Y : Fin n → Space d) (hR : 0 < R)
    (g : Spin d) (k : Fin d → ℤ) :
    Integrable (fun s => ‖cropCoeff b Y R g k s‖^2) := by
  have h := cloudWindow_L2 b (cropWindow_box hR g k) Y
  unfold cropCoeff
  simp_rw [norm_div,div_pow]
  have hi : MemLp (cloudWindow b Y (cropWindow R g k)) (↑(2:ℕ)) volume := by
    simpa using h
  exact (hi.integrable_norm_pow (by decide)).div_const _

lemma cutPower_le (Y : Fin n → Space d) (hR : 0 < R)
    (g : Spin d) (k : Fin d → ℤ) : cutPower b Y R g k ≤ cutPower b Y R g 0 :=
  integral_mono (cutPower_int b Y hR g k) (cutPower_int b Y hR g 0) (fun s =>
    pow_le_pow_left₀ (norm_nonneg _) (cropCoeff_le b Y hR g k s) 2)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {v : ℝ}

lemma gridOne_heat (hv : 0 < v) : Summable fun k : ℤ => sincHeat (v*k) := by
  let a := min v 1
  have ha : 0 < a := lt_min hv one_pos
  have hh : Summable fun k : ℤ => sincHeat (a*k) := by
    have h := (sincGaussian_sum ha (min_le_right _ _)).1.div_const (a^2)
    refine h.congr fun k => ?_
    rw [sincGaussian,mul_div_cancel_left₀ _ (by positivity)]
  refine Summable.of_nonneg_of_le (fun k => (sincHeat_pos _).le) ?_ hh
  intro k
  unfold sincHeat
  rw [Real.exp_le_exp,neg_le_neg_iff,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (min_le_left _ _) _) (sq_nonneg _))
    Real.pi_pos.le

lemma grid_heat (d : ℕ) (hv : 0 < v) :
    Summable fun k : Fin d → ℤ => modeHeat v (freqVector k) := by
  have h := series_fin_product (fun _ : Fin d => fun j : ℤ => sincHeat (v*j))
    (fun _ => ∑' j : ℤ, sincHeat (v*j)) (fun _ => (gridOne_heat hv).hasSum)
  exact h.summable.congr fun k => sincHeat_prod (freqVector k) v

open scoped Classical

def gridTail (v : ℝ) (k : Fin d → ℤ) :=
  if k = 0 then 0 else modeHeat v (freqVector k)

lemma gridTail_nn (v : ℝ) (k : Fin d → ℤ) : 0 ≤ gridTail v k := by
  unfold gridTail
  split_ifs
  · exact le_rfl
  exact (Real.exp_pos _).le

lemma gridTail_sum (d : ℕ) (hv : 0 < v) : Summable (gridTail (d := d) v) := by
  refine Summable.of_nonneg_of_le (gridTail_nn _) ?_ (grid_heat d hv)
  intro k
  unfold gridTail
  split_ifs
  · exact (Real.exp_pos _).le
  exact le_rfl

lemma gridTail_window (u : Space d) (v : ℝ) (k : Fin d → ℤ) :
    gridTail v k * sincWindow u k = nonzeroPiece u v k := by
  by_cases hk : k = 0 <;> simp [hk,gridTail,nonzeroPiece]

lemma gridPower_sum (Y : Fin n → Space d) {R : ℝ} (hR : 0 < R) (hv : 0 < v) (g : Spin d) :
    Summable fun k => gridTail v k * cutPower b Y R g k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (gridTail_nn _ _)
    (integral_nonneg (fun _ => sq_nonneg _))) ?_ ((gridTail_sum d hv).mul_right (cutPower b Y R g 0))
  exact fun k => mul_le_mul_of_nonneg_left (cutPower_le b Y hR g k) (gridTail_nn _ _)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {t R : ℝ}

def cutMatrix (Y : Fin n → Space d) (t R : ℝ) (g : Spin d) (k : Fin d → ℤ) (w : reciprocal b) :=
  ‖cellMode b Y (w:Space d)‖^2 * nonzeroPiece (R • rot g (w:Space d)) (t/R) k

lemma cutMatrix_row (Y : Fin n → Space d) (hR : 0 < R) (t : ℝ)
    (g : Spin d) (k : Fin d → ℤ) :
    HasSum (cutMatrix b Y t R g k) (gridTail (t/R) k * cutPower b Y R g k) := by
  refine ((cropCoeff_parseval b Y hR g k).mul_left (gridTail (t/R) k)).congr_fun fun w => ?_
  rw [cutMatrix,← gridTail_window,mul_left_comm]

lemma cutMatrix_col (Y : Fin n → Space d) (t R : ℝ)
    (g : Spin d) (w : reciprocal b) :
    (∑' k, cutMatrix b Y t R g k w) = spinMode b Y t R w g := by
  unfold cutMatrix spinMode angularTail boxTail
  rw [tsum_mul_left]

lemma cutMatrix_sum (Y : Fin n → Space d) (hR : 0 < R) (ht : 0 < t) (g : Spin d) :
    Summable (Function.uncurry (cutMatrix b Y t R g)) := by
  have hn : 0 ≤ Function.uncurry (cutMatrix b Y t R g) :=
    fun _ => mul_nonneg (sq_nonneg _) (nonzeroPiece_nn _ _ _)
  refine (summable_prod_of_nonneg hn).mpr ⟨fun k => (cutMatrix_row b Y hR t g k).summable,?_⟩
  exact (gridPower_sum b Y hR (div_pos ht hR) g).congr
    fun k => (cutMatrix_row b Y hR t g k).tsum_eq.symm

lemma cutMatrix_swap (Y : Fin n → Space d) (hR : 0 < R) (ht : 0 < t) (g : Spin d) :
    (∑' k, gridTail (t/R) k * cutPower b Y R g k) = spinCost b Y t R g := by
  have h := (cutMatrix_sum b Y hR ht g).tsum_comm
  simp_rw [(cutMatrix_row b Y hR t g _).tsum_eq,cutMatrix_col] at h
  exact h.symm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {t R T : ℝ}

def shiftedTerm (Y : Fin n → Space d) (t R : ℝ) (g : Spin d)
    (k : Fin d → ℤ) (s : UnitAddTorus ι) :=
  gridTail (t/R) k * ‖cropCoeff b Y R g k s‖^2

def shiftedCost (Y : Fin n → Space d) (t R : ℝ) (g : Spin d)
    (s : UnitAddTorus ι) := ∑' k, shiftedTerm b Y t R g k s

lemma shiftedTerm_int (Y : Fin n → Space d) (t : ℝ) (hR : 0 < R) (g : Spin d)
    (k : Fin d → ℤ) : Integrable (shiftedTerm b Y t R g k) :=
  (cutPower_int b Y hR g k).const_mul _

lemma shiftedTerm_nn (Y : Fin n → Space d) (t R : ℝ) (g : Spin d)
    (k : Fin d → ℤ) (s : UnitAddTorus ι) :
    0 ≤ shiftedTerm b Y t R g k s :=
  mul_nonneg (gridTail_nn _ _) (sq_nonneg _)

lemma shiftedTerm_mean (Y : Fin n → Space d) (t R : ℝ) (g : Spin d) (k : Fin d → ℤ) :
    (∫ s, shiftedTerm b Y t R g k s) = gridTail (t/R) k * cutPower b Y R g k := by
  unfold shiftedTerm cutPower
  rw [integral_const_mul]

theorem shiftedCost_mean (Y : Fin n → Space d) (hR : 0 < R) (ht : 0 < t) (g : Spin d) :
    Integrable (shiftedCost b Y t R g) ∧ (∫ s, shiftedCost b Y t R g s) = spinCost b Y t R g := by
  have hi := shiftedTerm_int b Y t hR g
  have hs := gridPower_sum b Y hR (div_pos ht hR) g
  refine ⟨(tsum_nn_expect hi (shiftedTerm_nn b Y t R g)
    (fun k => (shiftedTerm_mean b Y t R g k).le) hs.hasSum).1,?_⟩
  have h := integral_tsum_of_summable_integral_norm hi (by
    simp_rw [Real.norm_of_nonneg (shiftedTerm_nn b Y t R g _ _),shiftedTerm_mean]
    exact hs)
  simp_rw [shiftedTerm_mean] at h
  exact h.symm.trans (cutMatrix_swap b Y hR ht g)

theorem shiftedCost_mid (Y : Fin n → Space d) (hd : 0 < d) (ht : 0 < t) (hT : t ≤ T)
    (hr : T ≤ R) :
    (∫ g, ∫ s, shiftedCost b Y t R g s ∂volume ∂spinLaw d) ≤
      rawDefect b Y t + spinError d*(t/T)*polyDefect b Y t := by
  simp_rw [(shiftedCost_mean b Y ((ht.trans_le hT).trans_le hr) ht _).2]
  exact (spinCost_mid b Y hd ht hT hr).2

theorem shiftedCost_long (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T) (ht : T ≤ t)
    (hr : T ≤ R) (hr' : R ≤ 2*T) :
    (∫ g, ∫ s, shiftedCost b Y t R g s ∂volume ∂spinLaw d) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*polyDefect b Y T := by
  simp_rw [(shiftedCost_mean b Y (hT.trans_le hr) (hT.trans_le ht) _).2]
  exact (spinCost_long b Y hd hT ht hr hr').2
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R : ℝ}

abbrev unitFrame (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
abbrev unitNodes (d : ℕ) := Submodule.span ℤ (Set.range (unitFrame d).toBasis)
abbrev periodNodes (d : ℕ) (hR : 0 < R) := scaleGrid (unitNodes d) hR
abbrev periodBasis (d : ℕ) (hR : 0 < R) :=
  scaleBasis (Module.Free.chooseBasis ℤ (unitNodes d)) hR

lemma unitNodes_integer (x : Space d) : x ∈ unitNodes d ↔ ∀ i, isInteger (x i) := by
  rw [unitNodes,cube_integer]
  simp only [unitFrame,EuclideanSpace.basisFun_inner]

lemma unitNodes_range (x : Space d) : x ∈ unitNodes d ↔ ∃ k, freqVector k = x := by
  rw [unitNodes_integer]
  constructor
  · intro h
    unfold isInteger at h
    choose k hk using h
    exact ⟨k,by ext i; exact hk i⟩
  rintro ⟨k,rfl⟩ i
  exact ⟨k i,rfl⟩

lemma freqVector_injective (d : ℕ) : Function.Injective (freqVector (d := d)) := by
  intro k l h
  funext i
  apply Int.cast_injective (α := ℝ)
  exact congrArg (fun x : Space d => x i) h

lemma freqVector_zero (d : ℕ) : freqVector (0 : Fin d → ℤ) = 0 := by
  ext i
  change ((0:ℤ):ℝ) = 0
  simp

lemma periodNodes_grid (d : ℕ) (hR : 0 < R) : cubicGrid (periodNodes d hR) R := by
  have h : cubicGrid (unitNodes d) 1 := by
    refine ⟨unitFrame d,fun x => ?_⟩
    rw [unitNodes,cube_integer]
    simp only [isInteger,one_mul]
    exact forall_congr' fun i => exists_congr fun k => eq_comm
  simpa only [mul_one] using h.scale hR

lemma periodBasis_covol (d : ℕ) (hR : 0 < R) : covol (periodBasis d hR) = R^d := by
  rw [periodBasis,scale_covol,dual_covol _ (cube_dual (unitFrame d)),mul_one]

lemma periodNodes_range (hR : 0 < R) (x : Space d) :
    x ∈ periodNodes d hR ↔ ∃ k, R • freqVector k = x := by
  change (R⁻¹ • x ∈ unitNodes d) ↔ _
  rw [unitNodes_range]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h,smul_inv_smul₀ hR.ne']
  rw [← h,inv_smul_smul₀ hR.ne']

lemma unitNodes_self (x : Space d) :
    x ∈ unitNodes d ↔ ∀ y ∈ unitNodes d, isInteger ⟪x,y⟫ := by
  have h := cube_dual (unitFrame d) x
  change (∃ u ∈ unitNodes d, u = x) ↔ _ at h
  rw [exists_eq_right] at h
  exact h

lemma periodBasis_dual (hR : 0 < R) (x : Space d) :
    x ∈ reciprocal (periodBasis d hR) ↔ R • x ∈ unitNodes d := by
  rw [reciprocal_iff,unitNodes_self]
  constructor
  · intro h y hy
    have h' : R • y ∈ periodNodes d hR := by
      change R⁻¹ • R • y ∈ unitNodes d
      rwa [inv_smul_smul₀ hR.ne']
    rw [real_inner_smul_left,← real_inner_smul_right]
    exact h _ h'
  intro h y hy
  change R⁻¹ • y ∈ unitNodes d at hy
  have h' := h _ hy
  rwa [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hR.ne'] at h'
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R : ℝ}

def periodDual (hR : 0 < R) (k : Fin d → ℤ) : reciprocal (periodBasis d hR) :=
  ⟨R⁻¹ • freqVector k,by
    rw [periodBasis_dual,smul_inv_smul₀ hR.ne',unitNodes_range]
    exact ⟨k,rfl⟩⟩

lemma periodDual_scaled (hR : 0 < R) (k : Fin d → ℤ) :
    R • (periodDual hR k : Space d) = freqVector k :=
  smul_inv_smul₀ hR.ne' _

lemma periodDual_bij (d : ℕ) (hR : 0 < R) :
    Function.Bijective (periodDual (d := d) hR) := by
  constructor
  · intro k l h
    apply freqVector_injective d
    rw [← periodDual_scaled hR k,h,periodDual_scaled]
  intro w
  obtain ⟨k,hk⟩ := (unitNodes_range _).mp ((periodBasis_dual hR _).mp w.property)
  refine ⟨k,Subtype.ext ?_⟩
  change R⁻¹ • freqVector k = (w:Space d)
  rw [hk,inv_smul_smul₀ hR.ne']

lemma periodDual_zero (hR : 0 < R) (k : Fin d → ℤ) : periodDual hR k = 0 ↔ k = 0 := by
  have h : periodDual hR (0 : Fin d → ℤ) = 0 := by
    apply Subtype.ext
    change R⁻¹ • freqVector (0 : Fin d → ℤ) = 0
    rw [freqVector_zero,smul_zero]
  rw [← h,(periodDual_bij d hR).1.eq_iff]

lemma periodDual_heat (hR : 0 < R) (t : ℝ) (k : Fin d → ℤ) :
    modeHeat t (periodDual hR k : Space d) = modeHeat (t/R) (freqVector k) := by
  change modeHeat t (R⁻¹ • freqVector k) = _
  unfold modeHeat
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_mul_inv]
  congr 1
  ring

lemma period_residual {n : ℕ} (hR : 0 < R) (Y : Fin n → Space d) (t : ℝ) (k : Fin d → ℤ) :
    residualMode (periodBasis d hR) Y t (periodDual hR k) =
    gridTail (t/R) k * ‖cellMode (periodBasis d hR) Y (R⁻¹ • freqVector k)‖^2 := by
  classical
  simp only [residualMode,periodDual_zero,gridTail]
  split_ifs
  · rw [zero_mul]
  rw [modeTerm,periodDual_heat,mul_comm]
  rfl

lemma period_residual_sum {n : ℕ} (hR : 0 < R) (Y : Fin n → Space d) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => gridTail (t/R) k * ‖cellMode (periodBasis d hR) Y
      (R⁻¹ • freqVector k)‖^2) (rawDefect (periodBasis d hR) Y t) := by
  let a := Equiv.ofBijective (periodDual hR) (periodDual_bij d hR)
  exact (a.hasSum_iff.mpr (residualMode_sum _ Y ht)).congr_fun (fun k => (period_residual hR Y _ k).symm)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R P : ℝ} {n : ℕ}

def inCrop (R : ℝ) (x : Space d) := R⁻¹ • x ∈ basicCube d

lemma inCrop_iff (hR : 0 < R) (x : Space d) :
    inCrop R x ↔ ∀ i, x i ∈ Ioc (-(R/2)) (R/2) := by
  apply forall_congr'
  intro i
  change -(1/2) < R⁻¹*x i ∧ R⁻¹*x i ≤ 1/2 ↔ -(R/2) < x i ∧ x i ≤ R/2
  rw [lt_inv_mul_iff₀ hR,inv_mul_le_iff₀ hR]
  rw [show R * (-(1/2)) = -(R/2) by ring,show R * (1/2) = R/2 by ring]

lemma inCrop_dist (hR : 0 < R) {x y : Space d} (hx : inCrop R x) (hy : inCrop R y)
    (i : Fin d) : |x i-y i| < R := by
  obtain ⟨h₁,h₂⟩ := (inCrop_iff hR x).mp hx i
  obtain ⟨h₃,h₄⟩ := (inCrop_iff hR y).mp hy i
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma inCrop_distinct (hR : 0 < R) (hP : 0 < P) (h : R ≤ P)
    {x y : Space d} (hx : inCrop R x) (hy : inCrop R y)
    (z : periodNodes d hP) (he : (z:Space d)+(y-x) = 0) : x = y ∧ z = 0 := by
  obtain ⟨k,hk⟩ := (periodNodes_range hP (z:Space d)).mp z.property
  have h₀ : k = 0 := by
    funext i
    have hc : P * (k i:ℝ) + (y i-x i) = 0 := by
      rw [← hk] at he
      exact congrArg (fun v : Space d => v i) he
    have h₁ := inCrop_dist hR hy hx i
    rw [show y i-x i = -(P*(k i:ℝ)) by linarith,abs_neg,abs_mul,abs_of_pos hP] at h₁
    have h₂ : |(k i:ℝ)| < 1 := by
      apply (mul_lt_mul_iff_right₀ hP).mp
      rw [mul_one]
      exact h₁.trans_le h
    have h₃ : |k i| < 1 := by exact_mod_cast h₂
    change k i = 0
    exact abs_nonpos_iff.mp (Int.lt_add_one_iff.mp h₃)
  have hz : z = 0 := by
    apply Subtype.ext
    rw [← hk,h₀,freqVector_zero,smul_zero]
    rfl
  exact ⟨(sub_eq_zero.mp (by simpa [hz] using he : y-x = 0)).symm,hz⟩

def cropPos (Y : Fin n → Space d) (g : Spin d) (x : Space d)
    (p : L × Fin n) := rot g ((p.1:Space d)+x-Y p.2)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma cropPos_inj {Y : Fin n → Space d} (hy : CellSimple L Y) (g : Spin d) (x : Space d) :
    Function.Injective (cropPos (L := L) Y g x) := by
  rintro ⟨z,i⟩ ⟨w,j⟩ h
  have he : (z:Space d)+x-Y i = (w:Space d)+x-Y j := (rot g).injective h
  have hh : ((z-w:L):Space d)+(Y j-Y i) = 0 := by
    change (z:Space d)-w+(Y j-Y i) = 0
    rw [show (z:Space d)-w+(Y j-Y i) = ((z:Space d)+x-Y i)-((w:Space d)+x-Y j) by abel,
      he,sub_self]
  obtain ⟨hj,hz⟩ := hy i j (z-w) hh
  exact Prod.ext (sub_eq_zero.mp hz) hj.symm
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Classical
variable {R P : ℝ} {n : ℕ}

def cropRadius (Y : Fin n → Space d) (R : ℝ) (x : Space d) :=
  R*Real.sqrt d + (∑ i, ‖Y i‖) + ‖x‖

def cropList (L : Submodule ℤ (Space d)) [DiscreteTopology L]
    (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (x : Space d) :=
  (((latticeBall_finite L (cropRadius Y R x)).toFinset) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => inCrop R (cropPos Y g x p))

omit [IsZLattice ℝ L] in
lemma cropList_mem (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d) (x : Space d)
    (p : L × Fin n) :
    p ∈ cropList L Y R g x ↔ inCrop R (cropPos Y g x p) := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  rw [Finite.mem_toFinset]
  have hh : ‖(p.1:Space d)+x-Y p.2‖ ≤ R*Real.sqrt d := cropAxis_radius hR g h
  have hx : ‖(p.1:Space d)‖ ≤ ‖(p.1:Space d)+x‖+‖x‖ := by
    simpa using norm_sub_le ((p.1:Space d)+x) x
  have hy : ‖(p.1:Space d)+x‖ ≤ ‖(p.1:Space d)+x-Y p.2‖+‖Y p.2‖ := by
    simpa using norm_add_le ((p.1:Space d)+x-Y p.2) (Y p.2)
  have hi : ‖Y p.2‖ ≤ ∑ i, ‖Y i‖ := Finset.single_le_sum (f := fun i => ‖Y i‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ p.2)
  change ‖(p.1:Space d)‖ ≤ cropRadius Y R x
  unfold cropRadius
  linarith

def cropEnum (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (R : ℝ) (g : Spin d) (x : Space d) :=
  (Fintype.equivFin (↥(cropList L Y R g x))).symm

def cropMotif (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (R : ℝ) (g : Spin d) (x : Space d)
    (i : Fin (Fintype.card (↥(cropList L Y R g x)))) :=
  cropPos Y g x (cropEnum L Y R g x i).val

lemma cropMotif_mem (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (hR : 0 < R) (g : Spin d) (x : Space d) (i) : inCrop R (cropMotif L Y R g x i) :=
  (cropList_mem Y hR g x _).mp (cropEnum L Y R g x i).property

omit [IsZLattice ℝ L] in
lemma cropMotif_simple {Y : Fin n → Space d} (hy : CellSimple L Y) (hR : 0 < R)
    (hP : 0 < P) (h : R ≤ P) (g : Spin d) (x : Space d) :
    CellSimple (periodNodes d hP) (cropMotif L Y R g x) := by
  intro i j z hz
  obtain ⟨hij,hz⟩ := inCrop_distinct hR hP h (cropMotif_mem L Y hR g x i)
    (cropMotif_mem L Y hR g x j) z hz
  exact ⟨(cropEnum L Y R g x).injective (Subtype.ext (cropPos_inj hy g x hij.symm)),hz⟩

def cropSample {Y : Fin n → Space d} (hy : CellSimple L Y) (hR : 0 < R)
    (hP : 0 < P) (h : R ≤ P) (g : Spin d) (x : Space d) : CubicSample d :=
  ⟨periodNodes d hP,_,periodBasis d hP,_,cropMotif L Y R g x,cropMotif_simple hy hR hP h g x,
    P,periodNodes_grid d hP⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Classical
variable {R : ℝ} {n : ℕ}

lemma cropMotif_sum (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (hR : 0 < R) (g : Spin d) (x : Space d) {G : Type} [NormedAddCommGroup G]
    (f : Space d → G) :
    (∑ i, f (cropMotif L Y R g x i)) =
      ∑' z : L, ∑ i, if inCrop R (rot g ((z:Space d)+x-Y i)) then
        f (rot g ((z:Space d)+x-Y i)) else 0 := by
  let F (p : L × Fin n) := f (cropPos Y g x p)
  let S := (latticeBall_finite L (cropRadius Y R x)).toFinset
  have hh (z : L) (hz : z ∉ S) (i : Fin n) :
      ¬ inCrop R (rot g ((z:Space d)+x-Y i)) := by
    intro h
    have hp := (cropList_mem Y hR g x (z,i)).mpr h
    exact hz (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [tsum_eq_sum (s := S) (fun z hz => Finset.sum_eq_zero fun i _ => if_neg (hh z hz i))]
  calc
    _ = ∑ p : ↥(cropList L Y R g x), F p.val :=
      Fintype.sum_equiv (cropEnum L Y R g x) _ _ (fun _ => rfl)
    _ = ∑ p ∈ cropList L Y R g x, F p := Finset.sum_coe_sort _ _
    _ = _ := by
      rw [cropList,Finset.sum_filter,Finset.sum_product]
      rfl

lemma cropMotif_exp (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d)
    (s : UnitAddTorus ι) (k : Fin d → ℤ) :
    (∑ i, e ⟪cropMotif L Y R g (torusLift b s) i,R⁻¹ • freqVector k⟫) =
    cloudWindow b Y (cropWindow R g k) s := by
  rw [cropMotif_sum L Y hR g (torusLift b s) (fun v => e ⟪v,R⁻¹ • freqVector k⟫)]
  refine tsum_congr fun z => Finset.sum_congr rfl fun i _ => ?_
  let y := rot g ((z:Space d)+torusLift b s-Y i)
  change (if inCrop R y then e ⟪y,R⁻¹ • freqVector k⟫ else 0) =
    cubeCharacter (freqVector k) (R⁻¹ • y)
  by_cases h : inCrop R y
  · rw [if_pos h,cubeCharacter,indicator_of_mem h,real_inner_smul_left,real_inner_smul_right]
  rw [if_neg h,cubeCharacter,indicator_of_notMem h]

lemma cropMotif_coeff (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d)
    (s : UnitAddTorus ι) (k : Fin d → ℤ) :
    cellMode (periodBasis d hR) (cropMotif L Y R g (torusLift b s)) (R⁻¹ • freqVector k) =
      conj (cropCoeff b Y R g k s) := by
  rw [cellMode,periodBasis_covol,cropCoeff,← cropMotif_exp b Y hR,map_div₀,map_sum]
  simp only [conj_phase,map_pow,Complex.conj_ofReal,Complex.ofReal_pow]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {R P T t : ℝ} {n : ℕ} {Y : Fin n → Space d}

def translatedCube (hy : CellSimple L Y) (hR : 0 < R)
    (hP : 0 < P) (h : R ≤ P) (g : Spin d) (s : UnitAddTorus ι) :=
  cropSample hy hR hP h g (torusLift b s)

lemma translatedCube_far (hy : CellSimple L Y) (hR : 0 < R) (ht : 0 < t)
    (g : Spin d) (s : UnitAddTorus ι) :
    (translatedCube b hy hR hR le_rfl g s).far t = shiftedCost b Y t R g s := by
  have h := period_residual_sum hR (cropMotif L Y R g (torusLift b s)) ht
  simp_rw [cropMotif_coeff b Y hR,RCLike.norm_conj] at h
  exact h.tsum_eq.symm

theorem translatedCube_mid (hy : CellSimple L Y) (hd : 0 < d) (ht : 0 < t) (hT : t ≤ T)
    (hR : 0 < R) (hr : T ≤ R) :
    (∫ g, ∫ s, (translatedCube b hy hR hR le_rfl g s).far t ∂volume ∂spinLaw d) ≤
      rawDefect b Y t + spinError d*(t/T)*polyDefect b Y t := by
  simp_rw [translatedCube_far b hy hR ht]
  exact shiftedCost_mid b Y hd ht hT hr

theorem translatedCube_long (hy : CellSimple L Y) (hd : 0 < d) (hT : 0 < T)
    (ht : T ≤ t) (hR : 0 < R) (hr : T ≤ R) (hr' : R ≤ 2*T) :
    (∫ g, ∫ s, (translatedCube b hy hR hR le_rfl g s).far t ∂volume ∂spinLaw d) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*polyDefect b Y T := by
  simp_rw [translatedCube_far b hy hR (hT.trans_le ht)]
  exact shiftedCost_long b Y hd hT ht hr hr'

lemma cropMotif_zero (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d) (s : UnitAddTorus ι) :
    cropCoeff b Y R g 0 s =
    (↑(Fintype.card (↥(cropList L Y R g (torusLift b s)))):ℂ) / (R:ℂ)^d := by
  rw [cropCoeff,← cropMotif_exp b Y hR]
  simp [freqVector_zero]

lemma translatedCube_density (hy : CellSimple L Y) (hR : 0 < R)
    (hP : 0 < P) (h : R ≤ P) (g : Spin d) (s : UnitAddTorus ι) :
    ((translatedCube b hy hR hP h g s).density:ℂ) =
      ((R/P:ℝ):ℂ)^d * cropCoeff b Y R g 0 s := by
  rw [cropMotif_zero b Y hR]
  change ((cellDensity (periodBasis d hP)
    (Fintype.card (↥(cropList L Y R g (torusLift b s))))):ℂ) = _
  rw [cellDensity,periodBasis_covol]
  push_cast
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hP' : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [div_pow]
  field_simp

theorem translatedCube_mean (hy : CellSimple L Y) (hR : 0 < R)
    (hP : 0 < P) (h : R ≤ P) (g : Spin d) :
    (∫ s, (translatedCube b hy hR hP h g s).density) = (R/P)^d * cellDensity b n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [translatedCube_density b hy hR hP h,integral_const_mul,cropCoeff_mean b _ hR]
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal

def radiusBand (d : ℕ) : Set (Space d) := {x | ‖x‖ ∈ Icc (3/2:ℝ) 2}

lemma radiusBand_compact (d : ℕ) : IsCompact (radiusBand d) := by
  refine (isCompact_closedBall (0:Space d) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hx.2

lemma radiusBand_measure_pos (hd : 0 < d) : 0 < volume (radiusBand d) := by
  have ho : IsOpen {x : Space d | ‖x‖ ∈ Ioo (3/2:ℝ) 2} := isOpen_Ioo.preimage continuous_norm
  have hp : {x : Space d | ‖x‖ ∈ Ioo (3/2:ℝ) 2}.Nonempty := by
    refine ⟨PiLp.single 2 (β := fun _ : Fin d => ℝ) ⟨0,hd⟩ (7/4:ℝ),?_⟩
    simp only [mem_ofPred_eq,mem_Ioo,PiLp.norm_single,Real.norm_eq_abs]
    norm_num
  exact (ho.measure_pos volume hp).trans_le (measure_mono (fun _ hx => Ioo_subset_Icc_self hx))

def radiusMass (d : ℕ) := volume.real (radiusBand d)

lemma radiusMass_pos (hd : 0 < d) : 0 < radiusMass d :=
  ENNReal.toReal_pos (radiusBand_measure_pos hd).ne' (radiusBand_compact d).measure_lt_top.ne

def radiusLaw (_hd : 0 < d) : Measure (↥(radiusBand d)) :=
  (volume (radiusBand d))⁻¹ • Measure.comap Subtype.val volume

lemma radiusLaw_probability (hd : 0 < d) : IsProbabilityMeasure (radiusLaw hd) := by
  constructor
  rw [radiusLaw,Measure.smul_apply,smul_eq_mul,
    comap_subtype_coe_apply (radiusBand_compact d).measurableSet,image_univ,
    Subtype.range_coe,ENNReal.inv_mul_cancel (radiusBand_measure_pos hd).ne'
    (radiusBand_compact d).measure_lt_top.ne]

attribute [instance] radiusLaw_probability

lemma radiusLaw_integral (hd : 0 < d) (f : Space d → ℝ) :
    (∫ a, f a.val ∂radiusLaw hd) = (radiusMass d)⁻¹ * ∫ a in radiusBand d, f a := by
  rw [radiusLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    integral_subtype_comap (radiusBand_compact d).measurableSet f]
  rfl

def periodSide (T : ℝ) (a : ↥(radiusBand d)) := T*‖a.val‖

lemma periodSide_bounds {T : ℝ} (hT : 0 ≤ T) (a : ↥(radiusBand d)) :
    T*(3/2) ≤ periodSide T a ∧ periodSide T a ≤ 2*T := by
  rw [periodSide,mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left a.property.1 hT,mul_le_mul_of_nonneg_left a.property.2 hT⟩

lemma periodSide_pos {T : ℝ} (hT : 0 < T) (a : ↥(radiusBand d)) :
    0 < periodSide T a := lt_of_lt_of_le (by positivity) (periodSide_bounds hT.le a).1

lemma periodSide_cut {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T)
    (a : ↥(radiusBand d)) : T ≤ periodSide T a - δ ∧ periodSide T a - δ ≤ 2*T := by
  obtain ⟨ha,hb⟩ := periodSide_bounds hT a
  constructor <;> linarith
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t T : ℝ}

lemma continuous_rot_inv : Continuous (fun z : Spin d × Space d => (rot z.1).symm z.2) := by
  simp_rw [rot_symm]
  exact continuous_rot.comp (continuous_fst.inv.prodMk continuous_snd)

lemma spun_mass {f : Space d → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x in radiusBand d, ∫ g, f ((rot g).symm x) ∂spinLaw d) ≤ ∫ x, f x := by
  let F := fun (g : Spin d) x => f ((rot g).symm x)
  have hF : Integrable (Function.uncurry F)
      ((spinLaw d).prod (volume.restrict (radiusBand d))) := by
    have hh : Continuous (Function.uncurry F) := hc.comp continuous_rot_inv
    have h := hh.continuousOn.integrableOn_compact (μ := (spinLaw d).prod volume)
      (isCompact_univ.prod (radiusBand_compact d))
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  have hu (g : Spin d) : (∫ x in radiusBand d, F g x) ≤ ∫ x, f x := by
    have hs := (rot g).symm.measurePreserving
    refine (setIntegral_le_integral (hs.integrable_comp_of_integrable hi)
      (Eventually.of_forall fun _ => hn _)).trans_eq ?_
    exact hs.integral_comp (rot g).symm.toHomeomorph.measurableEmbedding f
  rw [← integral_integral_swap (f := F) hF]
  refine (integral_mono hF.integral_prod_left (integrable_const _) hu).trans_eq ?_
  simp

theorem periodSide_density (hd : 0 < d) (hT : 0 < T) {f : Space d → ℝ}
    (hc : Continuous f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (u : Space d) (hu : 0 < ‖u‖) :
    (∫ a, ∫ g, f (periodSide T a • (rot g).symm u) ∂spinLaw d ∂radiusLaw hd) ≤
      (radiusMass d)⁻¹ * (((T*‖u‖)^d)⁻¹ * ∫ x, f x) := by
  let r := T*‖u‖
  have hr : 0 < r := mul_pos hT hu
  let F (x : Space d) := f (r • x)
  have he (a : ↥(radiusBand d)) :
      (∫ g, f (periodSide T a • (rot g).symm u) ∂spinLaw d) =
      ∫ g, F ((rot g).symm a.val) ∂spinLaw d := by
    have h : ‖periodSide T a • u‖ = ‖r • a.val‖ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (periodSide_pos hT a).le,
        Real.norm_of_nonneg hr.le,periodSide]
      unfold r
      ring
    simpa only [map_smul] using spin_integral_eq_symm h f
  simp_rw [he]
  rw [radiusLaw_integral hd (fun x => ∫ g, F ((rot g).symm x) ∂spinLaw d)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (radiusMass_pos hd).le)
  have h₁ : Continuous F := hc.comp (continuous_id.const_smul r)
  have h₂ : Integrable F := hi.comp_smul hr.ne'
  refine (spun_mass h₁ h₂ (fun _ => hn _)).trans_eq ?_
  unfold F
  rw [Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    finrank_euclideanSpace_fin,smul_eq_mul]

lemma pointHeat_mass (d : ℕ) (ht : 0 < t) : (∫ x : Space d, pointHeat t x) = 1 := by
  have he : (∫ x, pulse d ((t^2)⁻¹) x) = ((t^d:ℝ):ℂ) := by
    simpa [Real.fourier_eq',modeHeat] using pulse_reciprocal ht (0:Space d)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [pointHeat_pulse]
  rw [integral_const_mul,he,inv_mul_cancel₀,Complex.ofReal_one]
  exact_mod_cast (pow_pos ht d).ne'

lemma pointHeat_int (d : ℕ) (ht : 0 < t) : Integrable (pointHeat (d := d) t) := by
  by_contra h
  have h' := pointHeat_mass d ht
  rw [integral_undef h] at h'
  exact zero_ne_one h'
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t T : ℝ}

def copyShift (T : ℝ) (a : ↥(radiusBand d)) (g : Spin d) (k : Fin d → ℤ) :=
  periodSide T a • (rot g).symm (freqVector k)

lemma copyShift_norm (hT : 0 < T) (a : ↥(radiusBand d)) (g : Spin d) (k : Fin d → ℤ) :
    ‖copyShift T a g k‖ = periodSide T a * ‖freqVector k‖ := by
  rw [copyShift,norm_smul,Real.norm_of_nonneg (periodSide_pos hT a).le,
    LinearIsometryEquiv.norm_map]

lemma copyShift_rot (T : ℝ) (a : ↥(radiusBand d)) (g : Spin d) (k : Fin d → ℤ) :
    rot g (copyShift T a g k) = periodSide T a • freqVector k := by
  rw [copyShift,map_smul,LinearIsometryEquiv.apply_symm_apply]

lemma copyShift_heat (hd : 0 < d) (hT : 0 < T) (ht : 0 < t)
    (z : Space d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ a, ∫ g, pointHeat t (z-copyShift T a g k) ∂spinLaw d ∂radiusLaw hd) ≤
      (radiusMass d)⁻¹ * (T^d)⁻¹ := by
  let f (x) := pointHeat t (z-x)
  have hc : Continuous f := by unfold f pointHeat; fun_prop
  have hi : Integrable f := (pointHeat_int d ht).comp_sub_left z
  have hn (x) : 0 ≤ f x := pointHeat_nonneg ht _
  have h : 1 ≤ ‖freqVector k‖ := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    refine le_trans ?_ (PiLp.norm_apply_le (freqVector k) i)
    change 1 ≤ ‖(k i:ℝ)‖
    rw [Real.norm_eq_abs]
    exact_mod_cast (show 1 ≤ |k i| by simpa using Int.add_one_le_of_lt (abs_pos.mpr hi))
  refine (periodSide_density hd hT hc hi hn (freqVector k) (zero_lt_one.trans_le h)).trans ?_
  unfold f
  rw [integral_sub_left_eq_self (pointHeat (d := d) t) volume z,pointHeat_mass d ht,mul_one]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hT.le (le_mul_of_one_le_right hT.le h) d))
    (inv_nonneg.mpr (radiusMass_pos hd).le)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t T δ : ℝ}

lemma gaussian_cross_scalar (d : ℕ) (s K g : ℝ)
    (hK : K^2 ≤ 2*s^2+8*d) (hg : g^2 ≤ s^2) :
    s * Real.exp (-(Real.pi*s^2)) ≤
      Real.exp (Real.pi*d) * Real.exp (-(Real.pi/4)*g^2) *
      Real.exp (-(Real.pi*K^2*(1/4)^2)) * Real.exp (-(Real.pi/4)*s^2) := by
  have he : s ≤ Real.exp (Real.pi/4*s^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg s),
      sq_nonneg (s-1),sq_nonneg s]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hK Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hg Real.pi_pos.le,
    mul_nonneg Real.pi_pos.le (sq_nonneg s),mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) d)]

def seamFactor (d : ℕ) (T δ t : ℝ) :=
  ((2:ℝ)^d * Real.exp (Real.pi*d)) * (t/T) * Real.exp (-(Real.pi/4)*(δ/t)^2)

lemma seamFactor_nn (d : ℕ) (hT : 0 < T) (ht : 0 < t) (δ : ℝ) :
    0 ≤ seamFactor d T δ t := by unfold seamFactor; positivity

lemma pointHeat_quot (x : Space d) (t : ℝ) :
    pointHeat t x = (t^d)⁻¹ * Real.exp (-(Real.pi*(‖x‖/t)^2)) := by
  rw [pointHeat,div_pow,div_eq_mul_inv,mul_assoc]

lemma gaussian_cross_decay (ht : 0 < t) (hT : 0 < T) (x y : Space d)
    (hδ : 0 ≤ δ) (hg : δ ≤ ‖x‖) (hk : ‖y‖ ≤ ‖x‖/t + 2*Real.sqrt d) :
    ‖x‖/T * pointHeat t x ≤ seamFactor d T δ t * modeHeat (1/4) y * pointHeat (2*t) x := by
  have hk' : ‖y‖^2 ≤ 2*(‖x‖/t)^2 + 8*d := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans ?_
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d),sq_nonneg (‖x‖/t-2*Real.sqrt d)]
  have hg' := pow_le_pow_left₀ (by positivity : 0 ≤ δ/t)
    (div_le_div_of_nonneg_right hg ht.le) 2
  have he := gaussian_cross_scalar d (‖x‖/t) ‖y‖ (δ/t) hk' hg'
  have hp : -(Real.pi*(‖x‖/(2*t))^2) = -(Real.pi/4)*(‖x‖/t)^2 := by field_simp; ring
  rw [pointHeat_quot,pointHeat_quot,hp,seamFactor,modeHeat]
  convert! mul_le_mul_of_nonneg_left he (show 0 ≤ (t/T)*(t^d)⁻¹ by positivity) using 1
  · field_simp
  rw [mul_pow]
  field_simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R P T : ℝ}

def overlap (R : ℝ) (v : Space d) := ∏ i, max (R-|v i|) 0

def cropFraction (R P : ℝ) (v : Space d) := overlap R v / P^d

lemma overlap_nn (R : ℝ) (v : Space d) : 0 ≤ overlap R v :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

lemma cropFraction_nn (R : ℝ) (hP : 0 < P) (v : Space d) : 0 ≤ cropFraction R P v :=
  div_nonneg (overlap_nn _ _) (pow_nonneg hP.le _)

lemma cropFraction_le (hR : 0 ≤ R) (hP : 0 < P) (v : Space d) :
    cropFraction R P v ≤ (R/P)^d := by
  rw [cropFraction,div_pow]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hP.le _)
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
    (fun i _ => le_max_right (R-|v i|) 0)
    (fun i _ => max_le (sub_le_self _ (abs_nonneg (v i))) hR)
  simpa only [overlap,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

lemma overlap_coord {v : Space d} (h : overlap R v ≠ 0) (i : Fin d) :
    |v i| < R := by
  by_contra! hh
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (sub_nonpos.mpr hh)))

lemma overlap_radius {v : Space d} (hR : 0 < R) (h : overlap R v ≠ 0) :
    ‖v‖ ≤ R * Real.sqrt d := by
  have he : ‖v‖^2 = ∑ i, (v i)^2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq v
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [he,mul_pow,Real.sq_sqrt (by positivity)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg (v i)) (overlap_coord h i).le 2)
  simpa [sq_abs,mul_comm] using hh

lemma translated_coord (hP : 0 < P) (v : Space d) (k : Fin d → ℤ) {i : Fin d}
    (hi : k i ≠ 0) :
    P-|v i| ≤ ‖v-P • freqVector k‖ := by
  have hi' : 1 ≤ |(k i:ℝ)| := by exact_mod_cast (show 1 ≤ |k i| by simpa using Int.add_one_le_of_lt (abs_pos.mpr hi))
  have hh : P ≤ |P*(k i:ℝ)| := by
    rw [abs_mul,abs_of_pos hP]
    exact le_mul_of_one_le_right hP.le hi'
  have ht : |P*(k i:ℝ)| ≤ |v i|+|v i-P*(k i:ℝ)| := by
    simpa [Real.norm_eq_abs] using norm_sub_le (v i) (v i-P*(k i:ℝ))
  refine le_trans ?_ (PiLp.norm_apply_le (v-P • freqVector k) i)
  change P-|v i| ≤ ‖v i-P*(k i:ℝ)‖
  rw [Real.norm_eq_abs]
  linarith

lemma overlap_shift {v : Space d} (hP : 0 < P) (h : R ≤ P)
    (hv : overlap R v ≠ 0) {k : Fin d → ℤ} (hk : k ≠ 0) :
    P-R ≤ ‖v-P • freqVector k‖ ∧ cropFraction R P v ≤ ‖v-P • freqVector k‖/P := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have hh := translated_coord hP v k hi
  refine ⟨by linarith [overlap_coord hv i],?_⟩
  let S := Finset.univ.erase i
  have he : P^d = P * ∏ _j ∈ S, P := by
    unfold S
    rw [Finset.mul_prod_erase _ (fun _ => P) (Finset.mem_univ i)]
    simp
  rw [cropFraction,div_le_iff₀ (by positivity),he,← mul_assoc,div_mul_cancel₀ _ hP.ne',
    overlap,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul (max_le (by linarith) (norm_nonneg _))
    (Finset.prod_le_prod (fun j _ => le_max_right _ _) (fun j _ =>
      max_le ((sub_le_self _ (abs_nonneg _)).trans h) hP.le)) ?_ (norm_nonneg _)
  exact Finset.prod_nonneg fun _ _ => le_max_right _ _
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R P t T δ : ℝ}

def copyLimit (d : ℕ) (T : ℝ) := (2*T)*Real.sqrt d

def copyPiece (R P t : ℝ) (k : Fin d → ℤ) (v : Space d) :=
  cropFraction R P v * pointHeat t (v-P • freqVector k)

lemma copyPiece_nn (R : ℝ) (hP : 0 < P) (ht : 0 < t) (k : Fin d → ℤ) (v : Space d) :
    0 ≤ copyPiece R P t k v := mul_nonneg (cropFraction_nn _ hP _) (pointHeat_nonneg ht _)

lemma copy_index_bound (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hp : T ≤ P)
    {v : Space d} (hv : ‖v‖ ≤ copyLimit d T) (k : Fin d → ℤ) :
    ‖freqVector k‖ ≤ ‖v-P • freqVector k‖/t + 2*Real.sqrt d := by
  let w := P • freqVector k
  have hh : P*‖freqVector k‖ ≤ ‖v‖+‖v-w‖ := by
    have h : ‖w‖ ≤ ‖v‖+‖v-w‖ := by simpa using norm_sub_le v (v-w)
    have hw : ‖w‖ = P*‖freqVector k‖ := by
      rw [show w = _ from (rfl : w = P • freqVector k),norm_smul,Real.norm_of_nonneg (hT.le.trans hp)]
    rwa [hw] at h
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) ht hu) le_rfl)
  change ‖freqVector k‖ ≤ ‖v-w‖/T + 2*Real.sqrt d
  rw [← sub_le_iff_le_add,le_div_iff₀ hT]
  unfold copyLimit at hv
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hp (norm_nonneg (freqVector k))]

lemma copyPiece_upper (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T)
    (hr : T ≤ R) (hr' : R ≤ 2*T) (hp : R ≤ P) {k : Fin d → ℤ} (hk : k ≠ 0)
    (v : Space d) :
    copyPiece R P t k v ≤ massProbe (copyLimit d T) v *
      (seamFactor d T (P-R) t * modeHeat (1/4) (freqVector k) *
        pointHeat (2*t) (v-P • freqVector k)) := by
  have hP := (hT.trans_le hr).trans_le hp
  by_cases hv : overlap R v = 0
  · rw [copyPiece,cropFraction,hv,zero_div,zero_mul]
    have hh : 0 ≤ massProbe (copyLimit d T) v := by unfold massProbe;split_ifs <;> norm_num
    exact mul_nonneg hh (mul_nonneg (mul_nonneg (seamFactor_nn d hT ht _)
      (Real.exp_pos _).le) (pointHeat_nonneg (by positivity) _))
  have hv' : ‖v‖ ≤ copyLimit d T := (overlap_radius (hT.trans_le hr) hv).trans
    (mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg _))
  rw [massProbe,if_pos hv',one_mul,copyPiece]
  obtain ⟨h₁,h₂⟩ := overlap_shift hP hp hv hk
  have hx := h₂.trans (div_le_div_of_nonneg_left (norm_nonneg _) hT (hr.trans hp))
  exact (mul_le_mul_of_nonneg_right hx (pointHeat_nonneg ht _)).trans
    (gaussian_cross_decay ht hT _ _ (sub_nonneg.mpr hp) h₁
      (copy_index_bound hT ht hu (hr.trans hp) hv' k))

lemma copyPiece_rotated (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T)
    (hδ : 0 ≤ δ) (h : 2*δ ≤ T) {k : Fin d → ℤ} (hk : k ≠ 0)
    (z : Space d) (a : ↥(radiusBand d)) (g : Spin d) :
    copyPiece (periodSide T a-δ) (periodSide T a) t k (rot g z) ≤
      massProbe (copyLimit d T) z * (seamFactor d T δ t * modeHeat (1/4) (freqVector k) *
        pointHeat (2*t) (z-copyShift T a g k)) := by
  obtain ⟨hr,hr'⟩ := periodSide_cut hT.le hδ h a
  have h' := copyPiece_upper hT ht hu hr hr' (sub_le_self _ hδ) hk (rot g z)
  have he : rot g z - periodSide T a • freqVector k = rot g (z-copyShift T a g k) := by
    rw [map_sub,copyShift_rot]
  simpa only [sub_sub_cancel,he,pointHeat,massProbe,LinearIsometryEquiv.norm_map] using h'
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {t T δ : ℝ}

abbrev BandSpin (d : ℕ) := ↥(radiusBand d) × Spin d
abbrev bandSpinLaw (hd : 0 < d) := (radiusLaw hd).prod (spinLaw d)

lemma radiusBand_space (d : ℕ) : CompactSpace (↥(radiusBand d)) :=
  isCompact_iff_compactSpace.mp (radiusBand_compact d)

attribute [instance] radiusBand_space

lemma periodSide_cont (T : ℝ) : Continuous (periodSide (d := d) T) :=
  continuous_const.mul continuous_subtype_val.norm

lemma copyShift_cont (T : ℝ) (k : Fin d → ℤ) :
    Continuous (fun w : BandSpin d => copyShift T w.1 w.2 k) := by
  have hc : Continuous (fun w : BandSpin d => (rot w.2).symm (freqVector k)) :=
    by
      simp_rw [rot_symm]
      have hh : Continuous (fun w : BandSpin d => (w.2⁻¹, freqVector k)) :=
        continuous_snd.inv.prodMk continuous_const
      exact (continuous_rot (d := d)).comp hh
  exact ((periodSide_cont T).comp continuous_fst).smul hc

lemma copyShift_int (hd : 0 < d) (t T : ℝ) (z : Space d) (k : Fin d → ℤ) :
    Integrable (fun w : BandSpin d => pointHeat t (z-copyShift T w.1 w.2 k))
      (bandSpinLaw hd) := by
  have hc : Continuous (fun x : Space d => pointHeat t (z-x)) := by unfold pointHeat;fun_prop
  exact (hc.comp (copyShift_cont T k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma overlap_cont :
    Continuous (fun w : ℝ × Space d => overlap w.1 w.2) := by
  unfold overlap
  apply continuous_finsetProd
  intro i _
  fun_prop

def shiftedPiece (T δ t : ℝ) (z : Space d) (k : Fin d → ℤ) (w : BandSpin d) :=
  copyPiece (periodSide T w.1-δ) (periodSide T w.1) t k (rot w.2 z)

lemma shiftedPiece_int (hd : 0 < d) (hT : 0 < T) (δ t : ℝ)
    (z : Space d) (k : Fin d → ℤ) :
    Integrable (shiftedPiece T δ t z k) (bandSpinLaw hd) := by
  have hp : Continuous (fun w : BandSpin d => periodSide T w.1) :=
    (periodSide_cont T).comp continuous_fst
  have hr : Continuous (fun w : BandSpin d => rot w.2 z) :=
    continuous_rot.comp (continuous_snd.prodMk continuous_const)
  have hc : Continuous (pointHeat (d := d) t) := by unfold pointHeat; fun_prop
  have hf : Continuous (shiftedPiece T δ t z k) :=
    ((overlap_cont.comp ((hp.sub continuous_const).prodMk hr)).div (hp.pow d)
      (fun w => pow_ne_zero d (periodSide_pos hT w.1).ne')).mul
      (hc.comp (hr.sub (hp.smul continuous_const)))
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def pieceBound (T δ t : ℝ) (z : Space d) :=
  massProbe (copyLimit d T) z * seamFactor d T δ t * (radiusMass d)⁻¹ * (T^d)⁻¹

theorem shiftedPiece_bound (hd : 0 < d) (hT : 0 < T) (ht : 0 < t)
    (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (z : Space d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ w, shiftedPiece T δ t z k w ∂bandSpinLaw hd) ≤
      pieceBound T δ t z * modeHeat (1/4) (freqVector k) := by
  have hi := copyShift_int hd (2*t) T z k
  have hm : 0 ≤ massProbe (copyLimit d T) z := by unfold massProbe;split_ifs <;> norm_num
  refine (integral_mono (shiftedPiece_int hd hT δ t z k)
    ((hi.const_mul _).const_mul _) (fun w => copyPiece_rotated hT ht hu hδ h hk z w.1 w.2)).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_prod _ hi]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (copyShift_heat hd hT (by positivity : 0 < 2*t) z hk)
    (mul_nonneg (seamFactor_nn d hT ht _) (Real.exp_pos _).le)) hm).trans_eq ?_
  unfold pieceBound modeHeat
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Classical
variable {t T δ : ℝ}

def crossPiece (T δ t : ℝ) (z : Space d) (k : Fin d → ℤ) (w : BandSpin d) :=
  if k = 0 then 0 else shiftedPiece T δ t z k w

def crossAll (T δ t : ℝ) (z : Space d) (w : BandSpin d) :=
  ∑' k, crossPiece T δ t z k w

def crossBudget (d : ℕ) (T δ t : ℝ) :=
  seamFactor d T δ t * (radiusMass d)⁻¹ * (T^d)⁻¹ *
    ∑' k : Fin d → ℤ, modeHeat (1/4) (freqVector k)

lemma crossPiece_int (hd : 0 < d) (hT : 0 < T) (δ t : ℝ) (z : Space d) (k : Fin d → ℤ) :
    Integrable (crossPiece T δ t z k) (bandSpinLaw hd) := by
  by_cases h : k = 0
  · simp only [show crossPiece T δ t z k = (fun _ => 0) by funext w;simp [crossPiece,h]]
    exact integrable_const _
  have he : crossPiece T δ t z k = shiftedPiece T δ t z k := by funext w;simp [crossPiece,h]
  rw [he]
  exact shiftedPiece_int hd hT δ t z k

lemma crossPiece_nn (hT : 0 < T) (ht : 0 < t) (δ : ℝ)
    (z : Space d) (k : Fin d → ℤ) (w : BandSpin d) :
    0 ≤ crossPiece T δ t z k w := by
  rw [crossPiece]
  split_ifs
  · exact le_rfl
  exact copyPiece_nn _ (periodSide_pos hT _) ht _ _

lemma crossBudget_nn (hd : 0 < d) (hT : 0 < T) (ht : 0 < t) (δ : ℝ) :
    0 ≤ crossBudget d T δ t :=
  mul_nonneg (mul_nonneg (mul_nonneg (seamFactor_nn d hT ht δ)
    (inv_nonneg.mpr (radiusMass_pos hd).le)) (by positivity))
    (tsum_nonneg fun k : Fin d → ℤ => (Real.exp_pos _).le)

theorem crossAll_bound (hd : 0 < d) (hT : 0 < T) (ht : 0 < t)
    (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (z : Space d) :
    Integrable (crossAll T δ t z) (bandSpinLaw hd) ∧
    (∫ w, crossAll T δ t z w ∂bandSpinLaw hd) ≤
      massProbe (copyLimit d T) z * crossBudget d T δ t := by
  have he (k : Fin d → ℤ) : (∫ w, crossPiece T δ t z k w ∂bandSpinLaw hd) ≤
      pieceBound T δ t z * modeHeat (1/4) (freqVector k) := by
    by_cases hk : k = 0
    · simp only [crossPiece,hk,if_true,integral_zero]
      have hm : 0 ≤ massProbe (copyLimit d T) z := by unfold massProbe;split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm (seamFactor_nn d hT ht δ))
        (inv_nonneg.mpr (radiusMass_pos hd).le)) (by positivity)) (Real.exp_pos _).le
    simp only [crossPiece,hk,if_false]
    exact shiftedPiece_bound hd hT ht hu hδ h z hk
  have hh := tsum_nn_expect (crossPiece_int hd hT δ t z) (crossPiece_nn hT ht δ z)
    he ((grid_heat d (by norm_num : (0:ℝ) < 1/4)).hasSum.mul_left (pieceBound T δ t z))
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  unfold pieceBound crossBudget
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
variable {R : ℝ}
open scoped Classical

def overlapI (R a : ℝ) := Ioc (max (-(R/2)) (a-R/2)) (min (R/2) (a+R/2))

lemma overlapI_iff (R a y : ℝ) :
    y ∈ overlapI R a ↔ y ∈ Ioc (-(R/2)) (R/2) ∧ y-a ∈ Ioc (-(R/2)) (R/2) := by
  simp only [overlapI,mem_Ioc,max_lt_iff,le_min_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,h₃⟩,by linarith,by linarith⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩

lemma overlapI_volume (R a : ℝ) :
    volume.real (overlapI R a) = max (R-|a|) 0 := by
  unfold overlapI
  rw [Real.volume_real_Ioc]
  congr 1
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,min_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos h,min_eq_right (by linarith),max_eq_left (by linarith)]
  ring

def overlapLine (R a y : ℝ) : ℝ := if y ∈ overlapI R a then 1 else 0

lemma overlapLine_mass (R a : ℝ) : (∫ y, overlapLine R a y) = max (R-|a|) 0 := by
  rw [← overlapI_volume]
  have he : overlapLine R a = (overlapI R a).indicator (fun _ => (1:ℝ)) := by
    ext x
    simp [overlapLine,indicator]
  rw [he,integral_indicator (show MeasurableSet (overlapI R a) from measurableSet_Ioc),
    setIntegral_const,smul_eq_mul,mul_one]

def boxIntersect (R : ℝ) (v y : Space d) : ℝ :=
  if inCrop R y ∧ inCrop R (y-v) then 1 else 0

lemma boxIntersect_eq (hR : 0 < R) (v y : Space d) :
    boxIntersect R v y = ∏ i, overlapLine R (v i) (y i) := by
  have hh : inCrop R y ∧ inCrop R (y-v) ↔ ∀ i, y i ∈ overlapI R (v i) := by
    rw [inCrop_iff hR,inCrop_iff hR,← forall_and]
    exact forall_congr' fun i => (overlapI_iff R (v i) (y i)).symm
  rw [boxIntersect]
  split_ifs with hx
  · exact (Finset.prod_eq_one fun i _ => if_pos ((hh.mp hx) i)).symm
  obtain ⟨i,hi⟩ := not_forall.mp (mt hh.mpr hx)
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

lemma boxIntersect_mass (hR : 0 < R) (v : Space d) :
    (∫ y, boxIntersect R v y) = overlap R v := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ => ∏ i, overlapLine R (v i) (y i))
  simp_rw [boxIntersect_eq hR]
  exact h.trans ((integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
    (fun j => overlapLine R (v j))).trans (by simp_rw [overlapLine_mass];rfl))

def joinWindow (R : ℝ) (g : Spin d) (v : Space d) (x : Space d) : ℂ :=
  boxIntersect R v (rot g x)

lemma joinWindow_box (hR : 0 < R) (g : Spin d) (v : Space d) :
    BoxFunction (joinWindow R g v) := by
  have hm : MeasurableSet {x : Space d | inCrop R x} :=
    (continuous_id.const_smul R⁻¹).measurable (basicCube_meas d)
  have hg := (rot g).continuous.measurable
  constructor
  · exact (Measurable.ite ((hg hm).inter ((hg.sub measurable_const) hm))
      measurable_const measurable_const).complex_ofReal
  · refine ⟨1,fun x => ?_⟩
    unfold joinWindow boxIntersect
    split_ifs <;> simp
  refine ⟨R*Real.sqrt d,fun x hx => ?_⟩
  have hh : ¬inCrop R (rot g x) := fun h => hx.not_ge (cropAxis_radius hR g h)
  simp [joinWindow,boxIntersect,hh]

lemma joinWindow_mass (hR : 0 < R) (g : Spin d) (v : Space d) :
    (∫ x, joinWindow R g v x) = (overlap R v:ℂ) := by
  unfold joinWindow
  rw [integral_complex_ofReal,
    (rot g).measurePreserving.integral_comp (rot g).toHomeomorph.measurableEmbedding
      (boxIntersect R v),boxIntersect_mass hR]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {R : ℝ}

lemma foldWindow_mean {f : Space d → ℂ} (hf : BoxFunction f) :
    (covol b : ℂ) * (∫ t, foldWindow b f t) = ∫ x, f x := by
  have h : modeIndex b 0 = 0 := by
    funext i
    apply Int.cast_injective (α := ℝ)
    simp [modeIndex_apply]
  simpa [h,mFourierCoeff,mFourier_zero,windowFT] using foldWindow_coeff b hf 0

def joinCount (R : ℝ) (g : Spin d) (v y : Space d) (s : UnitAddTorus ι) :=
  ∑' z : L, boxIntersect R v (rot g ((z:Space d)+(torusLift b s-y)))

lemma joinCount_fold (R : ℝ) (g : Spin d) (v y : Space d) (s : UnitAddTorus ι) :
    (joinCount b R g v y s:ℂ) = foldWindow b (joinWindow R g v) (s-torus b y) := by
  have hh : s-torus b y = torus b (torusLift b s-y) := by rw [map_sub,torusLift_spec]
  rw [hh,foldWindow_apply,joinCount,Complex.ofReal_tsum]
  rfl

lemma joinCount_real (R : ℝ) (g : Spin d) (v y : Space d) :
    joinCount b R g v y =
    fun s => (foldWindow b (joinWindow R g v) (s-torus b y)).re := by
  ext s
  rw [← joinCount_fold,Complex.ofReal_re]

lemma joinCount_int (hR : 0 < R) (g : Spin d) (v y : Space d) :
    Integrable (joinCount b R g v y) := by
  obtain ⟨C,hC⟩ := foldWindow_bound b (joinWindow_box hR g v)
  have hi : Integrable (foldWindow b (joinWindow R g v)) :=
    (integrable_const _).mono' (foldWindow_meas b (joinWindow_box hR g v)).aestronglyMeasurable
      (Eventually.of_forall hC)
  rw [joinCount_real]
  exact (hi.comp_sub_right _).re

lemma joinCount_mean (hR : 0 < R) (g : Spin d) (v y : Space d) :
    (∫ s, joinCount b R g v y s) = overlap R v / covol b := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [joinCount_fold]
  rw [integral_sub_right_eq_self,Complex.ofReal_div]
  apply (eq_div_iff (by exact_mod_cast (covol_pos b).ne')).mpr
  rw [mul_comm,foldWindow_mean b (joinWindow_box hR g v),joinWindow_mass hR]

lemma joinCount_zero (hR : 0 < R) (g : Spin d) (v y : Space d)
    (hv : R*Real.sqrt d < ‖v‖) (s : UnitAddTorus ι) : joinCount b R g v y s = 0 := by
  have h (x : Space d) : boxIntersect R v x = 0 := by
    by_cases hh : inCrop R x ∧ inCrop R (x-v)
    · have hn : overlap R v ≠ 0 := by
        refine ne_of_gt (Finset.prod_pos fun i _ => ?_)
        have hp := inCrop_dist hR hh.1 hh.2 i
        change |x i - (x i-v i)| < R at hp
        rw [sub_sub_cancel] at hp
        exact (sub_pos.mpr hp).trans_le (le_max_left _ _)
      exact (hv.not_ge (overlap_radius hR hn)).elim
    exact if_neg hh
  simp [joinCount,h]
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped Classical
variable {R : ℝ} {n : ℕ}

def edgePerm (L : Submodule ℤ (Space d)) (n : ℕ) :
    ((Fin n × Fin n) × L × L) ≃ ((L × Fin n) × (L × Fin n)) where
  toFun p := ((p.2.2,p.1.1),(p.2.2-p.2.1,p.1.2))
  invFun q := ((q.1.2,q.2.2),q.1.1-q.2.1,q.1.1)
  left_inv := by rintro ⟨⟨i,j⟩,z,u⟩;simp
  right_inv := by rintro ⟨⟨r,i⟩,s,j⟩;simp

def cropEdge (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (x : Space d)
    (f : Space d → ℝ) (p : (L × Fin n) × (L × Fin n)) :=
  if inCrop R (cropPos Y g x p.1) ∧ inCrop R (cropPos Y g x p.2) then
    f (cropPos Y g x p.1 - cropPos Y g x p.2) else 0

lemma cropEdge_sum (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (hR : 0 < R) (g : Spin d) (x : Space d) (f : Space d → ℝ) :
    HasSum (cropEdge (L := L) Y R g x f)
      (∑ i, ∑ j, f (cropMotif L Y R g x i - cropMotif L Y R g x j)) := by
  let S := cropList L Y R g x
  let F (p : (L × Fin n) × (L × Fin n)) := f (cropPos Y g x p.1 - cropPos Y g x p.2)
  have he (p : (L × Fin n) × (L × Fin n)) :
      cropEdge Y R g x f p = if p ∈ S ×ˢ S then F p else 0 := by
    simp only [S,Finset.mem_product,cropList_mem Y hR,cropEdge,F]
  have hz (p) (hp : p ∉ S ×ˢ S) : cropEdge Y R g x f p = 0 := by rw [he,if_neg hp]
  have hh : (∑ i, ∑ j, f (cropMotif L Y R g x i - cropMotif L Y R g x j)) =
      ∑ p ∈ S ×ˢ S, cropEdge Y R g x f p := by
    have hc : (∑ p ∈ S ×ˢ S, cropEdge Y R g x f p) = ∑ p ∈ S ×ˢ S, F p :=
      Finset.sum_congr rfl (fun p hp => (he p).trans (if_pos hp))
    rw [hc,Finset.sum_product]
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (cropEnum L Y R g x) _ _ fun i => ?_
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv (cropEnum L Y R g x) _ _ fun j => rfl
  rw [hh]
  exact hasSum_sum_of_ne_finset_zero hz

def edgeVector (Y : Fin n → Space d) (i j : Fin n) (z : L) :=
  (z:Space d) + (Y j-Y i)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma cropEdge_perm (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (x : Space d)
    (f : Space d → ℝ) (i j : Fin n) (z u : L) :
    cropEdge Y R g x f (edgePerm L n ((i,j),z,u)) =
      boxIntersect R (rot g (edgeVector Y i j z)) (rot g ((u:Space d)+(x-Y i))) *
        f (rot g (edgeVector Y i j z)) := by
  let a := rot g ((u:Space d)+x-Y i)
  let b' := rot g (((u-z:L):Space d)+x-Y j)
  have he : a-b' = rot g (edgeVector Y i j z) := by
    unfold a b' edgeVector
    rw [← map_sub]
    congr 1
    change (u:Space d)+x-Y i-((u:Space d)-z+x-Y j) = _
    abel
  change (if inCrop R a ∧ inCrop R b' then f (a-b') else 0) = _
  rw [← he,← add_sub_assoc,boxIntersect]
  change _ = (if inCrop R a ∧ inCrop R (a-(a-b')) then 1 else 0) * f (a-b')
  rw [sub_sub_cancel]
  split_ifs <;> simp
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {R : ℝ} {n : ℕ}

def edgeTerm (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (f : Space d → ℝ)
    (i j : Fin n) (z : L) (s : UnitAddTorus ι) :=
  joinCount b R g (rot g (edgeVector Y i j z)) (Y i) s * f (rot g (edgeVector Y i j z))

def edgeTotal (Y : Fin n → Space d) (R : ℝ) (g : Spin d) (f : Space d → ℝ)
    (s : UnitAddTorus ι) := ∑ i, ∑ j,
    f (cropMotif L Y R g (torusLift b s) i - cropMotif L Y R g (torusLift b s) j)

theorem edgeTotal_sum (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d)
    (f : Space d → ℝ) (s : UnitAddTorus ι) :
    edgeTotal b Y R g f s = ∑ i, ∑ j, ∑' z, edgeTerm b Y R g f i j z s := by
  have h := (edgePerm L n).hasSum_iff.mpr (cropEdge_sum L Y hR g (torusLift b s) f)
  refine h.tsum_eq.symm.trans ?_
  rw [h.summable.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(h.summable.prod_factor (i,j)).tsum_prod]
  refine tsum_congr fun z => ?_
  rw [edgeTerm,joinCount,← tsum_mul_right]
  exact tsum_congr fun u => cropEdge_perm _ _ _ _ _ _ _ _ _

lemma edgeActive (L : Submodule ℤ (Space d)) [DiscreteTopology L] (Y : Fin n → Space d)
    (A : ℝ) (i j : Fin n) :
    ∃ S : Finset L, ∀ z ∉ S, A < ‖edgeVector Y i j z‖ := by
  classical
  refine ⟨(latticeBall_finite L (A+‖Y j-Y i‖)).toFinset,?_⟩
  intro z hz
  have ht : A+‖Y j-Y i‖ < ‖(z:Space d)‖ :=
    lt_of_not_ge fun h => hz (by rw [Finite.mem_toFinset]; exact h)
  have hh : ‖(z:Space d)‖ ≤ ‖edgeVector Y i j z‖ + ‖Y j-Y i‖ := by
    simpa [edgeVector] using norm_sub_le ((z:Space d)+(Y j-Y i)) (Y j-Y i)
  linarith

lemma edgeRow_mean (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d) (f : Space d → ℝ)
    (i j : Fin n) :
    Integrable (fun s => ∑' z, edgeTerm b Y R g f i j z s) ∧
    (∫ s, ∑' z, edgeTerm b Y R g f i j z s) =
      (∑' z : L, overlap R (rot g (edgeVector Y i j z)) *
        f (rot g (edgeVector Y i j z))) / covol b := by
  obtain ⟨S,hS⟩ := edgeActive L Y (R*Real.sqrt d) i j
  have hv (z : L) (hz : z ∉ S) : R*Real.sqrt d < ‖rot g (edgeVector Y i j z)‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact hS z hz
  have h₁ (s) : (∑' z, edgeTerm b Y R g f i j z s) = ∑ z ∈ S, edgeTerm b Y R g f i j z s := by
    refine tsum_eq_sum fun z hz => ?_
    rw [edgeTerm,joinCount_zero b hR _ _ _ (hv z hz),zero_mul]
  have h₂ (z : L) (hz : z ∉ S) : overlap R (rot g (edgeVector Y i j z)) *
      f (rot g (edgeVector Y i j z)) = 0 := by
    have he : overlap R (rot g (edgeVector Y i j z)) = 0 :=
      Classical.byContradiction fun h => (hv z hz).not_ge (overlap_radius hR h)
    rw [he,zero_mul]
  have hi (z : L) (_ : z ∈ S) : Integrable (edgeTerm b Y R g f i j z) :=
    (joinCount_int b hR _ _ _).mul_const _
  simp_rw [h₁]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,tsum_eq_sum h₂,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold edgeTerm
  rw [integral_mul_const,joinCount_mean b hR]
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {R : ℝ} {n : ℕ}

lemma edgeTotal_mean (Y : Fin n → Space d) (hR : 0 < R) (g : Spin d)
    (f : Space d → ℝ) :
    Integrable (edgeTotal b Y R g f) ∧
    (∫ s, edgeTotal b Y R g f s) =
      (∑ i, ∑ j, ∑' z : L, overlap R (rot g (edgeVector Y i j z)) *
        f (rot g (edgeVector Y i j z))) / covol b := by
  have h₁ (i j : Fin n) (_ : j ∈ Finset.univ) :=
    (edgeRow_mean b Y hR g f i j).1
  have h₂ (i : Fin n) (_ : i ∈ Finset.univ) :=
    integrable_finsetSum Finset.univ (h₁ i)
  rw [funext (edgeTotal_sum b Y hR g f)]
  refine ⟨integrable_finsetSum _ h₂,?_⟩
  rw [integral_finsetSum _ h₂,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (h₁ i),Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => (edgeRow_mean b Y hR g f i j).2

def translatedHeat (Y : Fin n → Space d) (R P t : ℝ) (g : Spin d) (k : Fin d → ℤ)
    (s : UnitAddTorus ι) :=
  edgeTotal b Y R g (fun v => pointHeat t (v-P • freqVector k)) s / P^d

lemma translatedHeat_mean (Y : Fin n → Space d) (hR : 0 < R) (P t : ℝ)
    (g : Spin d) (k : Fin d → ℤ) :
    Integrable (translatedHeat b Y R P t g k) ∧
    (∫ s, translatedHeat b Y R P t g k s) =
      (∑ i, ∑ j, ∑' z : L, copyPiece R P t k (rot g (edgeVector Y i j z))) / covol b := by
  obtain ⟨hi,he⟩ := edgeTotal_mean b Y hR g (fun v => pointHeat t (v-P • freqVector k))
  refine ⟨hi.div_const _,?_⟩
  unfold translatedHeat
  rw [integral_div,he,div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr fun z => ?_
  unfold copyPiece cropFraction
  ring

lemma translatedHeat_nn (Y : Fin n → Space d) (R P : ℝ) (hP : 0 < P) {t : ℝ} (ht : 0 < t)
    (g : Spin d) (k : Fin d → ℤ) (s : UnitAddTorus ι) :
    0 ≤ translatedHeat b Y R P t g k s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pointHeat_nonneg ht _)
    (pow_nonneg hP.le _)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {P R t : ℝ} {n : ℕ}

def gridPoint (hP : 0 < P) (k : Fin d → ℤ) : periodNodes d hP :=
  ⟨P • freqVector k,(periodNodes_range hP _).mpr ⟨k,rfl⟩⟩

lemma gridPoint_bij (d : ℕ) (hP : 0 < P) : Function.Bijective (gridPoint (d := d) hP) := by
  constructor
  · intro k l h
    have he : P • freqVector k = P • freqVector l := congrArg Subtype.val h
    apply freqVector_injective d
    simpa only [inv_smul_smul₀ hP.ne'] using congrArg (fun x : Space d => P⁻¹ • x) he
  intro z
  obtain ⟨k,hk⟩ := (periodNodes_range hP (z:Space d)).mp z.property
  exact ⟨k,Subtype.ext hk⟩

lemma gridPoint_heat (hP : 0 < P) (ht : 0 < t) (x y : Space d) :
    HasSum (fun k => pointHeat t (x-y-P • freqVector k))
      (∑' z : periodNodes d hP, pointHeat t ((z:Space d)+(y-x))) := by
  let a := Equiv.ofBijective (gridPoint hP) (gridPoint_bij d hP)
  have h := (pointHeat_summable (periodNodes d hP) ht (y-x)).hasSum
  refine (a.hasSum_iff.mpr h).congr_fun fun k => ?_
  change pointHeat t (x-y-P • freqVector k) = pointHeat t (P • freqVector k+(y-x))
  rw [show x-y-P • freqVector k = -(P • freqVector k+(y-x)) by abel,pointHeat,pointHeat,norm_neg]

lemma gridPoint_heat_total (hP : 0 < P) (ht : 0 < t) (Z : Fin n → Space d) :
    HasSum (fun k => (∑ i, ∑ j, pointHeat t (Z i-Z j-P • freqVector k))/P^d)
      (heatSum (periodBasis d hP) Z t) := by
  rw [heatSum,periodBasis_covol]
  exact (hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => gridPoint_heat hP ht (Z i) (Z j)))).div_const _

lemma translatedHeat_sum (Y : Fin n → Space d) (R : ℝ) (hP : 0 < P) (ht : 0 < t)
    (g : Spin d) (s : UnitAddTorus ι) :
    HasSum (fun k => translatedHeat b Y R P t g k s)
      (heatSum (periodBasis d hP) (cropMotif L Y R g (torusLift b s)) t) :=
  gridPoint_heat_total hP ht _

lemma copyPiece_zero (hR : 0 < R) (hP : 0 < P) (ht : 0 < t) (g : Spin d) (z : Space d) :
    copyPiece R P t 0 (rot g z) ≤ (R/P)^d * pointHeat t z := by
  rw [copyPiece,freqVector_zero,smul_zero,sub_zero]
  have he : pointHeat t (rot g z) = pointHeat t z := by
    rw [pointHeat,pointHeat,LinearIsometryEquiv.norm_map]
  rw [he]
  exact mul_le_mul_of_nonneg_right (cropFraction_le hR.le hP _) (pointHeat_nonneg ht z)

lemma translatedHeat_zero (Y : Fin n → Space d) (hR : 0 < R) (hP : 0 < P)
    (ht : 0 < t) (g : Spin d) :
    (∫ s, translatedHeat b Y R P t g 0 s) ≤ (R/P)^d * heatSum b Y t := by
  rw [(translatedHeat_mean b Y hR P t g 0).2,heatSum,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (covol_pos b).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (pointHeat_summable L ht (Y j-Y i)).hasSum.mul_left ((R/P)^d)
  have hs : Summable fun z : L => copyPiece R P t 0 (rot g (edgeVector Y i j z)) :=
    Summable.of_nonneg_of_le (fun _ => copyPiece_nn _ hP ht _ _)
      (fun _ => copyPiece_zero hR hP ht _ _) h.summable
  exact hasSum_le (fun z => copyPiece_zero hR hP ht g (edgeVector Y i j z)) hs.hasSum h
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
lemma prod_majorant_int {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {F : Ω × Ξ → ℝ} {H : Ω → ℝ} (hm : AEStronglyMeasurable F (μ.prod ν))
    (hi : ∀ x, Integrable (fun s => F (x,s)) ν) (hn : ∀ x, 0 ≤ F x)
    (hh : Integrable H μ) (hle : ∀ x, (∫ s, F (x,s) ∂ν) ≤ H x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ ∫ x, H x ∂μ := by
  have h : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall hi,?_⟩
    refine hh.mono' hm.norm.integral_prod_right' ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hle x
  rw [integral_prod _ h]
  exact ⟨h,integral_mono h.integral_prod_left hh hle⟩

lemma prod_exact_int {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [SFinite ν]
    {F : Ω × Ξ → ℝ} {H : Ω → ℝ} (hm : AEStronglyMeasurable F (μ.prod ν))
    (hi : ∀ x, Integrable (fun s => F (x,s)) ν) (hn : ∀ x, 0 ≤ F x)
    (hh : Integrable H μ) (he : ∀ x, (∫ s, F (x,s) ∂ν) = H x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) = ∫ x, H x ∂μ := by
  have h := (prod_majorant_int hm hi hn hh (fun x => (he x).le)).1
  rw [integral_prod _ h]
  exact ⟨h,integral_congr_ae (Eventually.of_forall he)⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
open scoped Classical
variable {n : ℕ}

lemma inCrop_meas {Ω : Type} [MeasurableSpace Ω]
    {R : Ω → ℝ} {x : Ω → Space d} (hR : Measurable R) (hx : Measurable x) :
    MeasurableSet {w | inCrop (R w) (x w)} :=
  (hR.inv.smul hx) (basicCube_meas d)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma cropPos_meas {Ω : Type} [MeasurableSpace Ω] {g : Ω → Spin d} {x : Ω → Space d}
    (Y : Fin n → Space d) (hg : Measurable g) (hx : Measurable x) (p : L × Fin n) :
    Measurable (fun w => cropPos Y (g w) (x w) p) :=
  continuous_rot.measurable.comp (hg.prodMk ((measurable_const.add hx).sub measurable_const))

lemma edgeTotal_meas {Ω : Type} [MeasurableSpace Ω]
    {R : Ω → ℝ} {g : Ω → Spin d} {s : Ω → UnitAddTorus ι} {f : Ω → Space d → ℝ}
    (Y : Fin n → Space d) (hR : Measurable R) (hp : ∀ w, 0 < R w)
    (hg : Measurable g) (hs : Measurable s) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun w => edgeTotal b Y (R w) (g w) (f w) (s w)) := by
  have he (w) : edgeTotal b Y (R w) (g w) (f w) (s w) =
      ∑' p : (L × Fin n) × (L × Fin n),
        cropEdge Y (R w) (g w) (torusLift b (s w)) (f w) p :=
    (cropEdge_sum L Y (hp w) (g w) (torusLift b (s w)) (f w)).tsum_eq.symm
  simp_rw [he]
  apply Measurable.tsum
  intro p
  have hh := cropPos_meas (L := L) Y hg ((torusLift_measurable b).comp hs)
  exact Measurable.ite ((inCrop_meas hR (hh p.1)).inter (inCrop_meas hR (hh p.2)))
    (hf.comp (measurable_id.prodMk ((hh p.1).sub (hh p.2)))) measurable_const
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {Y : Fin n → Space d}
variable {Ω : Type} [MeasurableSpace Ω]
  {R P t : Ω → ℝ} {g : Ω → Spin d} {s : Ω → UnitAddTorus ι}

lemma pointHeat_meas {x : Ω → Space d} (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun w => pointHeat (t w) (x w)) := by unfold pointHeat; fun_prop

lemma translatedHeat_meas (Y : Fin n → Space d) (hR : Measurable R) (hp : ∀ w, 0 < R w)
    (hP : Measurable P) (ht : Measurable t) (hg : Measurable g)
    (hs : Measurable s) (k : Fin d → ℤ) :
    Measurable (fun w => translatedHeat b Y (R w) (P w) (t w) (g w) k (s w)) := by
  unfold translatedHeat
  refine Measurable.div (edgeTotal_meas b Y hR hp hg hs ?_) (by fun_prop)
  exact pointHeat_meas (ht.comp measurable_fst)
    (measurable_snd.sub ((hP.comp measurable_fst).smul measurable_const))

lemma cropHeat_meas (Y : Fin n → Space d) (hR : Measurable R) (hp : ∀ w, 0 < R w)
    (hP : Measurable P) (hQ : ∀ w, 0 < P w)
    (ht : Measurable t) (hU : ∀ w, 0 < t w) (hg : Measurable g) (hs : Measurable s) :
    Measurable (fun w => heatSum (periodBasis d (hQ w))
      (cropMotif L Y (R w) (g w) (torusLift b (s w))) (t w)) := by
  simp_rw [← (translatedHeat_sum b Y (R _) (hQ _) (hU _) _ _).tsum_eq]
  exact Measurable.tsum (translatedHeat_meas b Y hR hp hP ht hg hs)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {Y : Fin n → Space d} {Ω : Type} [MeasurableSpace Ω]
  {R P : Ω → ℝ} {g : Ω → Spin d} {s : Ω → UnitAddTorus ι}

lemma density_square_formula (hy : CellSimple L Y) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (h : r ≤ p) (u : Spin d) (v : UnitAddTorus ι) :
    (translatedCube b hy hr hp h u v).density^2 =
      edgeTotal b Y r u (fun _ => 1) v / (p^d)^2 := by
  change (cellDensity (periodBasis d hp)
    (Fintype.card (↥(cropList L Y r u (torusLift b v)))))^2 = _
  rw [cellDensity,periodBasis_covol,div_pow]
  simp [edgeTotal,pow_two]

lemma density_nn (Q : CubicSample d) : 0 ≤ Q.density :=
  div_nonneg (Nat.cast_nonneg _) (covol_pos Q.basis).le

lemma cropDensity_meas (hy : CellSimple L Y) (hR : Measurable R) (hp : ∀ w, 0 < R w)
    (hP : Measurable P) (hQ : ∀ w, 0 < P w) (hr : ∀ w, R w ≤ P w)
    (hg : Measurable g) (hs : Measurable s) :
    Measurable (fun w => (translatedCube b hy (hp w) (hQ w) (hr w) (g w) (s w)).density) := by
  have h := edgeTotal_meas b (f := fun _ _ => (1:ℝ)) Y hR hp hg hs measurable_const
  have he (w) : (translatedCube b hy (hp w) (hQ w) (hr w) (g w) (s w)).density =
      Real.sqrt (edgeTotal b Y (R w) (g w) (fun _ => 1) (s w)/(P w^d)^2) := by
    rw [← density_square_formula b hy (hp w) (hQ w) (hr w),Real.sqrt_sq (density_nn _)]
  simp_rw [he]
  fun_prop
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {t T δ : ℝ} {n : ℕ}

def singleBudget (T δ t : ℝ) (k : Fin d → ℤ) :=
  seamFactor d T δ t * (radiusMass d)⁻¹ * (T^d)⁻¹ * modeHeat (1/4) (freqVector k)

lemma copyLimit_pos (hd : 0 < d) (hT : 0 < T) : 0 < copyLimit d T := by
  unfold copyLimit
  positivity

lemma singleBudget_sum (d : ℕ) (T δ t : ℝ) :
    HasSum (singleBudget (d := d) T δ t) (crossBudget d T δ t) :=
  (grid_heat d (by norm_num : (0:ℝ) < 1/4)).hasSum.mul_left _

lemma shiftRow_bound (L : Submodule ℤ (Space d)) [DiscreteTopology L] [Countable L] (hd : 0 < d)
    (hT : 0 < T) (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T)
    (x : Space d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (fun w => ∑' z : L, shiftedPiece T δ t ((z:Space d)+x) k w) (bandSpinLaw hd) ∧
    (∫ w, ∑' z : L, shiftedPiece T δ t ((z:Space d)+x) k w ∂bandSpinLaw hd) ≤
      (∑' z : L, massProbe (copyLimit d T) ((z:Space d)+x))*singleBudget T δ t k := by
  have ha := (pairBall_row L x (copyLimit_pos hd hT)).1.hasSum.mul_right (singleBudget T δ t k)
  refine tsum_nn_expect (fun z => shiftedPiece_int hd hT δ t _ k)
    (fun z w => copyPiece_nn _ (periodSide_pos hT _) ht _ _) ?_ ha
  intro z
  refine (shiftedPiece_bound hd hT ht hu hδ h ((z:Space d)+x) hk).trans_eq ?_
  unfold singleBudget pieceBound
  ring
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {T t δ : ℝ}

def shiftKernel (Y : Fin n → Space d) (T δ t : ℝ) (k : Fin d → ℤ) (w : BandSpin d) :=
  (∑ i, ∑ j, ∑' z : L, shiftedPiece T δ t (edgeVector Y i j z) k w) / covol b

lemma shiftKernel_bound (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (shiftKernel b Y T δ t k) (bandSpinLaw hd) ∧
    (∫ w, shiftKernel b Y T δ t k w ∂bandSpinLaw hd) ≤
      pairBall b Y (copyLimit d T)*singleBudget T δ t k := by
  have h₁ (i j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun w => ∑' z : L, shiftedPiece T δ t (edgeVector Y i j z) k w) (bandSpinLaw hd) :=
    (shiftRow_bound L hd hT ht hu hδ h (Y j-Y i) hk).1
  have h₂ (i : Fin n) (_ : i ∈ Finset.univ) :=
    integrable_finsetSum Finset.univ (h₁ i)
  refine ⟨(integrable_finsetSum _ h₂).div_const _,?_⟩
  unfold shiftKernel
  rw [integral_div,integral_finsetSum _ h₂,pairBall,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (covol_pos b).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul,integral_finsetSum _ (h₁ i)]
  exact Finset.sum_le_sum fun j _ => (shiftRow_bound L hd hT ht hu hδ h (Y j-Y i) hk).2

abbrev CropState (d : ℕ) (ι : Type) := BandSpin d × UnitAddTorus ι
abbrev cropLaw (hd : 0 < d) (ι : Type) [Fintype ι] :=
  (bandSpinLaw hd).prod (volume : Measure (UnitAddTorus ι))

def jointHeat (Y : Fin n → Space d) (T δ t : ℝ) (k : Fin d → ℤ) (p : CropState d ι) :=
  translatedHeat b Y (periodSide T p.1.1-δ) (periodSide T p.1.1) t p.1.2 k p.2

lemma jointHeat_nn (Y : Fin n → Space d) (hT : 0 < T) (ht : 0 < t)
    (δ : ℝ) (k : Fin d → ℤ) (p : CropState d ι) :
    0 ≤ jointHeat b Y T δ t k p :=
  translatedHeat_nn b Y _ _ (periodSide_pos hT _) ht _ _ _

lemma jointHeat_meas (Y : Fin n → Space d) (hT : 0 < T)
    (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (t : ℝ) (k : Fin d → ℤ) :
    Measurable (jointHeat b Y T δ t k) := by
  have hp : Measurable (fun p : CropState d ι => periodSide T p.1.1) :=
    (periodSide_cont T).measurable.comp (measurable_fst.comp measurable_fst)
  exact translatedHeat_meas b Y (hp.sub measurable_const)
    (fun p => hT.trans_le (periodSide_cut hT.le hδ h p.1.1).1) hp measurable_const
    (measurable_snd.comp measurable_fst) measurable_snd k

lemma jointHeat_other (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) {k : Fin d → ℤ} (hk : k ≠ 0) :
    Integrable (jointHeat b Y T δ t k) (cropLaw hd ι) ∧
    (∫ p, jointHeat b Y T δ t k p ∂cropLaw hd ι) ≤
      pairBall b Y (copyLimit d T)*singleBudget T δ t k := by
  have he (w : BandSpin d) :=
    translatedHeat_mean b Y (hT.trans_le (periodSide_cut hT.le hδ h w.1).1)
      (periodSide T w.1) t w.2 k
  obtain ⟨hi,hb⟩ := shiftKernel_bound b Y hd hT ht hu hδ h hk
  obtain ⟨hi',ha⟩ := prod_exact_int (ν := (volume : Measure (UnitAddTorus ι)))
    (jointHeat_meas b Y hT hδ h t k).aestronglyMeasurable (fun w => (he w).1)
    (jointHeat_nn b Y hT ht δ k) hi (fun w => (he w).2)
  exact ⟨hi',ha.le.trans hb⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {T t δ : ℝ}

def cropRatio (T δ : ℝ) (w : BandSpin d) :=
  ((periodSide T w.1-δ)/periodSide T w.1)^d

def cropMean (hd : 0 < d) (T δ : ℝ) := ∫ w, cropRatio T δ w ∂bandSpinLaw hd

lemma cropRatio_int (hd : 0 < d) (hT : 0 < T) (δ : ℝ) :
    Integrable (cropRatio T δ) (bandSpinLaw hd) := by
  have hp : Continuous (fun w : BandSpin d => periodSide T w.1) :=
    (periodSide_cont T).comp continuous_fst
  have hc : Continuous (cropRatio (d := d) T δ) :=
    ((hp.sub continuous_const).div hp (fun w => (periodSide_pos hT w.1).ne')).pow d
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma jointHeat_zero_int (Y : Fin n → Space d) (hT : 0 < T) (ht : 0 < t)
    (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (w : BandSpin d) :
    Integrable (fun s => jointHeat b Y T δ t 0 (w,s)) ∧
    (∫ s, jointHeat b Y T δ t 0 (w,s)) ≤ cropRatio T δ w * heatSum b Y t := by
  have hr := hT.trans_le (periodSide_cut hT.le hδ h w.1).1
  have hp := periodSide_pos hT w.1
  exact ⟨(translatedHeat_mean b Y hr (periodSide T w.1) t w.2 0).1,
    translatedHeat_zero b Y hr hp ht w.2⟩

lemma jointHeat_zero (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 < t) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) :
    Integrable (jointHeat b Y T δ t 0) (cropLaw hd ι) ∧
    (∫ p, jointHeat b Y T δ t 0 p ∂cropLaw hd ι) ≤
      cropMean hd T δ * heatSum b Y t := by
  have hz := jointHeat_zero_int b Y hT ht hδ h
  have hi := (cropRatio_int hd hT δ).mul_const (heatSum b Y t)
  obtain ⟨hu,he⟩ := prod_majorant_int (μ := bandSpinLaw hd) (ν := (volume : Measure (UnitAddTorus ι)))
    (F := jointHeat b Y T δ t 0) (H := fun w => cropRatio T δ w * heatSum b Y t)
    (jointHeat_meas b Y hT hδ h t 0).aestronglyMeasurable (fun w => (hz w).1)
    (jointHeat_nn b Y hT ht δ 0) hi (fun w => (hz w).2)
  exact ⟨hu,he.trans_eq (integral_mul_const _ _)⟩

def jointSum (Y : Fin n → Space d) (T δ t : ℝ) (p : CropState d ι) :=
  ∑' k, jointHeat b Y T δ t k p

lemma pairBall_nn (Y : Fin n → Space d) (u : ℝ) : 0 ≤ pairBall b Y u :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    tsum_nonneg (fun _ => massProbe_nonneg _ _)) (covol_pos b).le

theorem jointSum_bound (Y : Fin n → Space d) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) :
    Integrable (jointSum b Y T δ t) (cropLaw hd ι) ∧
    (∫ p, jointSum b Y T δ t p ∂cropLaw hd ι) ≤
      cropMean hd T δ * heatSum b Y t + pairBall b Y (copyLimit d T)*crossBudget d T δ t := by
  classical
  have h₀ := jointHeat_zero b Y hd hT ht hδ h
  have h₁ := fun k hk => jointHeat_other b Y hd hT ht hu hδ h (k := k) hk
  have hi (k) : Integrable (jointHeat b Y T δ t k) (cropLaw hd ι) :=
    if hk : k = 0 then hk.symm ▸ h₀.1 else (h₁ k hk).1
  have hh := (hasSum_ite_eq (0:Fin d → ℤ) (cropMean hd T δ * heatSum b Y t)).add
    ((singleBudget_sum d T δ t).mul_left (pairBall b Y (copyLimit d T)))
  refine tsum_nn_expect hi (jointHeat_nn b Y hT ht δ) ?_ hh
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [if_true]
    refine h₀.2.trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (pairBall_nn _ _ _) (mul_nonneg
      (mul_nonneg (mul_nonneg (seamFactor_nn d hT ht _)
        (inv_nonneg.mpr (radiusMass_pos hd).le)) (by positivity)) (Real.exp_pos _).le)
  simpa only [hk,Ne.symm hk,if_false,zero_add] using (h₁ k hk).2
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {s T δ t : ℝ}

def seamConstant (d : ℕ) (s : ℝ) :=
  Real.exp Real.pi * heatCeiling d s * (2*Real.sqrt d)^d *
  ((2:ℝ)^d * Real.exp (Real.pi*d)) * (radiusMass d)⁻¹ *
  ∑' k : Fin d → ℤ, modeHeat (1/4) (freqVector k)

lemma seamConstant_nn (hd : 0 < d) (hs : 0 < s) : 0 ≤ seamConstant d s := by
  have hx := radiusMass_pos hd
  have hh := heatCeiling_pos d hs
  apply mul_nonneg (by positivity)
  exact tsum_nonneg fun _ => (Real.exp_pos _).le

lemma copyLimit_one (hd : 0 < d) (hT : 1 ≤ T) : 1 ≤ copyLimit d T := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*T) (Real.one_le_sqrt.mpr h₁)

lemma UnitCell.seam_price (P : UnitCell d) (hd : 0 < d) (hs : 0 < s)
    (hT : 1 ≤ T) (h : P.trunc s T ≤ truncMin d s T + T⁻¹) (ht : 0 < t) (δ : ℝ) :
    pairBall P.basis P.motif (copyLimit d T)*crossBudget d T δ t ≤
      seamConstant d s*(t/T)*Real.exp (-(Real.pi/4)*(δ/t)^2) := by
  have hp := zero_lt_one.trans_le hT
  have hh := (P.local_bounds hs hT h (copyLimit_one hd hT)).2.1
  refine (mul_le_mul_of_nonneg_right hh (crossBudget_nn hd hp ht δ)).trans_eq ?_
  unfold crossBudget copyLimit seamFactor seamConstant
  rw [mul_pow (2*T),mul_pow 2 T,mul_pow 2 (Real.sqrt d)]
  field_simp

theorem UnitCell.crop_heat (P : UnitCell d) (hd : 0 < d) (hs : 0 < s)
    (hT : 1 ≤ T) (h : P.trunc s T ≤ truncMin d s T + T⁻¹)
    (ht : 0 < t) (hu : t ≤ T) (hδ : 0 ≤ δ) (hj : 2*δ ≤ T) :
    Integrable (jointSum P.basis P.motif T δ t) (cropLaw hd P.idx) ∧
    (∫ p, jointSum P.basis P.motif T δ t p ∂cropLaw hd P.idx) ≤
      cropMean hd T δ * heatSum P.basis P.motif t +
        seamConstant d s*(t/T)*Real.exp (-(Real.pi/4)*(δ/t)^2) := by
  obtain ⟨hi,hh⟩ := jointSum_bound P.basis P.motif hd (by linarith) ht hu hδ hj
  exact ⟨hi,hh.trans (add_le_add le_rfl (P.seam_price hd hs hT h ht δ))⟩
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {n : ℕ} {T t δ : ℝ} {Y : Fin n → Space d}

lemma cropSide_pos (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (a : ↥(radiusBand d)) :
    0 < periodSide T a-δ := hT.trans_le (periodSide_cut hT.le hδ h a).1

def jointSample (hy : CellSimple L Y) (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T)
    (p : CropState d ι) : CubicSample d :=
  translatedCube b hy (cropSide_pos hT hδ h p.1.1) (periodSide_pos hT p.1.1)
    (sub_le_self _ hδ) p.1.2 p.2

def CubicSample.heat (Q : CubicSample d) (t : ℝ) := heatSum Q.basis Q.motif t

lemma jointSample_sides (hy : CellSimple L Y) (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T)
    (p : CropState d ι) :
    T ≤ (jointSample b hy hT hδ h p).side ∧ (jointSample b hy hT hδ h p).side ≤ 3*T := by
  obtain ⟨h₁,h₂⟩ := periodSide_bounds hT.le p.1.1
  change T ≤ periodSide T p.1.1 ∧ periodSide T p.1.1 ≤ 3*T
  constructor <;> linarith

lemma jointSample_heat (hy : CellSimple L Y) (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T)
    (ht : 0 < t) (p : CropState d ι) :
    (jointSample b hy hT hδ h p).heat t = jointSum b Y T δ t p :=
  (translatedHeat_sum b Y _ (periodSide_pos hT p.1.1) ht p.1.2 p.2).tsum_eq.symm

lemma jointSample_density_meas (hy : CellSimple L Y) (hT : 0 < T)
    (hδ : 0 ≤ δ) (h : 2*δ ≤ T) :
    Measurable (fun p => (jointSample b hy hT hδ h p).density) := by
  have hp : Measurable (fun p : CropState d ι => periodSide T p.1.1) :=
    (periodSide_cont T).measurable.comp (measurable_fst.comp measurable_fst)
  exact cropDensity_meas b hy (hp.sub measurable_const)
    (fun p => cropSide_pos hT hδ h p.1.1) hp (fun p => periodSide_pos hT p.1.1)
    (fun _ => sub_le_self _ hδ) (measurable_snd.comp measurable_fst) measurable_snd

lemma translatedCube_density_int (hy : CellSimple L Y) {r p : ℝ} (hr : 0 < r)
    (hp : 0 < p) (h : r ≤ p) (g : Spin d) :
    Integrable (fun x => (translatedCube b hy hr hp h g x).density) := by
  have hc := cloudWindow_L2 b (cropWindow_box hr g 0) Y
  have hi : Integrable (cropCoeff b Y r g 0) :=
    (hc.integrable (by norm_num)).div_const _
  have he (x) : (translatedCube b hy hr hp h g x).density =
      (((r/p:ℝ):ℂ)^d * cropCoeff b Y r g 0 x).re := by
    rw [← translatedCube_density b hy hr hp h,Complex.ofReal_re]
  simp_rw [he]
  exact (hi.const_mul _).re

lemma jointSample_density_int (hy : CellSimple L Y) (hd : 0 < d) (hT : 0 < T)
    (hδ : 0 ≤ δ) (h : 2*δ ≤ T) :
    Integrable (fun p => (jointSample b hy hT hδ h p).density) (cropLaw hd ι) ∧
    (∫ p, (jointSample b hy hT hδ h p).density ∂cropLaw hd ι) =
       cropMean hd T δ * cellDensity b n := by
  rw [cropMean,← integral_mul_const]
  exact prod_exact_int (μ := bandSpinLaw hd) (ν := (volume : Measure (UnitAddTorus ι)))
    (F := fun p => (jointSample b hy hT hδ h p).density)
    (jointSample_density_meas b hy hT hδ h).aestronglyMeasurable
    (fun w => translatedCube_density_int b hy (cropSide_pos hT hδ h w.1)
      (periodSide_pos hT w.1) (sub_le_self _ hδ) w.2) (fun _ => density_nn _)
    ((cropRatio_int hd hT δ).mul_const _) (fun w => translatedCube_mean b hy
      (cropSide_pos hT hδ h w.1) (periodSide_pos hT w.1) (sub_le_self _ hδ) w.2)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {T δ : ℝ}

lemma cropRatio_bounds (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) (w : BandSpin d) :
    1-d*δ/T ≤ cropRatio T δ w ∧ cropRatio T δ w ≤ 1 := by
  have hp := periodSide_pos hT w.1
  have hr := cropSide_pos hT hδ h w.1
  have hu : T ≤ periodSide T w.1 := by linarith [(periodSide_bounds hT.le w.1).1]
  constructor
  · have hlo : -2 ≤ -(δ/periodSide T w.1) := by
      have := (div_le_iff₀ hp).mpr (show δ ≤ 2 * periodSide T w.1 by linarith)
      linarith
    have h₁ := one_add_mul_le_pow hlo d
    rw [show 1+ -(δ/periodSide T w.1) = (periodSide T w.1-δ)/periodSide T w.1 by
      rw [sub_div,div_self hp.ne',sub_eq_add_neg]] at h₁
    refine LE.le.trans ?_ h₁
    rw [mul_neg,← mul_div_assoc,← sub_eq_add_neg]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hT hu) _
  exact pow_le_one₀ (div_nonneg hr.le hp.le)
    ((div_le_one hp).mpr (sub_le_self _ hδ))

lemma cropMean_bounds (hd : 0 < d) (hT : 0 < T) (hδ : 0 ≤ δ) (h : 2*δ ≤ T) :
    1-d*δ/T ≤ cropMean hd T δ ∧ cropMean hd T δ ≤ 1 := by
  have hi := cropRatio_int hd hT δ
  constructor
  · simpa [cropMean] using integral_mono (integrable_const _) hi
      (show (fun _ => 1-d*δ/T) ≤ cropRatio (d := d) T δ from
        fun w => (cropRatio_bounds hT hδ h w).1)
  simpa [cropMean] using integral_mono hi (integrable_const _)
    (show cropRatio (d := d) T δ ≤ (fun _ => 1) from
      fun w => (cropRatio_bounds hT hδ h w).2)

lemma cropMean_zero (hd : 0 < d) (hT : 0 < T) : cropMean hd T 0 = 1 := by
  obtain ⟨hh,hg⟩ := cropMean_bounds hd hT le_rfl (by linarith)
  exact le_antisymm hg (by simpa using hh)

structure CutPlan (P : UnitCell d) (s T δ : ℝ) : Prop where
  hd : 0 < d
  hs : 0 < s
  hT : 1 ≤ T
  opt : P.trunc s T ≤ truncMin d s T + T⁻¹
  gap : 0 ≤ δ
  step : 2*δ ≤ T

def cutCeiling (d : ℕ) (s : ℝ) := heatCeiling d s + seamConstant d s

lemma cutCeiling_pos (hd : 0 < d) {s : ℝ} (hs : 0 < s) : 0 < cutCeiling d s :=
  add_pos_of_pos_of_nonneg (heatCeiling_pos d hs) (seamConstant_nn hd hs)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {s T δ t : ℝ} {P : UnitCell d} (V : CutPlan P s T δ)
include V in
lemma CutPlan.pos : 0 < T := zero_lt_one.trans_le V.hT

abbrev CutPlan.μ := cropLaw V.hd P.idx

def CutPlan.draw := jointSample P.basis P.simple V.pos V.gap V.step

lemma CutPlan.heatMeas {Ω : Type} [MeasurableSpace Ω]
    {p : Ω → CropState d P.idx} {u : Ω → ℝ}
    (hp : Measurable p) (hu : Measurable u) (hpos : ∀ w, 0 < u w) :
    Measurable (fun w => (V.draw (p w)).heat (u w)) := by
  have hr : Measurable (fun w => periodSide T (p w).1.1) :=
    (periodSide_cont T).measurable.comp hp.fst.fst
  exact cropHeat_meas P.basis P.motif (hr.sub measurable_const)
    (fun w => cropSide_pos V.pos V.gap V.step (p w).1.1) hr
    (fun w => periodSide_pos V.pos (p w).1.1) hu hpos hp.fst.snd hp.snd

lemma CutPlan.densMeas : Measurable (fun p => (V.draw p).density) :=
  jointSample_density_meas P.basis P.simple V.pos V.gap V.step

lemma CutPlan.first :
    Integrable (fun p => (V.draw p).density) V.μ ∧
    (∫ p, (V.draw p).density ∂V.μ) = cropMean V.hd T δ := by
  have hh := jointSample_density_int P.basis P.simple V.hd V.pos V.gap V.step
  rw [P.dens,mul_one] at hh
  exact hh

lemma CutPlan.shortHeat (ht : 0 < t) (hu : t ≤ T) :
    Integrable (fun p => (V.draw p).heat t) V.μ ∧
    (∫ p, (V.draw p).heat t ∂V.μ) ≤ cropMean V.hd T δ * heatSum P.basis P.motif t +
      seamConstant d s*(t/T)*Real.exp (-(Real.pi/4)*(δ/t)^2) := by
  have he : (fun p => (V.draw p).heat t) = jointSum P.basis P.motif T δ t :=
    funext (jointSample_heat P.basis P.simple V.pos V.gap V.step ht)
  rw [he]
  exact P.crop_heat V.hd V.hs V.hT V.opt ht hu V.gap V.step

lemma CubicSample.heat_nn (Q : CubicSample d) (ht : 0 < t) : 0 ≤ Q.heat t :=
  (sq_nonneg _).trans (heatSum_floor Q.basis Q.motif ht)

lemma CutPlan.heatInt (ht : 0 < t) : Integrable (fun p => (V.draw p).heat t) V.μ := by
  rcases le_total t T with hu|hu
  · exact (V.shortHeat ht hu).1
  refine (V.shortHeat V.pos le_rfl).1.mono'
    (V.heatMeas measurable_id measurable_const (fun _ => ht)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg ((V.draw p).heat_nn ht)]
  exact heatSum_anti _ _ V.pos hu
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {s T δ t : ℝ} {P : UnitCell d} (V : CutPlan P s T δ)
lemma CutPlan.heatOne :
    (∫ p, (V.draw p).heat 1 ∂V.μ) ≤ cutCeiling d s := by
  have ha := (cropMean_bounds V.hd V.pos V.gap V.step).2
  have hh : 0 ≤ heatSum P.basis P.motif 1 :=
    (sq_nonneg _).trans (heatSum_floor _ _ zero_lt_one)
  have hb := seamConstant_nn V.hd V.hs
  have hc : Real.exp (-(Real.pi/4)*(δ/1)^2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; linarith) (sq_nonneg _)
  refine (V.shortHeat zero_lt_one V.hT).2.trans (add_le_add ?_ ?_)
  · exact (mul_le_of_le_one_left hh ha).trans (P.heat_one V.hs V.hT V.opt)
  have ht := V.pos
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    (mul_le_of_le_one_right hb ((div_le_one ht).mpr V.hT))

lemma CutPlan.second :
    Integrable (fun p => (V.draw p).density^2) V.μ ∧
    (∫ p, (V.draw p).density^2 ∂V.μ) ≤ cutCeiling d s := by
  have hh (p) : (V.draw p).density^2 ≤ (V.draw p).heat 1 :=
    heatSum_floor (V.draw p).basis (V.draw p).motif zero_lt_one
  have hi := V.heatInt zero_lt_one
  have hx : Integrable (fun p => (V.draw p).density^2) V.μ := by
    refine hi.mono' (V.densMeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh p
  exact ⟨hx,(integral_mono hx hi hh).trans V.heatOne⟩

lemma CutPlan.second_lower :
    1-2*(d*δ/T) ≤ ∫ p, (V.draw p).density^2 ∂V.μ := by
  have ha := (cropMean_bounds V.hd V.pos V.gap V.step).1
  have hh (p) : 2*(V.draw p).density-1 ≤ (V.draw p).density^2 := by
    nlinarith [sq_nonneg ((V.draw p).density-1)]
  have hi := V.first.1.const_mul (2:ℝ)
  refine LE.le.trans ?_ (integral_mono (hi.sub (integrable_const (1:ℝ))) V.second.1 hh)
  rw [integral_sub' hi (integrable_const _),integral_const_mul,V.first.2]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

lemma CutPlan.farInt (ht : 0 < t) : Integrable (fun p => (V.draw p).far t) V.μ :=
  (V.heatInt ht).sub V.second.1

lemma CutPlan.nearInt (ht : 0 < t) : Integrable (fun p => (V.draw p).near t) V.μ :=
  (V.heatInt ht).sub (V.first.1.mul_const ((t^d)⁻¹))
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {s T δ t : ℝ} {P : UnitCell d} (V : CutPlan P s T δ)
def cutDecay (δ : ℝ) := Real.pi/4*δ^2

theorem CutPlan.crossEst (ht : 0 < t) (hu : t ≤ T) :
    (∫ p, (V.draw p).near t ∂V.μ) ≤ cropMean V.hd T δ * (heatSum P.basis P.motif t - (t^d)⁻¹) +
      seamConstant d s*(t/T)*Real.exp (-cutDecay δ*(t^2)⁻¹) := by
  change (∫ p, (V.draw p).heat t - (V.draw p).density*(t^d)⁻¹ ∂V.μ) ≤ _
  rw [integral_sub (V.heatInt ht) (V.first.1.mul_const _),integral_mul_const,V.first.2]
  have he : -(Real.pi/4)*(δ/t)^2 = -cutDecay δ*(t^2)⁻¹ := by
    rw [div_pow,div_eq_mul_inv,cutDecay]
    ring
  have hb := (V.shortHeat ht hu).2
  rw [he] at hb
  linarith only [hb]

lemma CutPlan.nearEst (ht : 0 < t) (hu : t ≤ 1) :
    (∫ p, (V.draw p).near t ∂V.μ) ≤ heatSum P.basis P.motif t - (t^d)⁻¹ +
      seamConstant d s*(t/T)*Real.exp (-cutDecay δ*(t^2)⁻¹) := by
  have hh : 0 ≤ heatSum P.basis P.motif t - (t^d)⁻¹ := by
    simpa only [P.dens,one_mul] using sub_nonneg.mpr (heatSum_self P.basis P.motif ht)
  have hm := (cropMean_bounds V.hd V.pos V.gap V.step).2
  exact (V.crossEst ht (hu.trans V.hT)).trans
    (add_le_add (mul_le_of_le_one_left hh hm) le_rfl)

lemma CutPlan.hyperEst (ht : 1 ≤ t) (hu : t ≤ T) :
    (∫ p, (V.draw p).far t ∂V.μ) ≤ rawDefect P.basis P.motif t +
      (seamConstant d s+2*d*δ)*(t/T) := by
  have hp := zero_lt_one.trans_le ht
  have hh : 0 ≤ heatSum P.basis P.motif t :=
    (sq_nonneg _).trans (heatSum_floor _ _ hp)
  have hm := (cropMean_bounds V.hd V.pos V.gap V.step).2
  have hb := (V.shortHeat hp hu).2
  have hx := mul_le_of_le_one_left hh hm
  have hy : Real.exp (-(Real.pi/4)*(δ/t)^2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos;linarith) (sq_nonneg _)
  have hz := V.pos
  have ha := seamConstant_nn V.hd V.hs
  have hv := mul_le_of_le_one_right (show 0 ≤ seamConstant d s*(t/T) by positivity) hy
  have hg := V.gap
  have hu' := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*d*δ/T by positivity)
  change (∫ p, (V.draw p).heat t - (V.draw p).density^2 ∂V.μ) ≤ _
  rw [integral_sub (V.heatInt hp) V.second.1,rawDefect,P.dens]
  have hk := V.second_lower
  simp only [div_eq_mul_inv] at hb hv hu' hk ⊢
  linarith only [hb,hx,hv,hu',hk]

lemma CutPlan.farBound (ht : 1 ≤ t) :
    (∫ p, (V.draw p).far t ∂V.μ) ≤ cutCeiling d s := by
  refine LE.le.trans (integral_mono (V.farInt (zero_lt_one.trans_le ht)) (V.heatInt zero_lt_one) ?_)
    V.heatOne
  intro p
  exact (sub_le_self _ (sq_nonneg _)).trans
    (heatSum_anti (V.draw p).basis (V.draw p).motif zero_lt_one ht)
end
section
open C27PeriodAux C27PeriodAux.Period Module MeasureTheory UnitAddTorus
open scoped SchwartzMap FourierTransform ComplexConjugate
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ L)
open scoped ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : VAddInvariantMeasure L (Space d) volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
variable {s T δ t : ℝ} {P : UnitCell d} (V : CutPlan P s T δ)
lemma jointSample_at_zero {n : ℕ} {Y : Fin n → Space d} (hy : CellSimple L Y)
    (hT : 0 < T) (h : 2*0 ≤ T) (w : BandSpin d) (u : UnitAddTorus ι) :
    jointSample b hy hT (le_refl 0) h (w,u) =
      translatedCube b hy (periodSide_pos hT w.1) (periodSide_pos hT w.1) le_rfl w.2 u := by
  change translatedCube b hy (cropSide_pos hT (le_refl 0) h w.1)
    (periodSide_pos hT w.1) (sub_le_self _ le_rfl) w.2 u = _
  simp only [sub_zero]

lemma CutPlan.farAvg {V : CutPlan P s T 0} (ht : 0 < t) {A : ℝ}
    (h : ∀ (R : ℝ) (hR : 0 < R), T ≤ R → R ≤ 2*T →
      (∫ g, ∫ x, (translatedCube P.basis P.simple hR hR le_rfl g x).far t ∂volume
        ∂spinLaw d) ≤ A) :
    (∫ p, (V.draw p).far t ∂V.μ) ≤ A := by
  have hi := V.farInt ht
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  refine LE.le.trans (integral_mono hi.integral_prod_left.integral_prod_left
    (integrable_const A) ?_) (by simp)
  intro a
  have hx := V.pos
  obtain ⟨hl,hr⟩ := periodSide_bounds hx.le a
  simp only [CutPlan.draw,jointSample_at_zero]
  exact h _ (periodSide_pos hx a) (by linarith) hr

lemma CutPlan.midEst (W : CutPlan P s T 0) (ht : 1 ≤ t) (hu : t ≤ T) :
    (∫ p, (W.draw p).far t ∂W.μ) ≤ rawDefect P.basis P.motif t +
      spinError d*(t/T)*polyDefect P.basis P.motif t := by
  have hp := zero_lt_one.trans_le ht
  exact CutPlan.farAvg hp (fun _ hR hr _ =>
    translatedCube_mid P.basis P.simple W.hd hp hu hR hr)

lemma CutPlan.longEst (W : CutPlan P s T 0) (ht : T ≤ t) :
    (∫ p, (W.draw p).far t ∂W.μ) ≤
      spinError d*Real.exp (-(Real.pi/8)*(t/T)^2)*polyDefect P.basis P.motif T :=
  CutPlan.farAvg (W.pos.trans_le ht) (fun _ hR hr hr' =>
    translatedCube_long P.basis P.simple W.hd W.pos ht hR hr hr')
end
end C27.Aux.Period
end
