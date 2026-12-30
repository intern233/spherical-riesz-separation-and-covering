import Mathlib

/-!
# C27 Auxiliary Euclidean Lemmas (Lemma 3 and Corollary 4)

Self-contained formalization of:
- **Lemma 3** (`lem:positive`, eq. `eq:weighted`): weighted fractional Laplacian quadratic form
  lower bound on `ℝ^d` with weight `w_H(x) = (1 + ‖H⁻¹ • x‖^2)^(-(d+1)/2)`.
- **Corollary 4** (`cor:obst`, eq. `eq:obst`): flat Euclidean obstacle / contact rigidity
  forcing `W = 0` and `μ = volume`.

Pure-Lean proofs adapted from the verified `C29` / `finish219` Euclidean fractional-Laplacian
library (`CRPart012`, `CRPart013`, `CycleSurfaceFixedPaper*`), rewritten completely self-contained
under `C27.Aux.Liou` with `import Mathlib` only.
-/

open Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace C27.Aux.Liou
set_option linter.unusedSectionVars false
set_option autoImplicit false

section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def wShift (h : E) (u : E → ℝ) (x : E) := u (h+x)
def wStep (r : ℝ) (h : E) (u : E → ℝ) (x : E) := r*(u (h+x)-u x)
def wIter (r : ℝ) (h : E) : ℕ → (E → ℝ) → E → ℝ
  | 0 => id
  | m+1 => fun u => wStep r h (wIter r h m u)

def SignalBound (u : E → ℝ) := Continuous u ∧ ∃ A : ℝ, ∀ x, ‖u x‖ ≤ A

omit [BorelSpace E] [MeasurableSpace E] in
lemma SignalBound.shift (hu : SignalBound u) (h : E) : SignalBound (wShift h u) :=
  ⟨hu.1.comp (continuous_const.add continuous_id),
    hu.2.imp fun _ hA x => hA (h+x)⟩

omit [BorelSpace E] [MeasurableSpace E] in
lemma SignalBound.step (hu : SignalBound u) (r : ℝ) (h : E) : SignalBound (wStep r h u) := by
  obtain ⟨B,hB⟩ := hu.2
  refine ⟨continuous_const.mul ((hu.shift h).1.sub hu.1),‖r‖*(B+B),fun x => ?_⟩
  rw [wStep,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) (norm_nonneg _)

omit [BorelSpace E] [MeasurableSpace E] in
lemma SignalBound.iter (hu : SignalBound u) (r : ℝ) (h : E) (m : ℕ) :
    SignalBound (wIter r h m u) := by
  induction m with
  | zero => exact hu
  | succ m ih => exact ih.step _ _

omit [BorelSpace E] [MeasurableSpace E] in
lemma wIter_step (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) :
    wIter r h m (wStep r h u) = wIter r h (m+1) u := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (wStep r h) ih

omit [BorelSpace E] [MeasurableSpace E] in
lemma wIter_shift (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) :
    wIter r h m (wShift h u) = wShift h (wIter r h m u) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (wStep r h) ih

omit [BorelSpace E] [MeasurableSpace E] in
lemma wIter_add (r : ℝ) (h : E) (m : ℕ) (f g : E → ℝ) :
    wIter r h m (f+g) = wIter r h m f+wIter r h m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wIter,ih]
    ext x
    simp only [wStep,Pi.add_apply]
    ring

omit [BorelSpace E] [MeasurableSpace E] in
lemma wIter_mul (r : ℝ) (h : E) (m : ℕ) (f g : E → ℝ) :
    wIter r h (m+1) (f*g) =
      wIter r h m (wShift h f*wStep r h g)+wIter r h m (wStep r h f*g) := by
  have he : wStep r h (f*g) = wShift h f*wStep r h g+wStep r h f*g := by
    ext x
    simp only [wStep,wShift,Pi.add_apply,Pi.mul_apply]
    ring
  rw [← wIter_step,he,wIter_add]

lemma wShift_int (hu : Integrable u μ) (h : E) : Integrable (wShift h u) μ :=
  (measurePreserving_add_left μ h).integrable_comp_of_integrable hu

lemma wStep_int (hu : Integrable u μ) (r : ℝ) (h : E) :
    Integrable (wStep r h u) μ := ((wShift_int hu h).sub hu).const_mul _

lemma wIter_int (hu : Integrable u μ) (r : ℝ) (h : E) (m : ℕ) :
    Integrable (wIter r h m u) μ := by
  induction m with
  | zero => exact hu
  | succ m ih => exact wStep_int ih r h

omit [Measure.IsAddLeftInvariant μ] in
lemma SignalBound.weighted (hu : SignalBound u) (hw : Integrable w μ) :
    Integrable (fun x => w x*u x) μ := by
  obtain ⟨A,hA⟩ := hu.2
  exact hw.mul_bdd hu.1.aestronglyMeasurable (Eventually.of_forall hA)

lemma step_parts (hu : Integrable u μ) (hv : SignalBound v) (r : ℝ) (h : E) :
    (∫ x, u x*wStep r (-h) v x ∂μ) = ∫ x, wStep r h u x*v x ∂μ := by
  have ha := (hv.shift (-h)).weighted hu
  have hb := hv.weighted (wShift_int hu h)
  have he : (∫ x, u x*v (-h+x) ∂μ) = ∫ x, u (h+x)*v x ∂μ := by
    simpa only [neg_add_cancel_left] using
      (integral_add_left_eq_self (μ:=μ) (fun x => u x*v (-h+x)) h).symm
  have h₁ (x) : u x*wStep r (-h) v x = r*(u x*v (-h+x)-u x*v x) := by unfold wStep;ring
  have h₂ (x) : wStep r h u x*v x = r*(u (h+x)*v x-u x*v x) := by unfold wStep;ring
  simp_rw [h₁,h₂]
  simp only [wShift] at ha hb
  rw [integral_const_mul,integral_const_mul,integral_sub ha (hv.weighted hu),
    integral_sub hb (hv.weighted hu),he]

lemma iter_parts (hu : Integrable u μ) (hv : SignalBound v) (r : ℝ) (h : E) (m : ℕ) :
    (∫ x, u x*wIter r (-h) m v x ∂μ) = ∫ x, wIter r h m u x*v x ∂μ := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [wIter,step_parts hu (hv.iter _ _ _) r h,ih (wStep_int hu r h),wIter_step]
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def StepChain (K : ℝ → ℝ) (e : ℕ → ℝ) :=
  (∀ i, 0 ≤ e i) ∧ ∀ i, ∀ ε > 0, e (i+1) ≤ ε*e (i+2)+K ε*e i

lemma chain_interpolate {K : ℝ → ℝ} (hk : ∀ ε > 0, 0 < K ε) (m : ℕ) :
    ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ → ℝ, StepChain K e →
      ∑ i ∈ Finset.range m, e i ≤ ε*e m+C*e 0 := by
  induction m with
  | zero =>
    intro ε he
    refine ⟨1,one_pos,fun e h => ?_⟩
    rw [Finset.range_zero,Finset.sum_empty]
    exact add_nonneg (mul_nonneg he.le (h.1 _)) (mul_nonneg one_pos.le (h.1 _))
  | succ m ih =>
    intro ε he
    cases m with
    | zero =>
      refine ⟨1,one_pos,fun e h => ?_⟩
      simp only [Nat.zero_add,Finset.sum_range_one,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg he.le (h.1 _))
    | succ m =>
      let M := K (ε/4)
      have hm : 0 < M := hk _ (by positivity)
      obtain ⟨C,hC,h₁⟩ := ih 1 one_pos
      obtain ⟨B,hB,h₂⟩ := ih (1/(2*M)) (by positivity)
      refine ⟨C+4*M*B,by positivity,fun e h => ?_⟩
      have h₃ := (Finset.single_le_sum (f:=e) (fun j _ => h.1 j)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (h₂ e h)
      have h₄ : M*e m ≤ 1/2*e (m+1)+M*B*e 0 := by
        refine (mul_le_mul_of_nonneg_left h₃ hm.le).trans_eq ?_
        field_simp
      have h₅ : e (m+1) ≤ ε/4*e (m+2)+M*e m := h.2 m _ (by positivity)
      rw [Finset.sum_range_succ]
      linarith only [h₁ e h,h₄,h₅]

lemma cross_budget {a b t : ℝ} (ht : 0 < t) : |a*b| ≤ t*a^2+t⁻¹*b^2 := by
  rw [abs_mul]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  have hh := sq_nonneg (t*|a|-|b|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
  linarith only [hh,mul_nonneg ht.le (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def stepMass (μ : Measure E) (w u : E → ℝ) := ∫ x, w x*u x^2 ∂μ

def stairCost (A ε : ℝ) := 2*A^2*((ε/(2*A))⁻¹+(1/(2*A))⁻¹)

omit [MeasurableSpace E] [BorelSpace E] in
lemma SignalBound.sqr (hu : SignalBound u) : SignalBound (fun x => u x^2) := by
  obtain ⟨B,hB⟩ := hu.2
  refine ⟨hu.1.pow 2,B^2,fun x => ?_⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2

omit [BorelSpace E] [NormedAddCommGroup E] in
lemma stepMass_nn (hp : ∀ x, 0 ≤ w x) (μ : Measure E) (u : E → ℝ) :
    0 ≤ stepMass μ w u := integral_nonneg (fun x => mul_nonneg (hp x) (sq_nonneg _))

lemma stepMass_shift (hw : Integrable w μ) (hu : SignalBound u)
    (ha : ∀ x, w (-h+x) ≤ A*w x) :
    stepMass μ w (wShift h u) ≤ A*stepMass μ w u := by
  have he : (∫ x, w x*(wShift h u x)^2 ∂μ) = ∫ x, w (-h+x)*u x^2 ∂μ := by
    simpa only [wShift,add_neg_cancel_left] using
      integral_add_left_eq_self (μ:=μ) (fun x => w x*(wShift h u x)^2) (-h) |>.symm
  unfold stepMass
  rw [he,← integral_const_mul]
  exact integral_mono (hu.sqr.weighted (wShift_int hw (-h))) ((hu.sqr.weighted hw).const_mul A)
    (fun x => (mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _)).trans_eq (mul_assoc ..))

lemma stepMass_parts (hw : Integrable w μ) (hu : SignalBound u) (r : ℝ) (h : E) :
    stepMass μ w (wStep r h u) =
      ∫ x, -(wStep r h (w*wStep r h u) x*wShift h u x) ∂μ := by
  have hi : Integrable (w*wStep r h u) μ := (hu.step r h).weighted hw
  rw [integral_neg,← step_parts hi (hu.shift h) r h,← integral_neg]
  unfold stepMass
  congr 1
  ext x
  simp only [Pi.mul_apply,wStep,wShift,add_neg_cancel_left]
  ring

lemma step_cross {d e c v w w' : ℝ} (hw : 0 ≤ w) (ha : 0 < A) (ht : 0 < t)
    (h₁ : |w'| ≤ A*w) (h₂ : |c| ≤ A*w) :
    -((w'*e+c*d)*v) ≤ t/2*(w*e^2)+1/2*(w*d^2)+
      A*((t/(2*A))⁻¹+(1/(2*A))⁻¹)*(w*v^2) := by
  have he := mul_le_mul_of_nonneg_left (cross_budget (a:=e) (b:=v)
    (show 0 < t/(2*A) by positivity)) (mul_nonneg ha.le hw)
  have hd := mul_le_mul_of_nonneg_left (cross_budget (a:=d) (b:=v)
    (show 0 < 1/(2*A) by positivity)) (mul_nonneg ha.le hw)
  rw [add_mul,mul_assoc w',mul_assoc c]
  have hh (a b : ℝ) (h : |a| ≤ A*w) : -(a*b) ≤ A*w*|b| :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  rw [neg_add]
  refine (add_le_add ((hh _ _ h₁).trans he) ((hh _ _ h₂).trans hd)).trans_eq ?_
  field_simp
  ring
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
lemma stairCost_pos (ha : 0 < A) (ht : 0 < t) : 0 < stairCost A t := by
  unfold stairCost
  positivity

lemma stepMass_step (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) (hu : SignalBound u)
    (ha : 0 < A) (ht : 0 < t) (h₁ : ∀ x, w (-h+x) ≤ A*w x)
    (h₂ : ∀ x, w (h+x) ≤ A*w x) (h₃ : ∀ x, |wStep r h w x| ≤ A*w x) :
    stepMass μ w (wStep r h u) ≤ t*stepMass μ w (wStep r h (wStep r h u))+
      stairCost A t*stepMass μ w u := by
  let v := wStep r h u
  let D := wStep r h v
  let K := A*((t/(2*A))⁻¹+(1/(2*A))⁻¹)
  have hk : 0 < K := by unfold K;positivity
  have hv : SignalBound v := hu.step .. 
  have hd : SignalBound D := hv.step ..
  have hi := (hd.sqr.weighted hw).const_mul (t/2)
  have hj := (hv.sqr.weighted hw).const_mul (1/2)
  have hl := ((hu.shift h).sqr.weighted hw).const_mul K
  have h₄ : stepMass μ w v ≤
      t/2*stepMass μ w D+1/2*stepMass μ w v+K*stepMass μ w (wShift h u) := by
    conv_lhs => rw [show stepMass μ w v = _ from stepMass_parts hw hu r h]
    unfold stepMass
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add hi hj,← integral_add (hi.fun_add hj) hl]
    have hui : Integrable (w*v) μ := hv.weighted hw
    refine integral_mono ((hu.shift h).weighted (wStep_int hui r h)).neg ((hi.add hj).add hl) ?_
    intro x
    have he : wStep r h (w*v) x = w (h+x)*D x+wStep r h w x*v x := by
      unfold D
      simp only [wStep,Pi.mul_apply]
      ring
    change -(wStep r h (w*v) x*wShift h u x) ≤ _
    rw [he]
    exact step_cross (hp x) ha ht (by rw [abs_of_nonneg (hp _)];exact h₂ x) (h₃ x)
  have h₅ := mul_le_mul_of_nonneg_left (stepMass_shift hw hu h₁) hk.le
  have he : stairCost A t = 2*K*A := by unfold stairCost K;ring
  change stepMass μ w v ≤ t*stepMass μ w D+stairCost A t*stepMass μ w u
  rw [he]
  linarith only [h₄,h₅]

lemma stepMass_chain (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) (hu : SignalBound u)
    (ha : 0 < A) (h₁ : ∀ x, w (-h+x) ≤ A*w x)
    (h₂ : ∀ x, w (h+x) ≤ A*w x) (h₃ : ∀ x, |wStep r h w x| ≤ A*w x) :
    StepChain (stairCost A) (fun j => stepMass μ w (wIter r h j u)) := by
  exact ⟨fun _ => stepMass_nn hp _ _,fun j _ ht =>
    stepMass_step hw hp (hu.iter r h j) ha ht h₁ h₂ h₃⟩
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def jetSum (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) :=
  ∑ j ∈ Finset.range m, (wIter r h j u x)^2

def jetLeib (A B : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 3*(jetLeib A (B*A) m+jetLeib A B m+(B*A^m)^2)

def StepControl (r : ℝ) (h : E) (w v : E → ℝ) (B : ℝ) (m : ℕ) :=
  ∀ j ≤ m, ∀ x, |wIter r h j v x| ≤ B*w x

omit [MeasurableSpace E] [BorelSpace E] in
lemma jetSum_nn (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) : 0 ≤ jetSum r h m u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
lemma jetSum_next (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) :
    jetSum r h (m+1) u x = jetSum r h m u x+(wIter r h m u x)^2 :=
  Finset.sum_range_succ _ _

omit [MeasurableSpace E] [BorelSpace E] in
lemma jetSum_step (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) :
    jetSum r h m (wStep r h u) x ≤ jetSum r h (m+1) u x := by
  unfold jetSum
  rw [Finset.sum_range_succ' (fun j => (wIter r h j u x)^2) m]
  simp_rw [wIter_step]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma jetLeib_pos (A B : ℝ) (m : ℕ) : 0 < jetLeib A B m := by
  induction m generalizing B with
  | zero => exact one_pos
  | succ m ih =>
    rw [jetLeib]
    have := ih B
    have := ih (B*A)
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
lemma step_up (ha : 0 < A) (hw : ∀ x, w (h+x) ≤ A*w x) (m : ℕ) (x : E) :
    w (m • h+x) ≤ A^m*w x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,add_comm (_ • h),add_assoc,pow_succ',mul_assoc]
    exact (hw _).trans (mul_le_mul_of_nonneg_left ih ha.le)

omit [MeasurableSpace E] [BorelSpace E] in
lemma step_down (ha : 0 < A) (hw : ∀ x, w (-h+x) ≤ A*w x) (m : ℕ) (x : E) :
    (A^m)⁻¹*w x ≤ w (m • h+x) := by
  rw [inv_mul_le_iff₀ (by positivity : 0 < A^m)]
  simpa only [smul_neg,neg_add_cancel_left] using step_up ha hw m (m • h+x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepControl.shift (hv : StepControl r h w v B (m+1))
    (hb : 0 < B) (hw : ∀ x, w (h+x) ≤ A*w x) :
    StepControl r h w (wShift h v) (B*A) m := by
  intro j hj x
  rw [wIter_shift,wShift,mul_assoc]
  exact (hv j (by omega) _).trans (mul_le_mul_of_nonneg_left (hw x) hb.le)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepControl.step (hv : StepControl r h w v B (m+1)) :
    StepControl r h w (wStep r h v) B m := by
  intro j hj x
  rw [wIter_step]
  exact hv _ (by omega) _
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
lemma triple_square {x y z a b c L : ℝ}
    (hx : x^2 ≤ a*L) (hy : y^2 ≤ b*L) (hz : z^2 ≤ c*L) :
    (x+(y+z))^2 ≤ 3*(a+b+c)*L := by
  linarith only [hx,hy,hz,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepControl.leib (hv : StepControl r h w v B m) (ha : 0 < A) (hb : 0 < B)
    (hw : ∀ x, w (h+x) ≤ A*w x) (u : E → ℝ) (x : E) :
    (wIter r h m (v*u) x-v (m • h+x)*wIter r h m u x)^2 ≤
      jetLeib A B m*(w x^2*jetSum r h m u x) := by
  induction m generalizing B v u with
  | zero => simp [wIter,jetSum]
  | succ m ih =>
    have h₁ := ih (hv.shift hb hw) (mul_pos hb ha) (wStep r h u)
    have h₂ := ih hv.step hb u
    let L := w x^2*jetSum r h (m+1) u x
    have hu : jetSum r h m u x ≤ jetSum r h (m+1) u x := by
      rw [jetSum_next]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hv' : (wIter r h m u x)^2 ≤ jetSum r h (m+1) u x := by
      rw [jetSum_next]
      exact le_add_of_nonneg_left (jetSum_nn ..)
    have ht : |wStep r h v (m • h+x)| ≤ B*A^m*w x := by
      rw [mul_assoc]
      exact (hv.step 0 (Nat.zero_le _) _).trans
        (mul_le_mul_of_nonneg_left (step_up ha hw m x) hb.le)
    have h₃ : (wStep r h v (m • h+x)*wIter r h m u x)^2 ≤ (B*A^m)^2*L := by
      have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs,mul_pow] at he
      rw [mul_pow,show (B*A^m)^2*L =
        ((B*A^m)^2*w x^2)*jetSum r h (m+1) u x by unfold L;ring]
      exact mul_le_mul he hv' (sq_nonneg _) (by positivity)
    have ht' := triple_square
      (h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (jetSum_step r h m u x) (sq_nonneg _)) (jetLeib_pos ..).le))
      (h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
        (sq_nonneg _)) (jetLeib_pos ..).le)) h₃
    rw [wIter_mul,Pi.add_apply,jetLeib,succ_nsmul,add_comm (_ • h),add_assoc,
      ← wIter_step r h m u]
    simp only [wShift,sub_add_cancel] at ht'
    exact (le_of_eq (by ring)).trans ht'
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
lemma principal_bound {x y v w K S t : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hv : 2*t*w ≤ v) (he : (x-v*y)^2 ≤ K*(w^2*S)) :
    t*(w*y^2)-K/(4*t)*(w*S) ≤ x*y := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*t*w by positivity)
  have hh : 4*t*w*(K/(4*t)*(w*S)) = K*(w^2*S) := by field_simp
  rw [mul_sub,hh]
  have hi := mul_le_mul_of_nonneg_right hv (show 0 ≤ 4*t*w*y^2 by positivity)
  linarith only [he,hi,sq_nonneg (x-v*y+2*t*w*y)]

def gainCoeff (A : ℝ) (m : ℕ) := (A^m)⁻¹/2

lemma gainCoeff_pos (ha : 0 < A) (m : ℕ) : 0 < gainCoeff A m := by
  unfold gainCoeff
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepControl.point (hc : StepControl r h w w A m) (ha : 0 < A)
    (hp : ∀ x, 0 < w x) (hl : ∀ x, w (-h+x) ≤ A*w x) (hu : ∀ x, w (h+x) ≤ A*w x)
    (u : E → ℝ) (x : E) :
    gainCoeff A m*(w x*(wIter r h m u x)^2)-
      jetLeib A A m/(4*gainCoeff A m)*(w x*jetSum r h m u x) ≤
      wIter r h m (w*u) x*wIter r h m u x := by
  exact principal_bound (gainCoeff_pos ha _) (hp x)
    (by rw [gainCoeff,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact step_down ha hl m x)
    (hc.leib ha ha hu u x)

omit [Measure.IsAddLeftInvariant μ] in
lemma stepMass_sum (hw : Integrable w μ) (hu : SignalBound u)
    (r : ℝ) (h : E) (m : ℕ) :
    Integrable (fun x => w x*jetSum r h m u x) μ ∧
    (∫ x, w x*jetSum r h m u x ∂μ) =
      ∑ j ∈ Finset.range m, stepMass μ w (wIter r h j u) := by
  have hi (j) (_ : j ∈ Finset.range m) := (hu.iter r h j).sqr.weighted hw
  simp only [jetSum,Finset.mul_sum]
  exact ⟨integrable_finsetSum _ hi,integral_finsetSum _ hi⟩
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
lemma StepControl.energy (hc : StepControl r h w w A m) (ha : 0 < A)
    (hp : ∀ x, 0 < w x) (hl : ∀ x, w (-h+x) ≤ A*w x) (hb : ∀ x, w (h+x) ≤ A*w x)
    (hw : Integrable w μ) (hu : SignalBound u) :
    gainCoeff A m*stepMass μ w (wIter r h m u)-
      jetLeib A A m/(4*gainCoeff A m)*(∑ j ∈ Finset.range m,stepMass μ w (wIter r h j u)) ≤
      ∫ x, w x*u x*wIter r (-h) m (wIter r h m u) x ∂μ := by
  let v := wIter r h m u
  have hv : SignalBound v := hu.iter .. 
  have hi : Integrable (w*u) μ := hu.weighted hw
  obtain ⟨hj,he⟩ := stepMass_sum hw hu r h m
  change _ ≤ ∫ x, (w*u) x*wIter r (-h) m v x ∂μ
  rw [iter_parts hi hv r h m,← he]
  change gainCoeff A m*(∫ x, w x*v x^2 ∂μ)-_ ≤ _
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hv.sqr.weighted hw).const_mul _) (hj.const_mul _)]
  exact integral_mono (((hv.sqr.weighted hw).const_mul _).sub (hj.const_mul _))
    (hv.weighted (wIter_int hi r h m)) (hc.point ha hp hl hb u)

lemma jet_absorb {a b ε C X Y Z : ℝ} (hb : 0 < b)
    (hy : Y ≤ a/b*X+C*Z) (he : a*X-b*Y ≤ ε) :
    -(b*C)*Z ≤ ε := by
  have hh := mul_le_mul_of_nonneg_left hy hb.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hb.ne'] at hh
  linarith only [hh,he]
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
theorem difference_lower (ha : 0 < A) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w u : E → ℝ} {r : ℝ} {h : E},
      Integrable w μ → (∀ x, 0 < w x) → SignalBound u →
      (∀ x, w (-h+x) ≤ A*w x) → (∀ x, w (h+x) ≤ A*w x) →
      (∀ x, |wStep r h w x| ≤ A*w x) → StepControl r h w w A m →
      -C*stepMass μ w u ≤ ∫ x, w x*u x*wIter r (-h) m (wIter r h m u) x ∂μ := by
  let a := gainCoeff A m
  let b := jetLeib A A m/(4*a)
  have h₁ : 0 < a := gainCoeff_pos ha _
  have h₂ : 0 < b := div_pos (jetLeib_pos ..) (by positivity)
  obtain ⟨C,hC,hh⟩ := chain_interpolate (K:=stairCost A)
    (fun _ h => stairCost_pos ha h) m (a/b) (by positivity)
  refine ⟨b*C,by positivity,?_⟩
  intro w u r h hw hp hu hl hb hj hc
  have hi := stepMass_chain hw (fun x => (hp x).le) hu ha hl hb hj
  exact jet_absorb h₂ (hh _ hi) (hc.energy ha hp hl hb hw hu)
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def StepScale (w : E → ℝ) :=
  (∀ x, 0 < w x) ∧ ∃ A : ℝ, 0 < A ∧ ∀ h : E, ‖h‖ ≤ 1 → ∀ x, w (h+x) ≤ A*w x

def StepFamily (w : E → ℝ) (f : E → E → ℝ) (m : ℕ) :=
  ∃ B, 0 < B ∧ ∀ h, ‖h‖ ≤ 1 → StepControl ‖h‖⁻¹ h w (f h) B m

def StepRegular (w : E → ℝ) :=
  StepScale w ∧ ∀ m, StepFamily w (fun _ => w) m

variable {F G : E → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepScale.mul (hw : StepScale w) (hv : StepScale v) : StepScale (w*v) := by
  obtain ⟨hw,A,ha,hA⟩ := hw
  obtain ⟨hv,B,hb,hB⟩ := hv
  refine ⟨fun x => mul_pos (hw x) (hv x),A*B,mul_pos ha hb,fun h hh x => ?_⟩
  exact (mul_le_mul (hA h hh x) (hB h hh x) (hv _).le
    (mul_pos ha (hw x)).le).trans_eq (by simp only [Pi.mul_apply];ring)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepScale.inv (hw : StepScale w) : StepScale w⁻¹ := by
  obtain ⟨hw,A,ha,hA⟩ := hw
  refine ⟨fun x => inv_pos.mpr (hw x),A,ha,fun h hh x => ?_⟩
  have he := hA (-h) (by simpa using hh) (h+x)
  rw [neg_add_cancel_left] at he
  simp only [Pi.inv_apply]
  rw [← div_eq_mul_inv,le_div_iff₀ (hw x),inv_mul_eq_div,div_le_iff₀ (hw _)]
  exact he

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.lower (hf : StepFamily w F (m+1)) : StepFamily w F m := by
  obtain ⟨B,hb,h⟩ := hf
  exact ⟨B,hb,fun y hy j hj => h y hy j (by omega)⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.step (hf : StepFamily w F (m+1)) :
    StepFamily w (fun h => wStep ‖h‖⁻¹ h (F h)) m := by
  obtain ⟨B,hb,h⟩ := hf
  exact ⟨B,hb,fun y hy => (h y hy).step⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.shift (hf : StepFamily w F m) (hw : StepScale w) :
    StepFamily w (fun h => wShift h (F h)) m := by
  obtain ⟨B,hb,h⟩ := hf
  obtain ⟨_,A,ha,hA⟩ := hw
  refine ⟨B*A,mul_pos hb ha,fun y hy j hj x => ?_⟩
  rw [wIter_shift,wShift,mul_assoc]
  exact (h y hy j hj _).trans (mul_le_mul_of_nonneg_left (hA y hy x) hb.le)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.add (hf : StepFamily w F m) (hg : StepFamily w G m) :
    StepFamily w (fun h => F h+G h) m := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A+B,add_pos ha hb,fun h hh j hj x => ?_⟩
  rw [wIter_add,Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA h hh j hj x) (hB h hh j hj x))

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.next (hw : StepScale w) (hf : StepFamily w F 0)
    (hg : StepFamily w (fun h => wStep ‖h‖⁻¹ h (F h)) m) :
    StepFamily w F (m+1) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨max A B,lt_max_of_lt_left ha,fun h hh j hj x => ?_⟩
  cases j with
  | zero =>
    exact (hA h hh _ le_rfl x).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (hw.1 x).le)
  | succ j =>
    rw [← wIter_step]
    exact (hB h hh j (by omega) x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hw.1 x).le)
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
variable {F G : E → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.value (hf : StepFamily w F m) : StepFamily w F 0 := by
  obtain ⟨A,ha,hA⟩ := hf
  exact ⟨A,ha,fun h hh j hj => hA h hh j (by omega)⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.product_zero (hf : StepFamily w F 0) (hg : StepFamily v G 0) :
    StepFamily (w*v) (fun h => F h*G h) 0 := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A*B,mul_pos ha hb,fun h hh j hj x => ?_⟩
  have h₁ := hA h hh _ le_rfl x
  have h₂ := hB h hh _ le_rfl x
  obtain rfl : j = 0 := by omega
  change |F h x*G h x| ≤ A*B*(w x*v x)
  rw [abs_mul,mul_mul_mul_comm A B]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.product (hf : StepFamily w F m) (hg : StepFamily v G m)
    (hw : StepScale w) (hv : StepScale v) :
    StepFamily (w*v) (fun h => F h*G h) m := by
  induction m generalizing F G with
  | zero => exact hf.product_zero hg
  | succ m ih =>
    have he (h : E) : wStep ‖h‖⁻¹ h (F h*G h) =
        wShift h (F h)*wStep ‖h‖⁻¹ h (G h)+wStep ‖h‖⁻¹ h (F h)*G h := by
      exact wIter_mul _ _ 0 _ _
    apply StepFamily.next (hw.mul hv) (hf.value.product_zero hg.value)
    simp_rw [he]
    exact (ih (hf.lower.shift hw) hg.step).add (ih hf.step hg.lower)

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepRegular.product (hw : StepRegular w) (hv : StepRegular v) : StepRegular (w*v) :=
  ⟨hw.1.mul hv.1,fun m => (hw.2 m).product (hv.2 m) hw.1 hv.1⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepFamily.neg (hf : StepFamily w F m) : StepFamily w (fun h => -(F h)) m := by
  obtain ⟨A,ha,hA⟩ := hf
  refine ⟨A,ha,fun h hh j hj x => ?_⟩
  have he (k) : wIter ‖h‖⁻¹ h k (-(F h)) = -wIter ‖h‖⁻¹ h k (F h) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [wIter,ih]
      ext y
      simp only [Pi.neg_apply,wStep]
      ring
  rw [he,Pi.neg_apply,abs_neg]
  exact hA _ hh j hj x

omit [MeasurableSpace E] [BorelSpace E] in
lemma StepRegular.inv (hw : StepRegular w) : StepRegular w⁻¹ := by
  have hp := hw.1.inv
  have h₀ : StepFamily w⁻¹ (fun _ => w⁻¹) 0 := by
    refine ⟨1,one_pos,fun h _ j hj x => ?_⟩
    obtain rfl : j = 0 := by omega
    exact le_of_eq ((abs_of_pos (hp.1 x)).trans (one_mul _).symm)
  refine ⟨hp,fun m => ?_⟩
  induction m with
  | zero => exact h₀
  | succ m ih =>
    refine StepFamily.next hp h₀ ?_
    have hj := (((hw.2 (m+1)).step.neg.product (ih.shift hp) hw.1 hp).product
      ih (hw.1.mul hp) hp)
    have he : w*w⁻¹*w⁻¹ = w⁻¹ := by
      ext x
      simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_cancel₀ (hw.1.1 x).ne',one_mul]
    have he' (h : E) : wStep ‖h‖⁻¹ h w⁻¹ =
        -wStep ‖h‖⁻¹ h w*wShift h w⁻¹*w⁻¹ := by
      ext x
      simp only [wStep,wShift,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]
      have ha := hw.1.1 x
      have hb := hw.1.1 (h+x)
      field_simp
      ring
    rw [he] at hj
    simp_rw [he']
    exact hj
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
omit [MeasurableSpace E] [BorelSpace E] in
lemma StepRegular.power (hw : StepRegular w) (k : ℕ) :
    StepRegular (w^(k+1)) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ]
    exact ih.product hw

omit [MeasurableSpace E] [BorelSpace E] in
lemma wIter_const (r : ℝ) (h : E) (c : ℝ) (j : ℕ) :
    wIter r h (j+1) (fun _ => c) = 0 := by
  induction j with
  | zero => ext x;simp [wIter,wStep]
  | succ j ih =>
    ext x
    change wStep r h (wIter r h (j+1) (fun _ => c)) x = 0
    rw [ih]
    simp [wStep]
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
def weightBase (x : V) := 1+‖x‖^2

omit [InnerProductSpace ℝ V] in
lemma weightBase_scale : StepScale (weightBase (V:=V)) := by
  refine ⟨fun x => by unfold weightBase;positivity,3,by norm_num,fun h hh x => ?_⟩
  have hi := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le h x).trans (add_le_add_left hh _)) 2
  unfold weightBase
  nlinarith only [hi,sq_nonneg (‖x‖-1)]

lemma weightBase_first (h x : V) :
    wStep ‖h‖⁻¹ h weightBase x = ‖h‖⁻¹*(‖h‖^2+2*⟪h,x⟫) := by
  rw [wStep,weightBase,weightBase,norm_add_sq_real]
  ring

lemma weightBase_one (hh : ‖h‖ ≤ 1) (x : V) :
    |wStep ‖h‖⁻¹ h weightBase x| ≤ 3*weightBase x := by
  rw [weightBase_first,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖h‖⁻¹)]
  by_cases he : ‖h‖ = 0
  · rw [he,inv_zero,zero_mul];unfold weightBase;positivity
  rw [inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),weightBase]
  have hu := abs_real_inner_le_norm h x
  have hw : (‖h‖+2*‖x‖) ≤ 3*(1+‖x‖^2) := by nlinarith [sq_nonneg (‖x‖-1)]
  linarith only [hu,mul_le_mul_of_nonneg_left hw (norm_nonneg h)]

lemma weightBase_two (h : V) :
    wIter ‖h‖⁻¹ h 2 weightBase = fun _ => ‖h‖⁻¹*(‖h‖⁻¹*(2*‖h‖^2)) := by
  ext x
  change wStep ‖h‖⁻¹ h (wStep ‖h‖⁻¹ h weightBase) x = _
  rw [wStep,weightBase_first,weightBase_first,inner_add_right,real_inner_self_eq_norm_sq]
  ring

lemma weightBase_regular : StepRegular (weightBase (V:=V)) := by
  refine ⟨weightBase_scale,fun m => ⟨3,by norm_num,fun h hh j _ x => ?_⟩⟩
  match j with
  | 0 =>
    change |weightBase x| ≤ 3*weightBase x
    rw [abs_of_pos (weightBase_scale.1 x)]
    linarith [weightBase_scale.1 x]
  | 1 => exact weightBase_one hh x
  | 2 =>
    rw [weightBase_two]
    by_cases he : ‖h‖ = 0
    · rw [he,inv_zero,zero_mul,abs_zero];unfold weightBase;positivity
    rw [show ‖h‖⁻¹*(‖h‖⁻¹*(2*‖h‖^2)) = 2 by field_simp,abs_of_pos two_pos,weightBase]
    linarith [sq_nonneg ‖x‖]
  | j+3 =>
    have he : wIter ‖h‖⁻¹ h (j+3) weightBase =
        wIter ‖h‖⁻¹ h (j+1) (wIter ‖h‖⁻¹ h 2 weightBase) := by
      change _ = wIter ‖h‖⁻¹ h (j+1) (wStep _ _ (wStep _ _ weightBase))
      rw [wIter_step,wIter_step]
    rw [he,weightBase_two,wIter_const,Pi.zero_apply,abs_zero]
    unfold weightBase
    positivity
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

def weightPoly (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (weightBase (V:=V))⁻¹^(finrank ℝ V+1)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma weightPoly_regular : StepRegular (weightPoly V) :=
  weightBase_regular.inv.power _

lemma weightPoly_int (μ : Measure V) [μ.IsAddHaarMeasure] :
    Integrable (weightPoly V) μ := by
  let s : ℝ := 2*((finrank ℝ V : ℝ)+1)
  have hs : (finrank ℝ V : ℝ) < s := by unfold s;linarith [Nat.cast_nonneg (α:=ℝ) (finrank ℝ V)]
  have he (x : V) : weightPoly V x = (1+‖x‖^2)^(-s/2) := by
    rw [weightPoly,Pi.pow_apply,Pi.inv_apply,weightBase,
      show -s/2 = -((finrank ℝ V+1:ℕ):ℝ) by unfold s;push_cast;ring,
      Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]
  simp_rw [show weightPoly V = _ from funext he]
  exact integrable_rpow_neg_one_add_norm_sq hs
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def centeredDiff (h : E) (m : ℕ) (u : E → ℝ) := wIter 1 (-h) m (wIter 1 h m u)

omit [MeasurableSpace E] [BorelSpace E] in
lemma wIter_scale (r t : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) :
    wIter r h m (fun z => t*u z) x = r^m*t*wIter 1 h m u x := by
  induction m generalizing x with
  | zero => simp [wIter]
  | succ m ih =>
    change wStep r h (wIter r h m _) x = _*wStep 1 h (wIter 1 h m u) x
    rw [wStep,wStep,ih,ih,pow_succ]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma centeredDiff_scale (r : ℝ) (h : E) (m : ℕ) (u : E → ℝ) (x : E) :
    wIter r (-h) m (wIter r h m u) x = r^(2*m)*centeredDiff h m u x := by
  have he (z : E) : wIter r h m u z = r^m*wIter 1 h m u z := by
    simpa using wIter_scale r 1 h m u z
  rw [funext he,wIter_scale,two_mul,pow_add,centeredDiff]

lemma step_regular_lower (hw : Integrable w μ) (hc : StepRegular w) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 1 → ∀ u, SignalBound u →
      -(C*‖h‖^(2*m))*stepMass μ w u ≤ ∫ x, w x*u x*centeredDiff h m u x ∂μ := by
  obtain ⟨⟨hp,A,ha,hA⟩,hj⟩ := hc
  obtain ⟨B,hb,hB⟩ := hj (m+1)
  let K := max A B
  have hk : 0 < K := lt_max_of_lt_left ha
  obtain ⟨C,hC,hh⟩ := difference_lower (μ:=μ) hk m
  refine ⟨C,hC,fun h h₀ h₁ u hu => ?_⟩
  have h₂ (y : E) (hy : ‖y‖ ≤ 1) (x) : w (y+x) ≤ K*w x :=
    (hA y hy x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hp _).le)
  have h₃ : StepControl ‖h‖⁻¹ h w w K (m+1) :=
    fun j hj x => (hB _ h₁ j hj x).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hp _).le)
  have h₄ := hh hw hp hu (h₂ (-h) (by simpa)) (h₂ h h₁) (r:=‖h‖⁻¹)
    (h₃ 1 (by omega)) (fun j hj => h₃ j (by omega))
  simp_rw [centeredDiff_scale,mul_left_comm (w _*u _) ((‖h‖⁻¹)^(2*m))] at h₄
  rw [integral_const_mul,inv_pow,le_inv_mul_iff₀ (by positivity)] at h₄
  exact le_trans (le_of_eq (by ring)) h₄
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
open scoped ContDiff
variable {u : V → ℝ} {m j : ℕ} {A : ℝ}

lemma step_one_smooth (hu : ContDiff ℝ ∞ u) (h : V) :
    ContDiff ℝ ∞ (wStep 1 h u) := by
  have hf : ContDiff ℝ ∞ (fun z : V => u (h+z)) :=
    hu.comp (contDiff_const.add contDiff_id)
  unfold wStep
  simp only [one_mul]
  exact hf.sub hu

lemma iter_one_smooth (hu : ContDiff ℝ ∞ u) (h : V) (m : ℕ) :
    ContDiff ℝ ∞ (wIter 1 h m u) := by
  induction m with
  | zero => exact hu
  | succ m ih => exact step_one_smooth ih _

lemma step_one_der (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (j+1) u x‖ ≤ A) (x h : V) :
    ‖iteratedFDeriv ℝ j (wStep 1 h u) x‖ ≤ A*‖h‖ := by
  have hi : Differentiable ℝ (iteratedFDeriv ℝ j u) :=
    hu.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j)
  have hf (z) (_ : z ∈ (univ : Set V)) : ‖fderiv ℝ (iteratedFDeriv ℝ j u) z‖ ≤ A := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hb z
  have ht := (convex_univ (𝕜:=ℝ) (E:=V)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hi z) hf (mem_univ x) (mem_univ (h+x))
  rw [add_sub_cancel_right] at ht
  have he : wStep 1 h u = (fun z => u (h+z))-u := by ext z;simp [wStep]
  have ha : ContDiff ℝ j u := hu.of_le (mod_cast le_top)
  have hc : ContDiff ℝ j (fun z => u (h+z)) := ha.comp (contDiff_const.add contDiff_id)
  rw [he,iteratedFDeriv_sub_apply hc.contDiffAt ha.contDiffAt,iteratedFDeriv_comp_add_left]
  exact ht

lemma iter_one_der (hu : ContDiff ℝ ∞ u) (h : V)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (j+m) u x‖ ≤ A) (x : V) :
    ‖iteratedFDeriv ℝ j (wIter 1 h m u) x‖ ≤ A*‖h‖^m := by
  induction m generalizing j x with
  | zero => simpa [wIter] using hb x
  | succ m ih =>
    have he : ∀ y, ‖iteratedFDeriv ℝ (j+1+m) u y‖ ≤ A := by
      rw [show j+1+m = j+(m+1) by omega]
      exact hb
    rw [pow_succ,← mul_assoc]
    exact step_one_der (iter_one_smooth hu h m) (ih he) x h

lemma centeredDiff_der (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (2*m) u x‖ ≤ A) (h x : V) :
    ‖centeredDiff h m u x‖ ≤ A*‖h‖^(2*m) := by
  rw [two_mul] at hb ⊢
  have hi := iter_one_der (j:=0) (m:=m) (iter_one_smooth hu h m) (-h) (A:=A*‖h‖^m)
    (by rw [zero_add];exact iter_one_der hu h hb) x
  rw [norm_iteratedFDeriv_zero,norm_neg,mul_assoc,← pow_add] at hi
  exact hi
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
omit [MeasurableSpace E] [BorelSpace E] in
lemma wIter_large (hu : ∀ x, ‖u x‖ ≤ A) (m : ℕ) (h x : E) :
    ‖wIter 1 h m u x‖ ≤ 2^m*A := by
  induction m generalizing x with
  | zero => simpa [wIter] using hu x
  | succ m ih =>
    change ‖wStep 1 h (wIter 1 h m u) x‖ ≤ _
    rw [wStep,one_mul,pow_succ']
    exact (norm_sub_le _ _).trans ((add_le_add (ih _) (ih _)).trans_eq (by ring))

omit [MeasurableSpace E] [BorelSpace E] in
lemma centeredDiff_large (hu : ∀ x, ‖u x‖ ≤ A) (m : ℕ) (h x : E) :
    ‖centeredDiff h m u x‖ ≤ 2^(2*m)*A :=
  (wIter_large (wIter_large hu m h) m (-h) x).trans_eq (by rw [two_mul,pow_add,mul_assoc])

omit [MeasurableSpace E] [BorelSpace E] in
lemma wIter_joint (hu : Continuous u) (m : ℕ) :
    Continuous (fun z : E × E => wIter 1 z.1 m u z.2) := by
  induction m with
  | zero => exact hu.comp continuous_snd
  | succ m ih =>
    change Continuous (fun z : E × E => wStep 1 z.1 (wIter 1 z.1 m u) z.2)
    simp only [wStep,one_mul]
    exact (ih.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))).sub ih

omit [MeasurableSpace E] [BorelSpace E] in
lemma centeredDiff_joint (hu : Continuous u) (m : ℕ) :
    Continuous (fun z : E × E => centeredDiff z.1 m u z.2) := by
  have h (k : ℕ) : Continuous (fun z : E × E => wIter 1 (-z.1) k (wIter 1 z.1 m u) z.2) := by
    induction k with
    | zero => exact wIter_joint hu _
    | succ k ih =>
      change Continuous (fun z : E × E => wStep 1 (-z.1) (wIter 1 (-z.1) k (wIter 1 z.1 m u)) z.2)
      simp only [wStep,one_mul]
      exact (ih.comp (continuous_fst.prodMk (continuous_fst.neg.add continuous_snd))).sub ih
  exact h m
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
def fracRow (d : ℕ) (τ : ℝ) (h : E) := ‖h‖^(-((d:ℝ)+2*τ))
def fracCap (m : ℕ) (h : E) := (min ‖h‖ 1)^(2*m)
def fracBound (d m : ℕ) (τ : ℝ) (h : E) := fracRow d τ h*fracCap m h

omit [MeasurableSpace E] [BorelSpace E] in
lemma fracRow_nn (d : ℕ) (τ : ℝ) (h : E) : 0 ≤ fracRow d τ h :=
  Real.rpow_nonneg (norm_nonneg _) _

omit [MeasurableSpace E] [BorelSpace E] in
lemma fracCap_nn (m : ℕ) (h : E) : 0 ≤ fracCap m h :=
  pow_nonneg (le_min (norm_nonneg _) zero_le_one) _

omit [MeasurableSpace E] [BorelSpace E] in
lemma fracBound_nn (d m : ℕ) (τ : ℝ) (h : E) : 0 ≤ fracBound d m τ h :=
  mul_nonneg (fracRow_nn ..) (fracCap_nn ..)

omit [MeasurableSpace E] [BorelSpace E] in
lemma fracBound_short {d m : ℕ} {τ : ℝ} (ht : 0 < τ) (hh : ‖h‖ ≤ 1) :
    fracBound d m τ h ≤ 1*‖h‖^(-((d:ℝ)+2*τ-2*m)) := by
  rw [fracBound,fracRow,fracCap,min_eq_left hh,one_mul]
  by_cases h₀ : ‖h‖ = 0
  · have hu : -((d:ℝ)+2*τ) ≠ 0 := neg_ne_zero.mpr (by positivity)
    rw [h₀,Real.zero_rpow hu,zero_mul]
    exact Real.rpow_nonneg le_rfl _
  rw [← Real.rpow_natCast,← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))]
  push_cast
  exact le_of_eq (by congr 1;ring)

omit [MeasurableSpace E] [BorelSpace E] in
lemma fracBound_long {d m : ℕ} {τ : ℝ} (ht : 0 < τ) (hh : 1 ≤ ‖h‖) :
    fracBound d m τ h ≤ 2^((d:ℝ)+2*τ)*(1+‖h‖)^(-((d:ℝ)+2*τ)) := by
  rw [fracBound,fracRow,fracCap,min_eq_right hh,one_pow,mul_one,
    Real.rpow_neg (norm_nonneg _),Real.rpow_neg (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity),
    ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ} {τ : ℝ}

lemma fracBound_int (μ : Measure V) [μ.IsAddHaarMeasure]
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) :
    Integrable (fracBound (finrank ℝ V) m τ) μ := by
  let d := finrank ℝ V
  let β := (d:ℝ)+2*τ
  have hb : (finrank ℝ V:ℝ) < β := lt_add_of_pos_right _ (by positivity)
  have hi : AEStronglyMeasurable (fracBound d m τ) μ := by
    unfold fracBound fracCap fracRow
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hj : IntegrableOn (fracBound d m τ) (Metric.ball 0 1) μ := by
    refine integrableOn_ball_of_norm_le_rpow hd (show β-2*m < finrank ℝ V by
      unfold β d;linarith) (C:=1) ?_ hi
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (fracBound_nn ..)]
    exact fracBound_short ht (mem_ball_zero_iff.mp hx).le
  have hk : IntegrableOn (fracBound d m τ) (Metric.ball 0 1)ᶜ μ := by
    have hl := (integrable_one_add_norm (μ:=μ) hb).const_mul ((2:ℝ)^β)
    refine hl.integrableOn.mono' hi.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_of_nonneg (fracBound_nn ..)]
    exact fracBound_long ht (not_lt.mp (fun h => hx (mem_ball_zero_iff.mpr h)))
  exact (integrableOn_univ.mp (by simpa only [union_compl_self] using hj.union hk))
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
open scoped ContDiff
variable {u : V → ℝ} {m : ℕ} {A B : ℝ}

lemma centeredDiff_est (hu : ContDiff ℝ ∞ u)
    (ha : ∀ x, ‖u x‖ ≤ A) (hb : ∀ x, ‖iteratedFDeriv ℝ (2*m) u x‖ ≤ B) (h x : V) :
    ‖centeredDiff h m u x‖ ≤ max B (2^(2*m)*A)*fracCap m h := by
  unfold fracCap
  rcases le_total ‖h‖ 1 with hi|hi
  · rw [min_eq_left hi]
    exact (centeredDiff_der hu hb h x).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [min_eq_right hi,one_pow,mul_one]
  exact (centeredDiff_large ha m h x).trans (le_max_right ..)
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
variable {d : ℕ} {τ : ℝ}

def fracDiff (μ : Measure E) (d m : ℕ) (τ : ℝ) (u : E → ℝ) (x : E) :=
  ∫ h, fracRow d τ h*centeredDiff h m u x ∂μ

omit [MeasurableSpace E] [BorelSpace E] in
lemma centeredDiff_sign (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 < w x)
    (ha : ∀ x, ‖u x‖ ≤ A) (m : ℕ) (h x : E) :
    -(2^(2*m)*A)*(w x*u x) ≤ w x*u x*centeredDiff h m u x := by
  have he := centeredDiff_large ha m h x
  rw [Real.norm_eq_abs] at he
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_le.mp he).1 (mul_nonneg (hw x).le (hu x))

omit [Measure.IsAddLeftInvariant μ] in
lemma centeredDiff_pair (hw : Integrable w μ) (hu : SignalBound u)
    (m : ℕ) (h : E) : Integrable (fun x => w x*u x*centeredDiff h m u x) μ :=
  ((hu.iter _ _ m).iter _ _ m).weighted (hu.weighted hw)

lemma centeredDiff_lower (hw : Integrable w μ) (hc : StepRegular w) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, Continuous u → (∀ x, 0 ≤ u x) → ∀ A, (∀ x, ‖u x‖ ≤ A) →
    ∀ h : E, 0 < ‖h‖ →
      -(C*A)*(∫ x, w x*u x ∂μ)*fracCap m h ≤ ∫ x, w x*u x*centeredDiff h m u x ∂μ := by
  obtain ⟨C,hC,hh⟩ := step_regular_lower hw hc m
  refine ⟨max C (2^(2*m)),lt_max_of_lt_left hC,?_⟩
  intro u hu hp A ha h h₀
  have hi : SignalBound u := ⟨hu,A,ha⟩
  have hm := hi.weighted hw
  have hw' := hc.1.1
  have hj : 0 ≤ ∫ x, w x*u x ∂μ := integral_nonneg (fun x => mul_nonneg (hw' x).le (hp x))
  have ha' := (norm_nonneg (u 0)).trans (ha 0)
  unfold fracCap
  rcases le_total ‖h‖ 1 with he|he
  · rw [min_eq_left he]
    have ht : stepMass μ w u ≤ A*(∫ x, w x*u x ∂μ) := by
      unfold stepMass
      rw [← integral_const_mul]
      refine integral_mono (hi.sqr.weighted hw) (hm.const_mul _) (fun x => ?_)
      have hr := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (ha x))
      change w x*u x^2 ≤ A*(w x*u x)
      rw [pow_two,mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (hp x)) (hw' x).le
    refine le_trans ?_ (hh h h₀ he u hi)
    rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C (2^(2*m)))
      (pow_nonneg h₀.le (2*m))) ht (stepMass_nn (fun x => (hw' x).le) _ _)
      (by positivity)) (le_of_eq ?_)
    ring
  rw [min_eq_right he,one_pow,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_right (neg_le_neg
    (mul_le_mul_of_nonneg_right (le_max_right ..) ha')) hj) ?_
  rw [← integral_const_mul]
  exact integral_mono (hm.const_mul _) (centeredDiff_pair hw hi m h)
    (centeredDiff_sign hp hw' ha m h)
end
section
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddLeftInvariant μ]
  {w u v f g : E → ℝ} {x y h : E} {r t A B C K a b : ℝ} {m j : ℕ}
variable [SecondCountableTopology E] {d : ℕ} {τ : ℝ}

omit [Measure.IsAddLeftInvariant μ] in
lemma fracDiff_joint [SFinite μ] (hg : Integrable g μ)
    (hk : Integrable (fracBound d m τ) μ) (hu : Continuous u)
    (hb : ∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) :
    Integrable (fun z : E × E => g z.2*(fracRow d τ z.1*centeredDiff z.1 m u z.2))
      (μ.prod μ) := by
  have hm : Measurable (fun z : E × E => fracRow d τ z.1*centeredDiff z.1 m u z.2) := by
    refine Measurable.mul ?_ (centeredDiff_joint hu m).measurable
    unfold fracRow
    fun_prop
  refine ((hk.mul_prod hg.norm).const_mul B).mono'
    (hg.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable) ?_
  refine Eventually.of_forall (fun z => ?_)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (fracRow_nn ..)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb z.1 z.2) (fracRow_nn ..)) (norm_nonneg _)).trans_eq ?_
  unfold fracBound
  ring

omit [Measure.IsAddLeftInvariant μ] in
lemma fracDiff_swap [SFinite μ] (hg : Integrable g μ)
    (hk : Integrable (fracBound d m τ) μ) (hu : Continuous u)
    (hb : ∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) :
    Integrable (fun h => fracRow d τ h*(∫ x, g x*centeredDiff h m u x ∂μ)) μ ∧
    Integrable (fun x => g x*fracDiff μ d m τ u x) μ ∧
    (∫ x, g x*fracDiff μ d m τ u x ∂μ) =
      ∫ h, fracRow d τ h*(∫ x, g x*centeredDiff h m u x ∂μ) ∂μ := by
  let F := fun h x => g x*(fracRow d τ h*centeredDiff h m u x)
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := fracDiff_joint hg hk hu hb
  have he (h) : (∫ x, F h x ∂μ) = fracRow d τ h*(∫ x, g x*centeredDiff h m u x ∂μ) := by
    simp only [F,mul_left_comm (g _) (fracRow ..),integral_const_mul]
  have hh (x) : (∫ h, F h x ∂μ) = g x*fracDiff μ d m τ u x := by
    simp only [F,fracDiff,integral_const_mul]
  simp_rw [← he,← hh]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,(integral_integral_swap hi).symm⟩
end
section
open MeasureTheory Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h x y : V}
open scoped ContDiff
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {w u : V → ℝ} {m : ℕ} {τ A B : ℝ}

theorem fracDiff_capped (μ : Measure V) [μ.IsAddHaarMeasure]
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hw : Integrable w μ) (hc : StepRegular w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : V → ℝ}, Continuous u → (∀ x, 0 ≤ u x) →
    ∀ A, (∀ x, ‖u x‖ ≤ A) → ∀ B, (∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) →
      Integrable (fun x => w x*u x*fracDiff μ (finrank ℝ V) m τ u x) μ ∧
      -(C*A)*(∫ x, w x*u x ∂μ) ≤ ∫ x, w x*u x*fracDiff μ (finrank ℝ V) m τ u x ∂μ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  let d := finrank ℝ V
  have hk := fracBound_int μ hd ht hm
  obtain ⟨C,hC,hh⟩ := centeredDiff_lower hw hc m
  let J := ∫ h, fracBound d m τ h ∂μ
  have hj : 0 ≤ J := integral_nonneg (fun h => fracBound_nn ..)
  refine ⟨C*J+1,by positivity,?_⟩
  intro u hu hp A ha B hb
  have hi : SignalBound u := ⟨hu,A,ha⟩
  obtain ⟨h₁,h₂,he⟩ := fracDiff_swap (hi.weighted hw) hk hu hb
  refine ⟨h₂,?_⟩
  rw [he]
  let M := ∫ x, w x*u x ∂μ
  have ha' := (norm_nonneg (u 0)).trans (ha 0)
  have hM : 0 ≤ M := integral_nonneg (fun x => mul_nonneg (hc.1.1 x).le (hp x))
  have hu' : ∀ᵐ h ∂μ, h ≠ 0 := by
    rw [ae_iff];simp
  refine le_trans ?_ (integral_mono_ae (hk.const_mul (-(C*A)*M)) h₁
    (hu'.mono fun h hh' => ?_))
  · rw [integral_const_mul]
    change -((C*J+1)*A)*M ≤ -(C*A)*M*J
    linarith only [mul_nonneg ha' hM]
  change -(C*A)*M*fracBound d m τ h ≤ _
  rw [fracBound,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh u hu hp A ha h (norm_pos_iff.mpr hh'))
    (fracRow_nn ..)
theorem fracDiff_weighted (μ : Measure V) [μ.IsAddHaarMeasure]
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hw : Integrable w μ) (hc : StepRegular w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : V → ℝ}, ContDiff ℝ ∞ u → (∀ x, 0 ≤ u x) →
    ∀ A, (∀ x, ‖u x‖ ≤ A) → ∀ B, (∀ x, ‖iteratedFDeriv ℝ (2*m) u x‖ ≤ B) →
      Integrable (fun x => w x*u x*fracDiff μ (finrank ℝ V) m τ u x) μ ∧
      -(C*A)*(∫ x, w x*u x ∂μ) ≤ ∫ x, w x*u x*fracDiff μ (finrank ℝ V) m τ u x ∂μ := by
  obtain ⟨C,hC,hh⟩ := fracDiff_capped μ hd ht hm hw hc
  exact ⟨C,hC,fun {_} hu hp _ ha _ hb => hh hu.continuous hp _ ha _ (centeredDiff_est hu ha hb)⟩
end

section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ σ τ A B C D L : ℝ}
def ObstacleCap (μ : Measure V) (τ : ℝ) (m : ℕ) (w : V → ℝ) (C : ℝ) :=
  ∀ {u : V → ℝ}, Continuous u → (∀ x, 0 ≤ u x) →
    ∀ A, (∀ x, ‖u x‖ ≤ A) → ∀ B, (∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) →
      Integrable (fun x => w x*u x*fracDiff μ (finrank ℝ V) m τ u x) μ ∧
      -(C*A)*(∫ x, w x*u x ∂μ) ≤ ∫ x, w x*u x*fracDiff μ (finrank ℝ V) m τ u x ∂μ

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V] in
lemma ObstacleCap.test (hc : ObstacleCap μ τ m w C) (hw : Integrable w μ)
    (hu : Continuous u) (hp : ∀ x, 0 ≤ u x) (ha : ∀ x, ‖u x‖ ≤ A)
    (hb : ∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h)
    (hs : Integrable (fun x => w x*u x*g x) μ)
    (he : ∀ x, fracDiff μ (finrank ℝ V) m τ u x = L*(g x-ρ)) :
    (L*ρ-C*A)*(∫ x, w x*u x ∂μ) ≤ L*(∫ x, w x*u x*g x ∂μ) := by
  have hi : Integrable (fun x => w x*u x) μ :=
    hw.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall ha)
  have hh := (hc hu hp A ha B hb).2
  have ht (x) : w x*u x*fracDiff μ (finrank ℝ V) m τ u x =
      L*(w x*u x*g x)-L*ρ*(w x*u x) := by rw [he];ring
  simp_rw [ht] at hh
  rw [integral_sub (hs.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul] at hh
  linarith only [hh]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ σ τ A B C D L : ℝ}
variable {U G : ℕ → V → ℝ}

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V] in
lemma ObstacleCap.vanish (hc : ObstacleCap μ τ m w C) (hw : Integrable w μ)
    (hw' : ∀ x, 0 < w x) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, ‖f x‖ ≤ A)
    (hL : C*A < L*ρ) (hD : 0 < D)
    (hu : ∀ i, Continuous (U i)) (hp : ∀ i x, 0 ≤ U i x)
    (ha : ∀ i x, ‖U i x‖ ≤ A)
    (hj : ∀ i, ∃ B : ℝ, ∀ h x, ‖centeredDiff h m (U i) x‖ ≤ B*fracCap m h)
    (hm : ∀ i, (∫ x, w x*f x ∂μ) ≤ D*(∫ x, w x*U i x ∂μ))
    (hi : ∀ i, Integrable (fun x => w x*U i x*G i x) μ)
    (he : ∀ i x, fracDiff μ (finrank ℝ V) m τ (U i) x = L*(G i x-ρ))
    (ht : Tendsto (fun i => ∫ x, w x*U i x*G i x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, f x = 0 := by
  have hs : Integrable (fun x => w x*f x) μ :=
    hw.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hb)
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ w x*f x :=
    Eventually.of_forall fun x => mul_nonneg (hw' x).le (hn x)
  have h₂ (i) : (L*ρ-C*A)*(∫ x, w x*f x ∂μ) ≤ D*(L*(∫ x, w x*U i x*G i x ∂μ)) := by
    obtain ⟨B,hB⟩ := hj i
    have hh := hc.test hw (hu i) (hp i) (ha i) hB (hi i) (he i)
    refine (mul_le_mul_of_nonneg_left (hm i) (sub_nonneg.mpr hL.le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh hD.le
  have h₃ := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((ht.const_mul L).const_mul D) (Eventually.of_forall h₂)
  rw [mul_zero,mul_zero] at h₃
  have hz : (∫ x, w x*f x ∂μ) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right h₃ (sub_pos.mpr hL)) (integral_nonneg_of_ae h₁)
  have hy := (integral_eq_zero_iff_of_nonneg_ae h₁ hs).mp hz
  exact hy.mono fun x hx => (mul_eq_zero.mp hx).resolve_left (hw' x).ne'
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
structure RoundKernel (μ : Measure E) (d : ℕ) (r H : ℝ) (K : E → E → ℝ) : Prop where
  radius : r ∈ Ioc (0:ℝ) 1
  coeff : 0 < H
  meas : Measurable (Function.uncurry K)
  symm : ∀ x y, K x y = K y x
  nn : ∀ x y, 0 ≤ K x y
  off : ∀ x y, r ≤ dist x y → K x y = 0
  high : ∀ x y, K x y ≤ H/r^d
  mass : ∀ x, (∫ y, K x y ∂μ) = 1

def smoothAt (μ : Measure E) (K : E → E → ℝ) (f : E → ℝ) (x : E) := ∫ y, K x y*f y ∂μ
def smearAt (ν : Measure E) (K : E → E → ℝ) (x : E) := ∫ y, K x y ∂ν

omit [SFinite μ] [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.row (k : RoundKernel μ d r H K) (x : E) : Integrable (K x) μ :=
  .of_integral_ne_zero ((k.mass x).trans_ne one_ne_zero)

omit [SFinite μ] [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.average (k : RoundKernel μ d r H K) (hf : Measurable f)
    (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A) (x : E) :
    Integrable (fun y => K x y*f y) μ ∧ 0 ≤ smoothAt μ K f x ∧ smoothAt μ K f x ≤ A := by
  have hi : Integrable (fun y => K x y*f y) μ := (k.row x).mul_bdd hf.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (hp x)).le.trans (ha x))
  refine ⟨hi,integral_nonneg (fun y => mul_nonneg (k.nn x y) (hp y)),?_⟩
  refine (integral_mono hi ((k.row x).mul_const A)
    (fun y => mul_le_mul_of_nonneg_left (ha y) (k.nn x y))).trans_eq ?_
  rw [integral_mul_const,k.mass,one_mul]
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
omit [SFinite μ] [SFinite ν] [SecondCountableTopology E] in
lemma RoundKernel.row_bound (k : RoundKernel μ d r H K)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ L)
    (hball : ∀ x, ν (Metric.ball x 1) ≠ ⊤) (x : E) :
    Integrable (K x) ν ∧ smearAt ν K x ≤ H/r^d*L := by
  have hr := k.radius.1
  have hH := k.coeff
  have hi : Integrable ((Metric.ball x 1).indicator (fun _ => H/r^d)) ν :=
    (integrableOn_const (hball x)).integrable_indicator measurableSet_ball
  have hm : Measurable (K x) := k.meas.comp (measurable_const.prodMk measurable_id)
  have hb (y : E) : K x y ≤ (Metric.ball x 1).indicator (fun _ => H/r^d) y := by
    by_cases hy : y ∈ Metric.ball x 1
    · rw [indicator_of_mem hy]
      exact k.high x y
    rw [indicator_of_notMem hy,k.off]
    rw [dist_comm]
    exact k.radius.2.trans (le_of_not_gt hy)
  have hc : Integrable (K x) ν := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall
    fun y => (Real.norm_of_nonneg (k.nn x y)).le.trans (hb y))
  refine ⟨hc,(integral_mono hc hi hb).trans ?_⟩
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hν x) (by positivity)
end


section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
omit [SFinite μ] [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.pair (k : RoundKernel μ d r H K) (hg : Integrable g μ)
    (hi : ∀ x, Integrable (K x) ν) (hl : ∀ x, smearAt ν K x ≤ L) :
    Integrable (fun p : E × E => g p.1*K p.1 p.2) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : E × E => g p.1*K p.1 p.2) (μ.prod ν) :=
    hg.aestronglyMeasurable.comp_fst.mul k.meas.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (fun x => (hi x).const_mul (g x)),?_⟩
  have hn (x y) : ‖K x y‖ = K x y := Real.norm_of_nonneg (k.nn x y)
  simp only [norm_mul,hn,integral_const_mul]
  have hi' : AEStronglyMeasurable (smearAt ν K) μ :=
    (k.meas.aestronglyMeasurable (μ:=μ.prod ν)).integral_prod_right'
  exact hg.norm.mul_bdd hi' (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (integral_nonneg (k.nn x) (μ:=ν))).le.trans (hl x))

omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.transfer (k : RoundKernel μ d r H K) (hg : Integrable g μ)
    (hi : ∀ x, Integrable (K x) ν) (hl : ∀ x, smearAt ν K x ≤ L) :
    Integrable (fun x => g x*smearAt ν K x) μ ∧ Integrable (smoothAt μ K g) ν ∧
    (∫ x, g x*smearAt ν K x ∂μ) = ∫ y, smoothAt μ K g y ∂ν := by
  let F := fun x y => g x*K x y
  have hf : Integrable (Function.uncurry F) (μ.prod ν) := k.pair hg hi hl
  have he (x) : (∫ y, F x y ∂ν) = g x*smearAt ν K x := by
    simp only [F,smearAt,integral_const_mul]
  have ht (y) : (∫ x, F x y ∂μ) = smoothAt μ K g y := by
    have hh (x) : F x y = K y x*g x := by rw [show F x y = g x*K x y by rfl,k.symm x y,mul_comm]
    simp only [hh,smoothAt]
  rw [show smoothAt μ K g = _ from (funext ht).symm]
  simp_rw [← he]
  exact ⟨hf.integral_prod_left,hf.integral_prod_right,integral_integral_swap hf⟩
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
structure LocalWeight (μ : Measure E) (w : E → ℝ) (B : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  coeff : 0 < B
  int : Integrable w μ
  near : ∀ x y, dist x y ≤ 1 → w x ≤ B*w y

omit [SFinite μ] [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.weight_int (k : RoundKernel μ d r H K) (hg : Integrable g μ) (x : E) :
    Integrable (fun y => K x y*g y) μ := by
  have hm : Measurable (K x) := k.meas.comp (measurable_const.prodMk measurable_id)
  exact hg.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun y =>
    (Real.norm_of_nonneg (k.nn x y)).le.trans (k.high x y))

omit [SFinite μ] [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.weight_cmp (k : RoundKernel μ d r H K) (hw : LocalWeight μ w B) (x : E) :
    w x ≤ B*smoothAt μ K w x ∧ smoothAt μ K w x ≤ B*w x := by
  have hi := k.weight_int hw.int x
  have h₁ (y) : K x y*w x ≤ B*(K x y*w y) := by
    rw [mul_left_comm B]
    rcases le_total r (dist x y) with hh|hh
    · rw [k.off x y hh,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hw.near x y (hh.trans k.radius.2)) (k.nn x y)
  have h₂ (y) : K x y*w y ≤ K x y*(B*w x) := by
    rcases le_total r (dist x y) with hh|hh
    · rw [k.off x y hh,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hw.near y x (by rw [dist_comm];exact hh.trans k.radius.2))
      (k.nn x y)
  have ha := integral_mono ((k.row x).mul_const (w x)) (hi.const_mul B) h₁
  have hb := integral_mono hi ((k.row x).mul_const (B*w x)) h₂
  rw [integral_mul_const,integral_const_mul,k.mass,one_mul] at ha
  rw [integral_mul_const,k.mass,one_mul] at hb
  exact ⟨ha,hb⟩

omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.weight_measure (k : RoundKernel μ d r H K) (hw : LocalWeight μ w B)
    (hm : Measurable w) (hi : ∀ x, Integrable (K x) ν) (hl : ∀ x, smearAt ν K x ≤ L) :
    Integrable w ν := by
  have hh := (k.transfer hw.int hi hl).2.1
  exact (hh.const_mul B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (hw.pos x).le).le.trans (k.weight_cmp hw x).1)
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.weight_mass (k : RoundKernel μ d r H K) (hw : LocalWeight μ w B)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A) :
    (∫ x, w x*f x ∂μ) ≤ B*(∫ x, w x*smoothAt μ K f x ∂μ) := by
  let F := fun x y => (w x*K x y)*f y
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (k.pair hw.int k.row (L:=1) (fun x => (k.mass x).le)).mul_bdd
      (hf.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun z =>
        (Real.norm_of_nonneg (hp z.2)).le.trans (ha z.2))
  have he (x) : (∫ y, F x y ∂μ) = w x*smoothAt μ K f x := by
    simp only [F,smoothAt,mul_assoc,integral_const_mul]
  have ht (y) : (∫ x, F x y ∂μ) = smoothAt μ K w y*f y := by
    have hh (x) : F x y = (K y x*w x)*f y := by unfold F;rw [k.symm x y,mul_comm (w x)]
    simp only [hh,smoothAt,integral_mul_const]
  have hu : Integrable (fun y => smoothAt μ K w y*f y) μ := by
    simp_rw [← ht]
    exact hi.integral_prod_right
  have hv := hw.int.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (hp x)).le.trans (ha x))
  simp_rw [← he]
  rw [integral_integral_swap hi]
  simp_rw [ht]
  rw [← integral_const_mul]
  exact integral_mono hv (hu.const_mul _) fun x =>
    (mul_le_mul_of_nonneg_right (k.weight_cmp hw x).1 (hp x)).trans_eq (mul_assoc ..)
end


section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
omit [SecondCountableTopology E] [SFinite μ] in
lemma RoundKernel.local_average (k : RoundKernel μ d r H K)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (y : E) (hfin : μ (Metric.ball y (2*r)) ≠ ⊤)
    {x : E} (hx : dist y x < r) :
    smoothAt μ K f x ≤ H*((∫ z in Metric.ball y (2*r), f z ∂μ)/r^d) := by
  have hi := (k.average hf hp ha x).1
  let S := Metric.ball y (2*r)
  have hm : MeasurableSet S := measurableSet_ball
  have hj : IntegrableOn f S μ := (integrableOn_const (C:=A) hfin).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hp x)).le.trans (ha x))
  have ht := IntegrableOn.integrable_indicator (hj.const_mul (H/r^d)) hm
  refine (integral_mono hi ht (fun z => ?_)).trans_eq ?_
  · by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (k.high _ _) (hp _)
    have hh : r ≤ dist x z := by
      by_contra! he
      exact hz (Metric.mem_ball.mpr (by linarith [dist_triangle y x z,dist_comm z y]))
    rw [indicator_of_notMem hz,k.off _ _ hh,zero_mul]
  rw [integral_indicator hm,integral_const_mul]
  unfold S
  ring

omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.smooth_meas (k : RoundKernel μ d r H K) (hf : Measurable f) :
    Measurable (smoothAt μ K f) :=
  (k.meas.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.smooth_int (k : RoundKernel μ d r H K) (hw : Integrable w μ)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A) :
    Integrable (fun x => w x*smoothAt μ K f x) μ := by
  refine hw.mul_bdd (c:=A) (k.smooth_meas hf).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨_,h₁,h₂⟩ := k.average hf hp ha x
  exact (Real.norm_of_nonneg h₁).le.trans h₂
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
def contactAvg (μ : Measure E) (K : E → E → ℝ) (w f : E → ℝ) :=
  smoothAt μ K (fun x => w x*smoothAt μ K f x)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma RoundKernel.contact_bound (k : RoundKernel μ d r H K) (hw : LocalWeight μ w B)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (y : E) (D : ℝ) (hd : ∀ x, dist y x < r → smoothAt μ K f x ≤ D) :
    0 ≤ contactAvg μ K w f y ∧ contactAvg μ K w f y ≤ B*w y*D := by
  have hh (x) := (k.average hf hp ha x).2.1
  refine ⟨integral_nonneg (fun x => mul_nonneg (k.nn y x)
    (mul_nonneg (hw.pos x).le (hh x))),?_⟩
  have hi := k.weight_int (k.smooth_int hw.int hf hp ha) y
  refine (integral_mono hi ((k.row y).mul_const (B*w y*D)) (fun x => ?_)).trans_eq ?_
  · rcases lt_or_ge (dist y x) r with hx|hx
    · exact mul_le_mul_of_nonneg_left (mul_le_mul
        (hw.near x y (by rw [dist_comm];exact hx.le.trans k.radius.2)) (hd x hx) (hh x)
        (mul_pos hw.coeff (hw.pos y)).le) (k.nn y x)
    simp only [k.off y x hx,zero_mul,le_refl]
  rw [integral_mul_const,k.mass,one_mul]

omit [SecondCountableTopology E] in
lemma RoundKernel.contact_limit {R : ℕ → ℝ} {P : ℕ → E → E → ℝ}
    (k : ∀ i, RoundKernel μ d (R i) H (P i)) (hw : LocalWeight μ w B)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A) (y : E)
    (hfin : ∀ i, μ (Metric.ball y (2*R i)) ≠ ⊤)
    (hlim : Tendsto (fun i => (∫ z in Metric.ball y (2*R i), f z ∂μ)/(R i)^d) atTop (𝓝 0)) :
    Tendsto (fun i => contactAvg μ (P i) w f y) atTop (𝓝 0) := by
  have he := (hlim.const_mul H).const_mul (B*w y)
  rw [mul_zero,mul_zero] at he
  have ht (i) := (k i).contact_bound hw hf hp ha y _ (fun _ h =>
    (k i).local_average hf hp ha y (hfin i) h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun i => (ht i).1) (fun i => (ht i).2)
end
section
open MeasureTheory
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} [SFinite μ] [SFinite ν] {d : ℕ}
  {w f g : E → ℝ} {K : E → E → ℝ} {H r A B L : ℝ}
omit [SecondCountableTopology E] in
lemma RoundKernel.contact_integral {R : ℕ → ℝ} {P : ℕ → E → E → ℝ}
    (k : ∀ i, RoundKernel μ d (R i) H (P i)) (hw : LocalWeight μ w B) (hm : Measurable w)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ L) (hball : ∀ x, ν (Metric.ball x 1) ≠ ⊤)
    (hfin : ∀ y i, μ (Metric.ball y (2*R i)) ≠ ⊤)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun i => (∫ z in Metric.ball y (2*R i), f z ∂μ)/(R i)^d)
      atTop (𝓝 0)) :
    (∀ i, Integrable (fun x => w x*smoothAt μ (P i) f x*smearAt ν (P i) x) μ) ∧
    Tendsto (fun i => ∫ x, w x*smoothAt μ (P i) f x*smearAt ν (P i) x ∂μ)
      atTop (𝓝 0) := by
  have hi (i x) := ((k i).row_bound hν hball x).1
  have ht (i x) := ((k i).row_bound hν hball x).2
  have hj (i) := (k i).transfer ((k i).smooth_int hw.int hf hp ha) (hi i) (ht i)
  refine ⟨fun i => (hj i).1,?_⟩
  have he (i) : (∫ x, w x*smoothAt μ (P i) f x*smearAt ν (P i) x ∂μ) =
      ∫ y, contactAvg μ (P i) w f y ∂ν := (hj i).2.2
  simp_rw [he]
  have hx := (k 0).weight_measure hw hm (hi 0) (ht 0)
  have hb (i) (y) := (k i).contact_bound hw hf hp ha y A (fun x _ =>
    ((k i).average hf hp ha x).2.2)
  have hd : Tendsto (fun i => ∫ y, contactAvg μ (P i) w f y ∂ν)
      atTop (𝓝 (∫ _ : E, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => B*w y*A)
      (fun i => (hj i).2.1.aestronglyMeasurable) ((hx.const_mul _).mul_const _) ?_ ?_
    · exact fun i => Eventually.of_forall fun y =>
        (Real.norm_of_nonneg (hb i y).1).le.trans (hb i y).2
    exact hlim.mono fun y hy => RoundKernel.contact_limit k hw hf hp ha y (hfin y) hy
  simpa only [integral_zero] using hd
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {R : ℝ}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma wIter_zoom (u : V → ℝ) (R : ℝ) (m : ℕ) (h x : V) :
    wIter 1 h m (fun z => u (R • z)) x = wIter 1 (R • h) m u (R • x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change wStep 1 h (wIter 1 h m _) x = wStep 1 (R • h) (wIter 1 (R • h) m u) (R • x)
    rw [wStep,wStep,ih,ih,smul_add]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma centeredDiff_zoom (u : V → ℝ) (R : ℝ) (m : ℕ) (h x : V) :
    centeredDiff h m (fun z => u (R • z)) x = centeredDiff (R • h) m u (R • x) := by
  unfold centeredDiff
  rw [funext (wIter_zoom u R m h),wIter_zoom,smul_neg]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma fracCap_zoom (hr : 1 ≤ R) (m : ℕ) (h : V) :
    fracCap m (R • h) ≤ R^(2*m)*fracCap m h := by
  have hr' := zero_lt_one.trans_le hr
  unfold fracCap
  rw [← mul_pow,norm_smul,Real.norm_eq_abs,abs_of_pos hr',mul_min_of_nonneg _ _ hr'.le,mul_one]
  exact pow_le_pow_left₀ (by positivity) (min_le_min le_rfl hr) _

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma fracRow_zoom (hr : 0 < R) (d : ℕ) (τ : ℝ) (h : V) :
    fracRow d τ h = R^d*R^(2*τ)*fracRow d τ (R • h) := by
  rw [fracRow,fracRow,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg _),← Real.rpow_natCast,
    ← Real.rpow_add hr,← mul_assoc,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,one_mul]

lemma fracDiff_zoom (μ : Measure V) [μ.IsAddHaarMeasure] (hr : 0 < R)
    (τ : ℝ) (m : ℕ) (u : V → ℝ) (x : V) :
    fracDiff μ (finrank ℝ V) m τ (fun z => u (R • z)) x =
      R^(2*τ)*fracDiff μ (finrank ℝ V) m τ u (R • x) := by
  let d := finrank ℝ V
  let F := fun h => fracRow d τ h*centeredDiff h m u (R • x)
  have he (h) : fracRow d τ h*centeredDiff h m (fun z => u (R • z)) x =
      R^d*R^(2*τ)*F (R • h) := by
    unfold F
    rw [centeredDiff_zoom,fracRow_zoom hr d τ h,mul_assoc]
  change (∫ h, fracRow d τ h*centeredDiff h m (fun z => u (R • z)) x ∂μ) =
    R^(2*τ)*(∫ h, F h ∂μ)
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg μ F R (hR:=hr.le),smul_eq_mul]
  unfold d
  field_simp
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {R : ℝ}

lemma zoom_int (μ : Measure V) [μ.IsAddHaarMeasure] (hr : 0 < R) (w u : V → ℝ) :
    (∫ x, w x*u (R • x) ∂μ) =
      (R^finrank ℝ V)⁻¹*(∫ y, w (R⁻¹ • y)*u y ∂μ) := by
  have he := Measure.integral_comp_smul_of_nonneg μ (fun y => w (R⁻¹ • y)*u y) R (hR:=hr.le)
  simpa only [inv_smul_smul₀ hr.ne',smul_eq_mul] using he

lemma LocalWeight.zoom (hw : LocalWeight μ w B) (hr : 1 ≤ R) :
    LocalWeight μ (fun x => w (R⁻¹ • x)) B := by
  have hr' := zero_lt_one.trans_le hr
  refine ⟨fun x => hw.pos _,hw.coeff,hw.int.comp_smul (inv_ne_zero hr'.ne'),fun x y hxy => ?_⟩
  apply hw.near
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_eq_div,div_le_iff₀ hr',one_mul,← dist_eq_norm]
  exact hxy.trans hr

lemma ObstacleCap.zoom (hc : ObstacleCap μ τ m w C) (hr : 1 ≤ R) :
    ObstacleCap μ τ m (fun x => w (R⁻¹ • x)) (C/R^(2*τ)) := by
  have hr' := zero_lt_one.trans_le hr
  have hR := Real.rpow_pos_of_pos hr' (2*τ)
  intro u hu hp A ha B hb
  let T := R^(2*τ)
  let v := fun x => u x*fracDiff μ (finrank ℝ V) m τ u x
  have hb' (h x) : ‖centeredDiff h m (fun z => u (R • z)) x‖ ≤
      (|B| *R^(2*m))*fracCap m h := by
    rw [centeredDiff_zoom,mul_assoc]
    exact (hb _ _).trans (mul_le_mul (le_abs_self _) (fracCap_zoom hr m h)
      (fracCap_nn ..) (abs_nonneg _))
  obtain ⟨hi,he⟩ := hc (u:=fun x => u (R • x)) (hu.comp (continuous_const.smul continuous_id))
    (fun _ => hp _) A (fun _ => ha _) _ hb'
  have hh (x) : w x*u (R • x)*fracDiff μ (finrank ℝ V) m τ (fun z => u (R • z)) x =
      T*(w x*v (R • x)) := by
    unfold v T
    rw [fracDiff_zoom μ hr']
    ring
  simp_rw [hh] at hi he
  constructor
  · have h₁ : Integrable (fun x => w x*v (R • x)) μ := by
      have hi' := hi.const_mul T⁻¹
      simpa only [inv_mul_cancel_left₀ (show T ≠ 0 from hR.ne')] using hi'
    have h₂ := h₁.comp_smul (inv_ne_zero hr'.ne')
    simpa only [v,smul_inv_smul₀ hr'.ne',mul_assoc] using h₂
  rw [integral_const_mul,zoom_int μ hr' w v,zoom_int μ hr' w u] at he
  apply le_of_mul_le_mul_left _ (show 0 < T*(R^finrank ℝ V)⁻¹ from mul_pos hR (by positivity))
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · unfold T
    field_simp
  · unfold v
    simp only [mul_assoc]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
lemma weightPoly_local (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ B : ℝ, LocalWeight μ (weightPoly V) B := by
  obtain ⟨hp,B,hB,hb⟩ := (weightPoly_regular (V:=V)).1
  refine ⟨B,hp,hB,weightPoly_int μ,fun x y hh => ?_⟩
  rw [dist_eq_norm] at hh
  simpa only [sub_add_cancel] using hb _ hh y

lemma light_weight (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) (hL : 0 < L) (hρ : 0 < ρ) (A : ℝ) :
    ∃ (w : V → ℝ) (B C : ℝ), LocalWeight μ w B ∧ Measurable w ∧
      ObstacleCap μ τ m w C ∧ C*A < L*ρ := by
  obtain ⟨C,_,hc⟩ := fracDiff_capped μ hd ht hm (weightPoly_int μ) weightPoly_regular
  have hc' : ObstacleCap μ τ m (weightPoly V) C := hc
  obtain ⟨B,hw⟩ := weightPoly_local μ
  have h₁ : Tendsto (fun R : ℝ => C/R^(2*τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
  have h₂ := h₁.mul_const A
  rw [zero_mul] at h₂
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (h₂.eventually (gt_mem_nhds (mul_pos hL hρ)))).exists
  refine ⟨_,B,_,hw.zoom hR,?_,hc'.zoom hR,hr⟩
  simp only [weightPoly,Pi.pow_apply,Pi.inv_apply,weightBase]
  fun_prop
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {ν : Measure V} [IsLocallyFiniteMeasure ν]
  {R : ℕ → ℝ} {H J : ℝ} {P : ℕ → V → V → ℝ}

theorem round_vanish (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hL : 0 < L) (hρ : 0 < ρ)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ J)
    (k : ∀ i, RoundKernel μ (finrank ℝ V) (R i) H (P i))
    (hu : ∀ i, Continuous (smoothAt μ (P i) f))
    (hj : ∀ i, ∃ B : ℝ, ∀ h x, ‖centeredDiff h m (smoothAt μ (P i) f) x‖ ≤ B*fracCap m h)
    (he : ∀ i x, fracDiff μ (finrank ℝ V) m τ (smoothAt μ (P i) f) x =
      L*(smearAt ν (P i) x-ρ))
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun i => (∫ z in Metric.ball y (2*R i), f z ∂μ)/
      (R i)^(finrank ℝ V)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, f x = 0 := by
  obtain ⟨w,B,C,hw,hw',hc,hl⟩ := light_weight μ hd ht hm hL hρ A
  obtain ⟨hi,hj'⟩ := RoundKernel.contact_integral k hw hw' hf hp ha hν
    (fun x => (measure_ball_lt_top ..).ne) (fun _ _ => (measure_ball_lt_top ..).ne) hlim
  have hb (i x) := ((k i).average hf hp ha x).2
  exact hc.vanish hw.int hw.pos hf hp (fun x => (Real.norm_of_nonneg (hp x)).le.trans (ha x))
    hl hw.coeff hu (fun i x => (hb i x).1)
    (fun i x => (Real.norm_of_nonneg (hb i x).1).le.trans (hb i x).2)
    hj (fun i => (k i).weight_mass hw hf hp ha) hi he hj'
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {r : ℝ}

def smoothSeed (hr : 0 < r) (V : Type) [NormedAddCommGroup V] : ContDiffBump (0:V) :=
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def mollifier (μ : Measure V) (hr : 0 < r) (x : V) := (smoothSeed hr V).normed μ x

def kernelShift (g : V → ℝ) (x y : V) := g (y-x)

lemma mollifier_round (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ H, ∀ r : ℝ, ∀ hr : 0 < r, r ≤ 1 →
      RoundKernel μ (finrank ℝ V) r H (kernelShift (mollifier μ hr)) := by
  let v := μ.real (Metric.closedBall (0:V) 1)
  have hv : 0 < v := ENNReal.toReal_pos (lt_of_lt_of_le
      (Metric.measure_ball_pos μ (0:V) one_pos) (measure_mono Metric.ball_subset_closedBall)).ne'
    (measure_closedBall_lt_top ..).ne
  refine ⟨2^finrank ℝ V/v,fun r hr hr' => ?_⟩
  let b := smoothSeed hr V
  have hb : b.rOut ≤ 2*b.rIn := by change r ≤ 2*(r/2);linarith
  refine ⟨⟨hr,hr'⟩,by positivity,?_,?_,fun _ _ => b.nonneg_normed _,?_,?_,?_⟩
  · exact (b.continuous_normed (μ:=μ)).measurable.comp (measurable_snd.sub measurable_fst)
  · intro x y
    change b.normed μ (y-x) = b.normed μ (x-y)
    rw [← neg_sub x y,b.normed_neg]
  · intro x y h
    change b.normed μ (y-x) = 0
    rw [← Function.notMem_support,b.support_normed_eq,Metric.mem_ball,dist_zero_right,
      ← dist_eq_norm,dist_comm]
    exact not_lt.mpr h
  · intro x y
    refine (b.normed_le_div_measure_closedBall_rOut (μ:=μ) 2 hb (y-x)).trans_eq ?_
    rw [Measure.addHaar_real_closedBall' μ _ b.rOut_pos.le]
    change _ / (r^finrank ℝ V*v) = _
    ring
  intro x
  change (∫ y, b.normed μ (y-x) ∂μ) = 1
  rw [integral_sub_right_eq_self,b.integral_normed]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {H r : ℝ}

lemma RoundKernel.smooth_continuous
    (k : RoundKernel μ (finrank ℝ V) r H (kernelShift g)) (hg : Continuous g)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A) :
    Continuous (smoothAt μ (kernelShift g) f) := by
  have ha' := (hp 0).trans (ha 0)
  have hr := k.radius.1
  have hH := k.coeff
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  let S := Metric.ball x 2
  have hs : MeasurableSet S := measurableSet_ball
  let b := S.indicator (fun _ => H/r^finrank ℝ V*A)
  have hi : Integrable b μ := (integrableOn_const (measure_ball_lt_top (μ:=μ) (x:=x) (r:=2)).ne).integrable_indicator hs
  have he : ∀ᶠ z in 𝓝 x, ∀ᵐ y ∂μ, ‖kernelShift g z y*f y‖ ≤ b y := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz
    refine Eventually.of_forall (fun y => ?_)
    unfold b
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,Real.norm_of_nonneg (mul_nonneg (k.nn z y) (hp y))]
      exact mul_le_mul (k.high z y) (ha y) (hp y) (by positivity)
    have hh : r ≤ dist z y := by
      rw [Metric.mem_ball] at hz
      by_contra! ht
      exact hy (Metric.mem_ball.mpr (by linarith [k.radius.2,dist_triangle y z x,dist_comm y z]))
    rw [k.off _ _ hh,zero_mul,norm_zero,indicator_of_notMem hy]
  change Tendsto (fun z => ∫ y, kernelShift g z y*f y ∂μ) (𝓝 x)
    (𝓝 (∫ y, kernelShift g x y*f y ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall (fun z => (k.average hf hp ha z).1.aestronglyMeasurable))
    he hi (Eventually.of_forall fun y => ?_)
  exact ((hg.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousAt
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma wIter_integral (hu : Integrable u μ) (h : V) (m : ℕ) :
    (∫ x, ‖wIter 1 h m u x‖ ∂μ) ≤ 2^m*(∫ x, ‖u x‖ ∂μ) := by
  induction m with
  | zero => simp [wIter]
  | succ m ih =>
    let v := wIter 1 h m u
    have hi : Integrable v μ := wIter_int hu _ _ _
    have hj := wShift_int hi h
    have he (x) : ‖wIter 1 h (m+1) u x‖ ≤ ‖v (h+x)‖+‖v x‖ := by
      change ‖1*(v (h+x)-v x)‖ ≤ _
      rw [one_mul]
      exact norm_sub_le _ _
    have hb := integral_mono (wIter_int hu 1 h (m+1)).norm (hj.norm.fun_add hi.norm) he
    unfold wShift at hj
    change (∫ x, ‖wIter 1 h (m+1) u x‖ ∂μ) ≤ ∫ x, ‖v (h+x)‖+‖v x‖ ∂μ at hb
    rw [integral_add hj.norm hi.norm,integral_add_left_eq_self (fun x => ‖v x‖)] at hb
    rw [pow_succ']
    exact hb.trans ((add_le_add ih ih).trans_eq (by ring))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma wIter_away {s : ℝ} (hu : ∀ x, s ≤ ‖x‖ → u x = 0) {h : V} (hh : ‖h‖ ≤ 1)
    (m : ℕ) (x : V) (hx : s+m ≤ ‖x‖) :
    wIter 1 h m u x = 0 := by
  induction m generalizing x with
  | zero => exact hu x (by simpa using hx)
  | succ m ih =>
    rw [Nat.cast_succ] at hx
    have hc : ‖x‖ ≤ ‖h+x‖+‖h‖ := by simpa using norm_sub_le (h+x) h
    change wStep 1 h (wIter 1 h m u) x = 0
    rw [wStep,ih _ (by linarith),ih _ (by linarith),sub_zero,mul_zero]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma centeredDiff_away {s : ℝ} (hu : ∀ x, s ≤ ‖x‖ → u x = 0) {h : V} (hh : ‖h‖ ≤ 1)
    (m : ℕ) (x : V) (hx : s+2*m ≤ ‖x‖) :
    centeredDiff h m u x = 0 :=
  wIter_away (wIter_away hu hh m) (h:=-h) (by simpa using hh) m x (by linarith)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
lemma centeredDiff_integral (μ : Measure V) [μ.IsAddHaarMeasure] (m : ℕ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : V, (∫ x, ‖centeredDiff h m u x‖ ∂μ) ≤ B*fracCap m h := by
  have hi := hu.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have hj : BddAbove (range fun z => ‖iteratedFDeriv ℝ (2*m) u z‖) := by
    apply (hu.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact HasCompactSupport.comp_left (hc.iteratedFDeriv _) norm_zero
  obtain ⟨M,hM⟩ := hj
  obtain ⟨s,_,hs⟩ := hc.isBounded.exists_pos_norm_lt
  let S := Metric.ball (0:V) (s+2*m)
  let D := μ.real S*M
  let J := 2^(2*m)*(∫ x, ‖u x‖ ∂μ)
  refine ⟨max 1 (max D J),lt_max_of_lt_left one_pos,fun h => ?_⟩
  rcases le_total ‖h‖ 1 with hh|hh
  · have h₁ : ∀ x, s ≤ ‖x‖ → u x = 0 := by
      intro x hx
      by_contra hx'
      exact hx.not_gt (hs x (subset_closure (show x ∈ Function.support u from hx')))
    have h₂ (x) : ‖centeredDiff h m u x‖ ≤ S.indicator (fun _ => M*‖h‖^(2*m)) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact centeredDiff_der hu (fun z => hM (mem_range_self _)) h x
      have hx' : s+2*m ≤ ‖x‖ := le_of_not_gt (fun he => hx (mem_ball_zero_iff.mpr he))
      rw [centeredDiff_away h₁ hh _ _ hx',norm_zero,indicator_of_notMem hx]
    have ht : Integrable (S.indicator (fun _ => M*‖h‖^(2*m))) μ :=
      (integrableOn_const (measure_ball_lt_top (μ:=μ) (x:=(0:V)) (r:=s+2*m)).ne).integrable_indicator measurableSet_ball
    have hd : Integrable (centeredDiff h m u) μ :=
      wIter_int (wIter_int hi _ _ _) _ _ _
    refine (integral_mono hd.norm ht h₂).trans ?_
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,← mul_assoc,fracCap,
      min_eq_left hh]
    exact mul_le_mul_of_nonneg_right ((le_max_left D J).trans (le_max_right ..)) (by positivity)
  rw [fracCap,min_eq_right hh,one_pow,mul_one]
  have h₁ := wIter_integral hi h m
  have h₂ := wIter_integral (wIter_int hi 1 h m) (-h) m
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^m)).trans ?_)
  rw [← mul_assoc,← pow_add,← two_mul]
  exact (le_max_right D J).trans (le_max_right ..)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma wIter_swap (h k : V) (u : V → ℝ) (m j : ℕ) :
    wIter 1 h m (wIter 1 k j u) = wIter 1 k j (wIter 1 h m u) := by
  have hs (f : V → ℝ) (i : ℕ) :
      wStep 1 h (wIter 1 k i f) = wIter 1 k i (wStep 1 h f) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change wStep 1 h (wStep 1 k (wIter 1 k i f)) = wStep 1 k (wIter 1 k i (wStep 1 h f))
      rw [← ih]
      ext x
      simp only [wStep,one_mul,add_left_comm k h]
      ring
  induction m with
  | zero => rfl
  | succ m ih =>
    change wStep 1 h (wIter 1 h m (wIter 1 k j u)) = _
    rw [ih,hs]
    rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma wIter_center (h x : V) (u : V → ℝ) (m : ℕ) (y : V) :
    wIter 1 h m (kernelShift u x) y = kernelShift (wIter 1 h m u) x y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    change wStep 1 h (wIter 1 h m (kernelShift u x)) y = wStep 1 h (wIter 1 h m u) (y-x)
    rw [wStep,wStep,ih,ih,kernelShift,kernelShift,add_sub_assoc]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma centeredDiff_center (h x : V) (u : V → ℝ) (m : ℕ) (y : V) :
    centeredDiff h m (kernelShift u x) y = kernelShift (centeredDiff h m u) x y := by
  unfold centeredDiff
  rw [funext (wIter_center h x u m),wIter_center]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma shift_pair_int (hg : Integrable g μ) (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    (x : V) : Integrable (fun y => kernelShift g x y*f y) μ :=
  (hg.comp_sub_right x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall ha)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma wIter_smoothAt (hg : Integrable g μ) (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    (h : V) (m : ℕ) (x : V) :
    wIter 1 h m (smoothAt μ (kernelShift g) f) x =
      smoothAt μ (kernelShift (wIter 1 (-h) m g)) f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    let v := wIter 1 (-h) m g
    have hi : Integrable v μ := wIter_int hg _ _ _
    have hj := shift_pair_int hi hf ha
    change wStep 1 h (wIter 1 h m (smoothAt μ (kernelShift g) f)) x =
      smoothAt μ (kernelShift (wStep 1 (-h) v)) f x
    rw [wStep,ih,ih,one_mul]
    change smoothAt μ (kernelShift v) f (h+x)-smoothAt μ (kernelShift v) f x = _
    rw [smoothAt,smoothAt,← integral_sub (hj _) (hj _),smoothAt]
    congr 1
    ext y
    simp only [kernelShift,wStep,one_mul,sub_mul]
    rw [show y-(h+x) = -h+(y-x) by abel]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma centeredDiff_smoothAt (hg : Integrable g μ) (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    (h : V) (m : ℕ) (x : V) :
    centeredDiff h m (smoothAt μ (kernelShift g) f) x =
      ∫ y, f y*centeredDiff h m (kernelShift g x) y ∂μ := by
  unfold centeredDiff
  rw [funext (wIter_smoothAt hg hf ha h m),wIter_smoothAt (wIter_int hg _ _ _) hf ha,
    neg_neg,wIter_swap h (-h),smoothAt]
  congr 1
  ext y
  rw [mul_comm,funext (wIter_center h x g m),wIter_center]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
lemma centeredDiff_shift_lone (μ : Measure V) [μ.IsAddHaarMeasure] (m : ℕ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h x : V),
      Integrable (centeredDiff h m (kernelShift g x)) μ ∧
      (∫ y, ‖centeredDiff h m (kernelShift g x) y‖ ∂μ) ≤ B*fracCap m h := by
  obtain ⟨B,hB,hb⟩ := centeredDiff_integral μ m hg hc
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  refine ⟨B,hB,fun h x => ?_⟩
  have hi' : Integrable (kernelShift g x) μ := hi.comp_sub_right x
  refine ⟨wIter_int (wIter_int hi' _ _ _) _ _ _,?_⟩
  simp_rw [centeredDiff_center,kernelShift]
  rw [integral_sub_right_eq_self (fun y => ‖centeredDiff h m g y‖)]
  exact hb h

lemma centeredDiff_shift_est (μ : Measure V) [μ.IsAddHaarMeasure] (m : ℕ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A) :
    ∃ B : ℝ, ∀ (h x : V), ‖centeredDiff h m (smoothAt μ (kernelShift g) f) x‖ ≤ B*fracCap m h := by
  obtain ⟨B,hB,hb⟩ := centeredDiff_shift_lone μ m hg hc
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have ha' := (norm_nonneg _).trans (ha 0)
  refine ⟨A*B,fun h x => ?_⟩
  obtain ⟨ht,hu⟩ := hb h x
  rw [centeredDiff_smoothAt hi hf ha,mul_assoc]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hu ha'))
  rw [← integral_const_mul]
  exact integral_mono (ht.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall ha)).norm
    (ht.norm.const_mul A) (fun y =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (ha y) (norm_nonneg _)))
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
lemma centeredDiff_pair_joint (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hf : Measurable f)
    (ha : ∀ x, ‖f x‖ ≤ A) (x : V) :
    Integrable (fun z : V × V => f z.2*(fracRow (finrank ℝ V) τ z.1*
      centeredDiff z.1 m (kernelShift g x) z.2)) (μ.prod μ) := by
  let d := finrank ℝ V
  let F := fun z : V × V => f z.2*(fracRow d τ z.1*centeredDiff z.1 m (kernelShift g x) z.2)
  have hg' : Continuous (kernelShift g x) := hg.continuous.comp (continuous_id.sub continuous_const)
  have hF : Measurable F :=
    (hf.comp measurable_snd).mul (Measurable.mul (by unfold fracRow;fun_prop)
      (centeredDiff_joint hg' m).measurable)
  obtain ⟨B,_,hb⟩ := centeredDiff_shift_lone μ m hg hc
  have hA := (norm_nonneg _).trans (ha 0)
  have hi (h : V) : Integrable (fun y : V => F (h,y)) μ :=
    ((hb h x).1.const_mul (fracRow d τ h)).bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall ha)
  refine (integrable_prod_iff (hF.aestronglyMeasurable (μ:=μ.prod μ))).mpr
    ⟨Eventually.of_forall hi,?_⟩
  have hK := fracBound_int μ hd ht hm
  refine (hK.const_mul (A*B)).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    (Eventually.of_forall (fun h => ?_))
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have h₁ := fracRow_nn d τ h
  have h₂ := mul_le_mul_of_nonneg_left (hb h x).2 (mul_nonneg hA h₁)
  refine le_trans ?_ (h₂.trans_eq (by unfold fracBound d;ring))
  rw [← integral_const_mul]
  refine integral_mono (hi h).norm ((hb h x).1.norm.const_mul _) ?_
  intro y
  change ‖f y*(fracRow d τ h*centeredDiff h m (kernelShift g x) y)‖ ≤ _
  rw [norm_mul,norm_mul,Real.norm_of_nonneg h₁]
  exact (mul_le_mul_of_nonneg_right (ha y) (mul_nonneg h₁ (norm_nonneg _))).trans_eq
    (mul_assoc ..).symm

lemma fracDiff_smoothAt (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hf : Measurable f)
    (ha : ∀ x, ‖f x‖ ≤ A) (x : V) :
    fracDiff μ (finrank ℝ V) m τ (smoothAt μ (kernelShift g) f) x =
      ∫ y, f y*fracDiff μ (finrank ℝ V) m τ (kernelShift g x) y ∂μ := by
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  let F := fun h y => f y*(fracRow (finrank ℝ V) τ h*centeredDiff h m (kernelShift g x) y)
  have hj : Integrable (Function.uncurry F) (μ.prod μ) :=
    centeredDiff_pair_joint hd ht hm hg hc hf ha x
  have he := integral_integral_swap hj
  have h₁ (h) : (∫ y, F h y ∂μ) =
      fracRow (finrank ℝ V) τ h*centeredDiff h m (smoothAt μ (kernelShift g) f) x := by
    rw [centeredDiff_smoothAt hi hf ha]
    simp only [F,mul_left_comm (f _) (fracRow ..),integral_const_mul]
  have h₂ (y) : (∫ h, F h y ∂μ) = f y*fracDiff μ (finrank ℝ V) m τ (kernelShift g x) y := by
    simp only [F,fracDiff,integral_const_mul]
  simp_rw [h₁,h₂] at he
  exact he
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {s : Set V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup V] in
lemma open_approx_lims (hs : Function.support f = s)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (x : V) :
    Tendsto (fun i : ℕ => 1-(1-f x)^i) atTop (𝓝 (s.indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hx : x ∈ s
  · have hn : f x ≠ 0 := Function.mem_support.mp (hs.symm ▸ hx)
    have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hf x).2)
      (sub_lt_self 1 (lt_of_le_of_ne (hf x).1 (Ne.symm hn)))
    rw [indicator_of_mem hx]
    simpa only [sub_zero] using hi.const_sub 1
  have he : f x = 0 := by
    by_contra hh
    exact hx (hs ▸ (Function.mem_support.mpr hh))
  simp [he,hx]

lemma open_approx (ν : Measure V) [IsLocallyFiniteMeasure ν]
    (hs : Function.support f = s) (ho : IsOpen s) (hb : Bornology.IsBounded s)
    (hc : Continuous f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i : ℕ => ∫ x, (1-(1-f x)^i) ∂ν) atTop (𝓝 (ν.real s)) := by
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) ν :=
    (integrableOn_const (hb.measure_lt_top.ne)).integrable_indicator ho.measurableSet
  have hj (i : ℕ) (x : V) : ‖1-(1-f x)^i‖ ≤ s.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,Real.norm_eq_abs]
      have hh := sub_nonneg.mpr (hf x).2
      rw [abs_of_nonneg (sub_nonneg.mpr
        (pow_le_one₀ hh (sub_le_self _ (hf x).1)))]
      exact sub_le_self _ (pow_nonneg hh _)
    have he : f x = 0 := by
      by_contra hh
      exact hx (hs ▸ (Function.mem_support.mpr hh))
    simp [he,hx]
  rw [← integral_indicator_one ho.measurableSet]
  exact tendsto_integral_of_dominated_convergence _
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) hi
    (fun i => Eventually.of_forall (hj i)) (Eventually.of_forall (open_approx_lims hs hf))

theorem smooth_measure_eq {ν π : Measure V} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure π]
    (hh : ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x ∂ν) = ∫ x, g x ∂π) : ν = π := by
  apply Measure.OuterRegular.ext_isOpen_isBounded
  intro s hs hb
  obtain ⟨g,hg,hd,ht⟩ := hs.exists_contDiff_support_eq (n:=⊤)
  have hr (x : V) : g x ∈ Icc (0:ℝ) 1 := ht (mem_range_self x)
  have he (i : ℕ) : (∫ x, (1-(1-g x)^i) ∂ν) = ∫ x, (1-(1-g x)^i) ∂π := by
    apply hh _ (by fun_prop)
    refine (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure,hb.closure⟩).of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx
    rw [← hg,Function.mem_support]
    intro hz
    exact hx (by simp [hz])
  have hv := open_approx ν hg hs hb hd.continuous hr
  have hp := open_approx π hg hs hb hd.continuous hr
  simp_rw [he] at hv
  exact (ENNReal.toReal_eq_toReal_iff' hb.measure_lt_top.ne hb.measure_lt_top.ne).mp
    (tendsto_nhds_unique hv hp)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {ν : Measure V} [IsLocallyFiniteMeasure ν]

def WeakContact (μ ν : Measure V) (m : ℕ) (τ L ρ : ℝ) (f : V → ℝ) :=
  ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∫ x, f x*fracDiff μ (finrank ℝ V) m τ g x ∂μ) =
      L*((∫ x, g x ∂ν)-ρ*(∫ x, g x ∂μ))

omit [μ.IsAddHaarMeasure] in
lemma WeakContact.equal (he : WeakContact μ ν m τ L ρ f) (hl : 0 < L)
    (hr : 0 < ρ) (hf : ∀ᵐ x ∂μ, f x = 0) [IsLocallyFiniteMeasure μ] :
    ν = ENNReal.ofReal ρ • μ := by
  have : IsLocallyFiniteMeasure (ENNReal.ofReal ρ • μ) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨s,hx,ho,hs⟩ := μ.exists_isOpen_measure_lt_top x
    exact ⟨s,ho.mem_nhds hx,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs⟩
  apply smooth_measure_eq
  intro g hg hc
  have ht := he g hg hc
  have hz : (∫ x, f x*fracDiff μ (finrank ℝ V) m τ g x ∂μ) = 0 := by
    exact (integral_congr_ae (g:=fun _ => (0:ℝ)) (hf.mono fun x hx => by rw [hx,zero_mul])).trans
      (integral_zero ..)
  rw [hz] at ht
  rw [integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hl.ne')

lemma mollifier_support {r : ℝ} (hr : 0 < r) (μ : Measure V) [μ.IsAddHaarMeasure] (x : V) :
    HasCompactSupport (kernelShift (mollifier μ hr) x) := by
  let b := smoothSeed hr V
  apply (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  have hy' : y-x ∈ Function.support (b.normed μ) := hy
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,← dist_eq_norm] at hy'
  exact Metric.mem_closedBall.mpr hy'.le

omit [IsLocallyFiniteMeasure ν] in
lemma WeakContact.translated (he : WeakContact μ ν m τ L ρ f)
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A) {r : ℝ} (hr : 0 < r) (x : V) :
    let K := kernelShift (mollifier μ hr)
    fracDiff μ (finrank ℝ V) m τ (smoothAt μ K f) x = L*(smearAt ν K x-ρ) := by
  let b := smoothSeed hr V
  have hg : ContDiff ℝ ∞ (mollifier μ hr) := b.contDiff_normed
  have hc : HasCompactSupport (mollifier μ hr) := b.hasCompactSupport_normed
  have hj : ContDiff ℝ ∞ (kernelShift (mollifier μ hr) x) :=
    hg.comp (contDiff_id.sub contDiff_const)
  have he' : (∫ y, kernelShift (mollifier μ hr) x y ∂μ) = 1 := by
    unfold kernelShift
    rw [integral_sub_right_eq_self]
    exact b.integral_normed
  dsimp only
  rw [fracDiff_smoothAt hd ht hm hg hc hf ha,he _ hj (mollifier_support hr μ x),he',mul_one]
  rfl
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {ν : Measure V} [IsLocallyFiniteMeasure ν] {J : ℝ}

theorem WeakContact.rigidity (he : WeakContact μ ν m τ L ρ f)
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hL : 0 < L) (hρ : 0 < ρ)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ J)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun r : ℝ => (∫ z in Metric.ball y r, f z ∂μ)/
      r^(finrank ℝ V)) (𝓝[>] 0) (𝓝 0)) :
    (∀ᵐ x ∂μ, f x = 0) ∧ ν = ENNReal.ofReal ρ • μ := by
  let R (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have hr (i) : 0 < R i := by unfold R;positivity
  have hr' (i) : R i ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have ht' : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr'' : Tendsto (fun i => 2*R i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun i => mul_pos two_pos (hr i))⟩
    simpa using ht'.const_mul 2
  obtain ⟨H,hH⟩ := mollifier_round μ
  let P (i) := kernelShift (mollifier μ (hr i))
  have hk (i) : RoundKernel μ (finrank ℝ V) (R i) H (P i) := hH _ (hr i) (hr' i)
  have h₁ (i) : ContDiff ℝ ∞ (mollifier μ (hr i)) := (smoothSeed (hr i) V).contDiff_normed
  have h₂ (i) : HasCompactSupport (mollifier μ (hr i)) :=
    (smoothSeed (hr i) V).hasCompactSupport_normed
  have ha' (x) := (Real.norm_of_nonneg (hp x)).le.trans (ha x)
  suffices hz : ∀ᵐ x ∂μ, f x = 0 from ⟨hz,he.equal hL hρ hz⟩
  refine round_vanish hd ht hm hL hρ hf hp ha hν hk
    (fun i => (hk i).smooth_continuous (h₁ i).continuous hf hp ha)
    (fun i => centeredDiff_shift_est μ m (h₁ i) (h₂ i) hf ha')
    (fun i => he.translated hd ht hm hf ha' (hr i)) ?_
  filter_upwards [hlim] with y hy
  have hh := (hy.comp hr'').const_mul ((2:ℝ)^finrank ℝ V)
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall (fun i => ?_))
  simp only [Function.comp_apply,mul_pow]
  field_simp
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
def planeTone (a : ℝ) (ξ x : V) := Real.cos (a+⟪x,ξ⟫)
def toneStep (ξ h : V) := 2 - 2*Real.cos ⟪h,ξ⟫

lemma planeTone_bound (a : ℝ) (ξ : V) : SignalBound (planeTone a ξ) := by
  refine ⟨by unfold planeTone;fun_prop,1,fun x => ?_⟩
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

omit [InnerProductSpace ℝ V] in
lemma centeredDiff_succ (h : V) (m : ℕ) (u : V → ℝ) (x : V) :
    centeredDiff h (m+1) u x =
      2*centeredDiff h m u x - centeredDiff h m u (h+x) - centeredDiff h m u (-h+x) := by
  have he : wIter 1 (-h) m (wStep 1 h (wIter 1 h m u)) =
      wStep 1 h (centeredDiff h m u) :=
    wIter_swap (-h) h (wIter 1 h m u) m 1
  change wStep 1 (-h) (wIter 1 (-h) m (wStep 1 h (wIter 1 h m u))) x = _
  rw [he]
  simp only [wStep,one_mul,add_neg_cancel_left]
  ring

lemma centeredDiff_tone (h : V) (m : ℕ) (a : ℝ) (ξ x : V) :
    centeredDiff h m (planeTone a ξ) x = toneStep ξ h ^ m * planeTone a ξ x := by
  induction m generalizing x with
  | zero => rw [pow_zero,one_mul];rfl
  | succ m ih =>
    rw [centeredDiff_succ,ih,ih,ih,pow_succ]
    simp only [planeTone,toneStep,inner_add_left,inner_neg_left]
    rw [add_left_comm a ⟪h,ξ⟫,add_left_comm a (-⟪h,ξ⟫),Real.cos_add ⟪h,ξ⟫,
      Real.cos_add (-⟪h,ξ⟫),Real.sin_neg,Real.cos_neg]
    ring

lemma toneStep_nn (ξ h : V) : 0 ≤ toneStep ξ h := by
  unfold toneStep
  linarith [Real.cos_le_one ⟪h,ξ⟫]

lemma toneStep_cap {ξ : V} (hξ : ‖ξ‖ = 1) (h : V) (m : ℕ) :
    toneStep ξ h ^ m ≤ 4^m * fracCap m h := by
  rw [fracCap,pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (toneStep_nn ..) ?_ _
  unfold toneStep
  rcases le_total ‖h‖ 1 with hh|hh
  · rw [min_eq_left hh]
    have hn := abs_real_inner_le_norm h ξ
    rw [hξ,mul_one] at hn
    have ht := sq_le_sq.mpr (hn.trans (le_abs_self _))
    linarith [Real.one_sub_sq_div_two_le_cos (x:=⟪h,ξ⟫),sq_nonneg ‖h‖]
  rw [min_eq_right hh]
  linarith [Real.neg_one_le_cos ⟪h,ξ⟫]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
def toneSymbol (μ : Measure V) (m : ℕ) (τ : ℝ) (ξ : V) :=
  ∫ h, fracRow (finrank ℝ V) τ h * toneStep ξ h ^ m ∂μ

lemma toneSymbol_pos (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) {ξ : V} (hξ : ‖ξ‖ = 1) :
    0 < toneSymbol μ m τ ξ := by
  let d := finrank ℝ V
  let G := fun h => fracRow d τ h * toneStep ξ h ^ m
  have hh (h) : 0 ≤ G h := mul_nonneg (fracRow_nn ..) (pow_nonneg (toneStep_nn ..) _)
  have hi : Integrable G μ := by
    refine ((fracBound_int μ hd ht hm).const_mul ((4:ℝ)^m)).mono'
      (Measurable.aestronglyMeasurable (by unfold G fracRow toneStep;fun_prop)) ?_
    refine Eventually.of_forall (fun h => ?_)
    rw [Real.norm_of_nonneg (hh h)]
    exact (mul_le_mul_of_nonneg_left (toneStep_cap hξ h m) (fracRow_nn d τ h)).trans_eq
      (by unfold fracBound d;ring)
  refine (integral_pos_iff_support_of_nonneg hh hi).mpr ?_
  have hc : Continuous (toneStep ξ) := by unfold toneStep;fun_prop
  have he : 0 < toneStep ξ (Real.pi • ξ) := by
    rw [toneStep,real_inner_smul_left,real_inner_self_eq_norm_sq,hξ]
    norm_num
  refine Measure.measure_pos_of_mem_nhds μ (x:=Real.pi • ξ) ?_
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with h hpos
  have hn : h ≠ 0 := by
    rintro rfl
    change 0 < toneStep ξ 0 at hpos
    simp [toneStep] at hpos
  exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _) (pow_pos hpos m)).ne'

omit [BorelSpace V] [FiniteDimensional ℝ V] in
lemma fracDiff_tone (μ : Measure V) (m : ℕ) (τ a : ℝ) (ξ x : V) :
    fracDiff μ (finrank ℝ V) m τ (planeTone a ξ) x =
      toneSymbol μ m τ ξ * planeTone a ξ x := by
  simp only [fracDiff,centeredDiff_tone,← mul_assoc,integral_mul_const,toneSymbol]

lemma toneSymbol_smul (μ : Measure V) [μ.IsAddHaarMeasure] (m : ℕ) (τ : ℝ)
    {R : ℝ} (hr : 0 < R) (ξ : V) :
    toneSymbol μ m τ (R • ξ) = R^(2*τ) * toneSymbol μ m τ ξ := by
  have he := fracDiff_zoom μ hr τ m (planeTone 0 ξ) 0
  have hi : (fun x => planeTone 0 ξ (R • x)) = planeTone 0 (R • ξ) := by
    ext x
    rw [planeTone,planeTone,real_inner_smul_left,real_inner_smul_right]
  rw [hi,fracDiff_tone,fracDiff_tone] at he
  simpa only [smul_zero,planeTone,inner_zero_left,add_zero,Real.cos_zero,mul_one] using he
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped InnerProductSpace
lemma toneSymbol_unit (m : ℕ) (τ : ℝ) (ξ η : V) (hξη : ‖ξ‖ = ‖η‖) :
    toneSymbol volume m τ ξ = toneSymbol volume m τ η := by
  let T := Submodule.reflection (ℝ ∙ (ξ - η))ᗮ
  have hT : T ξ = η := Submodule.reflection_sub hξη
  let F := fun h => fracRow (finrank ℝ V) τ h * toneStep η h ^ m
  have hh : (fun h => fracRow (finrank ℝ V) τ h * toneStep ξ h ^ m) = F ∘ T := by
    ext h
    simp only [Function.comp_apply,F,fracRow,T.norm_map,toneStep,← hT,T.inner_map_map]
  exact (congrArg (fun g : V → ℝ => ∫ h, g h) hh).trans
    (T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding F)

theorem toneSymbol_radial (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : V, toneSymbol volume m τ ξ = ‖ξ‖^(2*τ) * c := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  let η : V := ‖x‖⁻¹ • x
  have hη : ‖η‖ = 1 := norm_smul_inv_norm hx
  refine ⟨_,toneSymbol_pos volume hd ht hm hη,fun ξ => ?_⟩
  by_cases hh : ξ = 0
  · have hm' : m ≠ 0 := by exact_mod_cast (ht.trans hm).ne'
    simp [hh,toneSymbol,toneStep,zero_pow hm',Real.zero_rpow (show 2*τ ≠ 0 by positivity)]
  have hn : ‖ξ‖ = ‖‖ξ‖ • η‖ := by
    rw [norm_smul,hη,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  exact (toneSymbol_unit m τ _ _ hn).trans
    (toneSymbol_smul volume m τ (norm_pos_iff.mpr hh) η)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma centeredDiff_parts (hu : Integrable u μ) (hf : SignalBound f) (h : V) (m : ℕ) :
    (∫ x, u x * centeredDiff h m f x ∂μ) = ∫ x, centeredDiff h m u x * f x ∂μ := by
  unfold centeredDiff
  rw [iter_parts hu (hf.iter 1 h m)]
  simpa only [neg_neg] using iter_parts (wIter_int hu 1 h m) hf 1 (-h) m

lemma fracDiff_int (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fracDiff μ (finrank ℝ V) m τ g) μ := by
  have hj := centeredDiff_pair_joint (μ:=μ) hd ht hm hg hc (f:=fun _ => (1:ℝ))
    measurable_const (A:=1) (fun _ => by simp) 0
  have he : kernelShift g 0 = g := by ext; simp [kernelShift]
  simp only [one_mul,he] at hj
  exact hj.integral_prod_right

lemma fracDiff_tone_int (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (a : ℝ) (ξ : V) :
    (∫ x, planeTone a ξ x * fracDiff μ (finrank ℝ V) m τ g x ∂μ) =
      toneSymbol μ m τ ξ * ∫ x, planeTone a ξ x * g x ∂μ := by
  let u := planeTone a ξ
  have hu : SignalBound u := planeTone_bound a ξ
  obtain ⟨A,ha⟩ := hu.2
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have he := fracDiff_smoothAt (μ:=μ) hd ht hm hg hc hu.1.measurable ha 0
  have h₀ : kernelShift g 0 = g := by ext; simp [kernelShift]
  rw [h₀] at he
  have hj (h) : centeredDiff h m (smoothAt μ (kernelShift g) u) 0 =
      toneStep ξ h ^ m * ∫ x, planeTone a ξ x * g x ∂μ := by
    rw [centeredDiff_smoothAt hi hu.1.measurable ha,h₀]
    calc
      _ = ∫ x, centeredDiff h m g x * u x ∂μ := integral_congr_ae (Eventually.of_forall fun x => mul_comm ..)
      _ = ∫ x, g x * centeredDiff h m u x ∂μ := (centeredDiff_parts hi hu h m).symm
      _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
        simp only [u,centeredDiff_tone]
        ring
  refine he.symm.trans ?_
  simp only [fracDiff,hj,← mul_assoc,integral_mul_const,toneSymbol]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped FourierTransform

lemma tone_fourier (hg : Integrable g) (ξ : V) :
    𝓕 (fun x => (g x : ℂ)) ξ =
      (↑(∫ x, planeTone 0 ((2*Real.pi) • ξ) x * g x) : ℂ) +
      (↑(∫ x, planeTone (Real.pi/2) ((2*Real.pi) • ξ) x * g x) : ℂ)*Complex.I := by
  let T := fun a x => planeTone a ((2*Real.pi) • ξ) x * g x
  have hi (a) : Integrable (fun x => (T a x : ℂ)) := by
    have hj : Integrable (T a) := by
      simpa only [T,mul_comm (g _)] using (planeTone_bound a ((2*Real.pi) • ξ)).weighted hg
    exact hj.ofReal
  have he (a) : (↑(∫ x, T a x) : ℂ) = (∫ x, (T a x : ℂ)) := integral_complex_ofReal.symm
  rw [Real.fourier_eq',he 0,he (Real.pi/2),← integral_mul_const,← integral_add (hi _)
    ((hi _).mul_const _)]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  simp only [smul_eq_mul,Complex.exp_ofReal_mul_I]
  simp only [T,planeTone,real_inner_smul_right,
    neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,zero_add,
    add_comm (Real.pi/2),Real.cos_add_pi_div_two,Complex.ofReal_mul]
  ring

theorem fracDiff_fourier (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (ξ : V) :
    𝓕 (fun x => (fracDiff volume (finrank ℝ V) m τ g x : ℂ)) ξ =
      (toneSymbol volume m τ ((2*Real.pi) • ξ) : ℂ) * 𝓕 (fun x => (g x : ℂ)) ξ := by
  rw [tone_fourier (fracDiff_int volume hd ht hm hg hc),
    tone_fourier (hg.continuous.integrable_of_hasCompactSupport hc),
    fracDiff_tone_int volume hd ht hm hg hc,fracDiff_tone_int volume hd ht hm hg hc,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem fracDiff_multiplier (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ ξ : V,
    𝓕 (fun x => (fracDiff volume (finrank ℝ V) m τ g x : ℂ)) ξ =
      (c:ℂ) * (((2*Real.pi*‖ξ‖)^(2*τ) : ℝ) : ℂ) * 𝓕 (fun x => (g x : ℂ)) ξ := by
  obtain ⟨c,hc,he⟩ := toneSymbol_radial hd ht hm
  refine ⟨c,hc,fun g hg hgc ξ => ?_⟩
  rw [fracDiff_fourier hd ht hm hg hgc,he,norm_smul,Real.norm_of_nonneg (by positivity),
    Complex.ofReal_mul,mul_comm _ (c:ℂ)]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
lemma fracDiff_continuous (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (fracDiff μ (finrank ℝ V) m τ g) := by
  have hi : BddAbove (range fun z => ‖iteratedFDeriv ℝ (2*m) g z‖) := by
    apply (hg.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact HasCompactSupport.comp_left (hc.iteratedFDeriv _) norm_zero
  obtain ⟨D,hD⟩ := hi
  obtain ⟨B,hB⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.comp_left hc norm_zero)
  let A := max D (2^(2*m)*B)
  let U := fun h x => fracRow (finrank ℝ V) τ h*centeredDiff h m g x
  have hb (x h) : ‖U h x‖ ≤ A*fracBound (finrank ℝ V) m τ h := by
    unfold U
    rw [norm_mul,Real.norm_of_nonneg (fracRow_nn ..)]
    apply (mul_le_mul_of_nonneg_left
      (centeredDiff_est hg (fun z => hB (mem_range_self z)) (fun z => hD (mem_range_self z)) h x)
      (fracRow_nn ..)).trans_eq
    rw [fracBound,mul_left_comm]
  have hU : Measurable (Function.uncurry U) := by
    refine Measurable.mul ?_ (centeredDiff_joint hg.continuous m).measurable
    unfold fracRow
    fun_prop
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  change Tendsto (fun y => ∫ h, U h y ∂μ) (𝓝 x) (𝓝 (∫ h, U h x ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (fun y => (hU.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable))
    (Eventually.of_forall (fun y => Eventually.of_forall (hb y)))
    ((fracBound_int μ hd ht hm).const_mul A) (Eventually.of_forall (fun h => ?_))
  exact (continuous_const.mul ((centeredDiff_joint hg.continuous m).comp
    (continuous_const.prodMk continuous_id))).continuousAt
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped SchwartzMap FourierTransform

def flatSpectrum (τ : ℝ) (g : V → ℝ) (ξ : V) : ℂ :=
  (((2*Real.pi*‖ξ‖)^(2*τ) : ℝ) : ℂ) * 𝓕 (fun x => (g x : ℂ)) ξ

def flatLap (τ : ℝ) (g : V → ℝ) (x : V) : ℝ := (𝓕⁻ (flatSpectrum τ g) x).re

lemma flatSpectrum_int (ht : 0 < τ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (flatSpectrum τ g) := by
  have hc' : HasCompactSupport (fun x => (g x : ℂ)) := HasCompactSupport.comp_left hc Complex.ofReal_zero
  have hg' : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  let F : 𝓢(V,ℂ) := 𝓕 (hc'.toSchwartzMap hg')
  obtain ⟨n,hn⟩ := exists_nat_gt (2*τ)
  let K := (2*Real.pi)^(2*τ)
  have hK : 0 < K := by unfold K;positivity
  have hj : Continuous (flatSpectrum τ g) := by
    change Continuous (fun ξ => (((2*Real.pi*‖ξ‖)^(2*τ) : ℝ) : ℂ) * F ξ)
    have hh := F.continuous
    fun_prop (disch:=positivity)
  have hi := (F.integrable (μ:=volume)).norm.add (F.integrable_pow_mul volume n)
  refine (hi.const_mul K).mono' hj.aestronglyMeasurable (Eventually.of_forall (fun ξ => ?_))
  have hu : ‖ξ‖^(2*τ) ≤ 1+‖ξ‖^n := by
    rcases le_total ‖ξ‖ 1 with h|h
    · exact (Real.rpow_le_one (norm_nonneg _) h (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h hn.le
  change ‖(((2*Real.pi*‖ξ‖)^(2*τ) : ℝ) : ℂ) * F ξ‖ ≤ K*(‖F ξ‖+‖ξ‖^n*‖F ξ‖)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  exact (mul_le_mul_of_nonneg_right hu (norm_nonneg (F ξ))).trans_eq (by ring)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped FourierTransform
theorem fracDiff_flat (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ x, fracDiff volume (finrank ℝ V) m τ g x = c * flatLap τ g x := by
  obtain ⟨c,hc,he⟩ := fracDiff_multiplier hd ht hm
  refine ⟨c,hc,fun g hg hgc x => ?_⟩
  let U (x : V) := (fracDiff volume (finrank ℝ V) m τ g x : ℂ)
  have hU : Continuous U :=
    Complex.continuous_ofReal.comp (fracDiff_continuous volume hd ht hm hg hgc)
  have hu : Integrable U := (fracDiff_int volume hd ht hm hg hgc).ofReal
  have hh : 𝓕 U = fun ξ => (c:ℂ)*flatSpectrum τ g ξ := by
    ext ξ : 1
    exact (he g hg hgc ξ).trans (mul_assoc ..)
  have hi : Integrable (𝓕 U) := by
    rw [hh]
    exact (flatSpectrum_int ht hg hgc).const_mul _
  have hv := hu.fourierInv_fourier_eq hi (hU.continuousAt (x:=x))
  rw [hh,Real.fourierInv_eq'] at hv
  simp only [smul_eq_mul,mul_left_comm _ (c:ℂ),integral_const_mul] at hv
  change (U x).re = _
  rw [← hv,Complex.re_ofReal_mul,flatLap,Real.fourierInv_eq']
  simp only [smul_eq_mul]

theorem flatLap_regular (hd : 0 < finrank ℝ V) (ht : 0 < τ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (flatLap τ g) ∧ Continuous (flatLap τ g) := by
  obtain ⟨m,hm⟩ := exists_nat_gt τ
  obtain ⟨c,hc,he⟩ := fracDiff_flat hd ht hm
  have hh : flatLap τ g = fun x => c⁻¹ * fracDiff volume (finrank ℝ V) m τ g x :=
    funext (fun x => by rw [he g hg hgc,inv_mul_cancel_left₀ hc.ne'])
  rw [hh]
  exact ⟨(fracDiff_int volume hd ht hm hg hgc).const_mul _,
    continuous_const.mul (fracDiff_continuous volume hd ht hm hg hgc)⟩
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {ν : Measure V} [IsLocallyFiniteMeasure ν] {J : ℝ}

def FlatContact (ν : Measure V) (τ L ρ : ℝ) (f : V → ℝ) :=
  ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∫ x, f x*flatLap τ g x) = L*((∫ x, g x ∂ν)-ρ*(∫ x, g x))

omit [IsLocallyFiniteMeasure ν] in
lemma FlatContact.weak (he : FlatContact ν τ L ρ f)
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ WeakContact volume ν m τ D ρ f := by
  obtain ⟨c,hc,hc'⟩ := fracDiff_flat hd ht hm
  refine ⟨c*L,mul_pos hc hL,fun g hg hgc => ?_⟩
  simp_rw [hc' g hg hgc,mul_left_comm (f _) c]
  rw [integral_const_mul,he g hg hgc,mul_assoc]

theorem FlatContact.rigidity (he : FlatContact ν τ L ρ f)
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hL : 0 < L) (hρ : 0 < ρ)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ J)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun r : ℝ => (∫ z in Metric.ball y r, f z)/
      r^(finrank ℝ V)) (𝓝[>] 0) (𝓝 0)) :
    (∀ᵐ x ∂volume, f x = 0) ∧ ν = ENNReal.ofReal ρ • volume := by
  obtain ⟨m,hm⟩ := exists_nat_gt τ
  obtain ⟨D,hD,hw⟩ := he.weak hd ht hm hL
  exact hw.rigidity hd ht hm hD hρ hf hp ha hν hlim
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
def diskMean (μ : Measure V) (z : V) (r : ℝ) (g : V → ℝ) :=
  ∫ w in Metric.ball (0:V) 1, g (z + r • w) ∂μ

lemma diskMean_eq (μ : Measure V) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : V) (g : V → ℝ) :
    diskMean μ z r g = (∫ x in Metric.ball z r, g x ∂μ) / r^finrank ℝ V := by
  let G := (Metric.ball z r).indicator g
  have he (w : V) : (Metric.ball (0:V) 1).indicator (fun w => g (z+r • w)) w =
      G (z+r • w) := by
    have hh : z+r • w ∈ Metric.ball z r ↔ w ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
        mem_ball_zero_iff,mul_lt_iff_lt_one_right hr]
    unfold G
    by_cases hw : w ∈ Metric.ball (0:V) 1
    · rw [indicator_of_mem hw,indicator_of_mem (hh.mpr hw)]
    rw [indicator_of_notMem hw,indicator_of_notMem (mt hh.mp hw)]
  rw [diskMean,← integral_indicator measurableSet_ball]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg μ (fun w => G (z+w)) r (hR:=hr.le),
    integral_add_left_eq_self,smul_eq_mul,inv_mul_eq_div]
  exact congrArg (fun a => a / r^finrank ℝ V) (integral_indicator measurableSet_ball)

lemma diskMean_lim (μ : Measure V) [μ.IsAddHaarMeasure] (z : V)
    (hg : Measurable g) (hc : ContinuousAt g z) :
    Tendsto (fun r : ℝ => diskMean μ z r g) (𝓝[>] 0)
      (𝓝 (μ.real (Metric.ball (0:V) 1) * g z)) := by
  let U := Metric.ball (0:V) 1
  have hi : IntegrableOn (fun _ => ‖g z‖+1) U μ := integrableOn_const (measure_ball_lt_top ..).ne
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ w ∂μ.restrict U, ‖g (z+r • w)‖ ≤ ‖g z‖+1 := by
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
      (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖g z‖)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hr'
    have hh : 0 < r := hr
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    apply le_of_lt
    apply h
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le]
    exact ((mul_lt_iff_lt_one_right hh).mpr (mem_ball_zero_iff.mp hw)).trans hr'
  rw [← smul_eq_mul,← setIntegral_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g z‖+1)
    (Eventually.of_forall (fun r => (hg.comp (by fun_prop)).aestronglyMeasurable))
    he hi (Eventually.of_forall (fun w => ?_))
  have ht : Tendsto (fun r : ℝ => z+r • w) (𝓝[>] 0) (𝓝 z) := by
    simpa using (show Continuous (fun r : ℝ => z+r • w) by fun_prop).continuousAt
      (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  exact hc.tendsto.comp ht
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
def inverseDist (b : ℝ) (y x : V) := ‖x-y‖^(-b)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma inverseDist_nn (b : ℝ) (y x : V) : 0 ≤ inverseDist b y x :=
  Real.rpow_nonneg (norm_nonneg _) _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma inverseDist_meas (b : ℝ) (y : V) : Measurable (inverseDist b y) := by
  unfold inverseDist
  fun_prop

lemma inverseDist_inner (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (hb : b < finrank ℝ V) {v : V} (hv : ‖v‖ ≤ 2) :
    IntegrableOn (inverseDist b v) (Metric.ball 0 1) μ ∧
    (∫ w in Metric.ball (0:V) 1, inverseDist b v w ∂μ) ≤
      ∫ w in Metric.ball (0:V) 3, ‖w‖^(-b) ∂μ := by
  let F : V → ℝ := (Metric.ball (0:V) 3).indicator (fun x => ‖x‖^(-b))
  have hi : Integrable F μ := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    apply integrableOn_ball_of_norm_le_rpow hd hb (C:=1)
    · exact Eventually.of_forall fun x => by rw [one_mul,Real.norm_of_nonneg (by positivity)]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  let G := (Metric.ball (0:V) 1).indicator (inverseDist b v)
  have h₁ (w : V) : G w ≤ F (w-v) := by
    unfold G F
    by_cases hh : w ∈ Metric.ball (0:V) 1
    · rw [indicator_of_mem hh,indicator_of_mem (mem_ball_zero_iff.mpr
        ((norm_sub_le w v).trans_lt (by linarith [mem_ball_zero_iff.mp hh])))]
      exact le_rfl
    rw [indicator_of_notMem hh]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have hi' := hi.comp_sub_right v
  have hj : Integrable G μ := by
    refine hi'.mono' ((inverseDist_meas b v).indicator measurableSet_ball).aestronglyMeasurable
      (Eventually.of_forall (fun w => ?_))
    rw [Real.norm_of_nonneg (show 0 ≤ G w from indicator_nonneg (fun x _ => inverseDist_nn b v x) _)]
    exact h₁ w
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp hj,?_⟩
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  exact (integral_mono hj hi' h₁).trans_eq (integral_sub_right_eq_self F v)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma inverseDist_scaled (hr : 0 < r) (b : ℝ) (z y w : V) :
    inverseDist b y (z+r • w) =
      r^(-b)*inverseDist b (r⁻¹ • (y-z)) w := by
  have he : z+r • w-y = r • (w-r⁻¹ • (y-z)) := by
    rw [smul_sub,smul_inv_smul₀ hr.ne']
    abel
  rw [inverseDist,inverseDist,he,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _)]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma inverseDist_outer (hr : 0 < r) (hb : 0 < b) (hy : 2*r ≤ ‖z-y‖) {w : V} (hw : ‖w‖ < 1) :
    inverseDist b y (z+r • w) ≤ 2^b * inverseDist b y z := by
  have hn : 0 < ‖z-y‖ := by linarith
  have he : ‖z-y‖/2 ≤ ‖z+r • w-y‖ := by
    have hh := norm_sub_le (z+r • w-y) (r • w)
    rw [show z+r • w-y-r • w = z-y by abel,norm_smul,Real.norm_of_nonneg hr.le] at hh
    nlinarith
  unfold inverseDist
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) he (neg_nonpos.mpr hb.le)).trans_eq ?_
  rw [Real.div_rpow hn.le (by positivity),Real.rpow_neg (by positivity : (0:ℝ) ≤ 2),
    div_inv_eq_mul,mul_comm]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
lemma inverseDist_mean (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (hb : 0 < b) (hb' : b < finrank ℝ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z y : V), y ≠ z → ∀ r : ℝ, 0 < r →
      IntegrableOn (fun w => inverseDist b y (z+r • w)) (Metric.ball (0:V) 1) μ ∧
      diskMean μ z r (inverseDist b y) ≤ C * inverseDist b y z := by
  let D := ∫ w in Metric.ball (0:V) 3, ‖w‖^(-b) ∂μ
  let U := Metric.ball (0:V) 1
  have hD : 0 ≤ D := integral_nonneg (fun _ => by positivity)
  let M := μ.real U
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨max (D*2^b) (M*2^b),by positivity,fun z y hy r hr => ?_⟩
  have hz : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  rcases le_total ‖z-y‖ (2*r) with h|h
  · have hv : ‖r⁻¹ • (y-z)‖ ≤ 2 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_le_iff₀ hr,norm_sub_rev]
      exact h
    obtain ⟨hi,hh⟩ := inverseDist_inner μ hd hb' hv
    unfold diskMean
    simp_rw [inverseDist_scaled hr]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul]
    have h₁ : r^(-b) ≤ 2^b * inverseDist b y z := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ‖z-y‖/2) (by linarith : ‖z-y‖/2 ≤ r)
        (neg_nonpos.mpr hb.le)).trans_eq ?_
      rw [inverseDist,Real.div_rpow hz.le (by positivity),
        Real.rpow_neg (by positivity : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r^(-b))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (inverseDist_nn ..))
    exact (mul_le_mul_of_nonneg_right h₁ hD).trans_eq (by ring)
  have hi : IntegrableOn (fun _ => 2^b*inverseDist b y z) U μ :=
    integrableOn_const (measure_ball_lt_top ..).ne
  have he : ∀ᵐ w ∂μ.restrict U, inverseDist b y (z+r • w) ≤ 2^b * inverseDist b y z :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hw => inverseDist_outer hr hb h (mem_ball_zero_iff.mp hw)
  have hj : IntegrableOn (fun w => inverseDist b y (z+r • w)) U μ := by
    refine hi.mono' ((inverseDist_meas b y).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [he] with w hw
    rw [Real.norm_of_nonneg (inverseDist_nn ..)]
    exact hw
  refine ⟨hj,(integral_mono_ae hj hi he).trans ?_⟩
  rw [setIntegral_const,smul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (inverseDist_nn ..)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
def singularField (ν : Measure V) (b : ℝ) (x : V) := ∫ y, inverseDist b y x ∂ν

lemma singularField_swap (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (hb : 0 < b) (hb' : b < finrank ℝ V) (hn : ∀ᵐ y ∂ν, y ≠ z)
    (hi : Integrable (fun y => inverseDist b y z) ν) (hr : 0 < r) :
    IntegrableOn (fun w => singularField ν b (z+r • w)) (Metric.ball (0:V) 1) μ ∧
    Integrable (fun y => diskMean μ z r (inverseDist b y)) ν ∧
    diskMean μ z r (singularField ν b) = ∫ y, diskMean μ z r (inverseDist b y) ∂ν := by
  let F := fun y w => inverseDist b y (z+r • w)
  let π := μ.restrict (Metric.ball (0:V) 1)
  obtain ⟨C,_,hC⟩ := inverseDist_mean μ hd hb hb'
  have hf : Measurable (Function.uncurry F) := by unfold Function.uncurry F inverseDist;fun_prop
  have hj : Integrable (Function.uncurry F) (ν.prod π) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨hn.mono fun y hy => (hC z y hy r hr).1,?_⟩
    refine (hi.const_mul C).mono' (hf.aestronglyMeasurable (μ:=ν.prod π)).norm.integral_prod_right' ?_
    filter_upwards [hn] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Function.uncurry,F,Real.norm_of_nonneg (inverseDist_nn ..)]
    exact (hC z y hy r hr).2
  exact ⟨hj.integral_prod_right,hj.integral_prod_left,(integral_integral_swap hj).symm⟩

lemma singularField_lim (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (hb : 0 < b) (hb' : b < finrank ℝ V) (hn : ∀ᵐ y ∂ν, y ≠ z)
    (hi : Integrable (fun y => inverseDist b y z) ν) :
    Tendsto (fun r : ℝ => diskMean μ z r (singularField ν b)) (𝓝[>] 0)
      (𝓝 (μ.real (Metric.ball (0:V) 1) * singularField ν b z)) := by
  have hs := fun r hr => singularField_swap μ hd hb hb' hn hi (r:=r) hr
  obtain ⟨C,_,hC⟩ := inverseDist_mean μ hd hb hb'
  let M := μ.real (Metric.ball (0:V) 1)
  suffices ht : Tendsto (fun r : ℝ => ∫ y, diskMean μ z r (inverseDist b y) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ y, M*inverseDist b y z ∂ν)) by
    rw [integral_const_mul] at ht
    exact ht.congr' ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun r hr => (hs r hr).2.2.symm)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C*inverseDist b y z)
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun r hr => (hs r hr).2.1.aestronglyMeasurable)
    ?_ (hi.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [hn] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ diskMean μ z r (inverseDist b y)
      from integral_nonneg (fun _ => inverseDist_nn ..))]
    exact (hC z y hy r hr).2
  filter_upwards [hn] with y hy
  exact diskMean_lim μ z (inverseDist_meas b y)
    ((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))))
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
lemma diskMean_reg_int (μ : Measure V) [μ.IsAddHaarMeasure] (z : V)
    (hg : Measurable g) (hc : ContinuousAt g z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn (fun w => g (z+r • w)) (Metric.ball (0:V) 1) μ := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖g z‖)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hr'
  have hh : 0 < r := hr
  have hi : IntegrableOn (fun _ => ‖g z‖+1) (Metric.ball (0:V) 1) μ :=
    integrableOn_const (measure_ball_lt_top ..).ne
  refine hi.mono' (hg.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  apply le_of_lt
  apply h
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le]
  exact ((mul_lt_iff_lt_one_right hh).mpr (mem_ball_zero_iff.mp hw)).trans hr'

theorem singularField_contact (hd : 0 < finrank ℝ V) (hb : 0 < b)
    (hb' : b < finrank ℝ V) (hn : ∀ᵐ y ∂ν, y ≠ z)
    (hi : Integrable (fun y => inverseDist b y z) ν)
    (hg : Measurable g) (hc : ContinuousAt g z)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) {R : ℝ} (hR : 0 < R)
    (he : ∀ᵐ x ∂μ, x ∈ Metric.ball z R → f x = C * singularField ν b x + g x)
    (hz : C * singularField ν b z + g z ≤ 0) :
    Tendsto (fun r : ℝ => (∫ x in Metric.ball z r, f x ∂μ) / r^finrank ℝ V)
      (𝓝[>] 0) (𝓝 0) := by
  let M := μ.real (Metric.ball (0:V) 1)
  have h₁ := singularField_lim μ hd hb hb' hn hi
  have h₂ := diskMean_lim μ z hg hc
  have h₃ : Tendsto (fun r : ℝ => (∫ x in Metric.ball z r, f x ∂μ) / r^finrank ℝ V)
      (𝓝[>] 0) (𝓝 (M*(C*singularField ν b z+g z))) := by
    rw [show M*(C*singularField ν b z+g z) = C*(M*singularField ν b z)+M*g z by ring]
    refine ((h₁.const_mul C).add h₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
      diskMean_reg_int μ z hg hc] with r hr hr' hgi
    have hh : 0 < r := hr
    have hj := (singularField_swap μ hd hb hb' hn hi hh).1
    let F := fun x => C * singularField ν b x + g x
    have hu : C * diskMean μ z r (singularField ν b) + diskMean μ z r g =
        diskMean μ z r F := by
      unfold diskMean F
      rw [← integral_const_mul,integral_add (hj.const_mul C) hgi]
    rw [hu,diskMean_eq μ hh]
    apply congrArg (fun a => a / r^finrank ℝ V)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae he] with x hx h
    exact (h (Metric.ball_subset_ball (le_of_lt hr') hx)).symm
  have h₄ : 0 ≤ M*(C*singularField ν b z+g z) := by
    refine ge_of_tendsto h₃ ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hf)) (pow_nonneg (le_of_lt hr) _)
  rwa [le_antisymm (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ M from measureReal_nonneg) hz) h₄] at h₃
end
section
open MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {b r A : ℝ} {z y : V}
def cutDist (b r : ℝ) (z y : V) := (max r ‖z-y‖)^(-b)

omit [MeasurableSpace V] [BorelSpace V] in
lemma cutDist_nn (b r : ℝ) (z y : V) : 0 ≤ cutDist b r z y :=
  Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right ..)) _

omit [MeasurableSpace V] [BorelSpace V] in
lemma cutDist_cont (b : ℝ) (hr : 0 < r) (z : V) : Continuous (cutDist b r z) := by
  unfold cutDist
  exact (continuous_const.max (continuous_const.sub continuous_id).norm).rpow_const
    fun _ => Or.inl (lt_of_lt_of_le hr (le_max_left ..)).ne'

lemma cutDist_int (ν : Measure V) [IsFiniteMeasure ν] (hb : 0 < b) (hr : 0 < r) (z : V) :
    Integrable (cutDist b r z) ν := by
  refine (integrable_const (r^(-b))).mono' (cutDist_cont b hr z).aestronglyMeasurable
    (Eventually.of_forall (fun y => ?_))
  rw [Real.norm_of_nonneg (cutDist_nn ..)]
  exact Real.rpow_le_rpow_of_nonpos hr (le_max_left ..) (neg_nonpos.mpr hb.le)

lemma cutDist_atom (hb : 0 < b) (h : ∀ r : ℝ, 0 < r → (∫ y, cutDist b r z y ∂ν) ≤ A) :
    ∀ᵐ y ∂ν, y ≠ z := by
  suffices he : ν {z} = 0 by simpa [ae_iff] using he
  apply (measureReal_eq_zero_iff (measure_ne_top ν {z})).mp
  by_contra hh
  have hn : 0 < ν.real {z} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hh)
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)).eventually (eventually_gt_atTop
      (A/ν.real {z})))).exists
  have hp : 0 < r := hr
  have hi := cutDist_int ν hb hp z
  have he := (integral_mono_measure (Measure.restrict_le_self (μ:=ν) (s:={z}))
    (Eventually.of_forall (cutDist_nn b r z)) hi).trans (h r hp)
  rw [integral_singleton,smul_eq_mul,cutDist,sub_self,norm_zero,max_eq_left hp.le] at he
  exact ((div_lt_iff₀' hn).mp hr').not_ge he
end
section
open MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {b r A : ℝ} {z y : V}
lemma cutDist_remove (hb : 0 < b) (h : ∀ r : ℝ, 0 < r → (∫ y, cutDist b r z y ∂ν) ≤ A) :
    (∀ᵐ y ∂ν, y ≠ z) ∧ Integrable (fun y => inverseDist b y z) ν ∧ singularField ν b z ≤ A := by
  have hn := cutDist_atom hb h
  let R (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr (n) : 0 < R n := by unfold R; positivity
  have hr' : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n => cutDist b (R n) z
  let G := fun y => inverseDist b y z
  have hi (n) : Integrable (F n) ν := cutDist_int ν hb (hr n) z
  have hm (y : V) : Monotone (fun n => F n y) := by
    intro i j hij
    have hh : R j ≤ R i :=
      one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hij) 1)
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (hr j) (le_max_left ..))
      (max_le_max hh le_rfl) (neg_nonpos.mpr hb.le)
  have hh : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (G y)) := by
    filter_upwards [hn] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr'.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))))]
      with n hn
    exact (congrArg (fun t : ℝ => t^(-b)) (max_eq_right hn.le)).symm
  have hG : Integrable G ν := by
    have ht : Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂ν) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (G y) ∂ν)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hi n).aemeasurable.ennreal_ofReal)
        (Eventually.of_forall (fun y _ _ hij => ENNReal.ofReal_le_ofReal (hm y hij)))
        (hh.mono (fun _ hy => (ENNReal.continuous_ofReal.tendsto _).comp hy))
    refine ⟨Measurable.aestronglyMeasurable (by unfold G inverseDist;fun_prop),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun y => inverseDist_nn b y z))).mpr
        (lt_of_le_of_lt (le_of_tendsto' ht (fun n => ?_)) (ENNReal.ofReal_lt_top (r:=A)))⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (cutDist_nn b (R n) z))]
    exact ENNReal.ofReal_le_ofReal (h _ (hr n))
  refine ⟨hn,hG,?_⟩
  exact le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hi hG (Eventually.of_forall hm) hh)
    (fun n => h _ (hr n))
end
section
open MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {b r A : ℝ} {z y : V}
omit [MeasurableSpace V] [BorelSpace V] in
lemma cutDist_move (hb : 0 < b) (hr : 0 < r) (z z' y : V) :
    cutDist b r z y ≤ (1 + ‖z-z'‖/r)^b * cutDist b r z' y := by
  let K := 1 + ‖z-z'‖/r
  have hk : 0 < K := by unfold K; positivity
  have hm : max r ‖z'-y‖ ≤ K * max r ‖z-y‖ := by
    let m := max r ‖z-y‖
    have hm₁ : r ≤ m := le_max_left ..
    have hm₂ : ‖z-y‖ ≤ m := le_max_right ..
    have hm₃ : ‖z-z'‖ ≤ ‖z-z'‖/r*m := by
      exact (div_mul_cancel₀ ‖z-z'‖ hr.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hm₁ (by positivity))
    change max r ‖z'-y‖ ≤ (1+‖z-z'‖/r)*m
    rw [add_mul,one_mul]
    have ht := norm_sub_le (z-y) (z-z')
    rw [show z-y-(z-z') = z'-y by abel] at ht
    exact max_le (hm₁.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hm₃))) (ht.trans
      (add_le_add hm₂ hm₃))
  have hh := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hr (le_max_left ..))
    hm (neg_nonpos.mpr hb.le)
  rw [Real.mul_rpow hk.le (hr.le.trans (le_max_left ..)),Real.rpow_neg hk.le] at hh
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hk b)).mp hh

lemma cutDist_move_int (ν : Measure V) [IsFiniteMeasure ν] (hb : 0 < b)
    (hr : 0 < r) (z z' : V) :
    (∫ y, cutDist b r z y ∂ν) ≤ (1 + ‖z-z'‖/r)^b * ∫ y, cutDist b r z' y ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono (cutDist_int ν hb hr z) ((cutDist_int ν hb hr z').const_mul _)
    (cutDist_move hb hr z z')
end
section
open MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {b r A : ℝ} {z y : V}
variable {π : ℕ → Measure V} [∀ i, IsFiniteMeasure (π i)]
  {Z : ℕ → V} {N : ℝ → ℕ → ℝ}

omit [IsFiniteMeasure ν] in
lemma cutDist_limit (hb : 0 < b) (hz : Tendsto Z atTop (𝓝 z))
    (hN : ∀ r : ℝ, 0 < r → Tendsto (N r) atTop (𝓝 A))
    (hw : ∀ r : ℝ, 0 < r → Tendsto (fun i => ∫ y, cutDist b r z y ∂π i)
      atTop (𝓝 (∫ y, cutDist b r z y ∂ν)))
    (he : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, (∫ y, cutDist b r (Z i) y ∂π i) ≤ N r i) :
    ∀ r : ℝ, 0 < r → (∫ y, cutDist b r z y ∂ν) ≤ A := by
  intro r hr
  have h : Tendsto (fun i => 1 + ‖z-Z i‖/r) atTop (𝓝 1) := by
    simpa using (((hz.const_sub z).norm).div_const r).const_add 1
  have h' := (h.rpow_const (p:=b) (Or.inl one_ne_zero)).mul (hN r hr)
  rw [Real.one_rpow,one_mul] at h'
  refine le_of_tendsto_of_tendsto (hw r hr) h' ?_
  filter_upwards [he r hr] with i hi
  exact (cutDist_move_int (π i) hb hr z (Z i)).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
end
section
open MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {b r A : ℝ} {z y : V}
lemma cutDist_weak {π : ℕ → FiniteMeasure V} {η : FiniteMeasure V}
    (hπ : Tendsto π atTop (𝓝 η)) (hb : 0 < b) (hr : 0 < r) (z : V) :
    Tendsto (fun i => ∫ y, cutDist b r z y ∂(π i : Measure V)) atTop
      (𝓝 (∫ y, cutDist b r z y ∂(η : Measure V))) := by
  let F : C(V,ℝ) := ⟨_,cutDist_cont b hr z⟩
  have hh (x : V) : F x ∈ Icc (0:ℝ) (r^(-b)) :=
    ⟨cutDist_nn ..,Real.rpow_le_rpow_of_nonpos hr (le_max_left ..) (neg_nonpos.mpr hb.le)⟩
  have hd (x y) : dist (F x) (F y) ≤ r^(-b) := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hh x).1,(hh x).2,(hh y).1,(hh y).2]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hπ
    (BoundedContinuousFunction.mkOfBound F _ hd)
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
theorem contact_along_nodes (hd : 0 < finrank ℝ V) (hb : 0 < b)
    (hb' : b < finrank ℝ V) {η : FiniteMeasure V} {π : ℕ → FiniteMeasure V}
    {Z : ℕ → V} {E : ℝ → ℕ → ℝ} {G : ℕ → ℝ}
    (hπ : Tendsto π atTop (𝓝 η)) (hz : Tendsto Z atTop (𝓝 z))
    (hG : Tendsto G atTop (𝓝 (g z))) (hE : ∀ r : ℝ, 0 < r → Tendsto (E r) atTop (𝓝 0))
    (hC : 0 < C) (hg : Measurable g) (hc : ContinuousAt g z)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) {R : ℝ} (hR : 0 < R)
    (he : ∀ᵐ x ∂μ, x ∈ Metric.ball z R → f x = C * singularField (η : Measure V) b x + g x)
    (hu : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      C*(∫ y, cutDist b r (Z i) y ∂(π i : Measure V)) + G i ≤ E r i) :
    Tendsto (fun r : ℝ => (∫ x in Metric.ball z r, f x ∂μ) / r^finrank ℝ V)
      (𝓝[>] 0) (𝓝 0) := by
  let N := fun r i => (E r i - G i)/C
  have hN (r) (hr : 0 < r) : Tendsto (N r) atTop (𝓝 ((0-g z)/C)) :=
    ((hE r hr).sub hG).div_const _
  have h : ∀ r : ℝ, 0 < r → (∫ y, cutDist b r z y ∂(η : Measure V)) ≤ (0-g z)/C := by
    refine cutDist_limit (π:=fun i => (π i : Measure V)) hb hz hN
      (fun r hr => cutDist_weak hπ hb hr z) (fun r hr => ?_)
    filter_upwards [hu r hr] with i hi
    exact (le_div_iff₀' hC).mpr (le_sub_iff_add_le.mpr hi)
  obtain ⟨hn,hi,hl⟩ := cutDist_remove hb h
  exact singularField_contact hd hb hb' hn hi hg hc hf hR he
    (le_sub_iff_add_le.mp ((le_div_iff₀' hC).mp hl))
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
variable {b r : ℝ} {z y : V} {ν : Measure V} [SFinite ν]
def NodeContact (μ : Measure V) (b : ℝ) (f : V → ℝ) (z : V) :=
  ∃ (η : FiniteMeasure V) (π : ℕ → FiniteMeasure V) (Z : ℕ → V) (E : ℝ → ℕ → ℝ)
    (G : ℕ → ℝ) (g : V → ℝ) (R C : ℝ),
    Tendsto π atTop (𝓝 η) ∧ Tendsto Z atTop (𝓝 z) ∧ Tendsto G atTop (𝓝 (g z)) ∧
    (∀ r : ℝ, 0 < r → Tendsto (E r) atTop (𝓝 0)) ∧ 0 < C ∧ Measurable g ∧
    ContinuousAt g z ∧ 0 < R ∧
    (∀ᵐ x ∂μ, x ∈ Metric.ball z R → f x = C * singularField (η : Measure V) b x + g x) ∧
    (∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      C*(∫ y, cutDist b r (Z i) y ∂(π i : Measure V)) + G i ≤ E r i)

lemma NodeContact.contact (hc : NodeContact μ b f z)
    (hd : 0 < finrank ℝ V) (hb : 0 < b) (hb' : b < finrank ℝ V)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Tendsto (fun r : ℝ => (∫ x in Metric.ball z r, f x ∂μ) / r^finrank ℝ V)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hc
  exact contact_along_nodes hd hb hb' h₁ h₂ h₃ h₄ h₅ h₆ h₇ hf h₈ h₉ h₁₀

omit [SFinite ν] in
theorem FlatContact.node_rigidity [IsLocallyFiniteMeasure ν] {J : ℝ}
    (he : FlatContact ν τ L ρ f)
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hL : 0 < L) (hρ : 0 < ρ)
    (hb : 0 < b) (hb' : b < finrank ℝ V)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : ∀ x, f x ≤ A)
    (hν : ∀ x, ν.real (Metric.ball x 1) ≤ J)
    (hn : ∀ᵐ z ∂ν, NodeContact volume b f z) :
    (∀ᵐ x ∂volume, f x = 0) ∧ ν = ENNReal.ofReal ρ • volume :=
  he.rigidity hd ht hL hρ hf hp ha hν
    (hn.mono (fun _ hc => hc.contact hd hb hb' (Eventually.of_forall hp)))
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped FourierTransform SchwartzMap
open Laplacian
variable {v : V → ℝ}
def minusLap (u : V → ℝ) := -(Δ u)

omit [MeasurableSpace V] [BorelSpace V] in
lemma minusLap_smooth (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (minusLap g) := by
  let F := hc.toSchwartzMap hg
  have he : minusLap g = fun x => -((Δ F) x) := by
    ext x
    rw [SchwartzMap.laplacian_apply]
    rfl
  rw [he]
  exact (Δ F).smooth'.neg

omit [MeasurableSpace V] [BorelSpace V] in
lemma minusLap_compact (hc : HasCompactSupport g) :
    HasCompactSupport (minusLap g) := by
  apply (hc.iteratedFDeriv (𝕜:=ℝ) 2).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  rw [Function.mem_support]
  intro h
  apply hx
  simp [minusLap,InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,h]

omit [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma wIter_compact (h : V) (m : ℕ) (hc : HasCompactSupport g) :
    HasCompactSupport (wIter 1 h m g) := by
  induction m with
  | zero => exact hc
  | succ n ih =>
    have hs := ih.comp_homeomorph (Homeomorph.addLeft h)
    have he : wIter 1 h (n+1) g = wIter 1 h n g ∘ Homeomorph.addLeft h - wIter 1 h n g :=
      funext (fun _ => one_mul _)
    rw [he]
    exact hs.sub ih

omit [MeasurableSpace V] [BorelSpace V] in
lemma minusLap_step (h : V) (hg : ContDiff ℝ ∞ g) :
    minusLap (wStep 1 h g) = wStep 1 h (minusLap g) := by
  have hh : ContDiff ℝ ∞ (fun x => g (h+x)) := hg.comp (contDiff_const.add contDiff_id)
  have he : wStep 1 h g = (fun x => g (h+x))-g := funext (fun _ => one_mul _)
  have ht : Δ (fun x => g (h+x)) = fun x => Δ g (h+x) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_left]
  rw [he]
  ext x
  rw [minusLap,Pi.neg_apply,((hh.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (x:=x)).laplacian_sub
    (hg.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt,ht]
  simp only [wStep,one_mul,minusLap,Pi.neg_apply]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma minusLap_iter (h : V) (m : ℕ) (hg : ContDiff ℝ ∞ g) :
    minusLap (wIter 1 h m g) = wIter 1 h m (minusLap g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change minusLap (wStep 1 h (wIter 1 h m g)) = _
    rw [minusLap_step h (iter_one_smooth hg h m),ih]
    rfl
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped FourierTransform SchwartzMap
open Laplacian
variable {v : V → ℝ}
lemma schwartz_lap_neg (F : 𝓢(V,ℂ)) (ξ : V) :
    (𝓕 (-(Δ F))) ξ = (((2*Real.pi*‖ξ‖)^2 : ℝ) : ℂ) * (𝓕 F) ξ := by
  have hh : (fun x : V => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM,SchwartzMap.fourierMultiplierCLM_apply,
    ← neg_smul,neg_neg,FourierTransform.fourier_smul,FourierTransform.fourier_fourierInv_eq,
    _root_.smul_apply,SchwartzMap.smulLeftCLM_apply_apply hh]
  rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← mul_pow]

lemma minusLap_fourier (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (ξ : V) :
    𝓕 (fun x => (minusLap g x : ℂ)) ξ =
      (((2*Real.pi*‖ξ‖)^2 : ℝ) : ℂ) * 𝓕 (fun x => (g x : ℂ)) ξ := by
  have hc' : HasCompactSupport (fun x => (g x : ℂ)) := HasCompactSupport.comp_left hc Complex.ofReal_zero
  have hg' : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  let F : 𝓢(V,ℂ) := hc'.toSchwartzMap hg'
  have he : (fun x => (minusLap g x : ℂ)) = ((-(Δ F) : 𝓢(V,ℂ)) : V → ℂ) := by
    ext x : 1
    change (minusLap g x : ℂ) = -((Δ F) x)
    rw [SchwartzMap.laplacian_apply,minusLap,Pi.neg_apply,Complex.ofReal_neg]
    have hh : ContDiffAt ℝ 2 g x := (hg.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    exact congrArg Neg.neg (hh.laplacian_CLM_comp_left (l:=Complex.ofRealCLM)).symm
  rw [he]
  exact schwartz_lap_neg F ξ

lemma flatLap_next (ht : 0 < τ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    flatLap (τ+1) g = flatLap τ (minusLap g) := by
  have he : flatSpectrum (τ+1) g = flatSpectrum τ (minusLap g) := by
    ext ξ : 1
    rw [flatSpectrum,flatSpectrum,minusLap_fourier hg hc,← mul_assoc,← Complex.ofReal_mul,
      show 2*(τ+1) = 2*τ+2 by ring,Real.rpow_add_of_nonneg (by positivity) (by positivity)
        (by positivity),Real.rpow_two]
  unfold flatLap
  rw [he]
end
section
open MeasureTheory Module
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {w u f g : V → ℝ} {m : ℕ} {ρ τ A B C D L : ℝ}
open scoped FourierTransform SchwartzMap
open Laplacian
variable {v : V → ℝ}
lemma fracDiff_pair_smooth (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < finrank ℝ V)
    (ht : 0 < τ) (hm : τ < m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A) :
    (∫ y, f y*fracDiff μ (finrank ℝ V) m τ g y ∂μ) =
    ∫ h, fracRow (finrank ℝ V) τ h * (∫ y, f y*centeredDiff h m g y ∂μ) ∂μ := by
  have he := fracDiff_smoothAt (μ:=μ) hd ht hm hg hc hf ha 0
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have hz : kernelShift g 0 = g := by ext; simp [kernelShift]
  rw [hz] at he
  refine he.symm.trans ?_
  unfold fracDiff
  simp_rw [centeredDiff_smoothAt hi hf ha,hz]

end

section PaperWeightSection
open Set Filter MeasureTheory Module
open scoped Topology ContDiff RealInnerProductSpace ENNReal
namespace PaperWeight
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h x : V} {a b r s t A B K δ τ : ℝ} {d j k m : ℕ} {w f g u : V → ℝ}
set_option maxHeartbeats 650000

section Paper_Step


def weight (a : ℝ) (x : V) := weightBase x ^ (-a)
def slope (h x : V) := ‖h‖⁻¹ * ⟪h,x⟫

theorem positive (a : ℝ) (x : V) : 0 < weight a x :=
  Real.rpow_pos_of_pos (weightBase_scale.1 _) _

theorem scale (ha : 0 ≤ a) : StepScale (weight (V:=V) a) := by
  obtain ⟨_,A,hA,hh⟩ := (weightBase_scale (V:=V)).inv
  refine ⟨positive a,A^a,by positivity,fun h h₀ x => ?_⟩
  have hi := Real.rpow_le_rpow ((weightBase_scale.inv.1 _).le) (hh h h₀ x) ha
  rw [Real.mul_rpow hA.le (weightBase_scale.inv.1 _).le] at hi
  simpa only [Pi.inv_apply, Real.inv_rpow (weightBase_scale.1 _).le,
    weight,Real.rpow_neg (weightBase_scale.1 _).le] using hi

theorem slope_step (h : V) :
    wStep ‖h‖⁻¹ h (slope h) = fun _ => ‖h‖⁻¹*(‖h‖⁻¹*‖h‖^2) := by
  funext x
  rw [wStep,slope,slope,inner_add_right,real_inner_self_eq_norm_sq]
  ring

theorem slope_family (m : ℕ) :
    StepFamily (weightBase (V:=V)) slope m := by
  refine ⟨1,one_pos,fun h _ j _ x => ?_⟩
  rw [one_mul]
  match j with
  | 0 =>
    change |slope h x| ≤ _
    rw [slope,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖h‖⁻¹)]
    by_cases hh : ‖h‖ = 0
    · rw [hh,inv_zero,zero_mul]
      exact (weightBase_scale.1 _).le
    have h₀ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
    rw [inv_mul_le_iff₀ h₀]
    exact (abs_real_inner_le_norm h x).trans (mul_le_mul_of_nonneg_left
      (by unfold weightBase;nlinarith [sq_nonneg (‖x‖-1)]) h₀.le)
  | 1 =>
    change |wStep _ _ (slope h) x| ≤ _
    rw [slope_step]
    by_cases hh : ‖h‖ = 0
    · rw [hh,inv_zero,zero_mul,abs_zero]
      exact (weightBase_scale.1 _).le
    rw [show ‖h‖⁻¹*(‖h‖⁻¹*‖h‖^2) = 1 by field_simp,abs_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | j + 2 =>
    rw [← wIter_step,slope_step,wIter_const,Pi.zero_apply,abs_zero]
    exact (weightBase_scale.1 _).le

end Paper_Step

section Paper_Power


theorem weight_deriv (a : ℝ) (h : V) (t : ℝ) (x : V) :
    HasDerivAt (fun s : ℝ => weight a (s • h + x))
      (‖h‖ * (-2*a) * ((slope h * (weightBase (V:=V))⁻¹ * weight a : V → ℝ) (t • h + x))) t := by
  have h₁ : HasDerivAt (fun s : ℝ => s • h + x) h t := by
    simpa using (((hasDerivAt_id' t).smul_const h).add_const x)
  have hp : 0 < 1 + ‖t • h + x‖ ^ 2 := by positivity
  have h₂ := (h₁.norm_sq.const_add (1:ℝ)).rpow_const (p:=-a) (Or.inl hp.ne')
  unfold weight weightBase
  simp only [Pi.mul_apply,Pi.inv_apply,slope]
  convert h₂ using 1
  rw [Real.rpow_sub_one hp.ne',real_inner_comm (t • h + x) h]
  by_cases hh : h = 0
  · simp [hh]
  have := norm_ne_zero_iff.mpr hh
  field_simp

end Paper_Power

section Paper_Velocity


theorem iter_velocity (c : ℝ)
    (hg : ∀ t : ℝ, ∀ x, HasDerivAt (fun s : ℝ => f (s • h + x))
      (c * g (t • h + x)) t) (r : ℝ) (m : ℕ) (t : ℝ) (x : V) :
    HasDerivAt (fun s : ℝ => wIter r h m f (s • h + x))
      (c * wIter r h m g (t • h + x)) t := by
  induction m generalizing x with
  | zero => exact hg t x
  | succ m ih =>
    have he (s : ℝ) : h + (s • h + x) = s • h + (h+x) := by abel
    simp only [wIter,wStep,he]
    convert ((ih (h+x)).sub (ih x)).const_mul r using 1 <;> try rfl
    ring

theorem next_derivative (hw : StepScale w) (hf : StepFamily w (fun _ => f) 0)
    {g : V → V → ℝ} (c : ℝ) (hg : StepFamily w g m)
    (hd : ∀ (h : V) (t : ℝ) x, HasDerivAt (fun s : ℝ => f (s • h + x))
      (‖h‖ * c * g h (t • h + x)) t) :
    StepFamily w (fun _ => f) (m+1) := by
  apply StepFamily.next hw hf
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨hp,B,hB,hb⟩ := hw
  refine ⟨(|c|+1)*A*B,by positivity,fun h hh j hj x => ?_⟩
  rw [wIter_step]
  change |‖h‖⁻¹*(wIter ‖h‖⁻¹ h j f (h+x)-wIter ‖h‖⁻¹ h j f x)| ≤ _
  by_cases hh' : ‖h‖ = 0
  · rw [hh',inv_zero,zero_mul,abs_zero]
    have := hp x
    positivity
  have h₀ := iter_velocity (‖h‖ * c) (hd h) ‖h‖⁻¹ j
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => wIter ‖h‖⁻¹ h j f (s • h + x))
    (fun t => ‖h‖ * c * wIter ‖h‖⁻¹ h j (g h) (t • h + x)) zero_lt_one
    (fun t _ => (h₀ t x).continuousAt.continuousWithinAt) (fun t _ => h₀ t x)
  simp only [one_smul,zero_smul,zero_add,sub_zero,div_one] at he
  rw [← he,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hh',one_mul,abs_mul]
  have ht' : ‖t • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_one₀ ht.2.le (norm_nonneg _) hh
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (ha h hh _ hj _)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ ht' _) hA.le)
    (by positivity)

end Paper_Velocity

section Paper_Regular


theorem regular (ha : 0 ≤ a) : StepRegular (weight (V:=V) a) := by
  have hw := scale (V:=V) ha
  have hf : StepFamily (weight (V:=V) a) (fun _ => weight a) 0 := by
    refine ⟨1,one_pos,fun h _ j hj x => ?_⟩
    obtain rfl : j = 0 := by omega
    change |weight a x| ≤ 1 * weight a x
    rw [abs_of_pos (positive _ _),one_mul]
  refine ⟨hw,fun m => ?_⟩
  induction m with
  | zero => exact hf
  | succ m ih =>
    have he : (weightBase (V:=V)) * weightBase⁻¹ * weight a = weight a := by
      funext x
      simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_cancel₀ (weightBase_scale.1 _).ne',one_mul]
    have h₀ := (slope_family (V:=V) m).product (weightBase_regular.inv.2 m)
      weightBase_scale weightBase_scale.inv
    have hh := h₀.product ih (weightBase_scale.mul weightBase_scale.inv) hw
    rw [he] at hh
    exact next_derivative hw hf (-2*a) hh (weight_deriv a)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem weight_int (μ : Measure V) [μ.IsAddHaarMeasure] (ha : finrank ℝ V < 2*a) :
    Integrable (weight (V:=V) a) μ := by
  unfold weight weightBase
  simpa only [show -(2*a)/2 = -a by ring] using
    (integrable_rpow_neg_one_add_norm_sq (μ:=μ) ha)

end Paper_Regular

section Paper_Energy


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem energy_large (hw : Integrable (weight (V:=V) a) μ) (hu : SignalBound u)
    (m : ℕ) (h : V) :
    -(stepMass μ (weight a) u + stepMass μ (weight a) (centeredDiff h m u)) ≤
      ∫ x, weight a x * u x * centeredDiff h m u x ∂μ := by
  have hi := hu.sqr.weighted hw
  have hj := ((hu.iter 1 h m).iter 1 (-h) m).sqr.weighted hw
  unfold stepMass
  erw [← integral_add hi hj,← integral_neg]
  refine integral_mono (hi.add hj).neg (centeredDiff_pair hw hu _ _) (fun x => ?_)
  change -(weight a x * u x^2 + weight a x * centeredDiff h m u x ^ 2) ≤ _
  rw [← mul_add,← mul_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u x + centeredDiff h m u x)])
    (positive a x).le

theorem energy_all (ha : 0 ≤ a) (hw : Integrable (weight (V:=V) a) μ)
    (d m : ℕ) (τ : ℝ) :
    ∃ C > (0:ℝ), ∀ u, SignalBound u → ∀ h : V, h ≠ 0 →
    -(fracBound d m τ h * (C * stepMass μ (weight a) u) +
      fracBound d m τ h * stepMass μ (weight a) (centeredDiff h m u)) ≤
      fracRow d τ h * (∫ x, weight a x * u x * centeredDiff h m u x ∂μ) := by
  obtain ⟨C,hC,h⟩ := step_regular_lower hw (regular ha) m
  refine ⟨C+1,by positivity,fun u hu v hv => ?_⟩
  have h₀ := stepMass_nn (μ:=μ) (fun x => (positive a x).le) u
  have h₁ := fracBound_nn d m τ v
  have h₂ := fracRow_nn d τ v
  rcases le_total ‖v‖ 1 with hl|hl
  · have hg := mul_le_mul_of_nonneg_left (h v (norm_pos_iff.mpr hv) hl u hu) h₂
    have hj := stepMass_nn (μ:=μ) (fun x => (positive a x).le) (centeredDiff v m u)
    have hi := mul_nonneg h₁ (add_nonneg h₀ hj)
    simp only [fracBound,fracCap,min_eq_left hl] at hi ⊢
    linarith only [hg,hi]
  have hg := mul_le_mul_of_nonneg_left (energy_large hw hu m v) h₂
  simp only [fracBound,fracCap,min_eq_right hl,one_pow,mul_one]
  linarith only [hg,mul_nonneg h₂ (mul_nonneg hC.le h₀)]

end Paper_Energy

section Paper_Ratio


theorem small (ha : 0 ≤ a) (x : V) : weight a x ≤ 1 := by
  unfold weight weightBase
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)

theorem ratio (ha : 0 ≤ a) (hK : 0 < K) (hr : 0 < r)
    (hx : weightBase x ≤ K*r) :
    r^(-a) ≤ K^a * weight a x := by
  rw [weight,Real.rpow_neg hr.le,Real.rpow_neg (weightBase_scale.1 x).le,
    ← div_eq_mul_inv,le_div_iff₀ (by exact Real.rpow_pos_of_pos (weightBase_scale.1 x) _),
    inv_mul_eq_div,div_le_iff₀ (by positivity),← Real.mul_rpow hK.le hr.le]
  exact Real.rpow_le_rpow (weightBase_scale.1 x).le hx ha

theorem displacement (ha : 0 ≤ a) (hp : 2*a ≤ (d:ℝ)+2*τ)
    (m : ℕ) (r : ℝ) (h x : V) :
    let C := (4+4*r^2)^a
    fracBound d m τ h * weight a (r • h+x) ≤
      C * weight a x * (fracBound d m τ h + weight a (r • h+x)) := by
  intro C
  let K := 4+4*r^2
  let y := r • h+x
  have hK : 0 < K := by unfold K;positivity
  have hC : 0 < C := Real.rpow_pos_of_pos hK _
  have h₀ := fracBound_nn d m τ h
  have hx := positive a x
  have hy := positive a y
  have hh : ‖x‖ ≤ |r| * ‖h‖ + ‖y‖ := by
    have hb := norm_sub_le y (r • h)
    rwa [show y - r • h = x by unfold y;abel,norm_smul,Real.norm_eq_abs,add_comm] at hb
  by_cases h₁ : ‖x‖ ≤ 2 * ‖y‖ ∨ ‖h‖ ≤ 1
  · have he : weightBase x ≤ K * weightBase y := by
      have hlo : 1+‖x‖^2 ≤ K + 4*‖y‖^2 := by
        unfold K
        rcases h₁ with h₁|h₁
        · nlinarith [pow_le_pow_left₀ (norm_nonneg x) h₁ 2,sq_nonneg r]
        have h₂ := hh.trans (add_le_add_left
          (mul_le_of_le_one_right (abs_nonneg r) h₁) _)
        nlinarith [pow_le_pow_left₀ (norm_nonneg x) h₂ 2,sq_nonneg (|r|-‖y‖),sq_abs r]
      unfold weightBase K at *
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖y‖)]
    have h₂ := ratio ha hK (weightBase_scale.1 y) he
    rw [mul_comm (fracBound ..)]
    exact mul_le_mul h₂ (le_add_of_nonneg_right hy.le) h₀ (mul_pos hC hx).le
  push Not at h₁
  have he : weightBase x ≤ K*‖h‖^2 := by
    have h₂ : ‖x‖ ≤ 2*(|r| *‖h‖) := by linarith [h₁.1]
    unfold weightBase K
    have h₃ := pow_le_pow_left₀ (norm_nonneg x) h₂ 2
    rw [mul_pow,mul_pow,sq_abs] at h₃
    nlinarith [h₁.2]
  have hhr := zero_lt_one.trans h₁.2
  have h₂ : fracBound d m τ h ≤ (‖h‖^2)^(-a) := by
    rw [fracBound,fracCap,min_eq_right h₁.2.le,one_pow,mul_one,fracRow,
      ← Real.rpow_natCast_mul hhr.le]
    apply Real.rpow_le_rpow_of_exponent_le h₁.2.le
    push_cast
    linarith
  exact mul_le_mul (h₂.trans (ratio ha hK (by positivity) he))
    (le_add_of_nonneg_left h₀) hy.le (mul_pos hC hx).le

end Paper_Ratio

section Paper_Row


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem row (ha : 0 ≤ a) (hp : 2*a ≤ (d:ℝ)+2*τ)
    (hk : Integrable (fracBound (E:=V) d m τ) μ)
    (hw : Integrable (weight (V:=V) a) μ) (r : ℝ) :
    ∃ C > (0:ℝ), ∀ x, (∫ h, fracBound d m τ h * weight a (r • h + x) ∂μ) ≤
      C * weight a x := by
  let k := fracBound (E:=V) d m τ
  let w := weight (V:=V) a
  have hk₀ : 0 ≤ ∫ h, k h ∂μ := integral_nonneg fun _ => fracBound_nn ..
  by_cases hr : r = 0
  · refine ⟨(∫ h, k h ∂μ)+1,by positivity,fun x => ?_⟩
    rw [hr]
    simp only [zero_smul,zero_add,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (positive a _).le
  let D := (4+4*r^2)^a
  let H := |(r^finrank ℝ V)⁻¹| * (∫ x, w x ∂μ)
  have hw₀ : 0 ≤ ∫ x, w x ∂μ := integral_nonneg fun x => (positive a x).le
  have hH : 0 ≤ H := by unfold H;positivity
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D*((∫ h, k h ∂μ)+H)+1,by positivity,fun x => ?_⟩
  have hu : Integrable (fun h : V => w (r • h+x)) μ :=
    (hw.comp_add_right x).comp_smul hr
  have he : (∫ h : V, w (r • h+x) ∂μ) = H := by
    rw [Measure.integral_comp_smul μ (fun y => w (y+x)) r,
      integral_add_right_eq_self (fun y => w y),smul_eq_mul]
  have hf := (hk.add hu).const_mul (D * w x)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun h =>
      mul_nonneg (fracBound_nn ..) (positive a _).le) hf
      (Eventually.of_forall fun h => displacement ha hp m r h x)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add hk hu,he]
  have hx := positive a x
  change D * weight a x * ((∫ h, k h ∂μ)+H) ≤ _
  linarith

end Paper_Row

section Paper_Schur


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem row_joint
    (hk : Integrable (fracBound (E:=V) d m τ) μ)
    (hw : Integrable (weight (V:=V) a) μ)
    (hu : SignalBound u) (r : ℝ) :
    Integrable (fun z : V × V => fracBound d m τ z.1 *
      weight a (r • z.1 + z.2) * u z.2^2) (μ.prod μ) := by
  let k := fracBound (E:=V) d m τ
  let w := weight (V:=V) a
  have h₀ : Integrable (fun z : V × V => k z.1 * w (r • z.1 + z.2)) (μ.prod μ) := by
    have hc : Continuous w := by
      unfold w weight weightBase
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun x => Or.inl (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity))
    have hc' : Continuous (fun z : V × V => w (r • z.1 + z.2)) :=
      hc.comp ((continuous_const.smul continuous_fst).add continuous_snd)
    refine (integrable_prod_iff (hk.aestronglyMeasurable.comp_fst.mul
      hc'.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun h =>
      (hw.comp_add_left (r • h)).const_mul (k h),?_⟩
    have he (h : V) : (∫ x, ‖k h * w (r • h+x)‖ ∂μ) =
        k h * (∫ x, w x ∂μ) := by
      have hw' (x : V) : ‖w x‖ = w x := Real.norm_of_nonneg (positive a x).le
      simp only [norm_mul,Real.norm_of_nonneg (show 0 ≤ k h from fracBound_nn ..),
        hw',
        integral_const_mul]
      rw [integral_add_left_eq_self (fun x => w x)]
    change Integrable (fun h : V => ∫ x, ‖k h * w (r • h+x)‖ ∂μ) μ
    simp_rw [he]
    exact hk.mul_const _
  obtain ⟨hc,A,hu'⟩ := hu.sqr
  exact h₀.mul_bdd (hc.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hu' z.2)

end Paper_Schur

section Paper_Shift


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem shift_mass (ha : 0 ≤ a) (hp : 2*a ≤ (d:ℝ)+2*τ)
    (hk : Integrable (fracBound (E:=V) d m τ) μ)
    (hw : Integrable (weight (V:=V) a) μ) (r : ℝ) :
    ∃ C > (0:ℝ), ∀ u, SignalBound u →
      (∫ h, fracBound d m τ h * stepMass μ (weight a) (fun x => u (r • h+x)) ∂μ) ≤
        C * stepMass μ (weight a) u := by
  obtain ⟨C,hC,h⟩ := row ha hp hk hw (-r)
  refine ⟨C,hC,fun u hu => ?_⟩
  let k := fracBound (E:=V) d m τ
  let w := weight (V:=V) a
  let F := fun (v x : V) => k v * w ((-r) • v+x) * u x^2
  have hj : Integrable (Function.uncurry F) (μ.prod μ) := row_joint hk hw hu _
  have he (v : V) : k v * stepMass μ w (fun x => u (r • v+x)) =
      ∫ x, F v x ∂μ := by
    rw [← integral_add_left_eq_self (F v) (r • v)]
    simp only [F,stepMass,neg_smul,neg_add_cancel_left,mul_assoc,integral_const_mul]
  change (∫ v, k v * stepMass μ w (fun x => u (r • v+x)) ∂μ) ≤ C * stepMass μ w u
  simp_rw [he]
  rw [integral_integral_swap hj,stepMass,← integral_const_mul]
  refine integral_mono hj.integral_prod_right ((hu.sqr.weighted hw).const_mul C) (fun x => ?_)
  change (∫ v, k v * w ((-r) • v+x) * u x^2 ∂μ) ≤ C * (w x * u x^2)
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

end Paper_Shift

section Paper_Jump


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

def jump (u : V → ℝ) (j : ℕ) (r : ℝ) (h x : V) :=
  centeredDiff h j u (r • h+x)

theorem jump_signal (hu : SignalBound u) (j : ℕ) (r : ℝ) (h : V) :
    SignalBound (jump u j r h) :=
  (((hu.iter 1 h j).iter 1 (-h) j).shift _)

theorem jump_int (hk : Integrable (fracBound (E:=V) d m τ) μ)
    (hw : Integrable w μ) (hu : SignalBound u) (j : ℕ) (r : ℝ) :
    Integrable (fun h => fracBound d m τ h * stepMass μ w (jump u j r h)) μ := by
  have hc : Continuous (fun z : V × V => jump u j r z.1 z.2) :=
    (centeredDiff_joint hu.1 j).comp (continuous_fst.prodMk
      ((continuous_const.smul continuous_fst).add continuous_snd))
  let F := fun z : V × V => fracBound d m τ z.1 * (w z.2 * jump u j r z.1 z.2^2)
  have hi : Integrable F (μ.prod μ) := by
    obtain ⟨_,A,hA⟩ := hu
    refine ((hk.norm.mul_prod hw.norm).mul_const ((2^(2*j)*A)^2)).mono'
      (hk.aestronglyMeasurable.comp_fst.mul (hw.aestronglyMeasurable.comp_snd.mul
        (hc.pow 2).aestronglyMeasurable)) ?_
    refine Eventually.of_forall fun z => ?_
    simp only [F,norm_mul,norm_pow]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (centeredDiff_large hA _ _ _) _) (by positivity)
  simpa only [F,integral_const_mul,stepMass] using hi.integral_prod_left

end Paper_Jump

section Paper_JumpBound


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem jump_one (hw : Integrable (weight (V:=V) a) μ)
    (hu : SignalBound u) (j : ℕ) (r : ℝ) (h : V) :
    stepMass μ (weight a) (jump u (j+1) r h) ≤
      12 * (stepMass μ (weight a) (jump u j r h) +
        stepMass μ (weight a) (jump u j (r+1) h) +
        stepMass μ (weight a) (jump u j (r-1) h)) := by
  have hi (j t) := (jump_signal hu j t h).sqr.weighted hw
  unfold stepMass
  erw [← integral_add (hi j r) (hi j (r+1)),
    ← integral_add ((hi j r).add (hi j (r+1))) (hi j (r-1)),← integral_const_mul]
  refine integral_mono (hi (j+1) r)
    ((((hi j r).add (hi j (r+1))).add (hi j (r-1))).const_mul _) (fun x => ?_)
  simp only [Pi.add_apply,jump,centeredDiff_succ,add_smul,sub_smul,one_smul,
    show r • h + h + x = h + (r • h+x) by abel,
    show r • h - h + x = -h + (r • h+x) by abel,← mul_add]
  rw [mul_left_comm (12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (positive a x).le
  generalize centeredDiff h j u (r • h+x) = a'
  generalize centeredDiff h j u (h+(r • h+x)) = b'
  generalize centeredDiff h j u (-h+(r • h+x)) = c'
  nlinarith [sq_nonneg (2*a'+b'),sq_nonneg (2*a'+c'),sq_nonneg (b'-c')]

theorem jump_bound (ha : 0 ≤ a) (hp : 2*a ≤ (d:ℝ)+2*τ)
    (hk : Integrable (fracBound (E:=V) d m τ) μ)
    (hw : Integrable (weight (V:=V) a) μ) (j : ℕ) (r : ℝ) :
    ∃ C > (0:ℝ), ∀ u, SignalBound u →
      (∫ h, fracBound d m τ h * stepMass μ (weight a) (jump u j r h) ∂μ) ≤
        C * stepMass μ (weight a) u := by
  induction j generalizing r with
  | zero => exact shift_mass ha hp hk hw r
  | succ j ih =>
    obtain ⟨C,hC,h₁⟩ := ih r
    obtain ⟨D,hD,h₂⟩ := ih (r+1)
    obtain ⟨E,hE,h₃⟩ := ih (r-1)
    refine ⟨12*(C+D+E),by positivity,fun u hu => ?_⟩
    have hi := jump_int hk hw hu
    have hj := (((hi j r).add (hi j (r+1))).add (hi j (r-1))).const_mul 12
    refine (integral_mono (hi (j+1) r) hj (fun h => ?_)).trans ?_
    · simp only [Pi.add_apply,← mul_add]
      rw [mul_left_comm (12:ℝ)]
      exact mul_le_mul_of_nonneg_left (jump_one hw hu j r h) (fracBound_nn ..)
    erw [integral_const_mul,integral_add ((hi j r).add (hi j (r+1))) (hi j (r-1)),
      integral_add (hi j r) (hi j (r+1))]
    linarith only [h₁ u hu,h₂ u hu,h₃ u hu]

end Paper_JumpBound

section Paper_Unit


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem unit (μ : Measure V) [μ.IsAddHaarMeasure]
    (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (ha : finrank ℝ V < 2*a) (hp : 2*a ≤ finrank ℝ V + 2*τ) :
    ∃ C > (0:ℝ), ∀ u : V → ℝ, SignalBound u → ∀ B : ℝ,
      (∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) →
      -C * stepMass μ (weight a) u ≤
        ∫ x, weight a x * u x * fracDiff μ (finrank ℝ V) m τ u x ∂μ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  let d := finrank ℝ V
  have ha₀ : 0 ≤ a := by linarith [Nat.cast_nonneg (α:=ℝ) (finrank ℝ V)]
  have hw := weight_int μ ha
  have hk := fracBound_int μ hd ht hm
  obtain ⟨C,hC,hc⟩ := energy_all ha₀ hw d m τ
  obtain ⟨D,hD,hj⟩ := jump_bound ha₀ hp hk hw m 0
  let J := ∫ h : V, fracBound d m τ h ∂μ
  have hJ : 0 ≤ J := integral_nonneg fun _ => fracBound_nn ..
  refine ⟨J*C+D,by positivity,fun u hu B hb => ?_⟩
  obtain ⟨hi,_,he⟩ := fracDiff_swap (hu.weighted hw) hk hu.1 hb
  have hj' := hj u hu
  have hv := jump_int hk hw hu m 0
  have hz (h : V) : jump u m 0 h = centeredDiff h m u := by
    ext x; simp only [jump,zero_smul,zero_add]
  simp_rw [hz] at hj' hv
  have hh : ∀ᵐ h : V ∂μ, h ≠ 0 := by rw [ae_iff];simp
  have hg := hk.mul_const (C*stepMass μ (weight a) u)
  rw [he]
  refine le_trans ?_ (integral_mono_ae (hg.add hv).neg hi (hh.mono fun h hh => hc u hu h hh))
  erw [integral_neg,integral_add hg hv,integral_mul_const]
  unfold J d
  linarith only [hj']

end Paper_Unit

section Paper_Scale


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem zoom (hr : 0 < r) (m : ℕ) (h : V) :
    fracCap m (r • h) ≤ (max r 1)^(2*m) * fracCap m h := by
  refine le_trans ?_ (fracCap_zoom (le_max_right r 1) m h)
  unfold fracCap
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos (lt_max_of_lt_left hr)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) le_rfl

theorem scaled (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (ha : finrank ℝ V < 2*a) (hp : 2*a ≤ finrank ℝ V + 2*τ) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ u : V → ℝ, SignalBound u → ∀ B,
      0 ≤ B → (∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) →
      -C * r^(-(2*τ)) * stepMass volume (fun x => weight a (r⁻¹ • x)) u ≤
        ∫ x, weight a (r⁻¹ • x) * u x * fracDiff volume (finrank ℝ V) m τ u x := by
  obtain ⟨C,hC,h⟩ := unit (V:=V) volume hd ht hm ha hp
  refine ⟨C,hC,fun r hr u hu B hB hb => ?_⟩
  let v := fun x : V => u (r • x)
  have hv : SignalBound v := by
    obtain ⟨hc,A,hA⟩ := hu
    exact ⟨hc.comp (continuous_const.smul continuous_id),A,fun x => hA _⟩
  have hp' (h x : V) : ‖centeredDiff h m v x‖ ≤ B*(max r 1)^(2*m) * fracCap m h := by
    unfold v
    rw [centeredDiff_zoom,mul_assoc]
    exact (hb _ _).trans (mul_le_mul_of_nonneg_left (zoom hr m h) hB)
  have hh := h v hv _ hp'
  let L := fracDiff volume (finrank ℝ V) m τ u
  have hv' : stepMass volume (weight a) v =
      (r^finrank ℝ V)⁻¹ * stepMass volume (fun x => weight a (r⁻¹ • x)) u :=
    zoom_int volume hr (weight a) (fun x => u x^2)
  have he (x : V) : weight a x * v x * fracDiff volume (finrank ℝ V) m τ v x =
      r^(2*τ) * (weight a x * (u (r • x)*L (r • x))) := by
    unfold v L
    rw [fracDiff_zoom volume hr]
    ring
  simp_rw [he] at hh
  rw [hv',integral_const_mul,zoom_int volume hr (weight a) (fun x => u x * L x)] at hh
  simp only [← mul_assoc] at hh
  rw [Real.rpow_neg hr.le]
  have hr' := Real.rpow_pos_of_pos hr (2*τ)
  unfold L at hh
  field_simp at hh ⊢
  linarith only [hh]

end Paper_Scale

section Paper_Weak


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

/-- The fractional Laplacian in the sense of distributions, using the
Fourier normalization of the contact equation (16). -/
def Represents (τ : ℝ) (u f : V → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x * f x) = ∫ x, u x * flatLap τ g x

theorem Represents.unique (hf : Represents τ u f) (hg : Represents τ u g) :
    f =ᵐ[volume] g :=
  ae_eq_of_integral_contDiff_smul_eq hf.1 hg.1 fun p hp hc =>
    (hf.2 p hp hc).trans (hg.2 p hp hc).symm

theorem frac_cont (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (hu : SignalBound u) (hb : ∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) :
    Continuous (fracDiff volume (finrank ℝ V) m τ u) := by
  let d := finrank ℝ V
  let U := fun h x => fracRow d τ h*centeredDiff h m u x
  have hU : Measurable (Function.uncurry U) := by
    refine Measurable.mul ?_ (centeredDiff_joint hu.1 m).measurable
    unfold fracRow
    fun_prop
  have hB (x h) : ‖U h x‖ ≤ B*fracBound d m τ h := by
    unfold U
    rw [norm_mul,Real.norm_of_nonneg (fracRow_nn ..),fracBound,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hb h x) (fracRow_nn ..)
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  change Tendsto (fun y => ∫ h, U h y) (𝓝 x) (𝓝 (∫ h, U h x))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => (hU.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall (hB y))
    ((fracBound_int volume hd ht hm).const_mul B) (Eventually.of_forall (fun h => ?_))
  exact (continuous_const.mul ((centeredDiff_joint hu.1 m).comp
    (continuous_const.prodMk continuous_id))).continuousAt

theorem realize (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m) :
    ∃ c > (0:ℝ), ∀ u : V → ℝ, SignalBound u → ∀ B,
      (∀ h x, ‖centeredDiff h m u x‖ ≤ B*fracCap m h) →
      Represents τ u (fun x => fracDiff volume (finrank ℝ V) m τ u x / c) := by
  obtain ⟨c,hc,he⟩ := fracDiff_flat hd ht hm
  refine ⟨c,hc,fun u hu B hb =>
    ⟨((frac_cont hd ht hm hu hb).div_const c).locallyIntegrable,?_⟩⟩
  intro g hg hg'
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=volume) hg'
  obtain ⟨A,hA⟩ := hu.2
  have hj := (fracDiff_swap hi (fracBound_int volume hd ht hm) hu.1 hb).2.2
  have hk := fracDiff_pair_smooth volume hd ht hm hg hg' hu.1.measurable hA
  simp_rw [centeredDiff_parts hi hu,mul_comm _ (u _)] at hj
  simp_rw [he g hg hg',mul_left_comm (u _) c,integral_const_mul] at hk
  simp_rw [← mul_div_assoc]
  rw [integral_div,hj,← hk,mul_div_cancel_left₀ _ hc.ne']

end Paper_Weak

section Paper_Quadratic


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

theorem quadratic (hd : 0 < finrank ℝ V) (ht : 0 < τ) (hm : τ < m)
    (ha : finrank ℝ V < 2*a) (hp : 2*a ≤ finrank ℝ V + 2*τ) :
    ∃ C > (0:ℝ), ∀ u : V → ℝ, ContDiff ℝ ∞ u → ∀ A B : ℝ,
    (∀ x, ‖u x‖ ≤ A) → (∀ x, ‖iteratedFDeriv ℝ (2*m) u x‖ ≤ B) →
    (∃ f, Continuous f ∧ Represents τ u f) ∧
    ∀ f, Represents τ u f → ∀ r > (0:ℝ),
      Integrable (fun x => weight a (r⁻¹ • x)*u x*f x) ∧
      -C * r^(-(2*τ)) * (∫ x, weight a (r⁻¹ • x)*u x^2) ≤
        ∫ x, weight a (r⁻¹ • x)*u x*f x := by
  obtain ⟨c,hc,he⟩ := realize hd ht hm
  obtain ⟨C,hC,h⟩ := scaled hd ht hm ha hp
  refine ⟨C/c,by positivity,fun u hu A B hA hB => ?_⟩
  have hi : SignalBound u := ⟨hu.continuous,A,hA⟩
  have hj := centeredDiff_est hu hA hB
  have hg := he u hi _ hj
  refine ⟨⟨_,(frac_cont hd ht hm hi hj).div_const _,hg⟩,fun f hf r hr => ?_⟩
  have h₀ : Integrable (fun x : V => weight a (r⁻¹ • x)) volume :=
    (weight_int volume ha).comp_smul (inv_ne_zero hr.ne')
  have h₁ := (fracDiff_swap (hi.weighted h₀) (fracBound_int volume hd ht hm) hi.1 hj).2.1
  have hh : (fun x => weight a (r⁻¹ • x)*u x*f x) =ᵐ[volume]
      (fun x => weight a (r⁻¹ • x)*u x*fracDiff volume (finrank ℝ V) m τ u x / c) := by
    filter_upwards [hf.unique hg] with x hx
    rw [hx,mul_div_assoc]
  refine ⟨(h₁.div_const c).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_div]
  have hb := (norm_nonneg _).trans (hB 0)
  have h₂ := div_le_div_of_nonneg_right (h r hr u hi _ (le_max_of_le_left hb) hj) hc.le
  refine le_trans (le_of_eq ?_) h₂
  unfold stepMass
  ring

end Paper_Quadratic

end PaperWeight
end PaperWeightSection

section PaperStatements
open MeasureTheory Module
open scoped Topology ContDiff RealInnerProductSpace ENNReal

/-- Paper weight `w_H(x) = (1 + ‖H⁻¹ • x‖^2)^(-((d+1)/2))` from Lemma 3. -/
def paperWeight (d : ℕ) (H : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖H⁻¹ • x‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2))

/-- General weight `w_{H,δ}(x) = (1 + ‖H⁻¹ • x‖^2)^(-((d+δ)/2))` for `τ > 0`. -/
def paperWeightGen (d : ℕ) (δ H : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖H⁻¹ • x‖ ^ 2) ^ (-(((d : ℝ) + δ) / 2))

/-- Distributional representation `f = (-Δ)^τ u` via compactly supported smooth tests. -/
abbrev FracLapRepresents {d : ℕ} (τ : ℝ) (u f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  PaperWeight.Represents τ u f

/-- Topological support of a Borel measure on `ℝ^d`: points every open ball around which has positive measure. -/
def measureSupport {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r)}

/-- General-order version of Lemma 3 valid for all `τ > 0` with exponent `-(d + min 1 τ)/2`. -/
theorem lemma3_weighted_positive_all_pos {d : ℕ} {τ : ℝ} (hd : 0 < d) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u →
      (∃ A : ℝ, ∀ x, ‖u x‖ ≤ A) →
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      (∃ f, Continuous f ∧ FracLapRepresents τ u f) ∧
      ∀ f, FracLapRepresents τ u f → ∀ H : ℝ, 0 < H →
        Integrable (fun x => paperWeightGen d (min 1 τ) H x * u x * f x) ∧
        -C * H ^ (-(2 * τ)) * (∫ x, paperWeightGen d (min 1 τ) H x * u x ^ 2) ≤
          ∫ x, paperWeightGen d (min 1 τ) H x * u x * f x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hD : finrank ℝ E = d := by simp [E]
  obtain ⟨m, hm⟩ := exists_nat_gt τ
  have hδ : 0 < min 1 τ := lt_min zero_lt_one hτ
  obtain ⟨C, hC, hq⟩ := PaperWeight.quadratic (V := E) (a := ((d : ℝ) + min 1 τ) / 2)
    (by rwa [hD]) hτ hm (by rw [hD]; linarith) (by rw [hD]; linarith [min_le_right 1 τ])
  refine ⟨C, hC, ?_⟩
  rintro u hu ⟨A, hA⟩ hb
  obtain ⟨B, hB⟩ := hb (2 * m)
  simpa only [paperWeightGen, PaperWeight.weight, weightBase] using hq u hu A B hA hB

/-- **Lemma 3 (`lem:positive`, eq. `eq:weighted`)**:
For `d > 0`, `τ > 1`, `w_H(x) = (1 + |x/H|^2)^(-(d+1)/2)`, and every smooth `u : ℝ^d → ℝ`
bounded together with all its derivatives, `(-Δ)^τ u` admits a continuous distributional
representative and satisfies `∫ w_H u (-Δ)^τ u ≥ -C H^(-2τ) ∫ w_H u^2` with `C` depending
only on `d, τ`. -/
theorem lemma3_weighted_positive {d : ℕ} {τ : ℝ} (hd : 0 < d) (hτ : 1 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u →
      (∃ A : ℝ, ∀ x, ‖u x‖ ≤ A) →
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      (∃ f, Continuous f ∧ FracLapRepresents τ u f) ∧
      ∀ f, FracLapRepresents τ u f → ∀ H : ℝ, 0 < H →
        Integrable (fun x => paperWeight d H x * u x * f x) ∧
        -C * H ^ (-(2 * τ)) * (∫ x, paperWeight d H x * u x ^ 2) ≤
          ∫ x, paperWeight d H x * u x * f x := by
  obtain ⟨C, hC, h⟩ := lemma3_weighted_positive_all_pos (d := d) hd (zero_lt_one.trans hτ)
  have hmin : min (1 : ℝ) τ = 1 := min_eq_left hτ.le
  refine ⟨C, hC, fun u hu hA hB => ?_⟩
  simpa only [paperWeightGen, paperWeight, hmin] using h u hu hA hB

lemma ae_mem_measureSupport {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ x ∂μ, x ∈ measureSupport μ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq E
  let U : Set E := (measureSupport μ)ᶜ
  let P : ℕ × ℕ → Prop := fun p => μ (Metric.ball (s p.1) (1 / ((p.2 : ℝ) + 1))) = 0
  have hsub : U ⊆ ⋃ p : {p : ℕ × ℕ // P p}, Metric.ball (s p.1.1) (1 / ((p.1.2 : ℝ) + 1)) := by
    intro x hx
    have hx' : ∃ r : ℝ, 0 < r ∧ μ (Metric.ball x r) = 0 := by
      by_contra h
      push Not at h
      exact hx (fun r hr => pos_iff_ne_zero.mpr (h r hr))
    obtain ⟨r, hr, hμr⟩ := hx'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : x ∈ closure (Set.range s) := by rw [hs.closure_eq]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨y, ⟨k, rfl⟩, hdist⟩ := hmem (1 / ((n : ℝ) + 1)) hpos
    have hball : Metric.ball (s k) (1 / ((n : ℝ) + 1)) ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      calc dist z x ≤ dist z (s k) + dist (s k) x := dist_triangle _ _ _
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
            rw [dist_comm (s k) x]
            exact add_lt_add hz hdist
        _ < r / 2 + r / 2 := add_lt_add hn hn
        _ = r := add_halves r
    have hP : P (k, n) := measure_mono_null hball hμr
    refine Set.mem_iUnion.mpr ⟨⟨(k, n), hP⟩, ?_⟩
    rw [Metric.mem_ball]
    exact hdist
  have hnull : μ U = 0 := by
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null (fun p => p.2)
  rwa [ae_iff]

lemma ball_average_tendsto_zero_of_continuous {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_cont : Continuous W)
    {y : EuclideanSpace ℝ (Fin d)} (hy : W y = 0) :
    Tendsto (fun r : ℝ => (∫ z in Metric.ball y r, W z) / r ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hlim := diskMean_lim (volume : Measure (EuclideanSpace ℝ (Fin d))) y hW_cont.measurable
    (hW_cont.continuousAt (x := y))
  rw [hy, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa [hdim] using diskMean_eq (volume : Measure (EuclideanSpace ℝ (Fin d))) hr y W

/-- General measurable / ball-average contact rigidity (for all `τ > 0`, `ρ > 0`). -/
theorem corollary4_contact_rigidity_general {d : ℕ} {τ L ρ A J : ℝ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hd : 0 < d) (hτ : 0 < τ) (hL : 0 < L) (hρ : 0 < ρ)
    (hW_meas : Measurable W) (hW_nonneg : ∀ x, 0 ≤ W x) (hW_bound : ∀ x, W x ≤ A)
    (hμ_ball : ∀ x, μ.real (Metric.ball x 1) ≤ J)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun r : ℝ => (∫ z in Metric.ball y r, W z) / r ^ d)
      (𝓝[>] 0) (𝓝 0))
    (heq : FlatContact μ τ L ρ W) :
    (∀ᵐ x ∂volume, W x = 0) ∧ μ = ENNReal.ofReal ρ • volume := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  exact heq.rigidity (by rwa [hdim]) hτ hL hρ hW_meas hW_nonneg hW_bound hμ_ball (by rwa [hdim])

/-- **Corollary 4 (`cor:obst`, eq. `eq:obst`)**:
For `d > 0`, `τ > 1`, `c₄ > 0`, if `W : ℝ^d → ℝ` is continuous and bounded with `0 ≤ W ≤ A`,
`μ` is a locally finite Borel measure with uniformly bounded unit-ball mass,
`W|_{supp μ} = 0`, and `(-Δ)^τ W = c₄ (μ - dx)` in the distributional sense (`FlatContact μ τ c₄ 1 W`),
then `W = 0` everywhere on `ℝ^d` and `μ = dx` (`volume`). -/
theorem corollary4_contact_rigidity {d : ℕ} {τ c₄ A J : ℝ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hd : 0 < d) (hτ : 1 < τ) (hc₄ : 0 < c₄)
    (hW_cont : Continuous W)
    (hW_nonneg : ∀ x, 0 ≤ W x)
    (hW_bound : ∀ x, W x ≤ A)
    (hμ_ball : ∀ x, μ.real (Metric.ball x 1) ≤ J)
    (hW_supp : ∀ x ∈ measureSupport μ, W x = 0)
    (heq : FlatContact μ τ c₄ 1 W) :
    (∀ x, W x = 0) ∧ μ = volume := by
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun r : ℝ => (∫ z in Metric.ball y r, W z) / r ^ d)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_mem_measureSupport μ] with y hy
    exact ball_average_tendsto_zero_of_continuous hW_cont (hW_supp y hy)
  obtain ⟨hae, hμ⟩ := corollary4_contact_rigidity_general hd (zero_lt_one.trans hτ) hc₄ zero_lt_one
    hW_cont.measurable hW_nonneg hW_bound hμ_ball hlim heq
  refine ⟨?_, by simpa using hμ⟩
  have hfun : W = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq hae hW_cont continuous_const
  intro x
  exact congrFun hfun x

end PaperStatements
end C27.Aux.Liou
end
