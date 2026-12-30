import C27Core
import C27AuxLiou
import C27AuxPeriod

/- Re-express the unit-sphere statement without Stable or Bounds.
   A forbidden move onto a retained singularity has comparison value +∞. -/
noncomputable section
open Finset
set_option autoImplicit false
namespace RieszCheck

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def score {d N : ℕ} (s : ℝ) (X : Fin N → E d) (i : Fin N) (y : E d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, if s = 0 then -Real.log (dist y (X j))
    else (dist y (X j)) ^ (-s) / s

def comparison {d N : ℕ} (s : ℝ) (X : Fin N → E d) (i : Fin N) (y : E d) : WithTop ℝ := by
  classical
  exact if 0 ≤ s ∧ ∃ j, j ≠ i ∧ y = X j then ⊤ else ↑(score s X i y)

theorem sharp {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -2 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
     ∀ (N : ℕ), 2 ≤ N → ∀ X : Fin N → E d,
      (∀ i, ‖X i‖ = 1) → (0 ≤ s → Function.Injective X) →
      (∀ i y, ‖y‖ = 1 → (score s X i (X i) : WithTop ℝ) ≤ comparison s X i y) →
      let scale := (N : ℝ)^(-1 / (d : ℝ))
      (∀ i j, i ≠ j → c * scale ≤ dist (X i) (X j)) ∧
      (∃ i j, i ≠ j ∧ dist (X i) (X j) ≤ C * scale) ∧
      (∀ y, ‖y‖ = 1 → ∃ i, dist y (X i) ≤ C * scale) ∧
      (∃ z : E d, ‖z‖ = 1 ∧ ∀ i, c * scale < dist z (X i)) := by
  obtain ⟨c,C,hc,hC,main⟩ := C27.sharp_unit hd hs
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN X unit inj move
  apply main hN
  refine ⟨⟨unit, inj⟩, le_rfl, ?_⟩
  intro i y hy hr
  have no : ¬ (0 ≤ s ∧ ∃ j, j ≠ i ∧ y = X j) := by
    rintro ⟨hs',j,hj,e⟩
    exact hr hs' j hj e
  have h := move i y hy
  rw [comparison, if_neg no, WithTop.coe_le_coe] at h
  rw [add_zero]
  exact h

theorem exists_comparable {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) (s : ℝ) :
    ∃ X : Fin N → E d, (∀ i, ‖X i‖ = 1) ∧ (0 ≤ s → Function.Injective X) ∧
      (∀ i y, ‖y‖ = 1 → (score s X i (X i) : WithTop ℝ) ≤ comparison s X i y) := by
  obtain ⟨X,hX⟩ := C27.optimal_exists (d := d) (by omega) zero_lt_one hN s
  refine ⟨X,hX.sphere,hX.distinct,?_⟩
  intro i y hy
  rw [comparison]
  split
  · exact le_top
  · rename_i h
    have ok : 0 ≤ s → ∀ j, j ≠ i → y ≠ X j :=
      fun h₁ j h₂ e => h ⟨h₁,j,h₂,e⟩
    rw [WithTop.coe_le_coe]
    have hc := hX.stable.compare i y hy ok
    rw [add_zero] at hc
    exact hc

end RieszCheck

