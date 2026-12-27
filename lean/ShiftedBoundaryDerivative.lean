/- SPDX-License-Identifier: MIT -/
import ShiftedScaledBallCurvature
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftedBoundaryDeriv (e y : E) (a p r : ℝ) : ℝ :=
  p * (a+‖r•e-y‖^2)^(p-1) * (2 * ⟪r•e-y,e⟫_ℝ)

theorem shiftedBoundaryDeriv_hasDerivAt (e y : E) {a p r : ℝ}
    (h : 0 < a+‖r•e-y‖^2) :
    HasDerivAt (fun s : ℝ => shiftedSquaredProfile a p (‖s•e-y‖^2))
      (shiftedBoundaryDeriv e y a p r) r := by
  have h1 : HasDerivAt (fun s : ℝ => s•e-y) e r := by
    simpa using ((hasDerivAt_id r).smul_const e).sub_const y
  have h2 := h1.norm_sq.const_add a
  unfold shiftedSquaredProfile shiftedBoundaryDeriv
  convert (h2.rpow_const (p:=p) (Or.inl h.ne')).sub_const (a^p) using 1 <;> ac_rfl

theorem shiftedBoundaryDeriv_bound (e y : E) (he : ‖e‖=1) {a p r B : ℝ}
    (ha : 0≤a) (hp1 : 1/2≤p) (_hp2 : p≤1)
    (h : 0<a+‖r•e-y‖^2) (hB : a+‖r•e-y‖^2≤B) :
    ‖shiftedBoundaryDeriv e y a p r‖ ≤ 2*p*B^(p-1/2) := by
  let z := a+‖r•e-y‖^2
  have hz : 0<z := h
  have hnorm : ‖r•e-y‖≤z^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (norm_nonneg _) hz.le).2
    dsimp [z]
    linarith
  have hi : |⟪r•e-y,e⟫_ℝ| ≤ z^(1/2:ℝ) := by
    calc
      _ ≤ ‖r•e-y‖*‖e‖ := abs_real_inner_le_norm _ _
      _ = ‖r•e-y‖ := by rw [he,mul_one]
      _ ≤ _ := hnorm
  have hp : 0≤p := by linarith
  have hzpow : 0≤z^(p-1) := Real.rpow_nonneg hz.le _
  unfold shiftedBoundaryDeriv
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg hzpow,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  change p*z^(p-1)*(2*|⟪r•e-y,e⟫_ℝ|)≤_
  calc
    _ ≤ p*z^(p-1)*(2*z^(1/2:ℝ)) := by gcongr
    _ = 2*p*z^(p-1/2) := by
      calc
        _ = 2*p*(z^(p-1)*z^(1/2:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hz]; congr 1; ring
    _ ≤ _ := by gcongr

#print axioms shiftedBoundaryDeriv_hasDerivAt
#print axioms shiftedBoundaryDeriv_bound
end
end PowerDistance
