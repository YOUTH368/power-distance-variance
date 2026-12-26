/- SPDX-License-Identifier: MIT -/
import WeightedPotentialResidual
import SharpRadialPotentialSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set

/-- An ordinary boundary derivative controls the normalized potential
difference uniformly by the true weighted radial moment difference.
Here r is the radial coordinate; for ball comparison take r=‖x‖.
The common region cancels, so the radial-shell condition is required
only on the excess and missing regions. -/
theorem weightedRadialPotentialResidual {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (P : ℝ → ℝ) (I : ℝ)
    (hP : HasDerivAt P I 1) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ {K B : Set X}
      (_hK : MeasurableSet K) (_hB : MeasurableSet B)
      (_hKfin : μ K≠⊤) (_hBfin : μ B≠⊤) (_hv : μ K=μ B)
      (_hvol : 0<μ.real B)
      (_hfK : IntegrableOn (fun x => P (r x)) K μ)
      (_hfB : IntegrableOn (fun x => P (r x)) B μ)
      (_hgK : IntegrableOn (fun x => (r x)^2-1) K μ)
      (_hgB : IntegrableOn (fun x => (r x)^2-1) B μ)
      (_hOut : ∀ x∈K\B, 1≤r x ∧ |r x-1|<δ)
      (_hIn : ∀ x∈B\K, 0≤r x ∧ r x≤1 ∧ |r x-1|<δ),
      |2*((∫ x in K,P (r x) ∂μ)-(∫ x in B,P (r x) ∂μ))/μ.real B -
        I*((∫ x in K,(r x)^2-1 ∂μ)-(∫ x in B,(r x)^2-1 ∂μ))/μ.real B| ≤
        ε*((∫ x in K,(r x)^2-1 ∂μ)-(∫ x in B,(r x)^2-1 ∂μ))/μ.real B := by
  obtain ⟨δ,hδ,hlin⟩ := SharpVarianceLocal.squaredRadiusPotential_linearization hP
    (show 0<ε/2 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro K B hK hB hKfin hBfin hv hvol hfK hfB hgK hgB hOut hIn
  have hTaylor : ∀ t : ℝ, |t-1|<δ →
      |2*(P t-P 1)-I*(t^2-1)|≤ε*|t^2-1| := by
    intro t ht
    have h := hlin t ht
    rw [show 2*(P t-P 1)-I*(t^2-1)=2*(P t-P 1-(I/2)*(t^2-1)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith only [h]
  have hfo : ∀ x∈K\B, |2*(P (r x)-P 1)-I*((r x)^2-1)|≤ε*((r x)^2-1) := by
    intro x hx
    obtain ⟨hr,hd⟩ := hOut x hx
    have hn : 0≤(r x)^2-1 := by nlinarith [sq_nonneg (r x-1)]
    have h := hTaylor (r x) hd
    rwa [abs_of_nonneg hn] at h
  have hfi : ∀ x∈B\K, |2*(P (r x)-P 1)-I*((r x)^2-1)|≤ε*(-((r x)^2-1)) := by
    intro x hx
    obtain ⟨hr,hr1,hd⟩ := hIn x hx
    have hn : (r x)^2-1≤0 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
    have h := hTaylor (r x) hd
    rwa [abs_of_nonpos hn] at h
  have h := weightedPotentialResidual μ hK hB hKfin hBfin hv
    (fun x => P (r x)) (fun x => (r x)^2-1) (P 1) I ε hfK hfB hgK hgB hfo hfi
  rw [←sub_div,abs_div,abs_of_pos hvol]
  exact div_le_div_of_nonneg_right h hvol.le

#print axioms weightedRadialPotentialResidual
end
end PowerDistance
