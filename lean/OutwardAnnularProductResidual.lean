/- SPDX-License-Identifier: MIT -/
import OutwardProductResidual
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Retain the additional actual squared deviation from the spherical
paraboloid on every larger fixed transverse annulus. -/
theorem actual_product_annular_residual_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    (hm:0<Module.finrank ℝ E)
    {h T R:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0<T) (hTR:T≤R)
    (hsafe:h*R^2<(1-h)^2) (herr:h*(1+2*R^2)≤1/2)
    (hcal:T^2/2=ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    h^(((Module.finrank ℝ E:ℝ)+4)/2)*
      ((volume:Measure E).real (closedBall (0:E) 1)*
        (8*T^(Module.finrank ℝ E)/(((Module.finrank ℝ E:ℝ)+1)^2*
          ((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4))) +
        (∫ x:E in closedBall 0 T,normalizedTopResidual K h T x) +
        (∫ x:E in closedBall 0 R \ closedBall 0 T,normalizedTopEnergy K h x) -
        (6*h*(1+2*R^2)^3)*R^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1)) ≤
      ∫ x:ℝ×E in (K\ballSquared 1)∪(ballSquared 1\K),
        |x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ,hθ⟩ := exists_norm_eq (E:=E) (show (0:ℝ)≤1 by norm_num)
  have hP := product_defect_ge_horizontal_profile K hc hcv hh hh1 hsafe herr hinner houter hapex θ hθ
  rw [horizontal_energy_dilation K hc hcv hh hh1 (hT.le.trans hTR) hsafe hinner] at hP
  have hsafeT : h*T^2<(1-h)^2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTR 2) hh.le).trans_lt hsafe
  have hA := actual_angular_top_energy_residual_lower K hc hcv hm hh hh1 hT hsafeT hcal hinner houter hapex
  let D := closedBall (0:E) R
  let B := closedBall (0:E) T
  let f := normalizedTopEnergy K h
  have hsub : B⊆D := closedBall_subset_closedBall hTR
  have hf : IntegrableOn f D volume := ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (normalizedTopEnergy_continuousOn K hc hcv hh hh1 hsafe hinner)
  have hun : B ∪ (D \ B)=D := union_sdiff_cancel hsub
  have hdis : Disjoint B (D \ B) := disjoint_sdiff_right
  have hsplit : (∫ x in B,f x)+(∫ x in D\B,f x)=∫ x in D,f x := by
    rw [←setIntegral_union hdis (isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet)
      (hf.mono_set hsub) (hf.mono_set sdiff_subset),hun]
  have hB := add_le_add hA (le_refl (∫ x in D\B,f x))
  rw [hsplit] at hB
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hB _) (Real.rpow_nonneg hh.le _)).trans hP

#print axioms actual_product_annular_residual_lower
end OutwardTopGraph
