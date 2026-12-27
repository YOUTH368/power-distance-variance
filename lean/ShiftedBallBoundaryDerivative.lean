/- SPDX-License-Identifier: MIT -/
import ShiftedBoundaryDerivative
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_off_axis (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E) :
    ∀ᵐ y : E ∂(volume : Measure E), y ∉ Submodule.span ℝ ({e}:Set E) := by
  have hne : e≠0 := by intro h; simp [h] at he
  have hproper : Submodule.span ℝ ({e}:Set E) ≠ ⊤ := by
    intro h
    have hh := finrank_span_singleton (K:=ℝ) hne
    rw [h,finrank_top] at hh
    omega
  rw [ae_iff]
  simpa using Measure.addHaar_submodule (volume : Measure E) _ hproper

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem axis_base_pos (e y : E) {R a : ℝ} (hR : 0<R) (ha : 0≤a)
    (hy : y ∉ Submodule.span ℝ ({e}:Set E)) (s : ℝ) :
    0<a+‖s•e-R•y‖^2 := by
  have hne : s•e-R•y≠0 := by
    intro h
    have hh : R•y = s•e := (sub_eq_zero.mp h).symm
    apply hy
    have hm : R•y ∈ Submodule.span ℝ ({e}:Set E) := by
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hm2 := Submodule.smul_mem (Submodule.span ℝ ({e}:Set E)) R⁻¹ hm
    rwa [smul_smul,inv_mul_cancel₀ hR.ne',one_smul] at hm2
  exact add_pos_of_nonneg_of_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hne))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundary_base_local_bound (e y : E) (he : ‖e‖=1)
    {R a r s : ℝ} (hy : ‖y‖≤1) (hs : s ∈ ball r 1) :
    a+‖s•e-R•y‖^2 ≤ a+(|r|+1+|R|)^2 := by
  have hdist : |s-r|<1 := by simpa [Metric.mem_ball,Real.dist_eq] using hs
  have hsN : |s|≤|r|+1 := by
    calc
      _ = |(s-r)+r| := by ring_nf
      _ ≤ |s-r|+|r| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hnorm : ‖s•e-R•y‖≤|r|+1+|R| := by
    calc
      _ ≤ ‖s•e‖+‖R•y‖ := norm_sub_le _ _
      _ = |s|+|R| * ‖y‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,mul_one]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hy (abs_nonneg R)
        linarith
  gcongr

theorem shiftedBoundaryDeriv_aeMeasurable (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a p r : ℝ} (hR : 0<R) (ha : 0≤a) :
    AEStronglyMeasurable (fun y : E => shiftedBoundaryDeriv e (R•y) a p r)
      ((volume:Measure E).restrict (closedBall (0:E) 1)) := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let H := (Submodule.span ℝ ({e}:Set E) : Set E)ᶜ
  have hH : MeasurableSet H := (Submodule.closed_of_finiteDimensional _).measurableSet.compl
  have hae : ∀ᵐ y ∂μ, y ∈ H := ae_restrict_of_ae (ae_off_axis e he hd)
  have hc : ContinuousOn (fun y : E => shiftedBoundaryDeriv e (R•y) a p r) H := by
    intro y hy
    have hbase : 0<a+‖r•e-R•y‖^2 := axis_base_pos e y hR ha hy r
    have hb : Continuous (fun z : E => a+‖r•e-R•z‖^2) := by fun_prop
    have hp : ContinuousAt (fun z : E => (a+‖r•e-R•z‖^2)^(p-1)) y :=
      (Real.continuousAt_rpow_const (a+‖r•e-R•y‖^2) (p-1) (.inl hbase.ne')).comp (f:=fun z : E => a+‖r•e-R•z‖^2) hb.continuousAt
    have hi : Continuous (fun z : E => 2*⟪r•e-R•z,e⟫_ℝ) := by fun_prop
    exact ((continuousAt_const.mul hp).mul hi.continuousAt).continuousWithinAt
  have hm := hc.aestronglyMeasurable (μ:=μ) hH
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hm
  exact hm

theorem shiftedRawBallPotential_hasDerivAt (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a p : ℝ} (hR : 0<R) (ha : 0≤a)
    (hp1 : 1/2≤p) (hp2 : p≤1) (r : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ y : E in closedBall (0:E) 1, shiftedSquaredProfile a p (‖s•e-R•y‖^2))
      (∫ y : E in closedBall (0:E) 1, shiftedBoundaryDeriv e (R•y) a p r) r := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let F := fun s : ℝ => fun y : E => shiftedSquaredProfile a p (‖s•e-R•y‖^2)
  let G := fun s : ℝ => fun y : E => shiftedBoundaryDeriv e (R•y) a p s
  have hF (s : ℝ) : Continuous (F s) :=
    (shiftedSquaredProfile_continuous a p (by linarith)).comp (by fun_prop)
  have hG : AEStronglyMeasurable (G r) μ := shiftedBoundaryDeriv_aeMeasurable e he hd hR ha
  have hAE : ∀ᵐ y ∂μ, y ∉ Submodule.span ℝ ({e}:Set E) :=
    ae_restrict_of_ae (ae_off_axis e he hd)
  have hDiff : ∀ᵐ y ∂μ, ∀ s ∈ ball r 1, HasDerivAt (F · y) (G s y) s := by
    filter_upwards [hAE] with y hy
    intro s _
    exact shiftedBoundaryDeriv_hasDerivAt e (R•y) (axis_base_pos e y hR ha hy s)
  let B := a+(|r|+1+|R|)^2
  let C := 2*p*B^(p-1/2)
  have hBound : ∀ᵐ y ∂μ, ∀ s ∈ ball r 1, ‖G s y‖≤C := by
    filter_upwards [hAE,ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1)
      measurableSet_closedBall] with y haxis hy
    intro s hs
    exact shiftedBoundaryDeriv_bound e (R•y) he ha hp1 hp2
      (axis_base_pos e y hR ha haxis s)
      (boundary_base_local_bound e y he (by simpa [mem_closedBall,dist_zero_right] using hy) hs)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds r (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hG hBound (integrable_const C) hDiff).2

#print axioms ae_off_axis
#print axioms axis_base_pos
#print axioms boundary_base_local_bound
#print axioms shiftedBoundaryDeriv_aeMeasurable
#print axioms shiftedRawBallPotential_hasDerivAt
end
end PowerDistance
