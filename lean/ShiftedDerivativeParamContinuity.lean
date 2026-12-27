/- SPDX-License-Identifier: MIT -/
import ShiftedNormalizedBoundaryDerivative
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [TopologicalSpace X] {S : Set X} {a p r : X→ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedBoundaryDeriv_continuousOn_param (e y : E) {R : ℝ} (hR : 0<R)
    (hy : y ∉ Submodule.span ℝ ({e}:Set E))
    (ha : ContinuousOn a S) (hp : ContinuousOn p S) (hr : ContinuousOn r S)
    (ha0 : ∀ x∈S, 0≤a x) :
    ContinuousOn (fun x => shiftedBoundaryDeriv e (R•y) (a x) (p x) (r x)) S := by
  have hd : ContinuousOn (fun x : X => r x • e-R•y) S :=
    (hr.smul continuousOn_const).sub continuousOn_const
  have hbase : ContinuousOn (fun x : X => a x+‖r x • e-R•y‖^2) S :=
    ha.add (hd.norm.pow 2)
  have hpow : ContinuousOn (fun x : X => (a x+‖r x • e-R•y‖^2)^(p x-1)) S :=
    hbase.rpow (hp.sub continuousOn_const) (fun x hx => .inl
      (axis_base_pos e y hR (ha0 x hx) hy (r x)).ne')
  have hi : ContinuousOn (fun x : X => 2*⟪r x • e-R•y,e⟫_ℝ) S :=
    continuousOn_const.mul (hd.inner continuousOn_const)
  exact (hp.mul hpow).mul hi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedSquaredProfile_continuousOn_param (e y : E) {R : ℝ}
    (ha : ContinuousOn a S) (hp : ContinuousOn p S) (hr : ContinuousOn r S)
    (hp0 : ∀ x∈S, 0<p x) :
    ContinuousOn (fun x => shiftedSquaredProfile (a x) (p x) (‖r x•e-R•y‖^2)) S := by
  have hd : ContinuousOn (fun x : X => r x • e-R•y) S :=
    (hr.smul continuousOn_const).sub continuousOn_const
  exact (ha.add (hd.norm.pow 2) |>.rpow hp (fun x hx => .inr (hp0 x hx))).sub
    (ha.rpow hp (fun x hx => .inr (hp0 x hx)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundary_base_uniform_bound (e y : E) (he : ‖e‖=1)
    {R a r L T : ℝ} (hy : ‖y‖≤1) (ha : a≤L) (hr : |r|≤T) :
    a+‖r•e-R•y‖^2 ≤ 1+L+(T+|R|)^2 := by
  have hnorm : ‖r•e-R•y‖≤T+|R| := by
    calc
      _ ≤ ‖r•e‖+‖R•y‖ := norm_sub_le _ _
      _ = |r|+|R| * ‖y‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,mul_one]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hy (abs_nonneg R)
        linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedBoundaryDeriv_uniform_bound (e y : E) (he : ‖e‖=1)
    {a p r B : ℝ} (ha : 0≤a) (hp1 : 1/2≤p) (hp2 : p≤1)
    (h : 0<a+‖r•e-y‖^2) (hB : a+‖r•e-y‖^2≤B) (hB1 : 1≤B) :
    ‖shiftedBoundaryDeriv e y a p r‖≤2*B := by
  have hp : 0≤p := by linarith
  have hrp : B^(p-1/2)≤B := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1 (show p-1/2≤1 by linarith)
  calc
    _ ≤ 2*p*B^(p-1/2) := shiftedBoundaryDeriv_bound e y he ha hp1 hp2 h hB
    _ ≤ _ := by
      have hB0 : 0≤B := by linarith
      calc
        _ ≤ 2*p*B := by gcongr
        _ ≤ 2*B := by nlinarith

theorem scaledShiftedDerivative_continuousOn_param [FirstCountableTopology X]
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {R L T : ℝ} (hR : 0<R) (hL : 0≤L)
    (ha : ContinuousOn a S) (hp : ContinuousOn p S) (hr : ContinuousOn r S)
    (hA : ∀ x∈S, 0≤a x ∧ a x≤L)
    (hP : ∀ x∈S, 1/2≤p x ∧ p x≤1)
    (hT : ∀ x∈S, |r x|≤T) :
    ContinuousOn (fun x => ∫ y : E, shiftedBoundaryDeriv e y (a x) (p x) (r x)
      ∂(powerDilationBallProb R : Measure E)) S := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let B := 1+L+(T+|R|)^2
  have hB : 1≤B := by dsimp [B]; nlinarith [sq_nonneg (T+|R|)]
  have hAE : ∀ᵐ y ∂μ, y ∉ Submodule.span ℝ ({e}:Set E) :=
    ae_restrict_of_ae (ae_off_axis e he hd)
  have hc : ContinuousOn (fun x => ∫ y : E, shiftedBoundaryDeriv e (R•y) (a x) (p x) (r x) ∂μ) S := by
    apply continuousOn_of_dominated (bound:=fun _ : E => 2*B)
    · intro x hx
      exact shiftedBoundaryDeriv_aeMeasurable e he hd hR (hA x hx).1
    · intro x hx
      filter_upwards [hAE,ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with y haxis hy
      have hyN : ‖y‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hy
      exact shiftedBoundaryDeriv_uniform_bound e (R•y) he (hA x hx).1 (hP x hx).1 (hP x hx).2
        (axis_base_pos e y hR (hA x hx).1 haxis (r x))
        (boundary_base_uniform_bound e y he hyN (hA x hx).2 (hT x hx)) hB
    · exact integrable_const _
    · filter_upwards [hAE] with y hy
      exact shiftedBoundaryDeriv_continuousOn_param e y hR hy ha hp hr (fun x hx => (hA x hx).1)
  simp_rw [dilationBallIntegral_eq_raw R hR]
  exact continuousOn_const.mul hc

#print axioms shiftedBoundaryDeriv_continuousOn_param
#print axioms shiftedSquaredProfile_continuousOn_param
#print axioms boundary_base_uniform_bound
#print axioms shiftedBoundaryDeriv_uniform_bound
#print axioms scaledShiftedDerivative_continuousOn_param
end
end PowerDistance
