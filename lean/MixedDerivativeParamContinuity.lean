/- SPDX-License-Identifier: MIT -/
import ShiftedDerivativeParamContinuity
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b p q r : X→ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mixedBoundaryDeriv_continuousOn_param (e y : E) {R : ℝ} (hR : 0<R)
    (hy : y ∉ Submodule.span ℝ ({e}:Set E))
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hp : ContinuousOn p S)
    (hq : ContinuousOn q S) (hr : ContinuousOn r S)
    (ha0 : ∀ x∈S, 0≤a x) (hb0 : ∀ x∈S, 0≤b x)
    (hp0 : ∀ x∈S, 0<p x) (hq0 : ∀ x∈S, 0<q x) :
    ContinuousOn (fun x => mixedBoundaryDeriv e (R•y) (a x) (b x) (p x) (q x) (r x)) S := by
  exact ((shiftedBoundaryDeriv_continuousOn_param e y hR hy ha hp hr ha0).mul
    (shiftedSquaredProfile_continuousOn_param e y hb hq hr hq0)).add
    ((shiftedSquaredProfile_continuousOn_param e y ha hp hr hp0).mul
      (shiftedBoundaryDeriv_continuousOn_param e y hR hy hb hq hr hb0))

theorem shiftedSquaredProfile_uniform_bound {a p z B : ℝ}
    (ha : 0≤a) (hp0 : 0≤p) (hp1 : p≤1)
    (hz : 0≤z) (hB : a+z≤B) (hB1 : 1≤B) :
    ‖shiftedSquaredProfile a p z‖≤2*B := by
  have hpow : B^p≤B := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1 hp1
  have hap : a^p≤B^p := Real.rpow_le_rpow ha (by linarith) hp0
  have hh := shiftedSquaredProfile_norm_bound ha hp0 hz hB
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mixedBoundaryDeriv_uniform_bound (e y : E) (he : ‖e‖=1)
    {a b p q r B : ℝ} (ha : 0≤a) (hb : 0≤b) (hp1 : 1/2≤p) (hp2 : p≤1)
    (hq1 : 1/2≤q) (hq2 : q≤1)
    (hpa : 0<a+‖r•e-y‖^2) (hpb : 0<b+‖r•e-y‖^2)
    (hA : a+‖r•e-y‖^2≤B) (hB : b+‖r•e-y‖^2≤B) (hB1 : 1≤B) :
    ‖mixedBoundaryDeriv e y a b p q r‖≤8*B^2 := by
  have ha' := shiftedBoundaryDeriv_uniform_bound e y he ha hp1 hp2 hpa hA hB1
  have hb' := shiftedBoundaryDeriv_uniform_bound e y he hb hq1 hq2 hpb hB hB1
  have hA' := shiftedSquaredProfile_uniform_bound ha (by linarith : 0≤p) hp2 (sq_nonneg ‖r•e-y‖) hA hB1
  have hB' := shiftedSquaredProfile_uniform_bound hb (by linarith : 0≤q) hq2 (sq_nonneg ‖r•e-y‖) hB hB1
  unfold mixedBoundaryDeriv
  calc
    _ ≤ ‖shiftedBoundaryDeriv e y a p r*shiftedSquaredProfile b q (‖r•e-y‖^2)‖+
      ‖shiftedSquaredProfile a p (‖r•e-y‖^2)*shiftedBoundaryDeriv e y b q r‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,norm_mul]
    _ ≤ (2*B)*(2*B)+(2*B)*(2*B) := by
      gcongr
    _ = 8*B^2 := by ring

theorem scaledMixedDerivative_continuousOn_param [FirstCountableTopology X]
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {R L T : ℝ} (hR : 0<R) (hL : 0≤L)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hp : ContinuousOn p S)
    (hq : ContinuousOn q S) (hr : ContinuousOn r S)
    (hA : ∀ x∈S, 0≤a x ∧ a x≤L) (hD : ∀ x∈S, 0≤b x ∧ b x≤L)
    (hP : ∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ : ∀ x∈S, 1/2≤q x ∧ q x≤1)
    (hT : ∀ x∈S, |r x|≤T) :
    ContinuousOn (fun x => ∫ y : E, mixedBoundaryDeriv e y (a x) (b x) (p x) (q x) (r x)
      ∂(powerDilationBallProb R : Measure E)) S := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let B := 1+L+(T+|R|)^2
  have hB : 1≤B := by dsimp [B]; nlinarith [sq_nonneg (T+|R|)]
  have hAE : ∀ᵐ y ∂μ, y ∉ Submodule.span ℝ ({e}:Set E) :=
    ae_restrict_of_ae (ae_off_axis e he hd)
  have hc : ContinuousOn (fun x => ∫ y : E, mixedBoundaryDeriv e (R•y) (a x) (b x) (p x) (q x) (r x) ∂μ) S := by
    apply continuousOn_of_dominated (bound:=fun _ : E => 8*B^2)
    · intro x hx
      have hFa : Continuous (fun y : E => shiftedSquaredProfile (a x) (p x) (‖r x•e-R•y‖^2)) :=
        (shiftedSquaredProfile_continuous _ _ (by have := (hP x hx).1; linarith)).comp (by fun_prop)
      have hFb : Continuous (fun y : E => shiftedSquaredProfile (b x) (q x) (‖r x•e-R•y‖^2)) :=
        (shiftedSquaredProfile_continuous _ _ (by have := (hQ x hx).1; linarith)).comp (by fun_prop)
      exact ((shiftedBoundaryDeriv_aeMeasurable e he hd hR (hA x hx).1).mul hFb.aestronglyMeasurable).add
        (hFa.aestronglyMeasurable.mul (shiftedBoundaryDeriv_aeMeasurable e he hd hR (hD x hx).1))
    · intro x hx
      filter_upwards [hAE,ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with y haxis hy
      have hyN : ‖y‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hy
      exact mixedBoundaryDeriv_uniform_bound e (R•y) he (hA x hx).1 (hD x hx).1
        (hP x hx).1 (hP x hx).2 (hQ x hx).1 (hQ x hx).2
        (axis_base_pos e y hR (hA x hx).1 haxis (r x))
        (axis_base_pos e y hR (hD x hx).1 haxis (r x))
        (boundary_base_uniform_bound e y he hyN (hA x hx).2 (hT x hx))
        (boundary_base_uniform_bound e y he hyN (hD x hx).2 (hT x hx)) hB
    · exact integrable_const _
    · filter_upwards [hAE] with y hy
      exact mixedBoundaryDeriv_continuousOn_param e y hR hy ha hb hp hq hr
        (fun x hx => (hA x hx).1) (fun x hx => (hD x hx).1)
        (fun x hx => by have := (hP x hx).1; linarith)
        (fun x hx => by have := (hQ x hx).1; linarith)
  simp_rw [dilationBallIntegral_eq_raw R hR]
  exact continuousOn_const.mul hc

#print axioms mixedBoundaryDeriv_continuousOn_param
#print axioms shiftedSquaredProfile_uniform_bound
#print axioms mixedBoundaryDeriv_uniform_bound
#print axioms scaledMixedDerivative_continuousOn_param
end
end PowerDistance
