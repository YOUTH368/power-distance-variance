/- SPDX-License-Identifier: MIT -/
import ShiftedAmbientBallCurvature
import ScaledBallPowerPotential
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def scaledSquaredBallPotential (e : E) (R : ℝ) (J : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y : E, J (‖r • e-y‖^2) ∂(powerDilationBallProb R : Measure E)

/-- The radial squared-kernel profile is genuinely the potential of the
normalized ball at any ambient point. Reflection invariance is applied
to the unit-ball measure before dilation. -/
theorem scaledSquaredBallPotential_actual (e : E) (he : ‖e‖=1) (R : ℝ)
    (J : ℝ→ℝ) (hJ : Continuous J) (x : E) :
    (∫ y : E, J (‖x-y‖^2) ∂(powerDilationBallProb R : Measure E)) =
      scaledSquaredBallPotential e R J ‖x‖ := by
  let x' := ‖x‖ • e
  have hxx : ‖x‖=‖x'‖ := by simp [x',norm_smul,he]
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-x'} : Set E)).orthogonal.reflection
  have hL : L x=x' := Submodule.reflection_sub hxx
  have hpre : L ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext z
    simp [mem_closedBall,dist_zero_right]
  let f : E → ℝ := fun z => J (‖L x-R•z‖^2)
  have hf : Continuous f := hJ.comp (by fun_prop)
  have hmap := setIntegral_map (μ:=(volume : Measure E))
    (show MeasurableSet (closedBall (0:E) 1) from measurableSet_closedBall)
    hf.aestronglyMeasurable L.continuous.measurable.aemeasurable
  rw [L.measurePreserving.map_eq,hpre] at hmap
  have hfun (z : E) : f (L z)=J (‖x-R•z‖^2) := by
    unfold f
    rw [←L.map_smul,←L.map_sub,L.norm_map]
  simp_rw [hfun] at hmap
  unfold f at hmap
  rw [hL] at hmap
  have hT : Measurable (fun y : E => R•y) := by fun_prop
  have hc (v:E) : Continuous (fun y : E => J (‖v-y‖^2)) := hJ.comp (by fun_prop)
  unfold scaledSquaredBallPotential powerDilationBallProb
  rw [integral_map hT.aemeasurable (hc x).aestronglyMeasurable,
    integral_map hT.aemeasurable (hc x').aestronglyMeasurable]
  unfold powerUnitBallProb
  rw [integral_smul_measure,integral_smul_measure,←hmap]

/-- Every continuous squared-distance kernel has a continuous radial
potential on the normalized ball; compact boundedness yields domination
locally in r, for arbitrary fixed radius R. -/
theorem scaledSquaredBallPotential_continuous (e : E) (he : ‖e‖=1) (R : ℝ)
    (J : ℝ→ℝ) (hJ : Continuous J) :
    Continuous (scaledSquaredBallPotential e R J) := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let G : ℝ → E → ℝ := fun r y => J (‖r•e-R•y‖^2)
  have hcont : Continuous (fun r : ℝ => ∫ y, G r y ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(|r|+1+|R|)^2)).exists_bound_of_continuousOn
      hJ.continuousOn
    apply continuousAt_of_dominated (bound:=fun _ : E => C)
    · exact Eventually.of_forall (fun s => (hJ.comp (by fun_prop : Continuous
        (fun y : E => ‖s•e-R•y‖^2))).aestronglyMeasurable)
    · filter_upwards [Metric.ball_mem_nhds r (by norm_num : 0<(1:ℝ))] with s hs
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with y hy
      have hyN : ‖y‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hy
      have hsN : |s-r|<1 := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have habs : |s|≤|r|+1 := by
        calc
          _ = |(s-r)+r| := by ring_nf
          _ ≤ |s-r|+|r| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hnorm : ‖s•e-R•y‖≤|r|+1+|R| := by
        calc
          _ ≤ ‖s•e‖+‖R•y‖ := norm_sub_le _ _
          _ = |s|+|R| * ‖y‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,mul_one]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hyN (abs_nonneg R)
            linarith
      exact hC _ ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) hnorm 2⟩
    · exact integrable_const _
    · exact ae_of_all _ (fun y => (hJ.comp (by fun_prop : Continuous
        (fun s : ℝ => ‖s•e-R•y‖^2))).continuousAt)
  have hEq : scaledSquaredBallPotential e R J =
    fun r => (((volume:Measure E) (closedBall (0:E) 1))⁻¹).toReal*(∫ y, G r y ∂μ) := by
    funext r
    unfold scaledSquaredBallPotential powerDilationBallProb powerUnitBallProb
    have hT : Measurable (fun y : E => R•y) := by fun_prop
    have hf : Continuous (fun y : E => J (‖r•e-y‖^2)) := hJ.comp (by fun_prop)
    rw [integral_map hT.aemeasurable hf.aestronglyMeasurable,
      integral_smul_measure,smul_eq_mul]
  rw [hEq]
  exact continuous_const.mul hcont

theorem shiftedSquaredProfile_scale {R a p z : ℝ} (hR : 0<R) (ha : 0≤a) (hz : 0≤z) :
    shiftedSquaredProfile a p (R^2*z) =
      (R^2)^p*shiftedSquaredProfile (a/R^2) p z := by
  have hR2 : 0<R^2 := sq_pos_of_pos hR
  have hdiv : 0≤a/R^2 := div_nonneg ha hR2.le
  have h1 : a+R^2*z=R^2*(a/R^2+z) := by field_simp [hR.ne']
  have h2 : a=R^2*(a/R^2) := (mul_div_cancel₀ a hR2.ne').symm
  unfold shiftedSquaredProfile
  rw [h1,Real.mul_rpow hR2.le (add_nonneg hdiv hz)]
  conv_lhs =>
    arg 2
    rw [h2,Real.mul_rpow hR2.le hdiv]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_sqrt_distance_sq (e y : E) {R u : ℝ} (hR : 0<R) :
    ‖√u • e-R•y‖^2=R^2*‖√(R⁻¹^2*u) • e-y‖^2 := by
  have h : R • (√(R⁻¹^2*u) • e-y)=√u • e-R•y := by
    rw [smul_sub,smul_smul,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hR.le)]
    rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  rw [←h,norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]

def scaledShiftedBallPotential (e : E) (R a p r : ℝ) : ℝ :=
  scaledSquaredBallPotential e R (shiftedSquaredProfile a p) r

def scaledMixedBallPotential (e : E) (R a b p q r : ℝ) : ℝ :=
  scaledSquaredBallPotential e R (fun z => shiftedSquaredProfile a p z*shiftedSquaredProfile b q z) r

theorem scaledShiftedBallPotential_sq_eq (e : E) {R a p : ℝ} (hR : 0<R) (ha : 0≤a)
    (hp : 0≤p) (u : ℝ) :
    scaledShiftedBallPotential e R a p (√u) =
      ((R^2)^p*((volume : Measure E).real (closedBall (0:E) 1))⁻¹) *
        ambientShiftedBallPotential e (a/R^2) p (R⁻¹^2*u) := by
  have hT : Measurable (fun y : E => R•y) := by fun_prop
  have hc : Continuous (fun y : E => shiftedSquaredProfile a p (‖√u • e-y‖^2)) :=
    (shiftedSquaredProfile_continuous a p hp).comp (by fun_prop)
  unfold scaledShiftedBallPotential scaledSquaredBallPotential powerDilationBallProb
  rw [integral_map hT.aemeasurable hc.aestronglyMeasurable]
  have hfun (y:E) : shiftedSquaredProfile a p (‖√u • e-R•y‖^2) =
      (R^2)^p * shiftedSquaredProfile (a/R^2) p (‖√(R⁻¹^2*u) • e-y‖^2) := by
    rw [scaled_sqrt_distance_sq e y hR,shiftedSquaredProfile_scale hR ha (sq_nonneg _)]
  simp_rw [hfun]
  unfold powerUnitBallProb ambientShiftedBallPotential
  rw [integral_const_mul,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [Measure.real]
  ring

theorem scaledMixedBallPotential_sq_eq (e : E) {R a b p q : ℝ} (hR : 0<R)
    (ha : 0≤a) (hb : 0≤b) (hp : 0≤p) (hq : 0≤q) (u : ℝ) :
    scaledMixedBallPotential e R a b p q (√u) =
      (((R^2)^p*(R^2)^q)*((volume : Measure E).real (closedBall (0:E) 1))⁻¹) *
        ambientMixedBallPotential e (a/R^2) (b/R^2) p q (R⁻¹^2*u) := by
  have hT : Measurable (fun y : E => R•y) := by fun_prop
  have hc : Continuous (fun y : E => shiftedSquaredProfile a p (‖√u • e-y‖^2)*
      shiftedSquaredProfile b q (‖√u • e-y‖^2)) :=
    ((shiftedSquaredProfile_continuous a p hp).comp (by fun_prop)).mul
      ((shiftedSquaredProfile_continuous b q hq).comp (by fun_prop))
  unfold scaledMixedBallPotential scaledSquaredBallPotential powerDilationBallProb
  rw [integral_map hT.aemeasurable hc.aestronglyMeasurable]
  have hfun (y:E) : shiftedSquaredProfile a p (‖√u • e-R•y‖^2)*
      shiftedSquaredProfile b q (‖√u • e-R•y‖^2) =
      ((R^2)^p*(R^2)^q)*(shiftedSquaredProfile (a/R^2) p (‖√(R⁻¹^2*u) • e-y‖^2)*
        shiftedSquaredProfile (b/R^2) q (‖√(R⁻¹^2*u) • e-y‖^2)) := by
    rw [scaled_sqrt_distance_sq e y hR,shiftedSquaredProfile_scale hR ha (sq_nonneg _),
      shiftedSquaredProfile_scale hR hb (sq_nonneg _)]
    ring
  simp_rw [hfun]
  unfold powerUnitBallProb ambientMixedBallPotential
  rw [integral_const_mul,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [Measure.real]
  ring

theorem scaledShiftedBallPotential_concave_sq (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a p : ℝ} (hR : 0<R)
    (ha : 0≤a) (hp1 : 1/2≤p) (hp2 : p≤1) :
    ConcaveOn ℝ (Ici 0) (fun u => scaledShiftedBallPotential e R a p (√u)) := by
  simp_rw [scaledShiftedBallPotential_sq_eq e hR ha (by linarith : 0≤p)]
  exact concaveOn_nonneg_scaled
    (ambientShiftedBallPotential_concave e he hd (div_nonneg ha (sq_nonneg _)) hp1 hp2)
    (sq_nonneg R⁻¹) (by positivity)

theorem scaledMixedBallPotential_convex_sq (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a b p q : ℝ} (hR : 0<R) (ha : 0≤a) (hb : 0≤b)
    (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1) :
    ConvexOn ℝ (Ici 0) (fun u => scaledMixedBallPotential e R a b p q (√u)) := by
  simp_rw [scaledMixedBallPotential_sq_eq e hR ha hb (by linarith : 0≤p) (by linarith : 0≤q)]
  exact convexOn_nonneg_scaled
    (ambientMixedBallPotential_convex e he hd (div_nonneg ha (sq_nonneg _))
      (div_nonneg hb (sq_nonneg _)) hp1 hp2 hq1 hq2)
    (sq_nonneg R⁻¹) (by positivity)

#print axioms scaledSquaredBallPotential_actual
#print axioms scaledSquaredBallPotential_continuous
#print axioms shiftedSquaredProfile_scale
#print axioms scaled_sqrt_distance_sq
#print axioms scaledShiftedBallPotential_sq_eq
#print axioms scaledMixedBallPotential_sq_eq
#print axioms scaledShiftedBallPotential_concave_sq
#print axioms scaledMixedBallPotential_convex_sq
end
end PowerDistance
