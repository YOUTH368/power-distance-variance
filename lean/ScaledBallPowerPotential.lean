/- SPDX-License-Identifier: MIT -/
import NormalizedBallPowerPotential
import RadialPotentialComparison
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def powerUnitBallProb : Measure E :=
  ((volume : Measure E) (closedBall (0:E) 1))⁻¹ •
    (volume : Measure E).restrict (closedBall (0:E) 1)

instance powerUnitBallProb_isProbabilityMeasure : IsProbabilityMeasure (powerUnitBallProb : Measure E) := ⟨by
  simp only [powerUnitBallProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (measure_closedBall_pos (μ := (volume : Measure E)) 0 zero_lt_one))
    (measure_closedBall_lt_top.ne)⟩

def powerDilationBallProb (a : ℝ) : Measure E :=
  (powerUnitBallProb : Measure E).map (fun x : E => a • x)

def scaledBallPowerPotential (e : E) (q a r : ℝ) : ℝ :=
  a^q * normalizedBallPowerPotential e q (r/a)

theorem scaledBallPowerPotential_continuous (e : E) (he : ‖e‖=1)
    {q : ℝ} (hq : 0≤q) (a : ℝ) :
    Continuous (scaledBallPowerPotential e q a) :=
  continuous_const.mul ((normalizedBallPowerPotential_continuous e he hq).comp (continuous_id.div_const a))

theorem scaledBallPowerPotential_sq_eq (e : E) (q : ℝ) {a : ℝ} (ha : 0<a) (u : ℝ) :
    scaledBallPowerPotential e q a (√u) = a^q * normalizedBallPowerPotential e q (√(a⁻¹^2*u)) := by
  unfold scaledBallPowerPotential
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  rw [div_eq_mul_inv,mul_comm (√u)]

theorem scaledBallPowerPotential_concave_sq (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {a q : ℝ} (ha : 0<a) (h1 : 1≤q) (h2 : q≤2) :
    ConcaveOn ℝ (Ici 0) (fun u => scaledBallPowerPotential e q a (√u)) := by
  simp_rw [scaledBallPowerPotential_sq_eq e q ha]
  exact concaveOn_nonneg_scaled (normalizedBallPowerPotential_concave_sq e he hd h1 h2)
    (sq_nonneg a⁻¹) (Real.rpow_nonneg ha.le _)

theorem scaledBallPowerPotential_convex_sq (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {a q : ℝ} (ha : 0<a) (h2 : 2≤q) :
    ConvexOn ℝ (Ici 0) (fun u => scaledBallPowerPotential e q a (√u)) := by
  simp_rw [scaledBallPowerPotential_sq_eq e q ha]
  exact convexOn_nonneg_scaled (normalizedBallPowerPotential_convex_sq e he hd h2)
    (sq_nonneg a⁻¹) (Real.rpow_nonneg ha.le _)

theorem unitBallPowerPotential_radial (e : E) (he : ‖e‖=1)
    {q : ℝ} (hq : 0≤q) (x : E) :
    (∫ y : E, ‖x-y‖^q ∂(powerUnitBallProb : Measure E)) =
      normalizedBallPowerPotential e q ‖x‖ := by
  let x' := ‖x‖ • e
  have hxx : ‖x‖=‖x'‖ := by simp [x',norm_smul,he]
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-x'} : Set E)).orthogonal.reflection
  have hL : L x=x' := Submodule.reflection_sub hxx
  have hpre : L ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext z
    simp [mem_closedBall,dist_zero_right]
  let f : E → ℝ := fun z => ‖L x-z‖^q
  have hf : Continuous f :=
    (Real.continuous_rpow_const hq).comp ((continuous_const.sub continuous_id).norm)
  have hmap := setIntegral_map (μ:=(volume : Measure E)) (show MeasurableSet (closedBall (0:E) 1) from measurableSet_closedBall)
    hf.aestronglyMeasurable L.continuous.measurable.aemeasurable
  rw [L.measurePreserving.map_eq,hpre] at hmap
  have hfun (z:E) : f (L z)=‖x-z‖^q := by
    unfold f
    rw [←L.map_sub,L.norm_map]
  simp_rw [hfun] at hmap
  unfold f at hmap
  rw [hL] at hmap
  unfold powerUnitBallProb normalizedBallPowerPotential
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←hmap,div_eq_inv_mul]
  rfl

theorem scaledBallPowerPotential_actual (e : E) (he : ‖e‖=1)
    {a q : ℝ} (ha : 0<a) (hq : 0≤q) (x : E) :
    (∫ y : E, ‖x-y‖^q ∂(powerDilationBallProb a : Measure E)) =
      scaledBallPowerPotential e q a ‖x‖ := by
  let x' := a⁻¹ • x
  have hx : a • x' = x := by simp [x',smul_smul,mul_inv_cancel₀ ha.ne']
  have hT : Measurable (fun y : E => a • y) := by fun_prop
  unfold powerDilationBallProb scaledBallPowerPotential
  have hf : Continuous (fun y : E => ‖x-y‖^q) :=
    (Real.continuous_rpow_const hq).comp (continuous_const.sub continuous_id).norm
  rw [integral_map hT.aemeasurable hf.aestronglyMeasurable]
  have hfun (y : E) : ‖x-a•y‖^q=a^q * ‖x'-y‖^q := by
    rw [←hx,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.le,Real.mul_rpow ha.le (norm_nonneg _)]
  simp_rw [hfun]
  rw [integral_const_mul,unitBallPowerPotential_radial e he hq]
  simp [x',norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.le,div_eq_mul_inv,mul_comm]

theorem scaledBallPowerPotential_radius_law_bounds
    (α β : Measure E) [IsProbabilityMeasure α] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s : ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s : ℝ => s) ν)
    (hmap : β = powerDilationBallProb (√(∫ s, s ∂ν)))
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {a p : ℝ} (ha : 0<a) (hp1 : 1≤p) (hp2 : p≤2)
    (hA : Integrable (fun x : E => scaledBallPowerPotential e p a ‖x‖) α)
    (hB : Integrable (fun x : E => scaledBallPowerPotential e p a ‖x‖) β)
    (hA2 : Integrable (fun x : E => scaledBallPowerPotential e (2*p) a ‖x‖) α)
    (hB2 : Integrable (fun x : E => scaledBallPowerPotential e (2*p) a ‖x‖) β) :
    (∫ x : E, scaledBallPowerPotential e p a ‖x‖ ∂α) ≤
      (∫ x : E, scaledBallPowerPotential e p a ‖x‖ ∂β) ∧
    (∫ x : E, scaledBallPowerPotential e (2*p) a ‖x‖ ∂β) ≤
      (∫ x : E, scaledBallPowerPotential e (2*p) a ‖x‖ ∂α) := by
  refine ⟨RadialPotentialComparison.cross_test_le_dilation α β _ ν hLaw hs hsI _
    (scaledBallPowerPotential_continuous e he (by linarith) a)
    (scaledBallPowerPotential_concave_sq e he hd ha hp1 hp2) hA hB hmap,?_⟩
  have hneg := RadialPotentialComparison.cross_test_le_dilation α β _ ν hLaw hs hsI
    (fun r => -scaledBallPowerPotential e (2*p) a r)
    (scaledBallPowerPotential_continuous e he (by linarith) a).neg
    (scaledBallPowerPotential_convex_sq e he hd ha (by linarith)).neg hA2.neg hB2.neg hmap
  simpa only [integral_neg,neg_le_neg_iff] using hneg

#print axioms powerUnitBallProb_isProbabilityMeasure
#print axioms scaledBallPowerPotential_continuous
#print axioms scaledBallPowerPotential_sq_eq
#print axioms scaledBallPowerPotential_concave_sq
#print axioms scaledBallPowerPotential_convex_sq
#print axioms unitBallPowerPotential_radial
#print axioms scaledBallPowerPotential_actual
#print axioms scaledBallPowerPotential_radius_law_bounds
end PowerDistance
