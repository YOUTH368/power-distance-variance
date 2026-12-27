/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open ConvexDistancePolar

/-- Actual radial law on the directional probability measure of the unit
ball: its rho^d integral equals the relative volume, and its rho^(d+2)
integral gives the normalized second moment. No radial-coordinate or
smooth boundary assumption beyond closed star shape is introduced. -/
theorem starRadial_volume_moment
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0:E) 1) (hd : 0<Module.finrank ℝ E)
    (hvol : (volume:Measure E) K≠0) :
    let μ := (unitBallProb : Measure E)
    let σ := μ.map rayDirection
    let ρ := starRayLength K
    let n := Module.finrank ℝ E
    μ.real K = (∫ u, (ρ u)^n ∂σ) ∧
    (∫ x:E, ‖x‖^2 ∂normalizedVolume K) =
      ((∫ u, (ρ u)^(n+2) ∂σ)/μ.real K) * (∫ x:E,‖x‖^2 ∂μ) := by
  dsimp only
  let μ := (unitBallProb : Measure E)
  let σ := μ.map rayDirection
  let ν := μ.map (fun x:E => ‖x‖)
  let ρ := starRayLength K
  let n := Module.finrank ℝ E
  let c := ((volume:Measure E) (closedBall (0:E) 1))⁻¹
  let w : E → ℝ≥0∞ := fun u => ENNReal.ofReal ((ρ u)^n)
  let α := (μ K)⁻¹ • μ.restrict K
  let τ := (μ K)⁻¹ • σ.withDensity w
  have hμ : μ=(c • (volume:Measure E)).restrict (closedBall (0:E) 1) := by
    dsimp only [μ,c,unitBallProb]; rw [Measure.restrict_smul]
  have hz : μ {0}=0 := unitBallProb_zero_singleton hd
  let _ : IsProbabilityMeasure μ := unitBallProb_isProbabilityMeasure
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρnon : ∀ u, 0≤ρ u := fun u => (starRayLength_mem K hK h0 u).1.1
  have hw : Measurable w := (hρ.pow_const n).ennreal_ofReal
  have hwfin : ∀ᵐ u ∂σ, w u<∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwr (u:E) : (w u).toReal=(ρ u)^n := ENNReal.toReal_ofReal (pow_nonneg (hρnon u) _)
  obtain ⟨hμK,hαK⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  change μ K≠0 at hμK
  change α=normalizedVolume K at hαK
  have hmix := lintegral_starBody_radius_scale_mixture c μ hμ hz hd K hK h0 hstar hsub
    (fun _ => 1) measurable_const
  change (∫⁻ x in K, (1:ℝ≥0∞) ∂μ) =
    ∫⁻ u, ∫⁻ t, (1:ℝ≥0∞) ∂ν ∂(σ.withDensity w) at hmix
  simp only [lintegral_const,measure_univ,one_mul,Measure.restrict_apply_univ] at hmix
  have hmass : μ K=(σ.withDensity w) univ := hmix
  have hmassR : (μ.real K)=(σ.withDensity w).real univ := congrArg ENNReal.toReal hmass
  have hvolInt := integral_withDensity_eq_integral_toReal_smul hw hwfin (fun _ : E => (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,hwr] at hvolInt
  have hvolume : μ.real K=∫ u, (ρ u)^n ∂σ := hmassR.trans hvolInt
  obtain ⟨hτ,hα,hprod,_,_⟩ := starBody_radius_map_eq_scale_product c μ hμ hz hd
    K hK h0 hstar hsub hμK
  change IsProbabilityMeasure τ at hτ
  change IsProbabilityMeasure α at hα
  let _ : IsProbabilityMeasure τ := hτ
  let _ : IsProbabilityMeasure α := hα
  change α.map (fun x:E => ‖x‖) =
    (τ.prod ν).map (fun z:E×ℝ => ρ z.1*z.2) at hprod
  have hM := radial_product_second_moment α τ ν ρ hρ continuous_norm.measurable hprod
  have hνmom : (∫ t:ℝ,t^2 ∂ν)=(∫ x:E, ‖x‖^2 ∂μ) := by
    dsimp only [ν]
    have hmeas : Continuous (fun t:ℝ => t^2) := continuous_id.pow 2
    exact integral_map continuous_norm.measurable.aemeasurable hmeas.aestronglyMeasurable
  have hτmom : (∫ u,(ρ u)^2 ∂τ)=(∫ u,(ρ u)^(n+2) ∂σ)/μ.real K := by
    dsimp only [τ]
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hw hwfin]
    simp only [smul_eq_mul,hwr,←pow_add,div_eq_inv_mul]
    rfl
  rw [hαK,hνmom,hτmom] at hM
  exact ⟨hvolume,hM⟩

#print axioms starRadial_volume_moment
end
end PowerDistance
