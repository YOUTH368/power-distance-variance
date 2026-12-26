/- SPDX-License-Identifier: MIT -/
import PowerRadiusLawCross
import ConvexGeometryCore
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem boundedLaws_pairPower_integrable
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {r t q : ℝ} (_hr : 0≤r) (_ht : 0≤t) (hq : 0≤q)
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ r) (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t) :
    Integrable (fun z : E×E => dist z.1 z.2^q) (α.prod β) := by
  have hc : Continuous (fun z : E×E => dist z.1 z.2^q) :=
    continuous_dist.rpow_const (fun _ => Or.inr hq)
  apply Integrable.of_bound hc.aestronglyMeasurable ((r+t)^q)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=α) (ν:=β)).tendsto_ae.eventually hα,
    (Measure.quasiMeasurePreserving_snd (μ:=α) (ν:=β)).tendsto_ae.eventually hβ] with z hz hz'
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  apply Real.rpow_le_rpow dist_nonneg _ hq
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add hz hz')

theorem powerUnitBallProb_norm_bound :
    ∀ᵐ x : E ∂(powerUnitBallProb : Measure E), ‖x‖ ≤ 1 := by
  unfold powerUnitBallProb
  rw [←Measure.restrict_smul]
  filter_upwards [ae_restrict_mem (μ:=((volume:Measure E) (closedBall (0:E) 1))⁻¹ • volume)
    (s:=closedBall (0:E) 1) measurableSet_closedBall] with x hx
  simpa [mem_closedBall,dist_zero_right] using hx

theorem powerDilationBallProb_norm_bound {a : ℝ} (ha : 0≤a) :
    ∀ᵐ x : E ∂(powerDilationBallProb a : Measure E), ‖x‖ ≤ a := by
  unfold powerDilationBallProb
  have hm : Measurable (fun x:E => a•x) := by fun_prop
  rw [ae_map_iff hm.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
  filter_upwards [powerUnitBallProb_norm_bound (E:=E)] with x hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha hx

/-- A closed star body inside the unit ball has an actual radial squared-scale
law, a positive scale mean, and exact second moment relation. -/
theorem closedStarBody_power_radius_law (K : Set E) (hK : IsClosed K)
    (h0 : 0∈K) (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0:E) 1)
    (hd : 2≤Module.finrank ℝ E) (hvol : (volume:Measure E) K ≠ 0) :
    let α := ConvexDistancePolar.normalizedVolume K
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsProbabilityMeasure α ∧
      RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν ∧
      (Filter.Eventually (fun s:ℝ => s∈Ioc 0 1) (ae ν)) ∧
      Integrable (fun s:ℝ => s) ν ∧
      0 < (∫ s, s ∂ν) ∧ (∫ s, s ∂ν) ≤ 1 ∧
      (∫ x : E, ‖x‖^2 ∂α) =
        (∫ s, s ∂ν) * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)) := by
  dsimp only
  obtain ⟨hv,hαeq⟩ := ConvexDistancePolar.unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  obtain ⟨ν,hν,hα,hLaw,hs,hsI,hm,hm1,_,_⟩ :=
    ConvexDistancePolar.starBody_exists_squared_scale K hK h0 hstar hsub (by omega) hv
  change _ = ConvexDistancePolar.normalizedVolume K at hαeq
  rw [hαeq] at hα hLaw
  have hLaw' : RadiusLawFubini.RadiusLaw (ConvexDistancePolar.normalizedVolume K)
      (powerUnitBallProb : Measure E) ν := hLaw
  let _ : IsProbabilityMeasure ν := hν
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume K) := hα
  exact ⟨ν,hν,hα,hLaw',hs,hsI,hm,hm1,
    RadiusLawFubini.radial_law_second_moment _ _ ν (hs.mono fun _ hs' => hs'.1.le) hLaw'⟩

/-- Actual cross moments for a verified bounded closed star body, no
unproved radius-law or integrability hypotheses exposed. -/
theorem closedStarBody_power_cross_moment_comparison (K : Set E) (hK : IsClosed K)
    (h0 : 0∈K) (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0:E) 1)
    (hd : 2≤Module.finrank ℝ E) (hvol : (volume:Measure E) K ≠ 0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) :
    let α := ConvexDistancePolar.normalizedVolume K
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ IsProbabilityMeasure α ∧
      (∫ x : E, ‖x‖^2 ∂α) = m * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)) ∧
      (Filter.Eventually (fun x:E => ‖x‖ ≤ 1) (ae α)) ∧
      (Filter.Eventually (fun x:E => ‖x‖ ≤ √m) (ae (powerDilationBallProb (√m)))) ∧
      pairPowerCross α (powerDilationBallProb (√m)) p ≤
        pairPowerMoment (powerDilationBallProb (√m) : Measure E) p ∧
      pairPowerMoment (powerDilationBallProb (√m) : Measure E) (2*p) ≤
        pairPowerCross α (powerDilationBallProb (√m)) (2*p) := by
  dsimp only
  let α := ConvexDistancePolar.normalizedVolume K
  obtain ⟨ν,hν,hα,hLaw,hs,hsI,hm,hm1,hQ⟩ := closedStarBody_power_radius_law K hK h0 hstar hsub hd hvol
  let _ : IsProbabilityMeasure α := hα
  let _ : IsProbabilityMeasure ν := hν
  let m := ∫ s,s ∂ν
  let β : Measure E := powerDilationBallProb (√m)
  have hαb : ∀ᵐ x ∂α, ‖x‖ ≤ 1 := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet] with x hx
    simpa [mem_closedBall,dist_zero_right] using hsub hx
  have hβb : ∀ᵐ x ∂β, ‖x‖ ≤ √m := powerDilationBallProb_norm_bound (Real.sqrt_nonneg _)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨e,he⟩ := exists_norm_eq (E:=E) (show 0≤(1:ℝ) from zero_le_one)
  have hcross := pairPowerCross_radius_law α ν hLaw (hs.mono fun _ hs' => hs'.1.le) hsI hm e he hd hp1 hp2
    (boundedLaws_pairPower_integrable α β zero_le_one (Real.sqrt_nonneg _) (by linarith) hαb hβb)
    (boundedLaws_pairPower_integrable α β zero_le_one (Real.sqrt_nonneg _) (by linarith) hαb hβb)
    (boundedLaws_pairPower_integrable β β (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith) hβb hβb)
    (boundedLaws_pairPower_integrable β β (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith) hβb hβb)
  exact ⟨m,hm,hm1,hα,hQ,hαb,hβb,hcross⟩

#print axioms boundedLaws_pairPower_integrable
#print axioms powerUnitBallProb_norm_bound
#print axioms powerDilationBallProb_norm_bound
#print axioms closedStarBody_power_radius_law
#print axioms closedStarBody_power_cross_moment_comparison
end PowerDistance
