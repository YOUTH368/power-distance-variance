/- SPDX-License-Identifier: MIT -/
import PowerDistanceAmbientEndpoint
import BoundedClosedStarPowerVariance
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem boundedLaw_projection_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (_hr : 0≤r) (hb : ∀ᵐ x ∂μ, ‖x‖≤r) (z : E) (n : ℕ) :
    Integrable (fun x => ⟪x,z⟫_ℝ^n) μ := by
  apply Integrable.of_bound (show Continuous (fun x:E => ⟪x,z⟫_ℝ^n) by fun_prop).aestronglyMeasurable
    ((r*‖z‖)^n)
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) n

omit [FiniteDimensional ℝ E] in
theorem boundedLaw_projection_fourthMoments (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0≤r) (hb : ∀ᵐ x ∂μ, ‖x‖≤r) (z : E) :
    FourthMoments μ (fun x => ⟪x,z⟫_ℝ) := by
  refine ⟨?_,boundedLaw_projection_integrable μ hr hb z 2,
    boundedLaw_projection_integrable μ hr hb z 3,boundedLaw_projection_integrable μ hr hb z 4⟩
  simpa only [pow_one] using boundedLaw_projection_integrable μ hr hb z 1

theorem boundedLaw_projection_mean_zero (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hb : ∀ᵐ x ∂μ, ‖x‖≤r)
    (hc : (∫ x : E, x ∂μ)=0) (z : E) :
    (∫ x : E, ⟪x,z⟫_ℝ ∂μ)=0 := by
  have hi : Integrable (fun x:E => x) μ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable r hb
  have hh := (innerSL ℝ z).integral_comp_comm hi
  simpa only [innerSL_apply_apply,real_inner_comm z, hc, inner_zero_right,inner_zero_left] using hh

theorem boundedCenteredPowerEnergySigns_actual (hd : 2≤Module.finrank ℝ E)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) : BoundedCenteredPowerEnergySigns E p := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖=1 := by
    dsimp [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  intro α β _ _ r t hr ht ha hb hca hcb
  have hpow (q : ℝ) (hq : 0≤q) :=
    And.intro (boundedLaws_pairPower_integrable α α hr hr hq ha ha)
      (And.intro (boundedLaws_pairPower_integrable β β ht ht hq hb hb)
        (boundedLaws_pairPower_integrable α β hr ht hq ha hb))
  have hα := boundedLaw_projection_fourthMoments α hr ha
  have hβ := boundedLaw_projection_fourthMoments β ht hb
  have hm (z:E) : (∫ y:E, ⟪y,z⟫_ℝ ∂α)=(∫ y:E, ⟪y,z⟫_ℝ ∂β) := by
    rw [boundedLaw_projection_mean_zero α ha hca, boundedLaw_projection_mean_zero β hb hcb]
  have hzero : signedKernelEnergy α β (fun z:E×E => dist z.1 z.2^(2:ℝ))=0 := by
    obtain ⟨h1,h2,h3⟩ := hpow 2 (by norm_num)
    exact ambientPowerEnergy_two_zero E α β e he hd h1 h2 h3
      (fun z => (hα z).1) (fun z => (hβ z).1) (fun z => (hα z).2.1) (fun z => (hβ z).2.1) hm
  change signedKernelEnergy α β (fun z:E×E => dist z.1 z.2^p) ≤ 0 ∧
    0 ≤ signedKernelEnergy α β (fun z:E×E => dist z.1 z.2^(2*p))
  constructor
  · rcases lt_or_eq_of_le hp2 with hp | hp
    · obtain ⟨h1,h2,h3⟩ := hpow p (by linarith)
      exact ambientPowerEnergy_nonpos E α β (by linarith) hp e he hd h1 h2 h3
    · rw [hp,hzero]
  · rcases eq_or_lt_of_le hp1 with hp | hp
    · rw [← hp,show (2:ℝ)*1=2 by norm_num,hzero]
    · rcases lt_or_eq_of_le hp2 with hp' | hp'
      · obtain ⟨h1,h2,h3⟩ := hpow (2*p) (by linarith)
        exact ambientPowerEnergy_nonneg E α β (by linarith) (by linarith) e he hd h1 h2 h3
          (fun z => (hα z).1) (fun z => (hβ z).1) (fun z => (hα z).2.1) (fun z => (hβ z).2.1) hm
      · rw [hp',show (2:ℝ)*2=4 by norm_num]
        obtain ⟨h1,h2,h3⟩ := hpow 4 (by norm_num)
        exact ambientPowerEnergy_four_nonneg E α β e he hd h1 h2 h3 hα hβ hm

/-- Actual all p∈[1,2] variance comparison of bounded closed centered
star bodies, with no unresolved signed energy premise. -/
theorem bounded_closedStarBody_power_variance
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hb : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume:Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume:Measure E) (closedBall (0:E) r)=(volume:Measure E) K ∧
      ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
      (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)))^p *
      pairPowerVariance (ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)) p ≤
      pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p :=
  bounded_closedStarBody_power_variance_of_energy_signs K hK h0 hstar hb hd hvol hcenter hp1 hp2
    (boundedCenteredPowerEnergySigns_actual hd hp1 hp2)

#print axioms boundedLaw_projection_integrable
#print axioms boundedLaw_projection_fourthMoments
#print axioms boundedLaw_projection_mean_zero
#print axioms boundedCenteredPowerEnergySigns_actual
#print axioms bounded_closedStarBody_power_variance
end
end PowerDistance
