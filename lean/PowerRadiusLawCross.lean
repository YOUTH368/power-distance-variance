/- SPDX-License-Identifier: MIT -/
import ScaledBallPowerPotential
import PowerDistanceComparison
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

instance powerDilationBallProb_isProbabilityMeasure (a : ℝ) :
    IsProbabilityMeasure (powerDilationBallProb a : Measure E) := by
  unfold powerDilationBallProb
  exact Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun x : E => a • x)).aemeasurable

/-- Actual pair moment Fubini for the cross-law Haar ball. -/
theorem pairPowerCross_ball_radial
    (α : Measure E) [IsProbabilityMeasure α]
    (e : E) (he : ‖e‖=1) {a q : ℝ} (ha : 0<a) (hq : 0≤q)
    (hI : Integrable (fun z : E×E => dist z.1 z.2^q)
      (α.prod (powerDilationBallProb a))) :
    Integrable (fun x : E => scaledBallPowerPotential e q a ‖x‖) α ∧
    pairPowerCross α (powerDilationBallProb a) q =
      ∫ x : E, scaledBallPowerPotential e q a ‖x‖ ∂α := by
  have hFubini := hI.integral_prod_left
  have hEq (x:E) : (∫ y : E, dist x y^q ∂(powerDilationBallProb a)) =
      scaledBallPowerPotential e q a ‖x‖ := by
    simp only [dist_eq_norm]
    exact scaledBallPowerPotential_actual e he ha hq x
  constructor
  · exact hFubini.congr (ae_of_all _ hEq)
  · rw [pairPowerCross,integral_prod _ hI]
    exact integral_congr_ae (ae_of_all _ hEq)

/-- Two actual independent-pair cross moments bound the same-ball moments,
when the competitor has a radial squared-scale law matching this ball. -/
theorem pairPowerCross_radius_law
    (α : Measure E) [IsProbabilityMeasure α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s : ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s : ℝ => s) ν)
    (hm : 0 < ∫ s, s ∂ν)
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2)
    (hI : Integrable (fun z : E×E => dist z.1 z.2^p)
      (α.prod (powerDilationBallProb (√(∫ s,s ∂ν)))))
    (hI2 : Integrable (fun z : E×E => dist z.1 z.2^(2*p))
      (α.prod (powerDilationBallProb (√(∫ s,s ∂ν)))))
    (hJ : Integrable (fun z : E×E => dist z.1 z.2^p)
      ((powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E).prod (powerDilationBallProb (√(∫ s,s ∂ν)))))
    (hJ2 : Integrable (fun z : E×E => dist z.1 z.2^(2*p))
      ((powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E).prod (powerDilationBallProb (√(∫ s,s ∂ν))))) :
    pairPowerCross α (powerDilationBallProb (√(∫ s,s ∂ν))) p ≤
      pairPowerMoment (powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E) p ∧
    pairPowerMoment (powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E) (2*p) ≤
      pairPowerCross α (powerDilationBallProb (√(∫ s,s ∂ν))) (2*p) := by
  let a := √(∫ s,s ∂ν)
  let β : Measure E := powerDilationBallProb a
  have ha : 0<a := Real.sqrt_pos.2 hm
  have := powerDilationBallProb_isProbabilityMeasure (E:=E) a
  have hβ : IsProbabilityMeasure β := this
  let _ := hβ
  obtain ⟨hA,hC⟩ := pairPowerCross_ball_radial α e he ha (by linarith : 0≤p) hI
  obtain ⟨hA2,hC2⟩ := pairPowerCross_ball_radial α e he ha (by linarith : 0≤2*p) hI2
  obtain ⟨hB,hD⟩ := pairPowerCross_ball_radial β e he ha (by linarith : 0≤p) hJ
  obtain ⟨hB2,hD2⟩ := pairPowerCross_ball_radial β e he ha (by linarith : 0≤2*p) hJ2
  have h := scaledBallPowerPotential_radius_law_bounds α β ν hLaw hs hsI rfl e he hd ha hp1 hp2
    hA hB hA2 hB2
  change pairPowerCross α β p ≤ pairPowerMoment β p ∧ pairPowerMoment β (2*p) ≤ pairPowerCross α β (2*p)
  change pairPowerMoment β p = _ at hD
  change pairPowerMoment β (2*p) = _ at hD2
  rw [hC,hC2,hD,hD2]
  exact h

#print axioms pairPowerCross_ball_radial
#print axioms pairPowerCross_radius_law
end PowerDistance
