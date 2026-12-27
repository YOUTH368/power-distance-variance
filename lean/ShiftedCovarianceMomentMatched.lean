/- SPDX-License-Identifier: MIT -/
import ObservableCovarianceDilation
import ShiftedScaledBallCurvature
import BoundedMixedShiftedEnergy
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual covariance comparator for a bounded centered radial-scale
law. No unproven curvature or energy assumptions remain. -/
theorem shiftedCovariance_momentMatched (hd : 2 ≤ Module.finrank ℝ E)
    (α : Measure E) [IsProbabilityMeasure α] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s:ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s:ℝ => s) ν)
    (hm : 0 < ∫ s,s ∂ν) {R a b p q : ℝ} (hR : 0 ≤ R)
    (hα : Filter.Eventually (fun x:E => ‖x‖ ≤ R) (ae α))
    (hc : (∫ x:E, x ∂α)=0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    pairObservableCovariance (powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E)
      (shiftedBallObservable a (p/2)) (shiftedBallObservable b (q/2)) ≤
    pairObservableCovariance α (shiftedBallObservable a (p/2)) (shiftedBallObservable b (q/2)) := by
  let r := √(∫ s,s ∂ν)
  let β : Measure E := powerDilationBallProb r
  let _ : IsProbabilityMeasure β := powerDilationBallProb_isProbabilityMeasure _
  have hr : 0 < r := Real.sqrt_pos.2 hm
  have hβ : ∀ᵐ x ∂β, ‖x‖ ≤ r := powerDilationBallProb_norm_bound hr.le
  have hcβ : (∫ x:E, x ∂β)=0 := (ConvexDistancePolar.unitBallProb_dilation_data (E:=E) r hr).2.2.2.1
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨e,he⟩ := exists_norm_eq (E:=E) (show 0≤(1:ℝ) from zero_le_one)
  let f := shiftedBallObservable a (p/2)
  let g := shiftedBallObservable b (q/2)
  let P := scaledShiftedBallPotential e r a (p/2)
  let Q := scaledShiftedBallPotential e r b (q/2)
  let S := scaledMixedBallPotential e r a b (p/2) (q/2)
  have hp : 0 < p/2 := by linarith
  have hq : 0 < q/2 := by linarith
  have hf := shiftedBallObservable_continuous a hp
  have hg := shiftedBallObservable_continuous b hq
  have hnon {c t : ℝ} (hct : 0 ≤ c) (ht : 0 ≤ t) (d : ℝ) : 0 ≤ shiftedBallObservable c t d := by
    unfold shiftedBallObservable
    exact sub_nonneg.2 (Real.rpow_le_rpow hct (le_add_of_nonneg_right (sq_nonneg _)) ht)
  have hf0 := shiftedSquaredProfile_continuous a (p/2) hp.le
  have hg0 := shiftedSquaredProfile_continuous b (q/2) hq.le
  have hfg0 : Continuous (fun z => shiftedSquaredProfile a (p/2) z * shiftedSquaredProfile b (q/2) z) := hf0.mul hg0
  have hP : Continuous P := scaledSquaredBallPotential_continuous e he r _ hf0
  have hQ : Continuous Q := scaledSquaredBallPotential_continuous e he r _ hg0
  have hS : Continuous S := scaledSquaredBallPotential_continuous e he r _ hfg0
  have hCP : ConcaveOn ℝ (Ici 0) (fun u=>P (√u)) :=
    scaledShiftedBallPotential_concave_sq e he hd hr ha (by linarith) (by linarith)
  have hCQ : ConcaveOn ℝ (Ici 0) (fun u=>Q (√u)) :=
    scaledShiftedBallPotential_concave_sq e he hd hr hb (by linarith) (by linarith)
  have hCS : ConvexOn ℝ (Ici 0) (fun u=>S (√u)) :=
    scaledMixedBallPotential_convex_sq e he hd hr ha hb (by linarith) (by linarith) (by linarith) (by linarith)
  have hAP (x:E) : (∫ y:E, f (dist x y) ∂β)=P ‖x‖ := by
    simpa only [f,β,P,scaledShiftedBallPotential,shiftedBallObservable,shiftedSquaredProfile,dist_eq_norm] using
      scaledSquaredBallPotential_actual e he r _ hf0 x
  have hAQ (x:E) : (∫ y:E, g (dist x y) ∂β)=Q ‖x‖ := by
    simpa only [g,β,Q,scaledShiftedBallPotential,shiftedBallObservable,shiftedSquaredProfile,dist_eq_norm] using
      scaledSquaredBallPotential_actual e he r _ hg0 x
  have hAS (x:E) : (∫ y:E, f (dist x y)*g (dist x y) ∂β)=S ‖x‖ := by
    simpa only [f,g,β,S,scaledMixedBallPotential,shiftedBallObservable,shiftedSquaredProfile,dist_eq_norm] using
      scaledSquaredBallPotential_actual e he r _ hfg0 x
  obtain ⟨hE1,hE2,hE3⟩ := boundedCentered_shiftedPair_energySigns hd α β hR hr.le
    ha hb hp1 hp2 hq1 hq2 hα hβ hc hcβ
  exact pairObservableCovariance_radius_law_compare α ν hLaw hs hsI hα f g P Q S
    hf hg (fun d _ => hnon ha hp.le d) (fun d _ => hnon hb hq.le d)
    hP hQ hS hCP hCQ hCS hAP hAQ hAS hE1 hE2 hE3

#print axioms shiftedCovariance_momentMatched
end PowerDistance
