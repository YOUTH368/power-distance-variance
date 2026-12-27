/- SPDX-License-Identifier: MIT -/
import ObservableRadiusComparison
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- General actual covariance transfer under low and high radial potential
curvatures and signed-energy inequalities. -/
theorem pairObservableCovariance_radius_law_compare
    (α : Measure E) [IsProbabilityMeasure α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s:ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s:ℝ => s) ν)
    {R : ℝ} (hα : Filter.Eventually (fun x:E => ‖x‖ ≤ R) (ae α))
    (f g P Q S : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfn : ∀ r, 0 ≤ r → 0 ≤ f r) (hgn : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hP : Continuous P) (hQ : Continuous Q) (hS : Continuous S)
    (hCP : ConcaveOn ℝ (Ici 0) (fun s=>P (√s)))
    (hCQ : ConcaveOn ℝ (Ici 0) (fun s=>Q (√s)))
    (hCS : ConvexOn ℝ (Ici 0) (fun s=>S (√s))) :
    let β : Measure E := powerDilationBallProb (√(∫ s,s ∂ν))
    (∀ x:E, (∫ y:E, f (dist x y) ∂β)=P ‖x‖) →
    (∀ x:E, (∫ y:E, g (dist x y) ∂β)=Q ‖x‖) →
    (∀ x:E, (∫ y:E, f (dist x y)*g (dist x y) ∂β)=S ‖x‖) →
    observableEnergy (pairObservableMoment α f) (pairObservableMoment β f)
      (pairObservableCross α β f) ≤ 0 →
    observableEnergy (pairObservableMoment α g) (pairObservableMoment β g)
      (pairObservableCross α β g) ≤ 0 →
    0 ≤ observableEnergy (pairObservableMoment α (fun r=>f r*g r))
      (pairObservableMoment β (fun r=>f r*g r)) (pairObservableCross α β (fun r=>f r*g r)) →
    pairObservableCovariance β f g ≤ pairObservableCovariance α f g := by
  dsimp only
  intro haP haQ haS hE1 hE2 hE3
  let β : Measure E := powerDilationBallProb (√(∫ s,s ∂ν))
  let _ : IsProbabilityMeasure β := powerDilationBallProb_isProbabilityMeasure _
  have hβ : ∀ᵐ x ∂β, ‖x‖ ≤ √(∫ s,s ∂ν) := powerDilationBallProb_norm_bound (Real.sqrt_nonneg _)
  let fg := fun r=>f r*g r
  have hfg : Continuous fg := hf.mul hg
  have hA (F : ℝ→ℝ) (hF : Continuous F) := boundedLaws_pairObservable_integrable α α hα hα F hF
  have hB (F : ℝ→ℝ) (hF : Continuous F) := boundedLaws_pairObservable_integrable β β hβ hβ F hF
  have hAB (F : ℝ→ℝ) (hF : Continuous F) := boundedLaws_pairObservable_integrable α β hα hβ F hF
  have hX := pairObservableCross_radius_law_le α ν hLaw hs hsI f P hP hCP haP (hAB f hf) (hB f hf)
  have hY := pairObservableCross_radius_law_le α ν hLaw hs hsI g Q hQ hCQ haQ (hAB g hg) (hB g hg)
  have hZ := pairObservableCross_radius_law_ge α ν hLaw hs hsI fg S hS hCS haS (hAB fg hfg) (hB fg hfg)
  exact pairObservableCovariance_compare_cross α β f g hfn hgn (hA f hf) (hA g hg) (hA fg hfg)
    (hB f hf) (hB g hg) (hB fg hfg) hX hE1 hY hE2 hZ hE3

#print axioms pairObservableCovariance_radius_law_compare
end PowerDistance
