/- SPDX-License-Identifier: MIT -/
import PairMixturePolarization
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Real
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The actual physical-distance observable moment under a measurable
similarity. This includes translation (c=1) and scaling. -/
theorem pairObservableMoment_map_similarity (μ:Measure E) [SFinite μ] (T:E→E) (hT:Measurable T)
    (c:ℝ) (hdist:∀ x y,dist (T x) (T y)=c*dist x y)
    (F:ℝ→ℝ) (hF:Continuous F) :
    pairObservableMoment (Measure.map T μ) F = pairObservableMoment μ (fun r=>F (c*r)) := by
  have hC : Continuous (fun z:E×E=>F (dist z.1 z.2)) := hF.comp continuous_dist
  unfold pairObservableMoment
  rw [Measure.map_prod_map μ μ hT hT,integral_map (hT.prodMap hT).aemeasurable
    hC.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  change F (dist (T z.1) (T z.2))= F (c*dist z.1 z.2)
  rw [hdist]

/-- Exact covariance reparametrization under a similarity. No moment or
integrability hypothesis is needed for the identity of actual integrals. -/
theorem pairObservableCovariance_map_similarity (μ:Measure E) [SFinite μ] (T:E→E) (hT:Measurable T)
    (c:ℝ) (hdist:∀ x y,dist (T x) (T y)=c*dist x y)
    (F G:ℝ→ℝ) (hF:Continuous F) (hG:Continuous G) :
    pairObservableCovariance (Measure.map T μ) F G =
      pairObservableCovariance μ (fun r=>F (c*r)) (fun r=>G (c*r)) := by
  unfold pairObservableCovariance
  rw [pairObservableMoment_map_similarity μ T hT c hdist F hF,
    pairObservableMoment_map_similarity μ T hT c hdist G hG]
  have hC : Continuous (fun z:E×E=>(F (dist z.1 z.2)-pairObservableMoment μ (fun r=>F (c*r))) *
      (G (dist z.1 z.2)-pairObservableMoment μ (fun r=>G (c*r)))) :=
    ((hF.comp continuous_dist).sub continuous_const).mul ((hG.comp continuous_dist).sub continuous_const)
  rw [Measure.map_prod_map μ μ hT hT,integral_map (hT.prodMap hT).aemeasurable hC.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  change (F (dist (T z.1) (T z.2))-_) * (G (dist (T z.1) (T z.2))-_) = _
  rw [hdist]

/-- Translation does not change any shifted-power covariance (nor any
continuous transformed-distance covariance). -/
theorem pairObservableCovariance_map_translation (μ:Measure E) [SFinite μ] (a:E) (F G:ℝ→ℝ)
    (hF:Continuous F) (hG:Continuous G) :
    pairObservableCovariance (Measure.map (fun x:E=>a+x) μ) F G =
      pairObservableCovariance μ F G := by
  simpa only [one_mul] using pairObservableCovariance_map_similarity μ (fun x:E=>a+x)
    (continuous_const.add continuous_id).measurable 1
    (by intro x y; simp) F G hF hG

#print axioms pairObservableMoment_map_similarity
#print axioms pairObservableCovariance_map_similarity
#print axioms pairObservableCovariance_map_translation
end
end PowerDistance
