/- SPDX-License-Identifier: MIT -/
import ObservableSimilarity
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Real ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Physical centering preserves covariance of arbitrary continuous functions
of interpoint distance under actual normalized Haar volume. -/
theorem actualNormalizedVolume_covariance_translate_preimage
    (K:Set E) (hK:MeasurableSet K) (hBound:Bornology.IsBounded K)
    (hvol : (volume:Measure E) K ≠ 0)
    (a:E) (F G:ℝ→ℝ) (hF:Continuous F) (hG:Continuous G) :
    pairObservableCovariance (normalizedVolume K) F G =
      pairObservableCovariance (normalizedVolume ((fun x:E=>a+x) ⁻¹' K)) F G := by
  let L := (fun x:E=>a+x) ⁻¹' K
  have hLBound : Bornology.IsBounded L := by
    obtain ⟨R,hR⟩ := hBound.subset_closedBall a
    apply isBounded_closedBall.subset (t:=closedBall (0:E) R)
    intro x hx
    have hx' := hR hx
    change dist (a+x) a ≤ R at hx'
    rw [dist_eq_norm,show a+x-a=x by abel] at hx'
    simpa only [mem_closedBall,dist_zero_right] using hx'
  have hLfin : (volume:Measure E) L ≠ ⊤ := hLBound.measure_lt_top.ne
  have hL0 : (volume:Measure E) L ≠ 0 := by
    change (volume:Measure E) ((fun x:E=>a+x) ⁻¹' K) ≠ 0
    rw [measure_preimage_add volume a K]
    exact hvol
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hL0 hLfin
  have hmap : (normalizedVolume L).map (fun x:E=>a+x)=normalizedVolume K := by
    simpa only [L,one_smul] using normalizedVolume_map_affinity K hK a 1 zero_lt_one
  rw [←hmap]
  exact pairObservableCovariance_map_translation (normalizedVolume L) a F G hF hG

#print axioms actualNormalizedVolume_covariance_translate_preimage
end
end PowerDistance
