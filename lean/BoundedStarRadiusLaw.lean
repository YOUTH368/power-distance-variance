/- SPDX-License-Identifier: MIT -/
import ClosedStarPowerRadiusLaw
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Radial squared-scale law is preserved by positive dilation, with its
scalar distribution dilated by the square of the geometric factor. -/
theorem RadiusLaw_dilation (α η : Measure E) (ν : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α η ν) {R : ℝ} (hR : 0 ≤ R) :
    RadiusLawFubini.RadiusLaw (α.map (fun x:E=>R•x)) η
      (ν.map (fun s:ℝ=>R^2*s)) := by
  let H (z : ℝ×E) := √z.1*‖z.2‖
  let F (x:E) := R•x
  let G (s:ℝ) := R^2*s
  let T (s:ℝ) := R*s
  let N (x:E) := ‖x‖
  have hH : Measurable H := by unfold H; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have hN : Measurable N := continuous_norm.measurable
  have hn : N ∘ F=T ∘ N := by
    funext x
    simp only [Function.comp_apply,N,F,T,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  have hp : H ∘ Prod.map G id=T ∘ H := by
    funext z
    change √(R^2*z.1)*‖z.2‖=R*(√z.1*‖z.2‖)
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR,mul_assoc]
  have hprod : (ν.map G).prod η=(ν.prod η).map (Prod.map G id) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map ν η hG measurable_id)
  change (α.map F).map N=((ν.map G).prod η).map H
  change α.map N=(ν.prod η).map H at hLaw
  rw [Measure.map_map hN hF,hn,←Measure.map_map hT hN,hLaw,
    Measure.map_map hT hH,hprod,Measure.map_map hH (hG.prodMap measurable_id),hp]

/-- Actual arbitrary bounded closed star body admits a nonnegative squared
scale law, with positive finite first moment and exact second moment. -/
theorem bounded_closedStarBody_radius_law (K : Set E) (hK : IsClosed K)
    (h0 : 0∈K) (hstar : StarConvex ℝ 0 K) (hb : Bornology.IsBounded K)
    (hd : 2≤Module.finrank ℝ E) (hvol : (volume:Measure E) K ≠ 0) :
    let α := ConvexDistancePolar.normalizedVolume K
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsProbabilityMeasure α ∧
      RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν ∧
      (Filter.Eventually (fun s:ℝ => 0 ≤ s) (ae ν)) ∧ Integrable (fun s:ℝ=>s) ν ∧
      0 < (∫ s,s ∂ν) ∧
      (∫ x:E, ‖x‖^2 ∂α)=(∫ s,s ∂ν)*(∫ x:E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)) := by
  dsimp only
  obtain ⟨R₀,hR₀⟩ := hb.subset_closedBall (0:E)
  let R := max R₀ 1
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : K ⊆ closedBall (0:E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let f : E→E := fun x=>R•x
  let L := f ⁻¹' K
  have hf : Continuous f := continuous_const.smul continuous_id
  have hL : IsClosed L := hK.preimage hf
  have hL0 : 0∈L := by simpa [L,f] using h0
  have hLstar : StarConvex ℝ 0 L := by
    apply StarConvex.preimage_smul
    simpa only [smul_zero] using hstar
  have hLsub : L ⊆ closedBall (0:E) 1 := by
    intro x hx
    have hh : R*‖x‖ ≤ R := by
      have := hKR hx
      simpa [f,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR] using this
    exact mem_closedBall.2 (by rw [dist_zero_right]; exact (mul_le_mul_iff_right₀ hR).1 (by simpa [mul_comm] using hh))
  have hLvol : (volume:Measure E) L ≠ 0 := by
    have hv := ConvexDistancePolar.volume_affinity_preimage K hK.measurableSet (0:E) R hR
    simp only [zero_add] at hv
    change (volume:Measure E) L = _ at hv
    rw [hv]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne' hvol
  have hmap : (ConvexDistancePolar.normalizedVolume L).map f = ConvexDistancePolar.normalizedVolume K := by
    simpa only [zero_add] using ConvexDistancePolar.normalizedVolume_map_affinity K hK.measurableSet (0:E) R hR
  obtain ⟨ν,hν,hα,hLaw,hs,hsI,hm,_,_⟩ := closedStarBody_power_radius_law L hL hL0 hLstar hLsub hd hLvol
  let _ : IsProbabilityMeasure ν := hν
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume L) := hα
  let G : ℝ→ℝ := fun s=>R^2*s
  have hG : Measurable G := by unfold G; fun_prop
  let ν' := ν.map G
  let _ : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map hG.aemeasurable
  have hα' : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume K) := hmap ▸ Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  let _ := hα'
  have hLaw' := RadiusLaw_dilation _ _ ν hLaw hR.le
  change RadiusLawFubini.RadiusLaw ((ConvexDistancePolar.normalizedVolume L).map f) _ ν' at hLaw'
  rw [hmap] at hLaw'
  have hs' : ∀ᵐ s ∂ν', 0 ≤ s := by
    change ∀ᵐ s ∂(ν.map G), 0 ≤ s
    apply (ae_map_iff hG.aemeasurable (measurableSet_le measurable_const measurable_id)).2
    filter_upwards [hs] with s h
    exact mul_nonneg (sq_nonneg R) h.1.le
  have hsI' : Integrable (fun s:ℝ=>s) ν' := by
    apply (integrable_map_measure continuous_id.aestronglyMeasurable hG.aemeasurable).2
    exact hsI.const_mul _
  have hm' : 0 < ∫ s,s ∂ν' := by
    change 0 < ∫ s,s ∂(ν.map G)
    rw [integral_map hG.aemeasurable (show Continuous (fun s:ℝ=>s) from continuous_id).aestronglyMeasurable]
    change 0 < ∫ s,R^2*s ∂ν
    rw [integral_const_mul]
    exact mul_pos (sq_pos_of_pos hR) hm
  exact ⟨ν',inferInstance,hα',hLaw',hs',hsI',hm',
    RadiusLawFubini.radial_law_second_moment _ _ ν' hs' hLaw'⟩

#print axioms RadiusLaw_dilation
#print axioms bounded_closedStarBody_radius_law
end PowerDistance
