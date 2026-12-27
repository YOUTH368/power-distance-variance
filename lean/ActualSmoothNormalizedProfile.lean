/- SPDX-License-Identifier: MIT -/
import ActualSmoothNormalizedBody
import SmoothRadialPowerFirstOrder
import UniformNormalizationProfile
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual smooth normalized radial power density. This is exactly the
mean-one density in actual_smoothNormalized_radialData. -/
def smoothNormalizedProfile (f:E→ℝ) (t:ℝ) (u:E) : ℝ :=
  (smoothPerturbationRadius f t u/2)^(Module.finrank ℝ E)/
    (unitBallProb : Measure E).real (smoothPerturbationHalfBody f t)

/-- The true mean-one radial density has the uniform first-order profile
−(d/2)(f−Ef) on every unit direction after volume normalization. -/
theorem smoothNormalizedProfile_uniform_first_order
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) {η:ℝ} (hη:0<η) :
    ∃ δ>0,∀ t:ℝ,0<t→t<δ→∀ u:E,‖u‖=1→
      |(smoothNormalizedProfile f t u-1)/t+
        ((Module.finrank ℝ E:ℝ)/2)*(f u-∫ z,f z∂(ballDirectionProb:Measure E))|<η := by
  let σ : Measure E := ballDirectionProb
  let d := Module.finrank ℝ E
  let q := (d:ℝ)/2
  let S := {u:E | ‖u‖=1}
  let A (t:ℝ) (u:E) := (smoothPerturbationRadius f t u)^d
  let F (u:E) := -q*f u
  have hS : ∀ᵐ u:E ∂σ,u∈S := ballDirectionProb_norm_one hd
  have hq : 0≤ q := by unfold q; positivity
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  let C := q*max D 0
  have hC : 0≤ C := mul_nonneg hq (le_max_right _ _)
  have hfBd (u:E) (hu:u∈S) : |f u| ≤ max D 0 := by
    have hu' : u∈closedBall (0:E) 1 := by simpa only [mem_closedBall,dist_zero_right,show ‖u‖=1 from hu] using le_refl (1:ℝ)
    simpa only [Real.norm_eq_abs] using (hD u hu').trans (le_max_left _ _)
  have hFb (u:E) (hu:u∈S) : |F u|≤ C := by
    unfold F C
    rw [abs_mul,abs_neg,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (hfBd u hu) hq
  have hfI : Integrable f σ := by
    apply Integrable.of_bound hf.continuous.aestronglyMeasurable (max D 0)
    filter_upwards [hS] with u hu
    rw [Real.norm_eq_abs]
    exact hfBd u hu
  have hFI : Integrable F σ := hfI.const_mul _
  obtain ⟨δ0,hδ0,hData⟩ := actual_smoothNormalized_radialData f hf heven hd
  have hDataA (t:ℝ) (ht:0<t) (htd:t<δ0) :
      Integrable (A t) σ ∧ (∫ u,A t u∂σ)=(2:ℝ)^d*((unitBallProb:Measure E).real (smoothPerturbationHalfBody f t)) := by
    obtain ⟨ha,_,had,_,_,_,_,_,_,hv,hg,_,_,hmean,_,_⟩ := hData t ht.le htd.le
    let v := (unitBallProb:Measure E).real (smoothPerturbationHalfBody f t)
    let g := smoothNormalizedProfile f t
    have hvp : 0<v := by
      change 0<(unitBallProb:Measure E).real (smoothPerturbationHalfBody f t)
      rw [←had]
      exact pow_pos ha _
    change Integrable g σ at hg
    change (∫ u,g u∂σ)=1 at hmean
    have hEq (u:E) : A t u=((2:ℝ)^d*v)*g u := by
      unfold A g smoothNormalizedProfile
      change (smoothPerturbationRadius f t u)^d=(2:ℝ)^d*v*((smoothPerturbationRadius f t u/2)^d/v)
      rw [div_pow]
      field_simp [hvp.ne']
    have hAe : A t=(fun u=>((2:ℝ)^d*v)*g u) := funext hEq
    rw [hAe]
    exact ⟨hg.const_mul _,by rw [integral_const_mul,hmean,mul_one]⟩
  have hA : ∀ e>0,∃ δ>0,∀ t:ℝ,0<t→t<δ→∀ u∈S,|(A t u-1)/t-F u|<e := by
    intro e he
    obtain ⟨δ,hδ,h⟩ := smoothPerturbationRadialPower_uniform_first_order f hf heven d he
    refine ⟨δ,hδ,?_⟩
    intro t ht htd u hu
    unfold A F q
    rw [neg_mul,sub_neg_eq_add]
    exact h t ht htd u hu
  obtain ⟨δ1,hδ1,hN⟩ := normalize_uniform_first_order σ S hS A F hFI hC hFb
    ⟨δ0,hδ0,fun t ht htd=>(hDataA t ht htd).1⟩ hA hη
  let δ := min δ0 δ1
  refine ⟨δ,lt_min hδ0 hδ1,?_⟩
  intro t ht htd u hu
  let m := ∫ z,A t z∂σ
  obtain ⟨hm,hprof⟩ := hN t ht (htd.trans_le (min_le_right _ _))
  have hmEq : m=(2:ℝ)^d*((unitBallProb:Measure E).real (smoothPerturbationHalfBody f t)) :=
    (hDataA t ht (htd.trans_le (min_le_left _ _))).2
  have hgEq : A t u/m=smoothNormalizedProfile f t u := by
    unfold A smoothNormalizedProfile
    rw [hmEq,div_pow]
    ring
  have h := hprof u hu
  change |(A t u/m-1)/t-(F u-∫ z,F z∂σ)|<η at h
  rw [hgEq] at h
  have hFmean : (∫ z,F z∂σ)= -q*(∫ z,f z∂σ) := by unfold F; rw [integral_const_mul]
  rw [hFmean] at h
  unfold F at h
  rw [show -q*f u- -q*(∫ z,f z∂σ)= -(q*(f u-∫ z,f z∂σ)) by ring, sub_neg_eq_add] at h
  exact h

#print axioms smoothNormalizedProfile_uniform_first_order
end PowerDistance
