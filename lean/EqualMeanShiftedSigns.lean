/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureEffectiveEnergy
import StrictShiftedEnergy
import QuarticEndpointRigidity
import ActualBallCovarianceLowerGrowth
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem boundedEqualProjectedMean_shiftedMixed_nonneg (e:E) (he:‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a b p q : ℝ} (hr : 0≤r) (ht : 0≤t)
    (ha : 0≤a) (hb : 0≤b) (hp0 : 1≤p) (hp1 : p≤2) (hq0 : 1≤q) (hq1 : q≤2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hm : ∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ) = (∫ x:E, ⟪x,z⟫_ℝ ∂ν)) :
    0 ≤ pairObservableEnergy μ ν (fun d:ℝ=> ((a+d^2)^(p/2)-a^(p/2))*((b+d^2)^(q/2)-b^(q/2))) := by
  have h2 (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {R T : ℝ}
      (hR : 0≤R) (hT : 0≤T) (hα : ∀ᵐ x ∂α, ‖x‖≤R) (hβ : ∀ᵐ x ∂β, ‖x‖≤T) :
      Integrable (squareDistance E) (α.prod β) := by
    change Integrable (fun z:E×E => dist z.1 z.2^2) (α.prod β)
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using
      boundedLaws_pairPower_integrable α β hR hT (show (0:ℝ)≤2 by norm_num) hα hβ
  have h4 (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {R T : ℝ}
      (hR : 0≤R) (hT : 0≤T) (hα : ∀ᵐ x ∂α, ‖x‖≤R) (hβ : ∀ᵐ x ∂β, ‖x‖≤T) :
      Integrable (fun z:E×E => (squareDistance E z)^2) (α.prod β) := by
    simpa only [squareDistance,←pow_mul,show (2:ℕ)*2=4 by norm_num,
      show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using
      boundedLaws_pairPower_integrable α β hR hT (show (0:ℝ)≤4 by norm_num) hα hβ
  have hμM := boundedLaw_projection_fourthMoments μ hr hμ
  have hνM := boundedLaw_projection_fourthMoments ν ht hν
  have h2r := ambientPowerEnergy_two_zero E μ ν e he hd
    (boundedLaws_pairPower_integrable μ μ hr hr (by norm_num : (0:ℝ)≤2) hμ hμ)
    (boundedLaws_pairPower_integrable ν ν ht ht (by norm_num : (0:ℝ)≤2) hν hν)
    (boundedLaws_pairPower_integrable μ ν hr ht (by norm_num : (0:ℝ)≤2) hμ hν)
    (fun z=>(hμM z).1) (fun z=>(hνM z).1) (fun z=>(hμM z).2.1) (fun z=>(hνM z).2.1) hm
  have hz : signedKernelEnergy μ ν (squareDistance E)=0 := by
    change signedKernelEnergy μ ν (fun z:E×E=>dist z.1 z.2^2)=0
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using h2r
  have h4r := ambientPowerEnergy_four_nonneg E μ ν e he hd
    (boundedLaws_pairPower_integrable μ μ hr hr (by norm_num : (0:ℝ)≤4) hμ hμ)
    (boundedLaws_pairPower_integrable ν ν ht ht (by norm_num : (0:ℝ)≤4) hν hν)
    (boundedLaws_pairPower_integrable μ ν hr ht (by norm_num : (0:ℝ)≤4) hμ hν)
    hμM hνM hm
  have hquartic : 0 ≤ signedKernelEnergy μ ν (fun z:E×E => (squareDistance E z)^2) := by
    simpa only [squareDistance,←pow_mul,show (2:ℕ)*2=4 by norm_num,
      show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using h4r
  change 0 ≤ signedKernelEnergy μ ν (shiftedMixedProductKernel E a b (p/2) (q/2))
  exact shiftedMixedProduct_energy_nonneg E μ ν ha hb (by linarith) (by linarith)
    (by linarith) (by linarith) (h2 μ μ hr hr hμ hμ) (h2 ν ν ht ht hν hν)
    (h2 μ ν hr ht hμ hν) (h4 μ μ hr hr hμ hμ) (h4 ν ν ht ht hν hν) (h4 μ ν hr ht hμ hν)
    hz hquartic

theorem boundedEqualProjectedMean_shiftedObservable_nonpos (e:E) (he:‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a p : ℝ} (hr : 0≤r) (ht : 0≤t) (ha : 0≤a) (hp0 : 1≤p) (hp1 : p≤2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hm : ∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ)=(∫ x:E, ⟪x,z⟫_ℝ ∂ν)) :
    pairObservableEnergy μ ν (fun d:ℝ=>(a+d^2)^(p/2)-a^(p/2))≤0 := by
  by_cases hne : μ=ν
  · subst ν
    unfold pairObservableEnergy observableEnergy pairObservableMoment pairObservableCross
    linarith
  rcases lt_or_eq_of_le hp1 with hlt | heq
  · exact (bounded_shiftedObservable_strict E μ ν hne ha (by linarith) hlt hμ hν).le
  · rw [heq,show (2:ℝ)/2=1 by norm_num]
    have hμM := boundedLaw_projection_fourthMoments μ hr hμ
    have hνM := boundedLaw_projection_fourthMoments ν ht hν
    have h := ambientPowerEnergy_two_zero E μ ν e he hd
      (boundedLaws_pairPower_integrable μ μ hr hr (by norm_num : (0:ℝ)≤2) hμ hμ)
      (boundedLaws_pairPower_integrable ν ν ht ht (by norm_num : (0:ℝ)≤2) hν hν)
      (boundedLaws_pairPower_integrable μ ν hr ht (by norm_num : (0:ℝ)≤2) hμ hν)
      (fun z=>(hμM z).1) (fun z=>(hνM z).1) (fun z=>(hμM z).2.1) (fun z=>(hνM z).2.1) hm
    have hF : (fun d:ℝ=>(a+d^2)^(1:ℝ)-a^(1:ℝ)) = fun d => d^2 := by
      funext d; simp
    rw [hF]
    change signedKernelEnergy μ ν (fun z:E×E=>dist z.1 z.2^2) ≤ 0
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using h.le

theorem shiftedBallFamilyMean_pos (hd:0<Module.finrank ℝ E) {L:ℝ} (t:ShiftParams L) :
    0 < shiftedBallFamilyMean (E:=E) t := by
  let β : Measure E := unitBallProb
  let F := shiftFamily t
  have hs : 0<t.val.2/2 := by have := t.property.2.2.1; linarith
  have hv := (shiftedCovariance_ball_linear_growth (E:=E) hd t.property.1 t.property.1 hs hs
    (by have := t.property.2.2.2; linarith) (by have := t.property.2.2.2; linarith)
    (by have := t.property.2.2.1; linarith) (m:=1) (n:=1) zero_lt_one le_rfl).1
  dsimp only at hv
  rw [Real.sqrt_one,powerDilationBallProb_one_eq_unit] at hv
  change 0 < pairObservableCovariance β F F at hv
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤1 := normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl
  have hc : Continuous F := shiftedBallObservable_continuous _ hs
  have hi := boundedLaws_pairObservable_integrable β β hβ hβ F hc
  have hF (d:ℝ) : 0≤F d := by
    unfold F shiftFamily shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow t.property.1 (by linarith [sq_nonneg d]) hs.le)
  change 0 < pairObservableMoment β F
  by_contra hn
  have hz : pairObservableMoment β F=0 := le_antisymm (le_of_not_gt hn) (integral_nonneg (fun z=>hF _))
  have hAE : (fun z:E×E => F (dist z.1 z.2)) =ᵐ[β.prod β] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z:E×E=>hF (dist z.1 z.2)) hi).mp hz
  have hcov : pairObservableCovariance β F F=0 := by
    unfold pairObservableCovariance
    rw [hz]
    apply integral_eq_zero_of_ae
    filter_upwards [hAE] with z hzz
    change F (dist z.1 z.2)=0 at hzz
    simp [hzz]
  linarith

#print axioms boundedEqualProjectedMean_shiftedMixed_nonneg
#print axioms boundedEqualProjectedMean_shiftedObservable_nonpos
#print axioms shiftedBallFamilyMean_pos
end
end PowerDistance
