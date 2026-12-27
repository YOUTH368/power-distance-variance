/- SPDX-License-Identifier: MIT -/
import LocalPairPotentialBridge
import ActualLocalCovariance
import ActualBallScaleCovariance
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

/-- Actual normalized restriction of Haar measure is supported on the
containing closed ball. -/
theorem normalizedVolume_norm_bound_of_subset (K : Set E) (hK : MeasurableSet K)
    {R:ℝ} (hsub:K⊆closedBall (0:E) R) :
    ∀ᵐ x:E ∂normalizedVolume K, ‖x‖≤R := by
  unfold normalizedVolume
  rw [←Measure.restrict_smul]
  filter_upwards [ae_restrict_mem (μ:=((volume:Measure E) K)⁻¹ • volume) hK] with x hx
  simpa only [mem_closedBall,dist_zero_right] using hsub hx

/-- Actual normalized moment difference equals the weighted radial
difference over equal-volume sets. -/
theorem normalizedVolume_second_difference (K B : Set E)
    (_hK : MeasurableSet K) (_hB : MeasurableSet B) (hkb : Bornology.IsBounded K)
    (hbb : Bornology.IsBounded B) (hv : (volume:Measure E) K=volume B)
    (_hpos : (volume:Measure E) B≠0) :
    (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E, ‖x‖^2 ∂normalizedVolume B) =
      ((∫ x in K,‖x‖^2-1)-(∫ x in B,‖x‖^2-1))/(volume:Measure E).real B := by
  have hKfin : (volume:Measure E) K≠⊤ := hkb.measure_lt_top.ne
  have hBfin : (volume:Measure E) B≠⊤ := hbb.measure_lt_top.ne
  have hKc := isCompact_of_isClosed_isBounded isClosed_closure hkb.closure
  have hBc := isCompact_of_isClosed_isBounded isClosed_closure hbb.closure
  have hfK : IntegrableOn (fun x:E => ‖x‖^2) K volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hKc).mono_set subset_closure
  have hfB : IntegrableOn (fun x:E => ‖x‖^2) B volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hBc).mono_set subset_closure
  have hconstK : (∫ _ : E in K,(1:ℝ))=(volume:Measure E).real K := by simp
  have hconstB : (∫ _ : E in B,(1:ℝ))=(volume:Measure E).real B := by simp
  have hsubK := integral_sub hfK (integrableOn_const hKfin (C:=(1:ℝ)))
  change (∫ x in K, ‖x‖^2-1)=(∫ x in K, ‖x‖^2)-(∫ _ : E in K, (1:ℝ)) at hsubK
  have hsubB := integral_sub hfB (integrableOn_const hBfin (C:=(1:ℝ)))
  change (∫ x in B, ‖x‖^2-1)=(∫ x in B, ‖x‖^2)-(∫ _ : E in B, (1:ℝ)) at hsubB
  rw [normalizedVolume,normalizedVolume,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul,hv,hsubK,hsubB,
    hconstK,hconstB,show (volume:Measure E).real K=volume.real B from congrArg ENNReal.toReal hv]
  simp only [Measure.real]
  ring

/-- A continuous actual radial potential derivative at radius one yields
the true normalized-volume residual estimate on small concentric shells
for equal-volume closed sets, with integrability automatically verified.
Only the derivative and actual radial profile identity are analytic data. -/
theorem actualUnitBallPotential_residual
    (J P:ℝ→ℝ) (I:ℝ) (hJ:Continuous J) (hP:Continuous P) (hDeriv:HasDerivAt P I 1)
    (hRadial:∀ x:E, (∫ y:E,J (dist x y) ∂(unitBallProb:Measure E))=P ‖x‖)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h) ⊆ K)
      (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β J I G|≤ε*G := by
  let B:=closedBall (0:E) 1
  obtain ⟨δ,hδ,hLocal⟩ := localPairPotentialResidual (volume:Measure E)
    (fun x:E=>‖x‖) J P I hDeriv hε
  let h:=min (δ/2) (1/2)
  have hh:0<h := lt_min (by positivity) (by norm_num)
  refine ⟨h,hh,?_⟩
  intro K hK hv hIn hOut
  dsimp only
  let α:=normalizedVolume K
  let β:Measure E:=unitBallProb
  let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
  have hB:MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin:(volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  have hBpos:(volume:Measure E) B≠0 := (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVol:0<(volume:Measure E).real B := ENNReal.toReal_pos hBpos hBfin
  have hKfin:(volume:Measure E) K≠⊤ := hv.trans_ne hBfin
  have hKpos:(volume:Measure E) K≠0 := hv.trans_ne hBpos
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKpos hKfin
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hKc:IsCompact K := isCompact_of_isClosed_isBounded hK (isBounded_closedBall.subset hOut)
  have hBc:IsCompact B := isCompact_closedBall _ _
  have hfK : IntegrableOn (fun x:E=>P ‖x‖) K volume := (hP.comp continuous_norm).continuousOn.integrableOn_compact hKc
  have hfB : IntegrableOn (fun x:E=>P ‖x‖) B volume := (hP.comp continuous_norm).continuousOn.integrableOn_compact hBc
  have hgcont : Continuous (fun x:E=>‖x‖^2-1) := (continuous_norm.pow 2).sub continuous_const
  have hgK := hgcont.continuousOn.integrableOn_compact (μ:=volume) hKc
  have hgB := hgcont.continuousOn.integrableOn_compact (μ:=volume) hBc
  have hα : ∀ᵐ x:E ∂α, ‖x‖≤1+h :=
    normalizedVolume_norm_bound_of_subset K hK.measurableSet hOut
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤1 := normalizedVolume_norm_bound_of_subset B hB Subset.rfl
  have hIntK := boundedLaws_pairObservable_integrable α β hα hβ J hJ
  have hIntB := boundedLaws_pairObservable_integrable β β hβ hβ J hJ
  have hhδ : h≤δ/2 := min_le_left _ _
  have hO : ∀ x∈K\B, 1≤‖x‖ ∧ |‖x‖-1|<δ := by
    intro x hx
    have hn : 1<‖x‖ := lt_of_not_ge fun ht=>hx.2 (by simpa [B,mem_closedBall,dist_zero_right] using ht)
    have hout : ‖x‖≤1+h := by simpa only [mem_closedBall,dist_zero_right] using hOut hx.1
    refine ⟨hn.le,?_⟩; rw [abs_of_nonneg (sub_nonneg.mpr hn.le)]; linarith
  have hI : ∀ x∈B\K, 0≤‖x‖ ∧ ‖x‖≤1 ∧ |‖x‖-1|<δ := by
    intro x hx
    have hn : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx.1
    have hin : 1-h<‖x‖ := lt_of_not_ge fun ht=>hx.2 (hIn (by simpa [mem_closedBall,dist_zero_right] using ht))
    refine ⟨norm_nonneg _,hn,?_⟩; rw [abs_of_nonpos (sub_nonpos.mpr hn)]; linarith
  have h := hLocal hK.measurableSet hB hKfin hBfin hv hVol hfK hfB hgK hgB hO hI hIntK hIntB hRadial
  have hG : G=((∫ x in K,‖x‖^2-1)-(∫ x in B,‖x‖^2-1))/(volume:Measure E).real B :=
    normalizedVolume_second_difference K B hK.measurableSet hB hKc.isBounded hBc.isBounded hv hBpos
  dsimp only at h
  change |pairObservableLocalResidual α β J I G|≤ε*G
  rw [hG]
  exact h

#print axioms normalizedVolume_norm_bound_of_subset
#print axioms normalizedVolume_second_difference
#print axioms actualUnitBallPotential_residual
end
end PowerDistance
