/- SPDX-License-Identifier: MIT -/
import ActualUnitBallMismatchBounds
import ShiftedUnitBallResidual
import LocalMomentIncrementControl
import BoundedMixedShiftedEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

/-- The exact boundary coefficient for mixed shifted powers on a normalized
unit ball; exponents s,t refer to squared distance. -/
def shiftedMixedLocalFactor (e:E) (a b s t:ℝ) : ℝ :=
  covarianceLocalFactor
    (pairObservableMoment (unitBallProb:Measure E) (shiftedBallObservable a s))
    (pairObservableMoment (unitBallProb:Measure E) (shiftedBallObservable b t))
    (shiftedUnitBoundaryFactor e a s) (shiftedUnitBoundaryFactor e b t)
    (mixedUnitBoundaryFactor e a b s t)

def shiftedMixedEnergyCorrection (α:Measure E) (a b s t:ℝ) : ℝ :=
  let β:Measure E:=unitBallProb
  let F:=shiftedBallObservable a s
  let H:=shiftedBallObservable b t
  covarianceEnergyCorrection (pairObservableMoment β F) (pairObservableMoment β H)
    (pairObservableEnergy α β F) (pairObservableEnergy α β H)
    (pairObservableEnergy α β (fun r=>F r*H r))

/-- Actual asymptotic covariance expansion for each fixed shifted pair,
with a uniform arbitrarily small error relative to the true quadratic
moment gap for all sufficiently thin equal-volume concentric shells.
All analytic ingredients, measure mismatch estimates and integrability
are proved, not assumed. The signed correction is kept exactly. -/
theorem actualShiftedLocalCovariance_expansion
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs1 : 1 / 2 ≤ s) (hs2:s≤1) (ht1 : 1 / 2 ≤ t) (ht2:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
    let α:=normalizedVolume K
    let β:Measure E:=unitBallProb
    let F:=shiftedBallObservable a s
    let H:=shiftedBallObservable b t
    let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    |pairObservableCovariance α F H-pairObservableCovariance β F H-
      (shiftedMixedLocalFactor e a b s t*G+shiftedMixedEnergyCorrection α a b s t)|≤ε*G := by
  let β:Measure E:=unitBallProb
  let F:=shiftedBallObservable a s
  let H:=shiftedBallObservable b t
  let M:=pairObservableMoment β F
  let N:=pairObservableMoment β H
  let iF:=shiftedUnitBoundaryFactor e a s
  let iG:=shiftedUnitBoundaryFactor e b t
  let iH:=mixedUnitBoundaryFactor e a b s t
  let L:ℝ := (Module.finrank ℝ E:ℝ)/2
  have hL:0≤L := by dsimp [L]; positivity
  have hF0 (r:ℝ) (_hr:0≤r) : 0≤F r := by
    unfold F shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith [sq_nonneg r]) (by linarith))
  have hH0 (r:ℝ) (_hr:0≤r) : 0≤H r := by
    unfold H shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow hb (by linarith [sq_nonneg r]) (by linarith))
  have hM:0≤M := pairObservableMoment_nonneg β F hF0
  have hN:0≤N := pairObservableMoment_nonneg β H hH0
  have hFcont : Continuous F := shiftedBallObservable_continuous a (by linarith)
  have hHcont : Continuous H := shiftedBallObservable_continuous b (by linarith)
  obtain ⟨CF,hCF,hFE⟩ := actualUnitBallEnergy_uniform_bound (E:=E) F hFcont
  obtain ⟨CG,hCG,hGE⟩ := actualUnitBallEnergy_uniform_bound (E:=E) H hHcont
  let τ := min 1 (ε/(2*(1+M+N)))
  have hden:0<2*(1+M+N) := by positivity
  have hτ:0<τ := lt_min zero_lt_one (div_pos hε hden)
  have hτ1:τ≤1 := min_le_left _ _
  have hτe:τ*(1+M+N)≤ε/2 := by
    have hh := (le_div_iff₀ hden).1 (min_le_right 1 (ε/(2*(1+M+N))))
    linarith only [hh]
  obtain ⟨hF,hhF,hRF⟩ := shiftedUnitBall_residual e he hd ha hs1 hs2 hτ
  obtain ⟨hG,hhG,hRG⟩ := shiftedUnitBall_residual e he hd hb ht1 ht2 hτ
  obtain ⟨hH,hhH,hRH⟩ := mixedUnitBall_residual e he hd ha hb hs1 hs2 ht1 ht2 hτ
  let C := max (|iF|+4*CF*L+1) (|iG|+4*CG*L+1)
  have hC:0≤C := (by positivity : 0≤|iF|+4*CF*L+1).trans (le_max_left _ _)
  let h := min (min hF (min hG hH)) (min 1 (ε/(12*(C^2+1))))
  have hcd:0<12*(C^2+1) := by positivity
  have hh:0<h := lt_min (lt_min hhF (lt_min hhG hhH)) (lt_min zero_lt_one (div_pos hε hcd))
  have hhF' : h≤hF := (min_le_left _ _).trans (min_le_left _ _)
  have hhG' : h≤hG := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhH' : h≤hH := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh1:h≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hhe:h≤ε/(12*(C^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,hh,?_⟩
  intro K hK hv hIn hOut
  dsimp only
  let α:=normalizedVolume K
  let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
  let δ:=(volume:Measure E).real (K\closedBall (0:E) 1)/
      (volume:Measure E).real (closedBall (0:E) 1)
  have hKbound : Bornology.IsBounded K := isBounded_closedBall.subset hOut
  have hKfin : (volume:Measure E) K≠⊤ := hKbound.measure_lt_top.ne
  have hKpos : (volume:Measure E) K≠0 :=
    hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKpos hKfin
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hSub:K⊆closedBall (0:E) 2 := hOut.trans (closedBall_subset_closedBall (by linarith))
  have hα : ∀ᵐ x:E ∂α, ‖x‖≤2 := normalizedVolume_norm_bound_of_subset K hK.measurableSet hSub
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤1 :=
    normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl
  obtain ⟨hG0,hδ⟩ := actualUnitBallMoment_gap_quadratic K hK.measurableSet hKbound hd hv
  change 0≤G at hG0
  change δ^2≤L*G at hδ
  have hGsmall := actualUnitBallMoment_gap_small K hK hh.le hh1 hIn hOut hv
  change G≤6*h at hGsmall
  have hEF := hFE K hK.measurableSet hSub hv
  have hEG := hGE K hK.measurableSet hSub hv
  change |pairObservableEnergy α β F|≤4*CF*δ^2 at hEF
  change |pairObservableEnergy α β H|≤4*CG*δ^2 at hEG
  have hRF' := hRF K hK hv ((closedBall_subset_closedBall (by linarith only [hhF'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhF'])))
  have hRG' := hRG K hK hv ((closedBall_subset_closedBall (by linarith only [hhG'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhG'])))
  have hRH' := hRH K hK hv ((closedBall_subset_closedBall (by linarith only [hhH'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhH'])))
  change |pairObservableLocalResidual α β F iF G|≤τ*G at hRF'
  change |pairObservableLocalResidual α β H iG G|≤τ*G at hRG'
  change |pairObservableLocalResidual α β (fun r=>F r*H r) iH G|≤τ*G at hRH'
  have hA := pairObservableLocalMoment_control α β F hG0 hCF hδ hEF hRF'
  have hB := pairObservableLocalMoment_control α β H hG0 hCG hδ hEG hRG'
  have hA' : |pairObservableMoment α F-pairObservableMoment β F|≤C*G := by
    apply hA.trans
    apply mul_le_mul_of_nonneg_right _ hG0
    exact (by linarith only [hτ1] : |iF|+4*CF*L+τ≤|iF|+4*CF*L+1).trans (le_max_left _ _)
  have hB' : |pairObservableMoment α H-pairObservableMoment β H|≤C*G := by
    apply hB.trans
    apply mul_le_mul_of_nonneg_right _ hG0
    exact (by linarith only [hτ1] : |iG|+4*CG*L+τ≤|iG|+4*CG*L+1).trans (le_max_right _ _)
  have hI := pairObservableLocalCovariance_error α β F H iF iG iH G C τ hF0 hH0
    hG0 hC
    (boundedLaws_pairObservable_integrable α α hα hα F hFcont)
    (boundedLaws_pairObservable_integrable α α hα hα H hHcont)
    (boundedLaws_pairObservable_integrable α α hα hα (fun r=>F r*H r) (hFcont.mul hHcont))
    (boundedLaws_pairObservable_integrable β β hβ hβ F hFcont)
    (boundedLaws_pairObservable_integrable β β hβ hβ H hHcont)
    (boundedLaws_pairObservable_integrable β β hβ hβ (fun r=>F r*H r) (hFcont.mul hHcont))
    hRF' hRG' hRH' hA' hB'
  have hhE : h*(12*(C^2+1))≤ε := (le_div_iff₀ hcd).1 hhe
  have hCG : C^2*G≤ε/2 := by
    have h := mul_le_mul_of_nonneg_left hGsmall (sq_nonneg C)
    linarith only [h,hhE,hh.le]
  have htotal : τ*(1+M+N)+C^2*G≤ε := by linarith only [hτe,hCG]
  change |pairObservableCovariance α F H-pairObservableCovariance β F H-
      (shiftedMixedLocalFactor e a b s t*G+shiftedMixedEnergyCorrection α a b s t)|≤ε*G
  exact hI.trans (mul_le_mul_of_nonneg_right htotal hG0)

#print axioms actualShiftedLocalCovariance_expansion
end
end PowerDistance
