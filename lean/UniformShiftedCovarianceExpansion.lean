/- SPDX-License-Identifier: MIT -/
import UniformShiftedCovarianceBounds
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {a b p q : P→ℝ}

theorem uniformActualShiftedLocalCovariance_expansion
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (hS:IsCompact S)
    (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ x∈S, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
    let α:=normalizedVolume K
    let β:Measure E:=unitBallProb
    let F:=shiftedBallObservable (a x) (p x)
    let H:=shiftedBallObservable (b x) (q x)
    let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    |pairObservableCovariance α F H-pairObservableCovariance β F H-
      (shiftedMixedLocalFactor e (a x) (b x) (p x) (q x)*G+
        shiftedMixedEnergyCorrection α (a x) (b x) (p x) (q x))|≤ε*G := by
  let β:Measure E:=unitBallProb
  let Ld:ℝ := (Module.finrank ℝ E:ℝ)/2
  have hLd:0≤Ld := by dsimp [Ld]; positivity
  let D:ℝ := 2*(1+L+16)
  have hD:0≤D := by dsimp [D]; linarith
  obtain ⟨I₁,hI₁⟩ := hS.exists_bound_of_continuousOn
    (shiftedUnitBoundaryFactor_continuousOn_param e he hd hL ha hp hA hP)
  obtain ⟨I₂,hI₂⟩ := hS.exists_bound_of_continuousOn
    (shiftedUnitBoundaryFactor_continuousOn_param e he hd hL hb hq hB hQ)
  let I := max 0 (max I₁ I₂)
  have hI:0≤I := le_max_left _ _
  let τ := min 1 (ε/(2*(1+2*D)))
  have hden:0<2*(1+2*D) := by positivity
  have hτ:0<τ := lt_min zero_lt_one (div_pos hε hden)
  have hτ1:τ≤1 := min_le_left _ _
  have hτbound:τ*(1+2*D)≤ε/2 := by
    have hh := (le_div_iff₀ hden).1 (min_le_right 1 (ε/(2*(1+2*D))))
    linarith only [hh]
  obtain ⟨hF,hhF,hRF⟩ := uniformShiftedUnitBall_residual e he hd hL hS ha hp hA hP hτ
  obtain ⟨hG,hhG,hRG⟩ := uniformShiftedUnitBall_residual e he hd hL hS hb hq hB hQ hτ
  obtain ⟨hH,hhH,hRH⟩ := uniformMixedUnitBall_residual e he hd hL hS ha hb hp hq hA hB hP hQ hτ
  let C := I+4*D*Ld+1
  have hC:0≤C := by dsimp [C]; positivity
  let h := min (min hF (min hG hH)) (min 1 (ε/(12*(C^2+1))))
  have hcd:0<12*(C^2+1) := by positivity
  have hh:0<h := lt_min (lt_min hhF (lt_min hhG hhH)) (lt_min zero_lt_one (div_pos hε hcd))
  have hhF' : h≤hF := (min_le_left _ _).trans (min_le_left _ _)
  have hhG' : h≤hG := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhH' : h≤hH := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh1:h≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hhe:h≤ε/(12*(C^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,hh,?_⟩
  intro x hx K hK hv hIn hOut
  dsimp only
  let F:=shiftedBallObservable (a x) (p x)
  let H:=shiftedBallObservable (b x) (q x)
  let M:=pairObservableMoment β F
  let N:=pairObservableMoment β H
  let iF:=shiftedUnitBoundaryFactor e (a x) (p x)
  let iG:=shiftedUnitBoundaryFactor e (b x) (q x)
  let iH:=mixedUnitBoundaryFactor e (a x) (b x) (p x) (q x)
  have hF0 (r:ℝ) (_hr:0≤r) : 0≤F r := by
    unfold F shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow (hA x hx).1 (by linarith [sq_nonneg r]) (by have := (hP x hx).1; linarith))
  have hH0 (r:ℝ) (_hr:0≤r) : 0≤H r := by
    unfold H shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow (hB x hx).1 (by linarith [sq_nonneg r]) (by have := (hQ x hx).1; linarith))
  have hM:0≤M := pairObservableMoment_nonneg β F hF0
  have hN:0≤N := pairObservableMoment_nonneg β H hH0
  have hFcont : Continuous F := shiftedBallObservable_continuous (a x) (by have := (hP x hx).1; linarith)
  have hHcont : Continuous H := shiftedBallObservable_continuous (b x) (by have := (hQ x hx).1; linarith)
  have hFbound : ∀ r∈Icc (0:ℝ) 4, |F r|≤D := fun r hr =>
    shiftedBallObservable_uniform_bound (hA x hx).1 (hA x hx).2 (hP x hx).1 (hP x hx).2 hr
  have hHbound : ∀ r∈Icc (0:ℝ) 4, |H r|≤D := fun r hr =>
    shiftedBallObservable_uniform_bound (hB x hx).1 (hB x hx).2 (hQ x hx).1 (hQ x hx).2 hr
  have hMD : M≤D := unitBallPairMoment_le_kernel F hFcont D hFbound
  have hND : N≤D := unitBallPairMoment_le_kernel H hHcont D hHbound
  have hτe : τ*(1+M+N)≤ε/2 := by
    calc
      _ ≤ τ*(1+2*D) := by exact mul_le_mul_of_nonneg_left (by linarith only [hMD,hND]) hτ.le
      _ ≤ _ := hτbound
  have hFE := actualUnitBallEnergy_bound_of_kernel (E:=E) F hFcont D hFbound
  have hGE := actualUnitBallEnergy_bound_of_kernel (E:=E) H hHcont D hHbound
  have hiF : |iF|≤I := (by simpa [iF,Real.norm_eq_abs] using hI₁ x hx : _≤I₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hiG : |iG|≤I := (by simpa [iG,Real.norm_eq_abs] using hI₂ x hx : _≤I₂).trans ((le_max_right _ _).trans (le_max_right _ _))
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
  change δ^2≤Ld*G at hδ
  have hGsmall := actualUnitBallMoment_gap_small K hK hh.le hh1 hIn hOut hv
  change G≤6*h at hGsmall
  have hEF := hFE K hK.measurableSet hSub hv
  have hEG := hGE K hK.measurableSet hSub hv
  change |pairObservableEnergy α β F|≤4*D*δ^2 at hEF
  change |pairObservableEnergy α β H|≤4*D*δ^2 at hEG
  have hRF' := hRF x hx K hK hv ((closedBall_subset_closedBall (by linarith only [hhF'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhF'])))
  have hRG' := hRG x hx K hK hv ((closedBall_subset_closedBall (by linarith only [hhG'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhG'])))
  have hRH' := hRH x hx K hK hv ((closedBall_subset_closedBall (by linarith only [hhH'])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hhH'])))
  change |pairObservableLocalResidual α β F iF G|≤τ*G at hRF'
  change |pairObservableLocalResidual α β H iG G|≤τ*G at hRG'
  change |pairObservableLocalResidual α β (fun r=>F r*H r) iH G|≤τ*G at hRH'
  have hA := pairObservableLocalMoment_control α β F hG0 hD hδ hEF hRF'
  have hB := pairObservableLocalMoment_control α β H hG0 hD hδ hEG hRG'
  have hA' : |pairObservableMoment α F-pairObservableMoment β F|≤C*G := by
    apply hA.trans
    apply mul_le_mul_of_nonneg_right _ hG0
    dsimp [C]; linarith only [hτ1,hiF]
  have hB' : |pairObservableMoment α H-pairObservableMoment β H|≤C*G := by
    apply hB.trans
    apply mul_le_mul_of_nonneg_right _ hG0
    dsimp [C]; linarith only [hτ1,hiG]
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
      (shiftedMixedLocalFactor e (a x) (b x) (p x) (q x)*G+shiftedMixedEnergyCorrection α (a x) (b x) (p x) (q x))|≤ε*G
  exact hI.trans (mul_le_mul_of_nonneg_right htotal hG0)


#print axioms uniformActualShiftedLocalCovariance_expansion
end
end PowerDistance
