/- SPDX-License-Identifier: MIT -/
import ActualUnitBallPotentialResidual
import UniformMixedBoundaryTaylor
import ShiftedUnitBallResidual
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actualUnitBallPotential_residual_of_sqTaylor
    (J P:ℝ→ℝ) (I:ℝ) (hJ:Continuous J) (hP:Continuous P)
    (hRadial:∀ x:E, (∫ y:E,J (dist x y) ∂(unitBallProb:Measure E))=P ‖x‖)
    {ε δ:ℝ} (_hδ:0<δ)
    (hTaylor : ∀ t : ℝ, |t-1|<δ → |2*(P t-P 1)-I*(t^2-1)|≤ε*|t^2-1|) :
    let h := min (δ/2) (1/2)
    ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h) ⊆ K)
      (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β J I G|≤ε*G := by
  let B:=closedBall (0:E) 1
  let h:=min (δ/2) (1/2)
  dsimp only
  intro K hK hv hIn hOut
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
    have hin : 1-h<‖x‖ := lt_of_not_ge fun ht=>hx.2 (hIn (by simpa only [mem_closedBall,dist_zero_right] using ht))
    refine ⟨norm_nonneg _,hn,?_⟩; rw [abs_of_nonpos (sub_nonpos.mpr hn)]; linarith
  have hfo : ∀ x∈K\B, |2*(P ‖x‖-P 1)-I*(‖x‖^2-1)|≤ε*(‖x‖^2-1) := by
    intro x hx
    obtain ⟨hr,hd⟩ := hO x hx
    have hn : 0≤‖x‖^2-1 := by nlinarith [sq_nonneg (‖x‖-1)]
    simpa [abs_of_nonneg hn] using hTaylor ‖x‖ hd
  have hfi : ∀ x∈B\K, |2*(P ‖x‖-P 1)-I*(‖x‖^2-1)|≤ε*(-(‖x‖^2-1)) := by
    intro x hx
    obtain ⟨hr,hr1,hd⟩ := hI x hx
    have hn : ‖x‖^2-1≤0 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
    simpa [abs_of_nonpos hn] using hTaylor ‖x‖ hd
  have h := weightedPotentialResidual volume hK.measurableSet hB hKfin hBfin hv
    (fun x:E => P ‖x‖) (fun x:E => ‖x‖^2-1) (P 1) I ε hfK hfB hgK hgB hfo hfi
  have hKcross := pairObservableCross_normalized_eq (volume:Measure E) β K J
    (fun x => P ‖x‖) hKfin hKpos hIntK hRadial
  have hBcross := pairObservableCross_normalized_eq (volume:Measure E) β B J
    (fun x => P ‖x‖) hBfin hBpos hIntB hRadial
  have hm : pairObservableMoment β J = pairObservableCross (setProbability volume B) β J := rfl
  have hG : G=((∫ x in K,‖x‖^2-1)-(∫ x in B,‖x‖^2-1))/(volume:Measure E).real B :=
    normalizedVolume_second_difference K B hK.measurableSet hB hKc.isBounded hBc.isBounded hv hBpos
  change |pairObservableLocalResidual α β J I G|≤ε*G
  unfold pairObservableLocalResidual
  change |2*(pairObservableCross (setProbability volume K) β J-pairObservableMoment β J)-I*G|≤ε*G
  rw [hG,hm,hKcross,hBcross,show (volume:Measure E).real K=volume.real B from congrArg ENNReal.toReal hv]
  rw [←sub_div,←mul_div_assoc,←mul_div_assoc,←sub_div,abs_div,abs_of_pos hVol]
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right h hVol.le


theorem uniform_sqTaylor_of_linear {X : Type*} {S : Set X}
    (P : X→ℝ→ℝ) (I : X→ℝ) {C : ℝ} (hC : 0≤C)
    (hI : ∀ x∈S, |I x|≤C)
    (hTaylor : ∀ ε>0, ∃ δ>0, ∀ x∈S, ∀ t : ℝ, |t-1|<δ →
      |P x t-P x 1-I x*(t-1)|≤ε*|t-1|)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ x∈S, ∀ t : ℝ, |t-1|<δ →
      |2*(P x t-P x 1)-I x*(t^2-1)|≤ε*|t^2-1| := by
  obtain ⟨d,hd,h⟩ := hTaylor (ε/4) (by positivity)
  let δ := min d (min 1 (ε/(2*(C+1))))
  have hδ : 0<δ := lt_min hd (lt_min zero_lt_one (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro x hx t ht
  have ht1 : |t-1|<1 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htC : |t-1|≤ε/(2*(C+1)) := ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL := h x hx t (ht.trans_le (min_le_left _ _))
  have ht0 : 0≤t := by linarith [(abs_lt.mp ht1).1]
  have hfac : |t-1|≤|t^2-1| := by
    rw [←show (t-1)*(t+1)=t^2-1 by ring,abs_mul,abs_of_nonneg (by linarith : 0≤t+1)]
    nlinarith [abs_nonneg (t-1)]
  have hCT : C*|t-1|≤ε/2 := by
    have hh := (le_div_iff₀ (show 0<2*(C+1) by positivity)).mp htC
    nlinarith [abs_nonneg (t-1)]
  rw [show 2*(P x t-P x 1)-I x*(t^2-1)=
    2*(P x t-P x 1-I x*(t-1))-I x*((t-1)^2) by ring]
  calc
    _ ≤ |2*(P x t-P x 1-I x*(t-1))|+|I x*((t-1)^2)| := abs_sub _ _
    _ = 2*|P x t-P x 1-I x*(t-1)|+|I x| *|t-1|^2 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,abs_pow]
    _ ≤ 2*((ε/4)*|t-1|)+C*|t-1|^2 := by gcongr; exact hI x hx
    _ ≤ ε*|t-1| := by
      have hm := mul_le_mul_of_nonneg_right hCT (abs_nonneg (t-1))
      nlinarith
    _ ≤ ε*|t^2-1| := by gcongr

#print axioms uniform_sqTaylor_of_linear
#print axioms actualUnitBallPotential_residual_of_sqTaylor
end
end PowerDistance
