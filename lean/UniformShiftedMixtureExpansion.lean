/- SPDX-License-Identifier: MIT -/
import UniformShiftedFactorContinuity
import UniformShiftedCovarianceExpansion
import ShiftedMixtureMinimum
import ActualShiftedLocalLower
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance (L : ℝ) : MetricSpace (ShiftParams L) :=
  inferInstanceAs (MetricSpace {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})

local instance (L : ℝ) : SecondCountableTopology (ShiftParams L) :=
  inferInstanceAs (SecondCountableTopology {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})

theorem shiftParams_compact (L : ℝ) : IsCompact (univ : Set (ShiftParams L)) := by
  have h : IsCompact (Icc (0:ℝ) L ×ˢ Icc (1:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hset : (Icc (0:ℝ) L ×ˢ Icc (1:ℝ) 2) =
      {t : ℝ×ℝ | 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2} := by
    ext t; simp only [mem_prod,mem_Icc,mem_ofPred_eq,and_assoc]
  rw [hset] at h
  let _ : CompactSpace (ShiftParams L) := isCompact_iff_compactSpace.mp h
  exact isCompact_univ

theorem shiftedMixture_factor_continuous (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {L:ℝ} (hL:0 ≤ L) :
    Continuous (fun z : ShiftParams L × ShiftParams L => 
      shiftedMixedLocalFactor e z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)) := by
  let A := fun z : ShiftParams L × ShiftParams L =>  z.1.val.1
  let B := fun z : ShiftParams L × ShiftParams L =>  z.2.val.1
  let P := fun z : ShiftParams L × ShiftParams L =>  z.1.val.2/2
  let Q := fun z : ShiftParams L × ShiftParams L =>  z.2.val.2/2
  have ha : Continuous A := by unfold A; exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous B := by unfold B; exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous P := by unfold P; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).div_const _
  have hq : Continuous Q := by unfold Q; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).div_const _
  apply continuousOn_univ.mp
  exact shiftedMixedLocalFactor_continuousOn_param e he hd hL ha.continuousOn hb.continuousOn hp.continuousOn hq.continuousOn
    (fun z _ =>  ⟨z.1.property.1,z.1.property.2.1⟩) (fun z _ =>  ⟨z.2.property.1,z.2.property.2.1⟩)
    (fun z _ =>  ⟨by have := z.1.property.2.2.1; linarith,by have := z.1.property.2.2.2; linarith⟩)
    (fun z _ =>  ⟨by have := z.2.property.2.2.1; linarith,by have := z.2.property.2.2.2; linarith⟩)

theorem shiftedMixture_correction_continuous (α:Measure E) [IsProbabilityMeasure α]
    (hα:∀ᵐ y:E ∂α, ‖y‖ ≤ 2) {L:ℝ} :
    Continuous (fun z : ShiftParams L × ShiftParams L => 
      shiftedMixedEnergyCorrection α z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)) := by
  let A := fun z : ShiftParams L × ShiftParams L =>  z.1.val.1
  let B := fun z : ShiftParams L × ShiftParams L =>  z.2.val.1
  let P := fun z : ShiftParams L × ShiftParams L =>  z.1.val.2/2
  let Q := fun z : ShiftParams L × ShiftParams L =>  z.2.val.2/2
  have ha : Continuous A := by unfold A; exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous B := by unfold B; exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous P := by unfold P; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).div_const _
  have hq : Continuous Q := by unfold Q; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).div_const _
  apply continuousOn_univ.mp
  exact shiftedMixedEnergyCorrection_continuousOn_param α hα ha.continuousOn hb.continuousOn hp.continuousOn hq.continuousOn
    (fun z _ =>  ⟨z.1.property.1,z.1.property.2.1⟩) (fun z _ =>  ⟨z.2.property.1,z.2.property.2.1⟩)
    (fun z _ =>  ⟨by have := z.1.property.2.2.1; linarith,by have := z.1.property.2.2.2; linarith⟩)
    (fun z _ =>  ⟨by have := z.2.property.2.2.1; linarith,by have := z.2.property.2.2.2; linarith⟩)

def shiftedMixtureLocalFactor (e:E) {L:ℝ} (lam:Measure (ShiftParams L)) : ℝ :=
  ∫ z, shiftedMixedLocalFactor e z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2) ∂(lam.prod lam)

def shiftedMixtureEnergyCorrection (α:Measure E) {L:ℝ} (lam:Measure (ShiftParams L)) : ℝ :=
  ∫ z, shiftedMixedEnergyCorrection α z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2) ∂(lam.prod lam)

theorem shiftedMixture_uniform_pair_expansion (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {L:ℝ} (hL:0 ≤ L) {ε:ℝ} (hε:0 < ε) :
    ∃ h > 0, h ≤ 1 ∧ ∀ z : ShiftParams L × ShiftParams L, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
    let α:=normalizedVolume K
    let β:Measure E:=unitBallProb
    let F:=shiftFamily z.1
    let H:=shiftFamily z.2
    let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    |pairObservableCovariance α F H-pairObservableCovariance β F H-
      (shiftedMixedLocalFactor e z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)*G+
        shiftedMixedEnergyCorrection α z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2))| ≤ ε*G := by
  let A := fun z : ShiftParams L × ShiftParams L =>  z.1.val.1
  let B := fun z : ShiftParams L × ShiftParams L =>  z.2.val.1
  let P := fun z : ShiftParams L × ShiftParams L =>  z.1.val.2/2
  let Q := fun z : ShiftParams L × ShiftParams L =>  z.2.val.2/2
  have ha : Continuous A := by unfold A; exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous B := by unfold B; exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous P := by unfold P; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).div_const _
  have hq : Continuous Q := by unfold Q; exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).div_const _
  have hc : IsCompact (univ : Set (ShiftParams L × ShiftParams L)) := by
    rw [←univ_prod_univ]; exact (shiftParams_compact L).prod (shiftParams_compact L)
  obtain ⟨h,hh,hE⟩ := uniformActualShiftedLocalCovariance_expansion e he hd hL hc
    ha.continuousOn hb.continuousOn hp.continuousOn hq.continuousOn
    (fun z _ =>  ⟨z.1.property.1,z.1.property.2.1⟩) (fun z _ =>  ⟨z.2.property.1,z.2.property.2.1⟩)
    (fun z _ =>  ⟨by have := z.1.property.2.2.1; change 1/2 ≤ z.1.val.2/2; linarith,by have := z.1.property.2.2.2; change z.1.val.2/2 ≤ 1; linarith⟩)
    (fun z _ =>  ⟨by have := z.2.property.2.2.1; change 1/2 ≤ z.2.val.2/2; linarith,by have := z.2.property.2.2.2; change z.2.val.2/2 ≤ 1; linarith⟩) hε
  refine ⟨min h 1,lt_min hh zero_lt_one,min_le_right _ _,?_⟩
  intro z K hK hv hIn hOut
  exact hE z (mem_univ _) K hK hv
    ((closedBall_subset_closedBall (by have := min_le_left h 1; linarith)).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by have := min_le_left h 1; linarith)))

theorem actualShiftedMixtureLocalExpansion (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {L:ℝ} (hL:0 ≤ L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    {ε:ℝ} (hε:0 < ε) :
    ∃ h > 0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
    let α:=normalizedVolume K
    let β:Measure E:=unitBallProb
    let F:=shiftMixture lam
    let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    |pairObservableCovariance α F F-pairObservableCovariance β F F-
      (shiftedMixtureLocalFactor e lam*G+shiftedMixtureEnergyCorrection α lam)| ≤ ε*G := by
  let ν := lam.prod lam
  let m := (ν univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let τ := ε/(m+1)
  have hτ : 0 < τ := div_pos hε (by positivity)
  have hτm : τ*m ≤ ε := by
    have h := (div_mul_cancel₀ ε (by positivity : m+1≠0))
    dsimp [τ]
    have hτ0 := hτ.le
    change 0 ≤ ε/(m+1) at hτ0
    nlinarith
  obtain ⟨h,hh,hh1,hE⟩ := shiftedMixture_uniform_pair_expansion e he hd hL hτ
  refine ⟨h,hh,?_⟩
  intro K hK hv hIn hOut
  dsimp only
  let α := normalizedVolume K
  let β : Measure E := unitBallProb
  let G := (∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
  let B := closedBall (0:E) 1
  have hKbound : Bornology.IsBounded K := isBounded_closedBall.subset hOut
  have hKfin : (volume:Measure E) K≠⊤ := hKbound.measure_lt_top.ne
  have hKpos : (volume:Measure E) K≠0 := hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKpos hKfin
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hα : ∀ᵐ x:E ∂α, ‖x‖ ≤ 2 := normalizedVolume_norm_bound_of_subset K hK.measurableSet
    (hOut.trans (closedBall_subset_closedBall (by linarith)))
  have hβ : ∀ᵐ x:E ∂β, ‖x‖ ≤ 2 := normalizedVolume_norm_bound_of_subset B measurableSet_closedBall
    (closedBall_subset_closedBall (by norm_num))
  have hDa := bounded_cross_distance_ae_four α α hα hα
  have hDb := bounded_cross_distance_ae_four β β hβ hβ
  let A := fun z : ShiftParams L × ShiftParams L =>  pairObservableCovariance α (shiftFamily z.1) (shiftFamily z.2)
  let C := fun z : ShiftParams L × ShiftParams L =>  pairObservableCovariance β (shiftFamily z.1) (shiftFamily z.2)
  let U := fun z : ShiftParams L × ShiftParams L => 
    shiftedMixedLocalFactor e z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)
  let V := fun z : ShiftParams L × ShiftParams L => 
    shiftedMixedEnergyCorrection α z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)
  have hA : Integrable A ν := shiftedMixture_covariance_integrable hL (by norm_num : (0:ℝ) ≤ 4) α lam hDa
  have hC : Integrable C ν := shiftedMixture_covariance_integrable hL (by norm_num : (0:ℝ) ≤ 4) β lam hDb
  have hc : IsCompact (univ : Set (ShiftParams L × ShiftParams L)) := by
    rw [←univ_prod_univ]; exact (shiftParams_compact L).prod (shiftParams_compact L)
  have hU : Integrable U ν := by
    rw [←integrableOn_univ]
    exact (shiftedMixture_factor_continuous e he hd hL).continuousOn.integrableOn_compact hc
  have hV : Integrable V ν := by
    rw [←integrableOn_univ]
    exact (shiftedMixture_correction_continuous α hα).continuousOn.integrableOn_compact hc
  have hPair (z : ShiftParams L × ShiftParams L) : |A z-C z-(U z*G+V z)| ≤ τ*G :=
    hE z K hK hv hIn hOut
  let W := fun z =>  A z-C z-(U z*G+V z)
  have hW : Integrable W ν := (hA.sub hC).sub ((hU.mul_const G).add hV)
  have hnorm : |∫ z,W z ∂ν| ≤ τ*G*m := by
    have hh := norm_integral_le_integral_norm (μ:=ν) (f:=W)
    have hh' := integral_mono hW.norm (integrable_const (τ*G))
      (fun z =>  by simpa only [Real.norm_eq_abs] using hPair z)
    have heq : (∫ _ : ShiftParams L × ShiftParams L, τ*G ∂ν)=τ*G*m := by simp [m,Measure.real,smul_eq_mul,mul_comm]
    rw [heq] at hh'
    simpa only [Real.norm_eq_abs] using hh.trans hh'
  have hG0 := (actualUnitBallMoment_gap_quadratic K hK.measurableSet hKbound hd hv).1
  change 0 ≤ G at hG0
  have hnorm' : |∫ z,W z ∂ν| ≤ ε*G := hnorm.trans (by
    calc
      _ = (τ*m)*G := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right hτm hG0)
  have hWeq : (∫ z,W z ∂ν)=(∫ z,A z ∂ν)-(∫ z,C z ∂ν)-((∫ z,U z ∂ν)*G+(∫ z,V z ∂ν)) := by
    calc
      _ = (∫ z, (A-C) z ∂ν) - (∫ z, ((fun z => U z*G)+V) z ∂ν) :=
        integral_sub (hA.sub hC) ((hU.mul_const G).add hV)
      _ = ((∫ z, A z ∂ν)-(∫ z, C z ∂ν)) -
          ((∫ z, U z*G ∂ν)+(∫ z, V z ∂ν)) := by
        congr 1
        · exact integral_sub hA hC
        · exact integral_add (hU.mul_const G) hV
      _ = _ := by rw [integral_mul_const]
  rw [hWeq] at hnorm'
  have hAeq := shiftedMixture_variance_identity hL (by norm_num : (0:ℝ) ≤ 4) α lam hDa
  have hCeq := shiftedMixture_variance_identity hL (by norm_num : (0:ℝ) ≤ 4) β lam hDb
  change |pairObservableCovariance α (shiftMixture lam) (shiftMixture lam)-
    pairObservableCovariance β (shiftMixture lam) (shiftMixture lam)-
    (shiftedMixtureLocalFactor e lam*G+shiftedMixtureEnergyCorrection α lam)| ≤ ε*G
  rw [hAeq,hCeq]
  exact hnorm'

theorem shiftedMixtureEnergyCorrection_nonneg (hd:2 ≤ Module.finrank ℝ E)
    (α:Measure E) [IsProbabilityMeasure α] (hα:∀ᵐ x:E ∂α, ‖x‖ ≤ 2)
    (hc:(∫ x:E,x ∂α)=0) {L:ℝ} (lam:Measure (ShiftParams L)) :
    0 ≤ shiftedMixtureEnergyCorrection α lam := by
  unfold shiftedMixtureEnergyCorrection
  apply integral_nonneg
  intro z
  exact shiftedMixedEnergyCorrection_nonneg hd α (by norm_num : (0:ℝ) ≤ 2)
    z.1.property.1 z.2.property.1
    (by have := z.1.property.2.2.1; linarith)
    (by have := z.1.property.2.2.2; linarith)
    (by have := z.2.property.2.2.1; linarith)
    (by have := z.2.property.2.2.2; linarith) hα hc

#print axioms shiftParams_compact
#print axioms shiftedMixture_factor_continuous
#print axioms shiftedMixture_correction_continuous
#print axioms shiftedMixture_uniform_pair_expansion
#print axioms actualShiftedMixtureLocalExpansion
#print axioms shiftedMixtureEnergyCorrection_nonneg
end
end PowerDistance
