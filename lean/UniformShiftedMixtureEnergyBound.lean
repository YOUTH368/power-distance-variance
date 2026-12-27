/- SPDX-License-Identifier: MIT -/
import UniformShiftedMixtureExpansion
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

theorem shiftedMixedEnergyCorrection_mismatch_bound
    (K:Set E) (hK:MeasurableSet K) (hSub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    {L a b p q:ℝ} (hL:0≤L) (ha:0≤a) (hb:0≤b) (haL:a≤L) (hbL:b≤L)
    (hp1:1/2≤p) (hp2:p≤1) (hq1:1/2≤q) (hq2:q≤1) :
    let D := 2*(1+L+16)
    let B := closedBall (0:E) 1
    let δ := (volume:Measure E).real (K\B)/(volume:Measure E).real B
    |shiftedMixedEnergyCorrection (normalizedVolume K) a b p q| ≤ 12*D^2*δ^2 := by
  dsimp only
  let D := 2*(1+L+16)
  have hD : 0≤D := by dsimp [D]; linarith
  let B := closedBall (0:E) 1
  let δ := (volume:Measure E).real (K\B)/(volume:Measure E).real B
  let α := normalizedVolume K
  let β : Measure E := unitBallProb
  let F := shiftedBallObservable a p
  let H := shiftedBallObservable b q
  let M := pairObservableMoment β F
  let N := pairObservableMoment β H
  have hF0 (r:ℝ) (_hr:0≤r) : 0≤F r := by
    unfold F shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith [sq_nonneg r]) (by linarith))
  have hH0 (r:ℝ) (_hr:0≤r) : 0≤H r := by
    unfold H shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow hb (by linarith [sq_nonneg r]) (by linarith))
  have hM : 0≤M := pairObservableMoment_nonneg β F hF0
  have hN : 0≤N := pairObservableMoment_nonneg β H hH0
  have hFc : Continuous F := shiftedBallObservable_continuous a (by linarith)
  have hHc : Continuous H := shiftedBallObservable_continuous b (by linarith)
  have hFb : ∀ r∈Icc (0:ℝ) 4, |F r|≤D := fun r hr => shiftedBallObservable_uniform_bound ha haL hp1 hp2 hr
  have hHb : ∀ r∈Icc (0:ℝ) 4, |H r|≤D := fun r hr => shiftedBallObservable_uniform_bound hb hbL hq1 hq2 hr
  have hPH : ∀ r∈Icc (0:ℝ) 4, |F r*H r|≤D^2 := by
    intro r hr
    rw [abs_mul,pow_two]
    exact mul_le_mul (hFb r hr) (hHb r hr) (abs_nonneg _) hD
  have hMD : M≤D := unitBallPairMoment_le_kernel F hFc D hFb
  have hND : N≤D := unitBallPairMoment_le_kernel H hHc D hHb
  have hEF := actualUnitBallEnergy_bound_of_kernel F hFc D hFb K hK hSub hv
  have hEH := actualUnitBallEnergy_bound_of_kernel H hHc D hHb K hK hSub hv
  have hEP := actualUnitBallEnergy_bound_of_kernel (fun r=>F r*H r) (hFc.mul hHc) (D^2) hPH K hK hSub hv
  change |pairObservableEnergy α β F|≤4*D*δ^2 at hEF
  change |pairObservableEnergy α β H|≤4*D*δ^2 at hEH
  change |pairObservableEnergy α β (fun r=>F r*H r)|≤4*D^2*δ^2 at hEP
  change |pairObservableEnergy α β (fun r=>F r*H r)-N*pairObservableEnergy α β F-
    M*pairObservableEnergy α β H| ≤ 12*D^2*δ^2
  calc
    _ ≤ |pairObservableEnergy α β (fun r=>F r*H r)-N*pairObservableEnergy α β F|+
      |M*pairObservableEnergy α β H| := abs_sub _ _
    _ ≤ |pairObservableEnergy α β (fun r=>F r*H r)|+|N*pairObservableEnergy α β F|+
      |M*pairObservableEnergy α β H| := add_le_add (abs_sub _ _) le_rfl
    _ = |pairObservableEnergy α β (fun r=>F r*H r)|+N*|pairObservableEnergy α β F|+
      M*|pairObservableEnergy α β H| := by rw [abs_mul,abs_mul,abs_of_nonneg hM,abs_of_nonneg hN]
    _ ≤ 4*D^2*δ^2+D*(4*D*δ^2)+D*(4*D*δ^2) := by
      exact add_le_add (add_le_add hEP (mul_le_mul hND hEF (abs_nonneg _) hD))
        (mul_le_mul hMD hEH (abs_nonneg _) hD)
    _ = _ := by ring

theorem shiftedMixtureEnergyCorrection_mismatch_bound
    (K:Set E) (hK:MeasurableSet K) (hSub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    let D := 2*(1+L+16)
    let B := closedBall (0:E) 1
    let δ := (volume:Measure E).real (K\B)/(volume:Measure E).real B
    |shiftedMixtureEnergyCorrection (normalizedVolume K) lam| ≤
      12*D^2*δ^2*((lam.prod lam) univ).toReal := by
  dsimp only
  let D := 2*(1+L+16)
  let B := closedBall (0:E) 1
  let δ := (volume:Measure E).real (K\B)/(volume:Measure E).real B
  let α := normalizedVolume K
  have hKfin : (volume:Measure E) K≠⊤ := (isBounded_closedBall.subset hSub).measure_lt_top.ne
  have hKpos : (volume:Measure E) K≠0 := hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKpos hKfin
  have hα := normalizedVolume_norm_bound_of_subset K hK hSub
  let V := fun z : ShiftParams L × ShiftParams L =>
    shiftedMixedEnergyCorrection α z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)
  let ν := lam.prod lam
  have hc : IsCompact (univ : Set (ShiftParams L × ShiftParams L)) := by
    rw [←univ_prod_univ]; exact (shiftParams_compact L).prod (shiftParams_compact L)
  have hV : Integrable V ν := by
    rw [←integrableOn_univ]
    exact (shiftedMixture_correction_continuous α hα).continuousOn.integrableOn_compact hc
  have hB (z : ShiftParams L × ShiftParams L) : ‖V z‖≤12*D^2*δ^2 := by
    rw [Real.norm_eq_abs]
    exact shiftedMixedEnergyCorrection_mismatch_bound K hK hSub hv hL z.1.property.1 z.2.property.1
      z.1.property.2.1 z.2.property.2.1 (by have := z.1.property.2.2.1; linarith)
      (by have := z.1.property.2.2.2; linarith) (by have := z.2.property.2.2.1; linarith)
      (by have := z.2.property.2.2.2; linarith)
  unfold shiftedMixtureEnergyCorrection
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖V z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ShiftParams L × ShiftParams L, 12*D^2*δ^2 ∂ν :=
      integral_mono hV.norm (integrable_const _) hB
    _ = _ := by
      change (∫ _ : ShiftParams L × ShiftParams L, 12*D^2*δ^2 ∂ν) =
        12*D^2*δ^2*(ν univ).toReal
      simp only [integral_const,Measure.real,smul_eq_mul]
      ring

#print axioms shiftedMixedEnergyCorrection_mismatch_bound
#print axioms shiftedMixtureEnergyCorrection_mismatch_bound
end
end PowerDistance
