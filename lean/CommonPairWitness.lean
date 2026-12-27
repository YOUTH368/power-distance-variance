/- SPDX-License-Identifier: MIT -/
import PairMixturePolarization
import CommonMixtureWitness
import ActualShiftedHausdorffRigidity
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual deficit of the two-atom mixture polarizes to twice the
actual shifted pair deficit. -/
theorem actualMixtureDeficit_dirac_polarize (K:Set E) (hK:IsClosed K)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    (hSub:K⊆closedBall (0:E) 2) {L:ℝ} (hL:0≤L) (u v:ShiftParams L) :
    shiftedMixtureVarianceDeficit K (Measure.dirac u+Measure.dirac v)-
    shiftedMixtureVarianceDeficit K (Measure.dirac u)-shiftedMixtureVarianceDeficit K (Measure.dirac v)=
    2*shiftedPairCovarianceDeficit K u.val.1 v.val.1 (u.val.2/2) (v.val.2/2) := by
  let α:=normalizedVolume K
  let β:Measure E:=unitBallProb
  have hV0:(volume:Measure E) K≠0 := hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVfin:(volume:Measure E) K≠⊤ := hv.trans_ne measure_closedBall_lt_top.ne
  let _ : IsProbabilityMeasure α := normalizedVolume_probability _ hV0 hVfin
  let _ : IsProbabilityMeasure β := inferInstanceAs (IsProbabilityMeasure (unitBallProb:Measure E))
  have hα : ∀ᵐ x:E∂α,‖x‖≤2 := normalizedVolume_norm_bound_of_subset K hK.measurableSet hSub
  have hβ : ∀ᵐ x:E∂β,‖x‖≤1 := normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl
  have ha := shiftedMixtureCovariance_dirac_polarize α hL (by norm_num : (0:ℝ)≤2) hα u v
  have hb := shiftedMixtureCovariance_dirac_polarize β hL (by norm_num : (0:ℝ)≤1) hβ u v
  unfold shiftedMixtureVarianceDeficit shiftedPairCovarianceDeficit
  change _ = 2*(pairObservableCovariance α (shiftFamily u) (shiftFamily v)-pairObservableCovariance β (shiftFamily u) (shiftFamily v))
  linarith only [ha,hb]

/-- One actual parameter-independent sequence reaches both every compact
positive mixture coefficient and every individual shifted-pair covariance
coefficient. -/
theorem exists_commonMixturePairRelativeVolumeWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    ∃ K:ℕ→Set E,
      (∀ n,IsCompact (K n) ∧ Convex ℝ (K n) ∧ originSymmetric (K n) ∧
        (volume:Measure E) (K n)=volume (closedBall (0:E) 1) ∧
        (∫ x:E,x ∂normalizedVolume (K n))=0 ∧ 0<geometryMismatch (K n)) ∧
      Tendsto (fun n=>geometryMismatch (K n)) atTop (𝓝 0) ∧
      (∀ (L:ℝ) (_hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam],lam≠0 →
        Tendsto (fun n=>shiftedMixtureVarianceDeficit (K n) lam/(geometryMismatch (K n))^2) atTop
          (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)))) ∧
      (∀ (a b s t : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hs : 1 / 2 ≤ s) (_hs1 : s ≤ 1) (_ht : 1 / 2 ≤ t) (_ht1 : t ≤ 1),
        Tendsto (fun n=>shiftedPairCovarianceDeficit (K n) a b s t/(geometryMismatch (K n))^2) atTop
          (𝓝 (4*shiftedMixedLocalFactor e a b s t/(Module.finrank ℝ E:ℝ)))) := by
  obtain ⟨K,hAdm,hδ,hAll⟩ := exists_commonMixtureRelativeVolumeWitness e he hd
  refine ⟨K,hAdm,hδ,hAll,?_⟩
  intro a b s t ha hb hs hs1 ht ht1
  let L:=max a b
  have hL:0≤L := ha.trans (le_max_left _ _)
  let u:ShiftParams L:=⟨(a,2*s),ha,le_max_left _ _,by linarith,by linarith⟩
  let v:ShiftParams L:=⟨(b,2*t),hb,le_max_right _ _,by linarith,by linarith⟩
  let lu:Measure (ShiftParams L):=Measure.dirac u
  let lv:Measure (ShiftParams L):=Measure.dirac v
  let _ : IsFiniteMeasure lu := inferInstanceAs (IsFiniteMeasure (Measure.dirac u))
  let _ : IsFiniteMeasure lv := inferInstanceAs (IsFiniteMeasure (Measure.dirac v))
  have hu:lu≠0 := by intro hz; have H:=congrArg (fun m:Measure (ShiftParams L)=>m univ) hz; simp [lu] at H
  have hv:lv≠0 := by intro hz; have H:=congrArg (fun m:Measure (ShiftParams L)=>m univ) hz; simp [lv] at H
  have huv:lu+lv≠0 := by intro hz; have H:=congrArg (fun m:Measure (ShiftParams L)=>m univ) hz; simp [lu,lv] at H
  have hU := hAll L hL lu hu
  have hV := hAll L hL lv hv
  have hUV := hAll L hL (lu+lv) huv
  let d:ℝ:=Module.finrank ℝ E
  let δ:=fun n=>geometryMismatch (K n)
  let D:=fun n (lam : Measure (ShiftParams L))=>shiftedMixtureVarianceDeficit (K n) lam
  let k:=fun (lam : Measure (ShiftParams L))=>shiftedMixtureLocalFactor e lam
  have h := (((hUV.sub hU).sub hV).div_const 2)
  change Tendsto (fun n=>(D n (lu+lv)/(δ n)^2-D n lu/(δ n)^2-D n lv/(δ n)^2)/2) atTop
    (𝓝 ((4*k (lu+lv)/d-4*k lu/d-4*k lv/d)/2)) at h
  have hCoef := shiftedMixtureLocalFactor_dirac_polarize e u v
  change k (lu+lv)-k lu-k lv=2*shiftedMixedLocalFactor e a b (2*s/2) (2*t/2) at hCoef
  rw [show 2*s/2=s by ring, show 2*t/2=t by ring] at hCoef
  have heq : (4*k (lu+lv)/d-4*k lu/d-4*k lv/d)/2=4*shiftedMixedLocalFactor e a b s t/d := by
    rw [←show 4*(k (lu+lv)-k lu-k lv)/d/2=(4*k (lu+lv)/d-4*k lu/d-4*k lv/d)/2 by ring,hCoef]
    ring
  rw [heq] at h
  have hShell := actualConvexMismatch_shell_trigger K (Eventually.of_forall fun n=>⟨(hAdm n).1.isClosed,(hAdm n).2.1,(hAdm n).2.2.2.1⟩) hδ
  apply h.congr'
  filter_upwards [hShell 1 zero_lt_one] with n hn
  have hP := actualMixtureDeficit_dirac_polarize (K n) (hAdm n).1.isClosed (hAdm n).2.2.2.1
    (hn.2.trans (closedBall_subset_closedBall (by norm_num))) hL u v
  change D n (lu+lv)-D n lu-D n lv=2*shiftedPairCovarianceDeficit (K n) a b (2*s/2) (2*t/2) at hP
  rw [show 2*s/2=s by ring, show 2*t/2=t by ring] at hP
  rw [←sub_div,←sub_div,hP]
  ring

#print axioms actualMixtureDeficit_dirac_polarize
#print axioms exists_commonMixturePairRelativeVolumeWitness
end
end PowerDistance
