/- SPDX-License-Identifier: MIT -/
import SphereContinuousExtension
import ConvexHausdorffDeficit
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume convergence for closed convex sets of fixed unit-ball volume
forces the actual shrinking concentric shells. -/
theorem actualConvexMismatch_shell_trigger {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ Convex ℝ (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1))
    (hδ:Tendsto (fun i=>geometryMismatch (K i)) l (𝓝 0)) :
    ∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h) := by
  intro h hh
  let B:=closedBall (0:E) 1
  let t:=min h 1
  have ht:0<t := lt_min hh zero_lt_one
  have ht1:t≤1 := min_le_right _ _
  have hth:t≤h := min_le_left _ _
  have hthr:0<(t/10)^Module.finrank ℝ E := by positivity
  have hB0 : (volume:Measure E) B≠0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
  have hBfin : (volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  filter_upwards [hAdm,hδ.eventually (gt_mem_nhds hthr)] with i ha hlt
  have hswap :(volume:Measure E) (K i\B)=volume (B\K i) :=
    measure_sdiff_symm ha.1.measurableSet.nullMeasurableSet measurableSet_closedBall.nullMeasurableSet ha.2.2
      (measure_ne_top_of_subset inter_subset_right hBfin)
  have hne:(K i).Nonempty := by
    by_contra! he
    rw [he,measure_empty] at ha
    exact hB0 ha.2.2.symm
  change (volume:Measure E).real (K i\B)/(volume:Measure E).real B < _ at hlt
  rw [Measure.real,hswap,←Measure.real] at hlt
  obtain ⟨hIn,hOut,_⟩ := convex_hausdorff_of_small_deficit_parameter (K i) ha.1 ha.2.1 hne
    ha.2.2.symm t ht ht1 hlt
  exact ⟨(closedBall_subset_closedBall (by linarith : 1-h≤1-t)).trans hIn,
    hOut.trans (closedBall_subset_closedBall (by linarith : 1+t≤1+h))⟩

/-- The full angular saturation criterion for actual centered convex
bodies with vanishing relative-volume defect: the shell condition and
origin star-convexity are derived, never supplied. -/
theorem actualMixtureConvexAngularSaturation_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ Convex ℝ (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hδ:Tendsto (fun i=>geometryMismatch (K i)) l (𝓝 0))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i)) :
    let Sat:=Tendsto (fun i=>shiftedMixtureVarianceDeficit (K i) lam/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)))
    let Amp:=Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2∂(ballDirectionProb:Measure E)) l (𝓝 0)
    (0<lam {t:ShiftParams L | t.val.2<2} →
      (Sat ↔ Amp ∧ ∀ T:BoundedContinuousFunction E ℝ, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*T u
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) ∧
    ((∀ᵐ t ∂lam,t.val.2=2) →
      (Sat ↔ Amp ∧ ∀ v:E, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*⟪u,v⟫_ℝ^2
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) := by
  have hShell := actualConvexMismatch_shell_trigger K
    (hAdm.mono fun i hi=>⟨hi.1,hi.2.1,hi.2.2.1⟩) hδ
  have hStar : ∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0 := by
    filter_upwards [hAdm,hShell (1/2) (by norm_num)] with i ha hs
    have hi0:0∈K i := hs.1 (mem_closedBall_self (by norm_num))
    exact ⟨ha.1,hi0,ha.2.1.starConvex hi0,ha.2.2.1,ha.2.2.2⟩
  exact actualMixtureRelativeVolume_angularSaturation_iff e he hd hL lam hlam K hStar hShell hPos

#print axioms actualConvexMismatch_shell_trigger
#print axioms actualMixtureConvexAngularSaturation_iff
end
end PowerDistance
