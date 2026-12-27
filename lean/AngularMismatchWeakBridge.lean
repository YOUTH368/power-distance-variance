/- SPDX-License-Identifier: MIT -/
import AngularMismatchTestBridge
import ActualRelativeVolumeFullRigidity
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem boundedTest_rayProjection_close (T:BoundedContinuousFunction E ℝ) {ε:ℝ} (hε:0<ε) :
    ∃ h>0, h≤1/2 ∧ ∀ (μ:Measure E) [IsProbabilityMeasure μ],
      (∀ᵐ x∂μ, |‖x‖-1|≤h) →
      |(∫ x,T x ∂μ)-(∫ x,T (rayDirection x) ∂μ)|≤ε := by
  have hUC := (isCompact_closedBall (0:E) 2).uniformContinuousOn_of_continuous T.continuous.continuousOn
  obtain ⟨η,hη,hUC'⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let h:=min (1/2:ℝ) (η/2)
  refine ⟨h,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro μ _ hμ
  have hI : Integrable (fun x=>T x) μ := T.integrable (μ:=μ)
  have hII : Integrable (fun x=>T (rayDirection x)) μ :=
    Integrable.of_bound (T.continuous.measurable.comp measurable_rayDirection).aestronglyMeasurable ‖T‖
      (Eventually.of_forall fun x=>T.norm_coe_le_norm _)
  apply integral_abs_difference_le μ _ _ hI hII hε.le
  filter_upwards [hμ] with x hx
  have hh1 : h≤1/2 := min_le_left _ _
  have hh2 : h≤η/2 := min_le_right _ _
  have hx0 : x≠0 := by
    intro hz
    rw [hz,norm_zero,show (0:ℝ)-1 = -1 by norm_num,abs_neg,abs_one] at hx
    linarith
  have hxB : x∈closedBall (0:E) 2 := by
    rw [mem_closedBall,dist_zero_right]
    linarith [le_abs_self (‖x‖-1)]
  have hyB : rayDirection x∈closedBall (0:E) 2 := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_rayDirection_le x).trans (by norm_num)
  have hdis : dist x (rayDirection x)<η := by
    rw [dist_rayDirection_eq x hx0]
    linarith
  exact (by simpa only [Real.dist_eq] using (hUC' x hxB (rayDirection x) hyB hdis).le :
    |T x-T (rayDirection x)|≤ε)

theorem actualAngularMismatch_test_limit_iff {ι:Type*} {l:Filter ι}
    (K:ι→Set E) (hd:0<Module.finrank ℝ E)
    (hAdm:∀ᶠ i in l, IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1))
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i))
    (T:BoundedContinuousFunction E ℝ) :
    Tendsto (fun i=>(∫ x,T x ∂normalizedVolume (K i\closedBall (0:E) 1))-
      (∫ x,T x ∂normalizedVolume (closedBall (0:E) 1\K i))) l (𝓝 0) ↔
    Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*T u ∂(ballDirectionProb:Measure E)) l (𝓝 0) := by
  let B:=closedBall (0:E) 1
  let A:=fun i=>normalizedVolume (K i\B)
  let N:=fun i=>normalizedVolume (B\K i)
  let D:=fun i=>(∫ x,T x∂A i)-(∫ x,T x∂N i)
  let P:=fun i=>(∫ x,T (rayDirection x)∂A i)-(∫ x,T (rayDirection x)∂N i)
  let G:=fun i=>∫ u,unitRadialSignedDefect (K i) u*T u ∂(ballDirectionProb:Measure E)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBfin : (volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  have hevent : (fun i=>2*G i)=ᶠ[l] P := by
    filter_upwards [hAdm,hShell 1 zero_lt_one,hPos] with i ha hs hp
    exact (actualAngularMismatch_test_exact (K i) ha.1 ha.2.1 ha.2.2.1
      (hs.2.trans (closedBall_subset_closedBall (by norm_num))) ha.2.2.2 hd hp T).symm
  have hErr : Tendsto (fun i=>D i-P i) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨h,hh,hh1,hClose⟩ := boundedTest_rayProjection_close T (show 0<ε/3 by positivity)
    filter_upwards [hAdm,hShell h hh,hPos] with i ha hs hp
    have hKfin : (volume:Measure E) (K i)≠⊤ := ha.2.2.2.trans_ne hBfin
    have hDiffFin : (volume:Measure E) (K i\B)≠⊤ := measure_ne_top_of_subset sdiff_subset hKfin
    have hmiss : (volume:Measure E) (K i\B)≠0 := by
      intro hz
      change 0<(volume:Measure E).real (K i\B)/(volume:Measure E).real B at hp
      simp [Measure.real,hz] at hp
    have hswap : (volume:Measure E) (K i\B)=volume (B\K i) := measure_sdiff_symm
      ha.1.measurableSet.nullMeasurableSet hB.nullMeasurableSet ha.2.2.2
      (measure_ne_top_of_subset inter_subset_right hBfin)
    let _ : IsProbabilityMeasure (A i) := normalizedVolume_probability _ hmiss hDiffFin
    let _ : IsProbabilityMeasure (N i) := normalizedVolume_probability _ (hswap ▸ hmiss) (hswap ▸ hDiffFin)
    have hAae : ∀ᵐ x∂A i,x∈K i\B := normalizedVolume_ae_mem _ (ha.1.measurableSet.diff hB)
    have hNae : ∀ᵐ x∂N i,x∈B\K i := normalizedVolume_ae_mem _ (hB.diff ha.1.measurableSet)
    have hAs : ∀ᵐ x∂A i, |‖x‖-1|≤h := by
      filter_upwards [hAae] with x hx
      have hlo : 1<‖x‖ := by
        by_contra! hb
        exact hx.2 (by simpa only [B,mem_closedBall,dist_zero_right] using hb)
      have hhi : ‖x‖≤1+h := by simpa only [mem_closedBall,dist_zero_right] using hs.2 hx.1
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hNs : ∀ᵐ x∂N i, |‖x‖-1|≤h := by
      filter_upwards [hNae] with x hx
      have hhi : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx.1
      have hlo : 1-h<‖x‖ := by
        by_contra! hb
        exact hx.2 (hs.1 (by simpa only [mem_closedBall,dist_zero_right] using hb))
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h1 := hClose (A i) hAs
    have h2 := hClose (N i) hNs
    rw [abs_le] at h1 h2
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp only [D,P]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hε]
  have hmult : Tendsto (fun i=>2*G i) l (𝓝 0) ↔ Tendsto G l (𝓝 0) := by
    constructor
    · intro H
      have H' := tendsto_const_nhds (x:= (1/2:ℝ)) |>.mul H
      simpa only [←mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul,mul_zero] using H'
    · intro H
      simpa only [mul_zero] using tendsto_const_nhds (x:=(2:ℝ)) |>.mul H
  change Tendsto D l (𝓝 0) ↔ Tendsto G l (𝓝 0)
  rw [←hmult,(tendsto_congr' hevent)]
  constructor
  · intro H
    have H' := H.sub hErr
    simpa only [sub_sub_cancel,sub_zero] using H'
  · intro H
    have H' := hErr.add H
    simpa only [sub_add_cancel,add_zero] using H'

#print axioms boundedTest_rayProjection_close
#print axioms actualAngularMismatch_test_limit_iff
end
end PowerDistance
