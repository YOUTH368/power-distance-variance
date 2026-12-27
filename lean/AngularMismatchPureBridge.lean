/- SPDX-License-Identifier: MIT -/
import AngularMismatchWeakBridge
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem clippedProjection_square_eq_of_norm_le (v x:E) {R:ℝ} (hR:0≤R) (hx:‖x‖≤R) :
    (clippedProjection v R hR x)^2=⟪x,v⟫_ℝ^2 := by
  have h := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  change (min (max ⟪x,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖))^2=_
  rw [max_eq_left hlo,min_eq_left hhi]

theorem actualAngularMismatch_quadratic_limit_iff {ι:Type*} {l:Filter ι}
    (K:ι→Set E) (hd:0<Module.finrank ℝ E)
    (hAdm:∀ᶠ i in l, IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1))
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i)) (v:E) :
    Tendsto (fun i=>(∫ x,⟪x,v⟫_ℝ^2 ∂normalizedVolume (K i\closedBall (0:E) 1))-
      (∫ x,⟪x,v⟫_ℝ^2 ∂normalizedVolume (closedBall (0:E) 1\K i))) l (𝓝 0) ↔
    Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*⟪u,v⟫_ℝ^2 ∂(ballDirectionProb:Measure E)) l (𝓝 0) := by
  let B:=closedBall (0:E) 1
  let A:=fun i=>normalizedVolume (K i\B)
  let N:=fun i=>normalizedVolume (B\K i)
  let T:BoundedContinuousFunction E ℝ := (clippedProjection v 2 (by norm_num))^2
  have hT (x:E) (hx:‖x‖≤2) : T x=⟪x,v⟫_ℝ^2 := clippedProjection_square_eq_of_norm_le v x (by norm_num) hx
  have heqA : (fun i=>∫ x,T x∂A i)=ᶠ[l] (fun i=>∫ x,⟪x,v⟫_ℝ^2∂A i) := by
    filter_upwards [hAdm,hShell 1 zero_lt_one] with i ha hs
    apply integral_congr_ae
    filter_upwards [normalizedVolume_norm_bound_of_subset (K i\B) (ha.1.measurableSet.diff measurableSet_closedBall)
      (sdiff_subset.trans (hs.2.trans (closedBall_subset_closedBall (ε₂:=2) (by norm_num))))] with x hx
    exact hT x hx
  have heqN : (fun i=>∫ x,T x∂N i)=ᶠ[l] (fun i=>∫ x,⟪x,v⟫_ℝ^2∂N i) := by
    filter_upwards [hAdm] with i ha
    apply integral_congr_ae
    filter_upwards [normalizedVolume_norm_bound_of_subset (B\K i) (measurableSet_closedBall.diff ha.1.measurableSet)
      (sdiff_subset.trans (closedBall_subset_closedBall (ε₂:=2) (by norm_num)))] with x hx
    exact hT x hx
  have heq := heqA.sub heqN
  have hG (i:ι) : (∫ u,unitRadialSignedDefect (K i) u*T u ∂(ballDirectionProb:Measure E))=
      ∫ u,unitRadialSignedDefect (K i) u*⟪u,v⟫_ℝ^2 ∂(ballDirectionProb:Measure E) := by
    apply integral_congr_ae
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    rw [hT u (by rw [hu]; norm_num)]
  have H:=actualAngularMismatch_test_limit_iff K hd hAdm hShell hPos T
  change Tendsto (fun i=>(∫ x,T x∂A i)-(∫ x,T x∂N i)) l (𝓝 0) ↔ _ at H
  exact (tendsto_congr' heq).symm.trans (H.trans (tendsto_congr' (Eventually.of_forall hG)))

#print axioms clippedProjection_square_eq_of_norm_le
#print axioms actualAngularMismatch_quadratic_limit_iff
end
end PowerDistance
