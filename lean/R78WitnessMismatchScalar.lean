/- SPDX-License-Identifier: MIT -/
import R78GeometryWitnessTransfer
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def geometryMismatch (K:Set E) : ℝ :=
  (volume : Measure E).real (K\closedBall (0:E) 1)/(volume : Measure E).real (closedBall (0:E) 1)

def geometrySymmMismatch (K:Set E) : ℝ :=
  (volume : Measure E).real ((K\closedBall (0:E) 1)∪(closedBall (0:E) 1\K))/(volume : Measure E).real (closedBall (0:E) 1)

theorem geometrySymmMismatch_eq_twice (K:Set E) (hK:MeasurableSet K)
    (hV:(volume : Measure E) K=volume (closedBall (0:E) 1)) :
    geometrySymmMismatch K=2*geometryMismatch K := by
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  have hKfin : μ K≠∞ := hV.trans_ne measure_closedBall_lt_top.ne
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hA : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hD : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hswap : μ (K\B)=μ (B\K) := measure_sdiff_symm hK.nullMeasurableSet
    measurableSet_closedBall.nullMeasurableSet hV (measure_ne_top_of_subset inter_subset_left hKfin)
  have hdisj : Disjoint (K\B) (B\K) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hx.2 hy.1
  have hu : μ ((K\B)∪(B\K))=μ (K\B)+μ (B\K) := measure_union hdisj (measurableSet_closedBall.diff hK)
  unfold geometrySymmMismatch geometryMismatch
  change (μ ((K\B)∪(B\K))).toReal/(μ B).toReal=2*((μ (K\B)).toReal/(μ B).toReal)
  rw [hu,ENNReal.toReal_add hA hD,←hswap]
  ring

/-- Any nonnegative mismatch of order height^(A-1) with A>2 has
squared mismatch negligible compared with height^A. -/
theorem geometry_mismatch_square_negligible {ι : Type*} {l : Filter ι}
    {H Δ : ι→ℝ} {A C : ℝ} (hA:2<A) (_hC:0≤ C)
    (hH:Tendsto H l (𝓝 0))
    (hBounds:∀ᶠ i in l, 0<H i ∧ 0≤ Δ i ∧ Δ i≤ C*(H i)^(A-1)) :
    Tendsto (fun i=>Δ i^2/(H i)^A) l (𝓝 0) := by
  have hlim := (hH.rpow_const_nhds_zero (by linarith : 0<A-2)).const_mul (C^2)
  rw [mul_zero] at hlim
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hBounds,hlim.eventually (Iio_mem_nhds hε)] with i h hb
  have hpow : 0<H i^A := Real.rpow_pos_of_pos h.1 _
  have hsq := pow_le_pow_left₀ h.2.1 h.2.2 2
  rw [mul_pow] at hsq
  have hPowSq : (H i^(A-1:ℝ))^2=H i^(2*(A-1):ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul h.1.le]
    congr 1
    norm_num
    ring
  have hPowDiv : (H i^(A-1:ℝ))^2/H i^A=H i^(A-2:ℝ) := by
    rw [hPowSq,←Real.rpow_sub h.1]
    congr 1
    ring
  have hle := div_le_div_of_nonneg_right hsq hpow.le
  rw [mul_div_assoc,hPowDiv] at hle
  have hnon : 0≤ Δ i^2/H i^A := div_nonneg (sq_nonneg _) hpow.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  exact hle.trans_lt hb

#print axioms geometrySymmMismatch_eq_twice
#print axioms geometry_mismatch_square_negligible
end ConvexDistancePolar
