/- SPDX-License-Identifier: MIT -/
import PowerClosedStarEquality
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A closed convex representative with positive-volume ball a.e. equality
is literally the ball; for general closed star bodies this is false
because zero-volume rays can be appended. -/
theorem closedConvex_eq_ball_of_ae (K : Set E) (hK : IsClosed K)
    (hconv : Convex ℝ K) {r : ℝ} (hr : 0<r) (hAE : K =ᵐ[(volume:Measure E)] closedBall (0:E) r) :
    K = closedBall (0:E) r := by
  let B := closedBall (0:E) r
  have hNull := ae_eq_set.mp hAE
  have hball : ball (0:E) r ⊆ K := by
    intro x hx
    by_contra hn
    have hOpen : IsOpen (ball (0:E) r \ K) := isOpen_ball.sdiff hK
    have hne : (ball (0:E) r \ K).Nonempty := ⟨x,hx,hn⟩
    have hSub : ball (0:E) r \ K ⊆ B \ K := sdiff_subset_sdiff_left ball_subset_closedBall
    have hpos := hOpen.measure_pos (volume:Measure E) hne
    exact (not_lt_of_ge (measure_mono_null hSub hNull.2).le) hpos
  have hBK : B ⊆ K := by
    calc
      B = closure (ball (0:E) r) := (closure_ball _ hr.ne').symm
      _ ⊆ closure K := closure_mono hball
      _ = K := hK.closure_eq
  have hInt : (interior K).Nonempty := ⟨0, (interior_maximal hball isOpen_ball) (mem_ball_self hr)⟩
  have hIntSub : interior K ⊆ B := by
    intro x hx
    by_contra hn
    have hOpen : IsOpen (interior K \ B) := isOpen_interior.sdiff isClosed_closedBall
    have hne : (interior K \ B).Nonempty := ⟨x,hx,hn⟩
    have hSub : interior K \ B ⊆ K \ B := sdiff_subset_sdiff_left interior_subset
    have hpos := hOpen.measure_pos (volume:Measure E) hne
    exact (not_lt_of_ge (measure_mono_null hSub hNull.1).le) hpos
  have hKB : K ⊆ B := by
    calc
      K = closure K := hK.closure_eq.symm
      _ = closure (interior K) := (hconv.closure_interior_eq_closure_of_nonempty_interior hInt).symm
      _ ⊆ closure B := closure_mono hIntSub
      _ = B := (isClosed_closedBall : IsClosed B).closure_eq
  exact Subset.antisymm hKB hBK

#print axioms closedConvex_eq_ball_of_ae

theorem bounded_closedConvex_centered_power_variance_minimum_iff
    (K : Set E) (hK : IsClosed K) (hconv : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume:Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume:Measure E) (closedBall (0:E) r)=(volume:Measure E) K ∧
      let B := closedBall (0:E) r
      pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p ≤
        pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p ∧
      (pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p =
        pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p ↔ K=B) := by
  have hfin : (volume:Measure E) K ≠ ∞ := hb.measure_lt_top.ne
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume K) :=
    ConvexDistancePolar.normalizedVolume_probability K hvol hfin
  have hmem : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K) ∈ K :=
    hconv.integral_mem hK (ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet)
      (ConvexDistancePolar.normalizedVolume_integrable_id K hK.measurableSet hb)
  rw [hcenter] at hmem
  obtain ⟨r,hr,hv,hle,hiff⟩ := bounded_closedStarBody_power_variance_minimum_iff K hK hmem
    (hconv.starConvex hmem) hb hd hvol hcenter hp1 hp2
  refine ⟨r,hr,hv,hle,?_⟩
  constructor
  · intro h
    exact closedConvex_eq_ball_of_ae K hK hconv hr (hiff.mp h)
  · intro h
    exact congrArg (fun S : Set E => pairPowerVariance (ConvexDistancePolar.normalizedVolume S) p) h

#print axioms bounded_closedConvex_centered_power_variance_minimum_iff
end PowerDistance
