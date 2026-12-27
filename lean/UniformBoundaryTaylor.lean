/- SPDX-License-Identifier: MIT -/
import MixedDerivativeParamContinuity
import Mathlib.Analysis.Calculus.MeanValue
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {P : Type*} [PseudoMetricSpace P] {K : Set P}

theorem uniform_boundary_taylor (hK : IsCompact K) (F D : P→ℝ→ℝ) (r₀ : ℝ)
    (hD : ContinuousOn (fun v : P×ℝ => D v.1 v.2) (K ×ˢ Icc (r₀-1) (r₀+1)))
    (hDer : ∀ x∈K, ∀ r : ℝ, HasDerivAt (F x) (D x r) r)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ x∈K, ∀ r : ℝ, |r-r₀|<δ →
      |F x r-F x r₀-D x r₀*(r-r₀)| ≤ ε*|r-r₀| := by
  have hu := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hD
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro x hx r hr
  let U := ball r₀ (min d 1)
  let G := fun s : ℝ => F x s-D x r₀*s
  have hG (s : ℝ) : HasDerivAt G (D x s-D x r₀) s := by
    unfold G
    have hlin : HasDerivAt (fun t : ℝ => D x r₀ * t) (D x r₀) s := by
      simpa using (hasDerivAt_id s).const_mul (D x r₀)
    convert (hDer x hx s).sub hlin using 1 <;> rfl
  have hbound (s : ℝ) (hs : s∈U) : ‖D x s-D x r₀‖≤ε := by
    have hs' : |s-r₀| < min d 1 := by simpa [U,Metric.mem_ball,Real.dist_eq] using hs
    have hle : |s-r₀| ≤ 1 := (hs'.trans_le (min_le_right _ _)).le
    have hsi : s∈Icc (r₀-1) (r₀+1) := by
      have := abs_le.mp hle
      exact ⟨by linarith [this.1],by linarith [this.2]⟩
    have hz : (x,r₀)∈K ×ˢ Icc (r₀-1) (r₀+1) := ⟨hx,by constructor <;> linarith⟩
    have hsx : (x,s)∈K ×ˢ Icc (r₀-1) (r₀+1) := ⟨hx,hsi⟩
    have hdist : dist (x,s) (x,r₀)<d := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
      exact hs'.trans_le (min_le_left _ _)
    exact (by simpa [Real.dist_eq,Real.norm_eq_abs] using (hh (x,s) hsx (x,r₀) hz hdist).le)
  have hrU : r∈U := by simpa [U,Metric.mem_ball,Real.dist_eq] using hr
  have hzU : r₀∈U := mem_ball_self (lt_min hd zero_lt_one)
  have hmv := (convex_ball r₀ (min d 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hG s).hasDerivWithinAt) hbound hzU hrU
  have heq : G r-G r₀=F x r-F x r₀-D x r₀*(r-r₀) := by unfold G; ring
  rw [heq,Real.norm_eq_abs,Real.norm_eq_abs] at hmv
  exact hmv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shiftedBall_uniform_boundary_taylor
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {R L : ℝ} (hR : 0<R) (hL : 0≤L) (hK : IsCompact K)
    {a p : P→ℝ} (ha : ContinuousOn a K) (hp : ContinuousOn p K)
    (hA : ∀ x∈K, 0≤a x ∧ a x≤L) (hP : ∀ x∈K, 1/2≤p x ∧ p x≤1)
    (r₀ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ x∈K, ∀ r : ℝ, |r-r₀|<δ →
      |scaledShiftedBallPotential e R (a x) (p x) r -
        scaledShiftedBallPotential e R (a x) (p x) r₀ -
        (∫ y : E, shiftedBoundaryDeriv e y (a x) (p x) r₀ ∂(powerDilationBallProb R : Measure E))*(r-r₀)|
          ≤ ε*|r-r₀| := by
  have ha' : ContinuousOn (fun v : P×ℝ => a v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    ha.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  have hp' : ContinuousOn (fun v : P×ℝ => p v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    hp.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  refine uniform_boundary_taylor hK (fun x r => scaledShiftedBallPotential e R (a x) (p x) r)
    (fun x r => ∫ y : E, shiftedBoundaryDeriv e y (a x) (p x) r ∂(powerDilationBallProb R : Measure E)) r₀
    (scaledShiftedDerivative_continuousOn_param e he hd hR hL ha' hp' continuous_snd.continuousOn
      (fun _ hv => hA _ hv.1) (fun _ hv => hP _ hv.1) (T:=|r₀|+1) ?_)
    (fun x hx r => scaledShiftedBallPotential_hasDerivAt e he hd hR (hA x hx).1 (hP x hx).1 (hP x hx).2 r)
    hε
  intro v hv
  have hh := hv.2
  rw [mem_Icc] at hh
  have h1 := le_abs_self r₀
  have h2 := neg_abs_le r₀
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

#print axioms uniform_boundary_taylor
#print axioms shiftedBall_uniform_boundary_taylor
end
end PowerDistance
