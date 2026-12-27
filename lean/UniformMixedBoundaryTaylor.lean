/- SPDX-License-Identifier: MIT -/
import UniformBoundaryTaylor
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {P : Type*} [PseudoMetricSpace P] {K : Set P}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem mixedBall_uniform_boundary_taylor
    (e : E) (he : ‖e‖=1) (hd : 2≤Module.finrank ℝ E)
    {R L : ℝ} (hR : 0<R) (hL : 0≤L) (hK : IsCompact K)
    {a b p q : P→ℝ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hp : ContinuousOn p K) (hq : ContinuousOn q K)
    (hA : ∀ x∈K, 0≤a x ∧ a x≤L) (hB : ∀ x∈K, 0≤b x ∧ b x≤L)
    (hP : ∀ x∈K, 1/2≤p x ∧ p x≤1) (hQ : ∀ x∈K, 1/2≤q x ∧ q x≤1)
    (r₀ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ x∈K, ∀ r : ℝ, |r-r₀|<δ →
      |scaledMixedBallPotential e R (a x) (b x) (p x) (q x) r -
        scaledMixedBallPotential e R (a x) (b x) (p x) (q x) r₀ -
        (∫ y : E, mixedBoundaryDeriv e y (a x) (b x) (p x) (q x) r₀ ∂(powerDilationBallProb R : Measure E))*(r-r₀)|
          ≤ ε*|r-r₀| := by
  have ha' : ContinuousOn (fun v : P×ℝ => a v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    ha.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  have hb' : ContinuousOn (fun v : P×ℝ => b v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    hb.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  have hp' : ContinuousOn (fun v : P×ℝ => p v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    hp.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  have hq' : ContinuousOn (fun v : P×ℝ => q v.1) (K ×ˢ Icc (r₀-1) (r₀+1)) :=
    hq.comp continuous_fst.continuousOn (fun _ hv => hv.1)
  refine uniform_boundary_taylor hK (fun x r => scaledMixedBallPotential e R (a x) (b x) (p x) (q x) r)
    (fun x r => ∫ y : E, mixedBoundaryDeriv e y (a x) (b x) (p x) (q x) r ∂(powerDilationBallProb R : Measure E)) r₀
    (scaledMixedDerivative_continuousOn_param e he hd hR hL ha' hb' hp' hq' continuous_snd.continuousOn
      (fun _ hv => hA _ hv.1) (fun _ hv => hB _ hv.1) (fun _ hv => hP _ hv.1) (fun _ hv => hQ _ hv.1)
      (T:=|r₀|+1) ?_)
    (fun x hx r => scaledMixedBallPotential_hasDerivAt e he hd hR (hA x hx).1 (hB x hx).1
      (hP x hx).1 (hP x hx).2 (hQ x hx).1 (hQ x hx).2 r) hε
  intro v hv
  have hh := hv.2
  rw [mem_Icc] at hh
  have h1 := le_abs_self r₀
  have h2 := neg_abs_le r₀
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

#print axioms mixedBall_uniform_boundary_taylor
end
end PowerDistance
