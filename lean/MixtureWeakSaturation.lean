/- SPDX-License-Identifier: MIT -/
import MixtureEffectiveEnergyRigidity
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def clippedProjection (v:E) (R:ℝ) (hR:0≤R) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x=>min (max ⟪x,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖),
      ((show Continuous (fun x:E=>⟪x,v⟫_ℝ) by fun_prop).max continuous_const).min continuous_const⟩
    (2*(R*‖v‖)) (fun x y=>by
      change dist (min (max ⟪x,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖))
        (min (max ⟪y,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖)) ≤ _
      rw [Real.dist_eq]
      have h0 : 0≤R*‖v‖ := mul_nonneg hR (norm_nonneg _)
      have hb (z:E) : -(R*‖v‖) ≤ min (max ⟪z,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖) ∧
          min (max ⟪z,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖)≤R*‖v‖ :=
        ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
      exact abs_le.mpr ⟨by linarith [(hb x).1,(hb y).2],by linarith [(hb x).2,(hb y).1]⟩)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem clippedProjection_integral_eq (v:E) (R:ℝ) (hR:0≤R)
    (μ:ProbabilityMeasure E) (hμ:∀ᵐ x ∂(μ:Measure E),‖x‖≤R) :
    (∫ x,clippedProjection v R hR x ∂(μ:Measure E)) = ∫ x,⟪x,v⟫_ℝ ∂(μ:Measure E) := by
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  have h := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  change min (max ⟪x,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖)=_
  rw [max_eq_left hlo,min_eq_left hhi]

omit [FiniteDimensional ℝ E] in
theorem projectedMean_weak_tendsto {ι : Type*} {l : Filter ι}
    (μ : ι→ProbabilityMeasure E) (μ₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) {R:ℝ} (hR:0≤R)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E),‖x‖≤R)
    (v:E) :
    Tendsto (fun i=>∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E)) l
      (𝓝 (∫ x,⟪x,v⟫_ℝ ∂(μ₀:Measure E))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm (clippedProjection v R hR)
  rw [clippedProjection_integral_eq v R hR μ₀ hμ₀] at h
  apply h.congr'
  filter_upwards [hμ] with i hi
  exact clippedProjection_integral_eq v R hR (μ i) hi

omit [FiniteDimensional ℝ E] in
theorem weak_equal_projected_means {ι : Type*} {l : Filter ι} [l.NeBot]
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    {R:ℝ} (hR:0≤R)
    (hμ:∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤R)
    (hν:∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E),‖x‖≤R)
    (hμ₀:∀ᵐ x ∂(μ₀:Measure E),‖x‖≤R)
    (hν₀:∀ᵐ x ∂(ν₀:Measure E),‖x‖≤R)
    (hmean:∀ᶠ i in l, ∀ v:E, (∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E)) =
      (∫ x,⟪x,v⟫_ℝ ∂(ν i:Measure E))) :
    ∀ v:E, (∫ x,⟪x,v⟫_ℝ ∂(μ₀:Measure E)) = (∫ x,⟪x,v⟫_ℝ ∂(ν₀:Measure E)) := by
  intro v
  have h1 := projectedMean_weak_tendsto μ μ₀ hm hR hμ hμ₀ v
  have h2 := projectedMean_weak_tendsto ν ν₀ hn hR hν hν₀ v
  exact tendsto_nhds_unique h1 (h2.congr' (hmean.mono fun i hi=>(hi v).symm))

/-- Full weak rigidity for a compact mixture with any active exponent
mass below two. The effective kernel incorporates the entire correction,
and equality of projected means passes to the weak limits. -/
theorem shiftedMixture_weak_saturation_active {ι : Type*} {l : Filter ι} [l.NeBot]
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    (hμ:∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E),‖x‖≤2)
    (hμ₀:∀ᵐ x ∂(μ₀:Measure E),‖x‖≤2)
    (hν₀:∀ᵐ x ∂(ν₀:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l, ∀ v:E, (∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E)) =
      (∫ x,⟪x,v⟫_ℝ ∂(ν i:Measure E)))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hactive:0<lam {t:ShiftParams L | t.val.2<2})
    (hzero : Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedMixtureEffectiveKernel (E:=E) lam)) l (𝓝 0)) :
    μ₀=ν₀ := by
  have hmean₀ := weak_equal_projected_means μ ν μ₀ ν₀ hm hn (by norm_num) hμ hν hμ₀ hν₀ hmean
  have h := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num)
    (shiftedMixtureEffectiveKernel (E:=E) lam) (shiftedMixtureEffectiveKernel_continuous lam)
    hμ hν hμ₀ hν₀
  have hz := tendsto_nhds_unique h hzero
  by_contra hne
  have hne' : (μ₀:Measure E)≠(ν₀:Measure E) := fun h=>hne (Subtype.ext h)
  exact (ne_of_gt (shiftedMixtureEffectiveKernel_equalMean_strict e he hd
    (μ₀:Measure E) (ν₀:Measure E) hne' hμ₀ hν₀ hmean₀ lam hactive)) hz

#print axioms clippedProjection_integral_eq
#print axioms projectedMean_weak_tendsto
#print axioms weak_equal_projected_means
#print axioms shiftedMixture_weak_saturation_active
end
end PowerDistance
