/- SPDX-License-Identifier: MIT -/
import StrictShiftedEnergy
import ActualLocalCovariance
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A clipped radial kernel defines a genuine bounded continuous function on
the full ambient product, agreeing with the original kernel on bounded laws. -/
def clippedRadialKernel (R : ℝ) (J : ℝ→ℝ) (hR : 0≤R) (hJ : Continuous J) : BoundedContinuousFunction (E×E) ℝ := by
  let h := (isCompact_Icc (a:=(0:ℝ)) (b:=2*R)).exists_bound_of_continuousOn hJ.continuousOn
  let C := h.choose
  have hC := h.choose_spec
  let f : C(E×E,ℝ) := ⟨fun z=>J (min (dist z.1 z.2) (2*R)),
    hJ.comp (continuous_dist.min continuous_const)⟩
  exact BoundedContinuousFunction.mkOfBound f (2*C) (fun z w => by
    change dist (J (min (dist z.1 z.2) (2*R))) (J (min (dist w.1 w.2) (2*R))) ≤ 2*C
    rw [dist_eq_norm]
    have hz := hC (min (dist z.1 z.2) (2*R)) ⟨le_min dist_nonneg (by positivity),min_le_right _ _⟩
    have hw := hC (min (dist w.1 w.2) (2*R)) ⟨le_min dist_nonneg (by positivity),min_le_right _ _⟩
    exact (norm_sub_le _ _).trans (by linarith))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem clippedRadialKernel_integral_eq (R : ℝ) (J : ℝ→ℝ) (hR : 0≤R) (hJ : Continuous J)
    (μ ν : ProbabilityMeasure E) (hμ : ∀ᵐ x ∂(μ:Measure E), ‖x‖≤R)
    (hν : ∀ᵐ x ∂(ν:Measure E), ‖x‖≤R) :
    (∫ z, clippedRadialKernel (E:=E) R J hR hJ z ∂(μ.prod ν : Measure (E×E))) =
      pairObservableCross (μ:Measure E) (ν:Measure E) J := by
  unfold pairObservableCross
  change (∫ z, clippedRadialKernel (E:=E) R J hR hJ z ∂((μ:Measure E).prod (ν:Measure E))) = _
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=(μ:Measure E)) (ν:=(ν:Measure E))).tendsto_ae.eventually hμ,
    (Measure.quasiMeasurePreserving_snd (μ:=(μ:Measure E)) (ν:=(ν:Measure E))).tendsto_ae.eventually hν] with z hz hz'
  have hd : dist z.1 z.2 ≤ 2*R := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold clippedRadialKernel
  simp [BoundedContinuousFunction.mkOfBound,min_eq_left hd]

/-- Actual weak convergence of all three pair integrals follows from
continuous product measures and clipping, without assuming pair-integral
convergence separately. -/
theorem pairObservableCross_weak_tendsto {ι : Type*} {l : Filter ι}
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    {R : ℝ} (hR : 0≤R) (J : ℝ→ℝ) (hJ : Continuous J)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E), ‖x‖≤R)
    (hν : ∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E), ‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E), ‖x‖≤R)
    (hν₀ : ∀ᵐ x ∂(ν₀:Measure E), ‖x‖≤R) :
    Tendsto (fun i=>pairObservableCross (μ i:Measure E) (ν i:Measure E) J) l
      (𝓝 (pairObservableCross (μ₀:Measure E) (ν₀:Measure E) J)) := by
  have hprod : Tendsto (fun i=> (μ i).prod (ν i)) l (𝓝 (μ₀.prod ν₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hm.prodMk_nhds hn)
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod)
    (clippedRadialKernel (E:=E) R J hR hJ)
  rw [clippedRadialKernel_integral_eq R J hR hJ μ₀ ν₀ hμ₀ hν₀] at hint
  apply hint.congr'
  filter_upwards [hμ,hν] with i hi hj
  exact clippedRadialKernel_integral_eq R J hR hJ (μ i) (ν i) hi hj

theorem pairObservableEnergy_weak_tendsto {ι : Type*} {l : Filter ι}
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    {R : ℝ} (hR : 0≤R) (J : ℝ→ℝ) (hJ : Continuous J)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E), ‖x‖≤R)
    (hν : ∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E), ‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E), ‖x‖≤R)
    (hν₀ : ∀ᵐ x ∂(ν₀:Measure E), ‖x‖≤R) :
    Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) J) l
      (𝓝 (pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) J)) := by
  exact ((pairObservableCross_weak_tendsto μ μ μ₀ μ₀ hm hm hR J hJ hμ hμ hμ₀ hμ₀).add
    (pairObservableCross_weak_tendsto ν ν ν₀ ν₀ hn hn hR J hJ hν hν hν₀ hν₀)).sub
    (tendsto_const_nhds.mul (pairObservableCross_weak_tendsto μ ν μ₀ ν₀ hm hn hR J hJ hμ hν hμ₀ hν₀))

/-- Vanishing shifted signed energy at a weak limit forces equality of the
positive and negative probability limits whenever the exponent is below two. -/
theorem shiftedEnergy_weak_saturation {ι : Type*} {l : Filter ι} [l.NeBot]
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    {R a p : ℝ} (hR : 0≤R) (ha : 0≤a) (hp : 0<p) (hp2 : p<2)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E), ‖x‖≤R)
    (hν : ∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E), ‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E), ‖x‖≤R)
    (hν₀ : ∀ᵐ x ∂(ν₀:Measure E), ‖x‖≤R)
    (hzero : Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (fun d=>(a+d^2)^(p/2)-a^(p/2))) l (𝓝 0)) :
    μ₀ = ν₀ := by
  let J := fun d:ℝ => (a+d^2)^(p/2)-a^(p/2)
  have hc : Continuous J := ((Real.continuous_rpow_const (show 0≤p/2 by linarith)).comp
    (continuous_const.add (continuous_id.pow 2))).sub continuous_const
  have he := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn hR J hc hμ hν hμ₀ hν₀
  have hz : pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) J = 0 :=
    tendsto_nhds_unique he hzero
  by_contra hne
  have hn : (μ₀:Measure E)≠(ν₀:Measure E) := fun h=>hne (Subtype.ext h)
  have hneg := bounded_shiftedObservable_strict E (μ₀:Measure E) (ν₀:Measure E) hn ha hp hp2 hμ₀ hν₀
  change pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) J < 0 at hneg
  linarith

#print axioms clippedRadialKernel_integral_eq
#print axioms pairObservableCross_weak_tendsto
#print axioms pairObservableEnergy_weak_tendsto
#print axioms shiftedEnergy_weak_saturation
end
end PowerDistance
