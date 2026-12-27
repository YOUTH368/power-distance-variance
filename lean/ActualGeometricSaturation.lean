/- SPDX-License-Identifier: MIT -/
import SharpSaturationLimit
import R78SymmetricMomentRigidity
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- True geometric moment ratio lower bounds, along actual shrinking
Hausdorff families, in general and symmetric convex classes. -/
theorem geometryMomentRatio_eventual_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ i in l, outwardSharpMomentCoefficient e-ε≤geometryMomentRatio (K i) := by
  have hH' : Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  filter_upwards [hAdm,hH'.eventually (all_convex_sharp_moment_lower_uniform e he hd hε)] with i hA hM
  exact hM (K i) hA.2.1 hA.2.2 (by rw [hA.1.isClosed.closure_eq]; rfl)

theorem geometrySymmetricMomentRatio_eventual_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ i in l, 2*outwardSharpMomentCoefficient e-ε≤geometryMomentRatio (K i) := by
  have hH' : Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  filter_upwards [hAdm,hSym,hH'.eventually (symmetric_convex_sharp_moment_lower_uniform e he hd hε)] with i hA hs hM
  exact hM (K i) hA.2.1 hA.2.2 hs (by rw [hA.1.isClosed.closure_eq]; rfl)

/-- Transfer of near-saturation from a local covariance/variance lower
law to actual moment-saturation, in either convex class. The function
D is the actual deficit of the observable; no signed correction premise. -/
theorem actualGeometricSaturation_of_shell_lower
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (D:Set E→ℝ) {k c:ℝ} (hk:0<k) (hc:0≤c)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hMin:∀ ε>0,∀ᶠ i in l,c-ε≤geometryMomentRatio (K i))
    (hLower:∀ ε>0,∃ h>0,∀ S:Set E,IsClosed S →
      (volume:Measure E) S=volume (closedBall (0:E) 1) →
      closedBall (0:E) (1-h)⊆S → S⊆closedBall (0:E) (1+h) →
      (∫ x:E,x ∂normalizedVolume S)=0 →
      (k-ε)*geometryQuadraticRadialDefect S≤D S)
    (hD:Tendsto (fun i=>D (K i)/(geometryHausdorffHeight (K i))^(((Module.finrank ℝ E:ℝ)+3)/2))
      l (𝓝 (k*c))) :
    Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 c) := by
  apply sharpSaturation_moment_limit hk hc hMin _ hD
  intro ε hε
  obtain ⟨h,hh,hl⟩ := hLower ε hε
  have hsmall := hH.eventually (Iio_mem_nhds hh)
  filter_upwards [hAdm,hCenter,hPos,hsmall] with i ha hcenter hp hsm
  have hne : (K i).Nonempty := by
    by_contra! hEmpty
    have hv := ha.2.2
    rw [hEmpty,measure_empty] at hv
    exact (measure_closedBall_pos volume (0:E) zero_lt_one).ne' hv
  obtain ⟨hin,hout,_⟩ := compact_convex_hausdorff_annulus_dichotomy
    (K i) ha.1 ha.2.1 hne hp
  change closedBall (0:E) (1-geometryHausdorffHeight (K i))⊆K i at hin
  change K i⊆closedBall (0:E) (1+geometryHausdorffHeight (K i)) at hout
  have h := hl (K i) ha.1.isClosed ha.2.2.symm
    ((closedBall_subset_closedBall (by linarith)).trans hin)
    (hout.trans (closedBall_subset_closedBall (by linarith))) hcenter
  have hq := div_le_div_of_nonneg_right h (Real.rpow_nonneg hp.le (((Module.finrank ℝ E:ℝ)+3)/2))
  simpa only [geometryMomentRatio,geometryQuadraticRadialDefect,mul_div_assoc] using hq

#print axioms geometryMomentRatio_eventual_lower
#print axioms geometrySymmetricMomentRatio_eventual_lower
#print axioms actualGeometricSaturation_of_shell_lower
end
end PowerDistance
