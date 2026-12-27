/- SPDX-License-Identifier: MIT -/
-- Geometry-only limit consequence of historical exact symmetric moment bounds.
import R78GeometryMomentRigidity
import R78SymmetricAmbientDiskEnergy
import SymmetricSharpMomentLower
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SharpMomentGeometry
open ConvexDistancePolar OutwardTopGraph InwardCapMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual doubled moment residual budget at an attaining outward tip,
with only geometrical assumptions. This is the historical symmetric
half-budget proof, stripped of unnecessary p=1 variance API imports. -/
theorem geometry_symmetric_moment_profile_residual_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    (K:Set E) (hAdm:geometryAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤ 1/64) (hH:geometryHausdorffHeight K=h)
    (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈K) :
    2*(outwardSharpMomentCoefficient e₀+axisTopResidual K e he h-
      h*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))≤ geometryMomentRatio K := by
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd' : 2≤ d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := by unfold T calibratedRadius; exact Real.sq_sqrt (by positivity)
  have hT4 : T^2≤ 4 := by
    rw [hT2]
    apply (div_le_iff₀ hd0).2
    linarith
  have hH4 := mul_le_mul_of_nonneg_left hT4 hh.le
  have hsafe : h*T^2<(1-h)^2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤ 63/64)
      (show (63:ℝ)/64≤ 1-h by linarith) 2
    nlinarith only [hH4,hpow,hsmall]
  have herr : h*(1+2*T^2)≤ 1/2 := by
    nlinarith only [hH4,hsmall]
  have hh1 : h≤ 1/2 := by linarith
  have hPos : 0<geometryHausdorffHeight K := hH.symm ▸ hh
  have hne : K.Nonempty := ⟨(1+h)•e,hApex⟩
  obtain ⟨hi,ho,_⟩ := compact_convex_hausdorff_annulus_dichotomy K hAdm.1 hAdm.2.1 hne hPos
  change closedBall (0:E) (1-geometryHausdorffHeight K)⊆K at hi
  change K⊆closedBall (0:E) (1+geometryHausdorffHeight K) at ho
  rw [hH] at hi ho
  have hBig := actual_symmetric_axis_disk_energy_upper K hAdm.1 hAdm.2.1 hd
    hSym hAdm.2.2 e he hh hh1 hT hsafe herr hi ho hApex
  have hInner := actual_axis_calibrated_disk_energy_lower K hAdm.1 hAdm.2.1 hd e he hh hh1 hsafe hi ho hApex
  have hErr : diskEnergyError e T=diskEnergyError e₀ T := by
    unfold diskEnergyError outwardVolumeRatio
    rw [transverse_volume_independent e e₀ he he₀]
  rw [hErr] at hBig
  rw [outward_coefficient_direction_independent e e₀ he he₀] at hInner
  have hBig' : 2*(axisTopDiskEnergy K e he h T-h*diskEnergyError e₀ T)≤ geometryMomentRatio K := by
    unfold geometryMomentRatio
    rw [hH]
    exact hBig
  change 2*(outwardSharpMomentCoefficient e₀+axisTopResidual K e he h-
    h*diskEnergyError e₀ T)≤ geometryMomentRatio K
  linarith only [hInner,hBig']

/-- For centrally symmetric moment-optimal families an inward attaining
branch is eventually impossible. -/
theorem geometry_symmetric_moment_optimal_no_inward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (2*outwardSharpMomentCoefficient e₀))) :
    ∀ᶠ i in l, ¬∃ e:E, ‖e‖=1 ∧ ∀ x∈K i, ⟪e,x⟫_ℝ≤ 1-geometryHausdorffHeight (K i) := by
  have hGap : outwardSharpMomentCoefficient e₀<capCoefficient e₀ := by
    rw [outward_coefficient_agrees e₀ hd]
    have h := actual_inward_coefficient_gap e₀ hd
    have hC : 0≤ capCoefficient e₀ := by unfold capCoefficient; dsimp only; positivity
    exact h.trans_le (by linarith)
  let δ := capCoefficient e₀-outwardSharpMomentCoefficient e₀
  have hδ : 0<δ := by unfold δ; linarith
  have hH' : Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  have hI := hH'.eventually (symmetric_inward_branch_uniform_lower e₀ he₀ hd hδ)
  have hClose := hRatio.eventually (Iio_mem_nhds (show 2*outwardSharpMomentCoefficient e₀<2*capCoefficient e₀-δ by unfold δ; linarith))
  filter_upwards [hI,hClose,hAdm,hSym,hPos] with i hi hc ha hsym hp
  rintro ⟨e,he,hs⟩
  have h := hi e he (K i) ha.1.isClosed.measurableSet ha.1.isBounded ha.2.2 hsym hs
  have hl := (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).2 h
  exact (not_le_of_gt hc) hl

/-- All choices of actual outward axes on a centrally symmetric
moment-saturating family have vanishing Haar L² calibrated residual. -/
theorem geometry_symmetric_moment_optimal_outward_axis_L2
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (2*outwardSharpMomentCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) :
    Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  let H := fun i=>geometryHausdorffHeight (K i)
  let R := fun i=>axisTopResidual (K i) (e i) (he i) (H i)
  let C := diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ))
  let D := outwardSharpMomentCoefficient e₀
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : Tendsto (fun i=>H i*C) l (𝓝 0) := by simpa using hH.mul_const C
  have hEs := hE.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))
  have hClose := hRatio.eventually (Iio_mem_nhds (show 2*D<2*D+ε by linarith))
  have hSmall := hH.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/64))
  filter_upwards [hAdm,hSym,hPos,hApex,hEs,hClose,hSmall] with i ha hsym hp hap herr hv hsm
  have hlow := geometry_symmetric_moment_profile_residual_bound e₀ he₀ hd (K i) ha hsym hp hsm.le rfl (e i) (he i) hap
  change 2*(D+R i-H i*C)≤ geometryMomentRatio (K i) at hlow
  have hR0 : 0≤ R i := axisTopResidual_nonneg _ _ _ _
  change dist (R i) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hR0]
  linarith

/-- A symmetric moment-optimal family has an actual antipodal apex pair,
with L² calibrated residual vanishing simultaneously at either tip. -/
theorem geometry_symmetric_moment_optimal_antipodal_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (2*outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i ∧ (1+geometryHausdorffHeight (K i))•(-e i)∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) ∧
      Tendsto (fun i=>axisTopResidual (K i) (-e i) (by simpa only [norm_neg] using he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  classical
  let P := fun i:ι=>∃ e:E,‖e‖=1 ∧ (1+geometryHausdorffHeight (K i))•e∈K i
  let e := fun i:ι=>if hi:P i then Classical.choose hi else e₀
  have hExists : ∀ᶠ i in l,P i := by
    filter_upwards [hAdm,hPos,geometry_symmetric_moment_optimal_no_inward e₀ he₀ hd K hAdm hSym hPos hH hRatio] with i ha hp hn
    have hne : (K i).Nonempty := by
      by_contra! h
      have hvol := ha.2.2
      rw [h,measure_empty] at hvol
      exact (measure_closedBall_pos volume (0:E) zero_lt_one).ne' hvol
    rcases (compact_convex_hausdorff_annulus_dichotomy (K i) ha.1 ha.2.1 hne hp).2.2 with ho|hi
    · exact ho
    · exact (hn hi).elim
  have he : ∀ i,‖e i‖=1 := by
    intro i
    unfold e
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · exact he₀
  have hApex : ∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i := by
    filter_upwards [hExists] with i hi
    unfold e
    rw [dif_pos hi]
    exact (Classical.choose_spec hi).2
  have hNeg : ∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•(-e i)∈K i := by
    filter_upwards [hApex,hSym] with i hi hs
    rw [smul_neg]
    exact hs _ hi
  exact ⟨e,he,hApex.and hNeg,
    geometry_symmetric_moment_optimal_outward_axis_L2 e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex,
    geometry_symmetric_moment_optimal_outward_axis_L2 e₀ he₀ hd K hAdm hSym hPos hH hRatio (fun i=>-e i)
      (fun i=>by simpa only [norm_neg] using he i) hNeg⟩
end SharpMomentGeometry
#print axioms SharpMomentGeometry.geometry_symmetric_moment_profile_residual_bound
#print axioms SharpMomentGeometry.geometry_symmetric_moment_optimal_no_inward
#print axioms SharpMomentGeometry.geometry_symmetric_moment_optimal_outward_axis_L2
#print axioms SharpMomentGeometry.geometry_symmetric_moment_optimal_antipodal_rigidity
