/- SPDX-License-Identifier: MIT -/
-- Geometry-only limit consequence of historical exact sharp moment bounds.
import SharpAllConvexMomentLower
import OutwardAmbientResidual
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SharpMomentGeometry
open ConvexDistancePolar OutwardTopGraph InwardCapMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def geometryHausdorffHeight (K : Set E) : ℝ := hausdorffDist K (closedBall (0:E) 1)
def geometryMomentRatio (K : Set E) : ℝ :=
  ((∫ x:E, ‖x‖^2 ∂normalizedVolume K) -
    (∫ x:E, ‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1))) /
  (geometryHausdorffHeight K)^(((Module.finrank ℝ E:ℝ)+3)/2)

def geometryAdmissible (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧
  (volume : Measure E) (closedBall (0:E) 1)=(volume:Measure E) K

/-- Geometry-only exclusion of an attaining inward branch, once the
quadratic moment ratio converges to its sharp outward coefficient. -/
theorem geometry_moment_optimal_no_inward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (outwardSharpMomentCoefficient e₀))) :
    ∀ᶠ i in l, ¬∃ e:E, ‖e‖=1 ∧ ∀ x∈K i, ⟪e,x⟫_ℝ≤ 1-geometryHausdorffHeight (K i) := by
  have hGap : outwardSharpMomentCoefficient e₀<capCoefficient e₀ := by
    rw [outward_coefficient_agrees e₀ hd]
    have h := actual_inward_coefficient_gap e₀ hd
    have hC : 0≤ capCoefficient e₀ := by unfold capCoefficient; dsimp only; positivity
    exact h.trans_le (by linarith)
  let δ := (capCoefficient e₀-outwardSharpMomentCoefficient e₀)/2
  have hδ : 0<δ := by unfold δ; linarith
  have hH' : Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  have hI := hH'.eventually (inward_branch_uniform_lower e₀ he₀ hd hδ)
  have hClose := hRatio.eventually (Iio_mem_nhds (show outwardSharpMomentCoefficient e₀<capCoefficient e₀-δ by unfold δ; linarith))
  filter_upwards [hI,hClose,hAdm,hPos] with i hi hc ha hp
  rintro ⟨e,he,hs⟩
  have h := hi e he (K i) ha.2.1 ha.2.2 hs
  have hl := (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).2 h
  exact (not_le_of_gt hc) hl

/-- Actual apex exists eventually and all choices of attaining apex have
vanishing calibrated Haar L² residual under moment saturation. -/
theorem geometry_moment_optimal_outward_axis_L2
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (outwardSharpMomentCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) :
    Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  let H := fun i=>geometryHausdorffHeight (K i)
  let R := fun i=>axisTopResidual (K i) (e i) (he i) (H i)
  let C := outwardMomentErrorCoefficient e₀
  let D := outwardSharpMomentCoefficient e₀
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : Tendsto (fun i=>H i*C) l (𝓝 0) := by simpa using hH.mul_const C
  have hEs := hE.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))
  have hClose := hRatio.eventually (Iio_mem_nhds (show D<D+ε/2 by linarith))
  have hSmall := hH.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/64))
  filter_upwards [hAdm,hPos,hApex,hEs,hClose,hSmall] with i ha hp hap herr hv hsm
  have hne : (K i).Nonempty := ⟨(1+H i)•e i,hap⟩
  obtain ⟨hin,hout,_⟩ := compact_convex_hausdorff_annulus_dichotomy (K i) ha.1 ha.2.1 hne hp
  have hlow := actual_outward_sharp_moment_residual_lower (K i) ha.1 ha.2.1 hd ha.2.2
    (e i) (he i) hp hsm.le hin hout hap
  rw [outward_coefficient_direction_independent (e i) e₀ (he i) he₀,
    outward_error_direction_independent (e i) e₀ (he i) he₀] at hlow
  change D-H i*C+R i≤ geometryMomentRatio (K i) at hlow
  have hR0 : 0≤ R i := axisTopResidual_nonneg _ _ _ _
  change dist (R i) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hR0]
  linarith

/-- There is an actual outward choice for asymptotically sharp moment
families; the conclusion is true Haar L² on the calibrated disk. -/
theorem geometry_moment_optimal_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤ Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  classical
  let P := fun i:ι=>∃ e:E,‖e‖=1 ∧ (1+geometryHausdorffHeight (K i))•e∈K i
  let e := fun i:ι=>if hi:P i then Classical.choose hi else e₀
  have hExists : ∀ᶠ i in l,P i := by
    filter_upwards [hAdm,hPos,geometry_moment_optimal_no_inward e₀ he₀ hd K hAdm hPos hH hRatio] with i ha hp hn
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
  exact ⟨e,he,hApex,geometry_moment_optimal_outward_axis_L2 e₀ he₀ hd K hAdm hPos hH hRatio e he hApex⟩
end SharpMomentGeometry
#print axioms SharpMomentGeometry.geometry_moment_optimal_no_inward
#print axioms SharpMomentGeometry.geometry_moment_optimal_outward_axis_L2
#print axioms SharpMomentGeometry.geometry_moment_optimal_profile_rigidity
