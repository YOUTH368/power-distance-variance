/- SPDX-License-Identifier: MIT -/
import StarRadialMismatch
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem ballDirectionProb_map_isometry (L : E ≃ₗᵢ[ℝ] E) :
    (ballDirectionProb : Measure E).map L = ballDirectionProb := by
  unfold ballDirectionProb
  have hc : (L ∘ rayDirection : E→E)= rayDirection ∘ L := by
    funext x
    simp [rayDirection,L.map_smul,L.norm_map]
  rw [Measure.map_map L.continuous.measurable measurable_rayDirection,hc,
    ←Measure.map_map measurable_rayDirection L.continuous.measurable,unitBallProb_map_isometry]

/-- The actual angular probability has zero mass on every proper linear
hyperplane; no spherical atomlessness is assumed. -/
theorem ballDirectionProb_hyperplane_null (v:E) (hv:v≠0) :
    (ballDirectionProb : Measure E) {x:E | ⟪x,v⟫_ℝ=0} = 0 := by
  let S := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hS : S≠⊤ := by
    intro h
    have hmem : v∈S := by rw [h]; exact Submodule.mem_top
    change ⟪v,v⟫_ℝ=0 at hmem
    exact hv (inner_self_eq_zero.mp hmem)
  have hnull := Measure.addHaar_submodule (volume:Measure E) S hS
  unfold ballDirectionProb
  rw [Measure.map_apply measurable_rayDirection (measurableSet_eq_fun
    (show Measurable (fun x:E=>⟪x,v⟫_ℝ) by fun_prop) measurable_const)]
  have hsub : rayDirection ⁻¹' {x:E | ⟪x,v⟫_ℝ=0} ⊆ S := by
    intro x hx
    by_cases hzero : x=0
    · subst x; exact Submodule.zero_mem _
    · change ⟪rayDirection x,v⟫_ℝ=0 at hx
      rw [rayDirection,real_inner_smul_left] at hx
      have hh := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hzero))
      change ⟪v,x⟫_ℝ=0
      rw [real_inner_comm]
      exact hh
  apply measure_mono_null hsub
  unfold unitBallProb
  rw [Measure.smul_apply,smul_eq_mul]
  have hrest : (volume:Measure E).restrict (closedBall (0:E) 1) S=0 :=
    le_antisymm (hnull ▸ Measure.restrict_le_self (μ:=volume) (s:=closedBall (0:E) 1) S) bot_le
  rw [hrest,mul_zero]

/-- A finite or countable union of proper hyperplanes remains angular null;
this applies to zero sets of the trigonometric sign modes. -/
theorem ballDirectionProb_countable_hyperplanes_null {ι : Type*} [Countable ι]
    (v : ι→E) (hv : ∀ i, v i≠0) :
    (ballDirectionProb : Measure E) (⋃ i, {x:E | ⟪x,v i⟫_ℝ=0})=0 := by
  exact measure_iUnion_null (fun i => ballDirectionProb_hyperplane_null (v i) (hv i))

#print axioms ballDirectionProb_map_isometry
#print axioms ballDirectionProb_hyperplane_null
#print axioms ballDirectionProb_countable_hyperplanes_null
end
end PowerDistance
