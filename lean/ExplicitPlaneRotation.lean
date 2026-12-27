/- SPDX-License-Identifier: MIT -/
import BalancedAngularModeTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open Real Filter Set
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def angularPlaneRotationMap (e f:E) (θ:ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id +
    (Real.cos θ-1) • ((innerSL ℝ e).toLinearMap.smulRight e) -
    Real.sin θ • ((innerSL ℝ f).toLinearMap.smulRight e) +
    Real.sin θ • ((innerSL ℝ e).toLinearMap.smulRight f) +
    (Real.cos θ-1) • ((innerSL ℝ f).toLinearMap.smulRight f)

omit [FiniteDimensional ℝ E] in
theorem angularPlaneRotationMap_apply (e f x:E) (θ:ℝ) :
    angularPlaneRotationMap e f θ x =
      x+((Real.cos θ-1)*⟪e,x⟫_ℝ-Real.sin θ*⟪f,x⟫_ℝ)•e+
        (Real.sin θ*⟪e,x⟫_ℝ+(Real.cos θ-1)*⟪f,x⟫_ℝ)•f := by
  simp only [angularPlaneRotationMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
    smul_smul,sub_smul,add_smul]
  module

omit [FiniteDimensional ℝ E] in
theorem angularPlaneRotationMap_inner (e f:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (θ:ℝ) (x y:E) :
    ⟪angularPlaneRotationMap e f θ x,angularPlaneRotationMap e f θ y⟫_ℝ=⟪x,y⟫_ℝ := by
  have hfe : ⟪f,e⟫_ℝ=0 := by rw [real_inner_comm,hef]
  rw [angularPlaneRotationMap_apply,angularPlaneRotationMap_apply]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,he,hf,hef,hfe,
    mul_zero,add_zero,mul_one]
  have hxe : ⟪x,e⟫_ℝ=⟪e,x⟫_ℝ := real_inner_comm _ _
  have hxf : ⟪x,f⟫_ℝ=⟪f,x⟫_ℝ := real_inner_comm _ _
  simp only [hxe,hxf]
  linear_combination (⟪e,x⟫_ℝ*⟪e,y⟫_ℝ+⟪f,x⟫_ℝ*⟪f,y⟫_ℝ)*Real.sin_sq_add_cos_sq θ

def angularPlaneRotationIso (e f:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (θ:ℝ) : E ≃ₗᵢ[ℝ] E := by
  let L := LinearMap.isometryOfInner (angularPlaneRotationMap e f θ)
    (angularPlaneRotationMap_inner e f he hf hef θ)
  exact LinearIsometryEquiv.ofSurjective L
    ((LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp L.injective)

theorem angularPlaneRotationIso_apply (e f x:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (θ:ℝ) :
    angularPlaneRotationIso e f he hf hef θ x =
      x+((Real.cos θ-1)*⟪e,x⟫_ℝ-Real.sin θ*⟪f,x⟫_ℝ)•e+
        (Real.sin θ*⟪e,x⟫_ℝ+(Real.cos θ-1)*⟪f,x⟫_ℝ)•f := by
  exact angularPlaneRotationMap_apply e f x θ

theorem angularPlaneRotationIso_tendsto (e f x:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    {θ:ℕ→ℝ} (hθ:Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun n=>angularPlaneRotationIso e f he hf hef (θ n) x) atTop (𝓝 x) := by
  simp_rw [angularPlaneRotationIso_apply]
  have hc : Continuous (fun θ:ℝ=>
      x+((Real.cos θ-1)*⟪e,x⟫_ℝ-Real.sin θ*⟪f,x⟫_ℝ)•e+
        (Real.sin θ*⟪e,x⟫_ℝ+(Real.cos θ-1)*⟪f,x⟫_ℝ)•f) := by fun_prop
  have hh := hc.continuousAt.tendsto.comp hθ
  simpa [Function.comp_def] using hh

theorem exists_orthogonal_unit_pair (hd:2≤Module.finrank ℝ E) :
    ∃ e f:E, ⟪e,e⟫_ℝ=1 ∧ ⟪f,f⟫_ℝ=1 ∧ ⟪e,f⟫_ℝ=0 := by
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (Module.finrank ℝ E) := ⟨0,by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1,by omega⟩
  have hij : i≠j := by intro h; exact zero_ne_one (congrArg Fin.val h)
  refine ⟨b i,b j,?_,?_,?_⟩
  · simp
  · simp
  · exact b.orthonormal.2 hij

#print axioms angularPlaneRotationMap_apply
#print axioms angularPlaneRotationMap_inner
#print axioms angularPlaneRotationIso_apply
#print axioms angularPlaneRotationIso_tendsto
#print axioms exists_orthogonal_unit_pair
end
end PowerDistance
