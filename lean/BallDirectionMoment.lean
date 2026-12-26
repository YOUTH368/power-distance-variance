/- SPDX-License-Identifier: MIT -/
import AxialBallPowerProjection
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Set Metric MeasureTheory Real
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def ballDirectionMoment (q : ℝ) (x : E) : ℝ :=
  ∫ z : E in closedBall (0:E) 1, |⟪x,z⟫_ℝ|^q

/-- All equal-norm directions have the same absolute power moment
over the actual Haar unit ball, by a volume-preserving reflection. -/
theorem ballDirectionMoment_eq_of_norm_eq {x y : E} (hxy : ‖x‖=‖y‖)
    {q : ℝ} (hq : 0  ≤  q) :
    ballDirectionMoment q x = ballDirectionMoment q y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  have hpre : L ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext z
    simp [mem_closedBall,dist_zero_right]
  let f : E → ℝ := fun z => |⟪L x,z⟫_ℝ|^q
  have hf : Continuous f :=
    (Real.continuous_rpow_const hq).comp ((by fun_prop : Continuous (fun z : E => ⟪L x,z⟫_ℝ)).abs)
  have hmap := setIntegral_map (μ:=(volume : Measure E)) (show MeasurableSet (closedBall (0:E) 1) from measurableSet_closedBall)
    hf.aestronglyMeasurable L.continuous.measurable.aemeasurable
  rw [L.measurePreserving.map_eq,hpre] at hmap
  have hfun (z:E) : f (L z)=|⟪x,z⟫_ℝ|^q := by
    unfold f
    rw [L.inner_map_map]
  simp_rw [hfun] at hmap
  unfold f at hmap
  rw [hL] at hmap
  exact hmap.symm

theorem ballDirectionMoment_smul (q : ℝ) (x : E) {c : ℝ} (hc : 0  ≤  c) :
    ballDirectionMoment q (c•x) = c^q*ballDirectionMoment q x := by
  unfold ballDirectionMoment
  simp_rw [real_inner_smul_left,abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]
  rw [integral_const_mul]

/-- Exact homogeneous power representation using *ball* directions,
avoiding a separate sphere probability construction. -/
theorem ballDirectionMoment_formula (e : E) (he : ‖e‖=1) (q : ℝ) (hq : 0<q) (x : E) :
    ballDirectionMoment q x = ‖x‖^q*ballDirectionMoment q e := by
  by_cases hx : x=0
  · subst x
    simp [ballDirectionMoment,Real.zero_rpow hq.ne']
  · let u : E := (‖x‖⁻¹:ℝ) • x
    have hu : ‖u‖=1 := norm_smul_inv_norm hx
    have hxScale : ‖x‖ • u=x := by
      unfold u
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    calc
      ballDirectionMoment q x = ballDirectionMoment q (‖x‖•u) := congrArg _ hxScale.symm
      _ = ‖x‖^q*ballDirectionMoment q u := ballDirectionMoment_smul q u (norm_nonneg _)
      _ = _ := by rw [ballDirectionMoment_eq_of_norm_eq (hu.trans he.symm) hq.le]

/-- The directional normalization constant is strictly positive,
proved from the actual axial projection density. -/
theorem ballDirectionMoment_pos (e : E) (he : ‖e‖=1) (hd : 2  ≤  Module.finrank ℝ E)
    (q : ℝ) (hq : 0<q) : 0<ballDirectionMoment q e := by
  let L : Submodule ℝ E := ℝ ∙ e
  let k := ((Module.finrank ℝ E:ℝ)-1)/2
  have hd' : (2:ℝ)  ≤  Module.finrank ℝ E := by exact_mod_cast hd
  have hk : 0<k := by dsimp [k];linarith
  have hc : Continuous (fun t : ℝ => |t|^q) := (Real.continuous_rpow_const hq.le).comp continuous_abs
  unfold ballDirectionMoment
  rw [ambientBall_projection_density e he _ hc]
  change 0<(volume:Measure Lᗮ).real (closedBall (0:Lᗮ) 1) *
    (∫ s in Icc (-1:ℝ) 1, |s|^q*(1-s^2)^k)
  apply mul_pos
  · exact ENNReal.toReal_pos (measure_closedBall_pos volume (0:Lᗮ) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  · rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    apply intervalIntegral.integral_pos (by norm_num)
    · exact (hc.mul ((Real.continuous_rpow_const hk.le).comp
        (continuous_const.sub (continuous_id.pow 2)))).continuousOn
    · intro s hs
      have hs0 : -1 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hA : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg (show 0 ≤ s+1 by linarith) (show 0 ≤ 1-s by linarith)]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hA _)
    · refine ⟨(1/2:ℝ),by norm_num,?_⟩
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)

#print axioms ballDirectionMoment_eq_of_norm_eq
#print axioms ballDirectionMoment_smul
#print axioms ballDirectionMoment_formula
#print axioms ballDirectionMoment_pos
end PowerDistance
