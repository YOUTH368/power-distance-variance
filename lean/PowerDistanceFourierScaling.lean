/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set

/-- Scalar half-line kernel normalization; convergence and strict positivity
are separate claims. -/
def halflineKernelIntegral (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), K t * t^(-q-1)

theorem halflineKernel_scale_nonneg (K : ℝ → ℝ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), K (t*x)*t^(-q-1)) = x^q*halflineKernelIntegral K q := by
  let g := fun t : ℝ => K t*t^(-q-1)
  have hpow : x^(q+1)*x^(-q-1)=1 := by
    rw [← Real.rpow_add hx,show q+1+(-q-1)=0 by ring,Real.rpow_zero]
  have he : (fun t : ℝ => K (t*x)*t^(-q-1)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => x^(q+1)*g (x*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change K (t*x)*t^(-q-1)=x^(q+1)*(K (x*t)*(x*t)^(-q-1))
    rw [Real.mul_rpow hx.le ht'.le,mul_comm t x]
    calc
      _ = (x^(q+1)*x^(-q-1))*(K (x*t)*t^(-q-1)) := by rw [hpow,one_mul]
      _ = _ := by ring
  rw [integral_congr_ae he,integral_const_mul,integral_comp_mul_left_Ioi g 0 hx,mul_zero,
    smul_eq_mul,← mul_assoc]
  have hpow' : x^(q+1)*x⁻¹=x^q := by
    rw [Real.rpow_add hx,Real.rpow_one,mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]
  rw [hpow']
  rfl

/-- Exact homogeneity of the Fourier power kernel for every real argument
and positive exponent. Only evenness and vanishing at zero are needed
of the scalar kernel. -/
theorem halflineKernel_scale (K : ℝ → ℝ) (hK : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), K (t*x)*t^(-q-1)) = |x|^q*halflineKernelIntegral K q := by
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [abs_of_pos hx]
    exact halflineKernel_scale_nonneg K q hx
  · subst x
    simp [hK0,Real.zero_rpow hq.ne']
  · rw [abs_of_neg hx,← halflineKernel_scale_nonneg K q (neg_pos.mpr hx)]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [mul_neg,hK]

def lowerScalarKernel (t : ℝ) := 1-Real.cos t
def upperScalarKernel (t : ℝ) := Real.cos t-1+t^2/2

theorem lowerScalarKernel_bounds (t : ℝ) :
    0 ≤ lowerScalarKernel t ∧ lowerScalarKernel t ≤ 2 ∧ lowerScalarKernel t ≤ t^2/2 := by
  unfold lowerScalarKernel
  have h1 := Real.cos_le_one t
  have h2 := Real.neg_one_le_cos t
  have h3 : 1-t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  exact ⟨by linarith, by linarith, by linarith⟩

theorem upperScalarKernel_bounds (t : ℝ) :
    0 ≤ upperScalarKernel t ∧ upperScalarKernel t ≤ t^2/2 := by
  unfold upperScalarKernel
  have h1 := Real.cos_le_one t
  have h3 : 1-t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  exact ⟨by linarith, by linarith⟩

theorem upperScalarKernel_near_bound {t : ℝ} (ht : |t| ≤ 1) :
    upperScalarKernel t ≤ |t|^4*(5/96) := by
  have h := Real.cos_bound ht
  unfold upperScalarKernel
  linarith [le_abs_self (Real.cos t-(1-t^2/2))]

theorem lowerScalarKernel_scale {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), lowerScalarKernel (t*x)*t^(-q-1)) =
      |x|^q*halflineKernelIntegral lowerScalarKernel q := by
  apply halflineKernel_scale
  · intro y; simp [lowerScalarKernel]
  · simp [lowerScalarKernel]
  · exact hq

theorem upperScalarKernel_scale {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), upperScalarKernel (t*x)*t^(-q-1)) =
      |x|^q*halflineKernelIntegral upperScalarKernel q := by
  apply halflineKernel_scale
  · intro y; simp [upperScalarKernel]
  · simp [upperScalarKernel]
  · exact hq

#print axioms halflineKernel_scale_nonneg
#print axioms halflineKernel_scale
#print axioms lowerScalarKernel_bounds
#print axioms upperScalarKernel_bounds
#print axioms upperScalarKernel_near_bound
#print axioms lowerScalarKernel_scale
#print axioms upperScalarKernel_scale
end
end PowerDistance
