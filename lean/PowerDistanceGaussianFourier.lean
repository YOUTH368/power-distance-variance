/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PowerDistanceCosEnergy
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianWeight (b : ℝ) (v : E) : ℝ := Real.exp (-b*‖v‖^2)

def gaussianNormKernel (t : ℝ) (p : E×E) : ℝ :=
  Real.exp (-t*dist p.1 p.2^2)

def gaussianCosKernel (b : ℝ) (v : E) (p : E×E) : ℝ :=
  gaussianWeight E b v * Real.cos ⟪p.1-p.2,v⟫_ℝ

def gaussianMass (b : ℝ) : ℝ :=
  (Real.pi/b)^(Module.finrank ℝ E / 2 : ℝ)

theorem gaussianWeight_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (gaussianWeight E b) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=(b:ℂ)) (show 0 < (b:ℂ).re by simpa using hb) 0 (0:E)
  apply h.norm.congr
  filter_upwards [] with v
  simp [← Complex.ofReal_pow, gaussianWeight, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianMass_pos {b : ℝ} (hb : 0 < b) : 0 < gaussianMass E b :=
  Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

theorem gaussianCosKernel_integral {b : ℝ} (hb : 0 < b) (p : E×E) :
    ∫ v : E, gaussianCosKernel E b v p =
      gaussianMass E b * gaussianNormKernel E (1/(4*b)) p := by
  let F : E → ℂ := fun v => Complex.exp (-(b:ℂ)*‖v‖^2 + Complex.I*⟪p.1-p.2,v⟫_ℝ)
  have hF : Integrable F := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=(b:ℂ)) (show 0 < (b:ℂ).re by simpa using hb) Complex.I (p.1-p.2)
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b:=(b:ℂ)) (show 0 < (b:ℂ).re by simpa using hb) Complex.I (p.1-p.2)
  change (∫ v, F v) = _ at h
  have hRe := Complex.reCLM.integral_comp_comm hF
  change (∫ v, (F v).re) = (∫ v,F v).re at hRe
  have hpoint (v:E) : (F v).re = gaussianCosKernel E b v p := by
    simp [F,← Complex.ofReal_pow,Complex.exp_re,Complex.mul_re,Complex.mul_im,gaussianCosKernel,gaussianWeight]
  simp_rw [hpoint] at hRe
  rw [hRe,h]
  have hfirst : ((Real.pi:ℂ)/(b:ℂ))^(Module.finrank ℝ E/2:ℂ) =
      (gaussianMass E b : ℂ) := by
    unfold gaussianMass
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hsecond : Complex.I^2*↑‖p.1-p.2‖^2/(4*(b:ℂ)) =
      ((-(1/(4*b))*dist p.1 p.2^2:ℝ):ℂ) := by
    rw [Complex.I_sq,dist_eq_norm]
    push_cast
    ring
  rw [hfirst,hsecond,← Complex.ofReal_exp,← Complex.ofReal_mul]
  change (↑(gaussianMass E b * Real.exp (-(1/(4*b))*dist p.1 p.2^2)):ℂ).re = _
  rfl

#print axioms gaussianWeight_integrable
#print axioms gaussianMass_pos
#print axioms gaussianCosKernel_integral
end
end PowerDistance
