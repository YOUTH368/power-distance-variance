import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set
noncomputable section

def shiftedIncrement (a α z : ℝ) : ℝ := (a+z)^α-a^α
def shiftedFTCIntegrand (a α z t : ℝ) : ℝ := (a+z*t)^(α-1)

theorem shiftedFTC_integrable {a α z : ℝ} (ha : 0≤a) (hα : 0<α) (hα1 : α≤1) (hz : 0≤z) :
    IntegrableOn (shiftedFTCIntegrand a α z) (Ioc 0 1) := by
  rcases eq_or_lt_of_le hz with h0|hpos
  · rw [←h0]
    have hEq : shiftedFTCIntegrand a α 0=(fun _ : ℝ => a^(α-1)) := by funext t; simp [shiftedFTCIntegrand]
    rw [hEq]
    exact integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hI := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (r:=α-1) (by linarith)
  have hh := hI.1.const_mul (z^(α-1))
  apply hh.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    unfold shiftedFTCIntegrand
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
      (fun t ht => Or.inl (add_pos_of_nonneg_of_pos ha (mul_pos hpos ht.1)).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold shiftedFTCIntegrand
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg ha (mul_nonneg hz ht.1.le)) _),
      ←Real.mul_rpow hz ht.1.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hpos ht.1) (by linarith) (by linarith)

theorem shiftedFTC_integral {a α z : ℝ} (hα : 0<α) :
    shiftedIncrement a α z=α*z*(∫ t in Ioc 0 1, shiftedFTCIntegrand a α z t) := by
  by_cases hz : z=0
  · simp [hz,shiftedIncrement]
  have hh := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) (fun t:ℝ => t^(α-1)) z a
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at hh
  have hEq : (fun t:ℝ => (z*t+a)^(α-1))=shiftedFTCIntegrand a α z := by
    funext t
    simp [shiftedFTCIntegrand,add_comm]
  rw [hEq,intervalIntegral.integral_of_le zero_le_one] at hh
  have h := integral_rpow (a:=a) (b:=z+a) (r:=α-1) (Or.inl (by linarith))
  rw [show α-1+1=α by ring] at h
  rw [h] at hh
  unfold shiftedIncrement
  rw [add_comm a z,mul_assoc,hh]
  field_simp [hα.ne']

/-- Actual double parameter integral for the product of the two shifted
increments, with the integrable product slices derived above. -/
theorem shiftedFTC_product {a b α β z : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hα : 0<α) (hβ : 0<β) (hα1 : α≤1) (hβ1 : β≤1) (hz : 0≤z) :
    Integrable (fun p : ℝ×ℝ => z^2*shiftedFTCIntegrand a α z p.1*
      shiftedFTCIntegrand b β z p.2) ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) ∧
      shiftedIncrement a α z*shiftedIncrement b β z =
      α*β*(∫ p : ℝ×ℝ,z^2*shiftedFTCIntegrand a α z p.1*shiftedFTCIntegrand b β z p.2
      ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))) := by
  have h1 := shiftedFTC_integrable ha hα hα1 hz
  have h2 := shiftedFTC_integrable hb hβ hβ1 hz
  have h3 := (h1.const_mul (z^2)).mul_prod h2
  refine ⟨h3,?_⟩
  have heq := integral_prod_mul (μ:=volume.restrict (Ioc (0:ℝ) 1)) (ν:=volume.restrict (Ioc (0:ℝ) 1))
    (fun t => z^2*shiftedFTCIntegrand a α z t) (shiftedFTCIntegrand b β z)
  rw [shiftedFTC_integral hα,shiftedFTC_integral hβ,heq,integral_const_mul]
  ring

theorem shiftedIncrement_nonneg_bound {a α z : ℝ}
    (ha : 0≤a) (hz : 0≤z) (hα0 : 0≤α) (hα1 : α≤1) :
    0 ≤ shiftedIncrement a α z ∧ shiftedIncrement a α z≤1+a+z := by
  unfold shiftedIncrement
  have h := Real.rpow_le_rpow ha (by linarith : a≤a+z) hα0
  have h0 := Real.rpow_nonneg ha α
  refine ⟨by linarith,?_⟩
  by_cases h1 : a+z≤1
  · have hh := Real.rpow_le_rpow (add_nonneg ha hz) h1 hα0
    rw [Real.one_rpow] at hh
    linarith
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hα1
    rw [Real.rpow_one] at hh
    linarith

#print axioms shiftedFTC_integrable
#print axioms shiftedFTC_integral
#print axioms shiftedFTC_product
#print axioms shiftedIncrement_nonneg_bound
end
end PowerDistance
