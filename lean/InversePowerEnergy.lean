import StieltjesScalar
import PositiveKernelMixture
import PowerDistanceShiftedLaplaceGroup
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_realRpow_const (q : ℝ) : Measurable (fun x : ℝ => x^q) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  exact (Real.continuousAt_rpow_const x q (Or.inl hx)).continuousWithinAt

def squareDistance (z : E×E) : ℝ := dist z.1 z.2^2
def inversePowerPairKernel (q c : ℝ) (z : E×E) : ℝ :=
  (squareDistance E z)^2*(squareDistance E z+c)^(-q)

def stieltjesPairIntegrand (q c w : ℝ) (z : E×E) : ℝ :=
  (squareDistance E z)^2/(squareDistance E z+c+w)*w^(-q)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inversePower_scalar_bound {q c D : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q≤1) :
    0 ≤ D^2*(D+c)^(-q) ∧ D^2*(D+c)^(-q) ≤ D+D^2 := by
  refine ⟨by positivity,?_⟩
  rcases eq_or_lt_of_le hD with h0|h0
  · simp [←h0]
  have h := Real.rpow_le_rpow_of_nonpos h0 (by linarith : D≤D+c) (neg_nonpos.mpr hq0)
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg D)
  by_cases hD1 : D≤1
  · have he := Real.rpow_le_rpow_of_exponent_ge h0 hD1 (show -(1:ℝ)≤ -q by linarith)
    have h2 := mul_le_mul_of_nonneg_left he (sq_nonneg D)
    rw [Real.rpow_neg_one] at h2
    have h3 : D^2*D⁻¹=D := by field_simp
    rw [h3] at h2
    linarith [sq_nonneg D]
  · have he := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hD1) (neg_nonpos.mpr hq0)
    rw [Real.rpow_zero] at he
    have h2 := mul_le_mul_of_nonneg_left he (sq_nonneg D)
    rw [mul_one] at h2
    linarith


theorem inversePowerPair_integrable (ρ : Measure (E×E)) {q c : ℝ}
    (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q≤1)
    (h2 : Integrable (squareDistance E) ρ)
    (h4 : Integrable (fun z => (squareDistance E z)^2) ρ) :
    Integrable (inversePowerPairKernel E q c) ρ := by
  apply (h2.add h4).mono'
  · have hm : Measurable (inversePowerPairKernel E q c) := by
      unfold inversePowerPairKernel squareDistance
      exact (continuous_dist.pow 2 |>.pow 2).measurable.mul
        ((measurable_realRpow_const (-q)).comp ((continuous_dist.pow 2 |>.add continuous_const).measurable))
    exact hm.aestronglyMeasurable
  · filter_upwards [] with z
    have h := inversePower_scalar_bound (sq_nonneg (dist z.1 z.2)) hc hq0 hq1
    unfold inversePowerPairKernel squareDistance
    rw [Real.norm_of_nonneg h.1]
    exact h.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stieltjesPair_point {q c w : ℝ} (hw : 0<w) (hc : 0≤c) (z:E×E) :
    stieltjesPairIntegrand E q c w z=reciprocalProductKernel E (c+w) z*w^(-q) := by
  unfold stieltjesPairIntegrand reciprocalProductKernel squareDistance
  rw [if_neg (add_pos_of_nonneg_of_pos hc hw).ne',add_assoc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stieltjesPairIntegral {q c : ℝ} (hq0 : 0<q) (hq1 : q<1) (hc : 0≤c) (z:E×E) :
    IntegrableOn (fun w => stieltjesPairIntegrand E q c w z) (Ioi 0) ∧
      (∫ w in Ioi 0, stieltjesPairIntegrand E q c w z) =
        inversePowerPairKernel E q c z*stieltjesConstant q := by
  let D := squareDistance E z
  change IntegrableOn (fun w => D^2/(D+c+w)*w^(-q)) (Ioi 0) ∧
    (∫ w in Ioi 0, D^2/(D+c+w)*w^(-q))=D^2*(D+c)^(-q)*stieltjesConstant q
  have hD : 0≤D := sq_nonneg _
  rcases eq_or_lt_of_le hD with hzero|hpos
  · rw [←hzero]
    simp
  have hEq (w : ℝ) :
      D^2/(D+c+w)*w^(-q)=stieltjesIntegrand q (D+c) w*D^2 := by
    unfold stieltjesIntegrand
    ring
  simp_rw [hEq]
  refine ⟨(stieltjes_integrable hq0 hq1 (add_pos_of_pos_of_nonneg hpos hc)).mul_const _,?_⟩
  rw [integral_mul_const,stieltjes_scale (add_pos_of_pos_of_nonneg hpos hc)]
  ring

theorem inversePowerPair_energy_nonneg
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q≤1) (hc : 0≤c)
    (h2μ : Integrable (squareDistance E) (μ.prod μ))
    (h2ν : Integrable (squareDistance E) (ν.prod ν))
    (h2c : Integrable (squareDistance E) (μ.prod ν))
    (h4μ : Integrable (fun z => (squareDistance E z)^2) (μ.prod μ))
    (h4ν : Integrable (fun z => (squareDistance E z)^2) (ν.prod ν))
    (h4c : Integrable (fun z => (squareDistance E z)^2) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (squareDistance E)=0)
    (hquartic : 0 ≤ signedKernelEnergy μ ν (fun z => (squareDistance E z)^2)) :
    0 ≤ signedKernelEnergy μ ν (inversePowerPairKernel E q c) := by
  rcases eq_or_lt_of_le hq0 with hq|hq
  · subst q
    have he : inversePowerPairKernel E 0 c=(fun z => (squareDistance E z)^2) := by
      funext z
      simp [inversePowerPairKernel]
    rwa [he]
  rcases eq_or_lt_of_le hq1 with he|hq'
  · subst q
    have hk : inversePowerPairKernel E 1 c=reciprocalProductKernel E c := by
      funext z
      unfold inversePowerPairKernel reciprocalProductKernel squareDistance
      rw [Real.rpow_neg_one]
      rcases eq_or_lt_of_le hc with hc0|hcpos
      · rw [←hc0,if_pos rfl,add_zero]
        by_cases h : dist z.1 z.2=0
        · simp [h]
        · field_simp
      · rw [if_neg hcpos.ne',div_eq_mul_inv]
    rw [hk]
    exact reciprocalProduct_energy_nonneg E μ ν hc h2μ h2ν h2c hzero
  · let lam := volume.restrict (Ioi (0:ℝ))
    let K := stieltjesPairIntegrand E q c
    have hm : Measurable (fun p : (E×E)×ℝ => K p.2 p.1) := by
      dsimp [K,stieltjesPairIntegrand,squareDistance]
      fun_prop
    have hn : ∀ z:E×E, ∀ᵐ w ∂lam, 0 ≤ K w z := by
      intro z
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with w hw
      dsimp [K,stieltjesPairIntegrand,squareDistance]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [sq_nonneg (dist z.1 z.2),hc,(mem_Ioi.mp hw)]))
        (Real.rpow_nonneg hw.le _)
    have hI : ∀ z:E×E, Integrable (fun w => K w z) lam := fun z =>
      (stieltjesPairIntegral E hq hq' hc z).1
    have hEq : (fun z:E×E => ∫ w,K w z ∂lam) =
        (fun z => inversePowerPairKernel E q c z*stieltjesConstant q) := funext fun z =>
      (stieltjesPairIntegral E hq hq' hc z).2
    have h1 := (inversePowerPair_integrable E (μ.prod μ) hc hq.le hq'.le h2μ h4μ).mul_const (stieltjesConstant q)
    have h2 := (inversePowerPair_integrable E (ν.prod ν) hc hq.le hq'.le h2ν h4ν).mul_const (stieltjesConstant q)
    have h3 := (inversePowerPair_integrable E (μ.prod ν) hc hq.le hq'.le h2c h4c).mul_const (stieltjesConstant q)
    rw [← hEq] at h1 h2 h3
    have hs : ∀ᵐ w ∂lam, 0 ≤ signedKernelEnergy μ ν (K w) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with w hw
      have hr := reciprocalProduct_energy_nonneg E μ ν (add_nonneg hc hw.le) h2μ h2ν h2c hzero
      have hfun : K w=fun z => reciprocalProductKernel E (c+w) z*w^(-q) :=
        funext (stieltjesPair_point E hw hc)
      rw [hfun,signedEnergy_mul_const]
      exact mul_nonneg hr (Real.rpow_nonneg hw.le _)
    have h := positiveKernelMixture_energy_nonneg μ ν lam K hm hn hI h1 h2 h3 hs
    rw [hEq,signedEnergy_mul_const] at h
    exact nonneg_of_mul_nonneg_left h (stieltjesConstant_pos hq hq')

#print axioms measurable_realRpow_const
#print axioms inversePower_scalar_bound
#print axioms inversePowerPair_integrable
#print axioms stieltjesPair_point
#print axioms stieltjesPairIntegral
#print axioms inversePowerPair_energy_nonneg
end
end PowerDistance
