/- SPDX-License-Identifier: MIT -/
import PowerDistanceGaussianEnergy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem charFun_real_imag_moments (μ : Measure E) [IsProbabilityMeasure μ] (v:E) :
    (charFun μ v).re = cosMoment μ (fun x:E => ⟪x,v⟫_ℝ) 1 ∧
    (charFun μ v).im = sinMoment μ (fun x:E => ⟪x,v⟫_ℝ) 1 := by
  have hi : Integrable (fun x:E => Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I)) μ := by
    apply Integrable.of_bound (show Continuous (fun x:E => Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable 1
    filter_upwards [] with x
    simp
  constructor
  · unfold charFun cosMoment
    rw [←show (∫ x:E, (Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I)).re ∂μ) =
      (∫ x:E, Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I) ∂μ).re from integral_re hi]
    simp [Complex.exp_ofReal_mul_I,-Complex.ofReal_cos,-Complex.ofReal_sin]
  · unfold charFun sinMoment
    rw [←show (∫ x:E, (Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I)).im ∂μ) =
      (∫ x:E, Complex.exp ((⟪x,v⟫_ℝ : ℂ)*Complex.I) ∂μ).im from integral_im hi]
    simp [Complex.exp_ofReal_mul_I,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem gaussianCos_signedEnergy_charFun (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (b : ℝ) (v:E) :
    signedKernelEnergy μ ν (gaussianCosKernel E b v) =
      gaussianWeight E b v * (((charFun μ v).re-(charFun ν v).re)^2+
        ((charFun μ v).im-(charFun ν v).im)^2) := by
  have hk : gaussianCosKernel E b v = fun p => gaussianWeight E b v *
      cosDiff (fun x : E => ⟪x,v⟫_ℝ) 1 p := by
    funext p
    simp [gaussianCosKernel,cosDiff,inner_sub_left]
  rw [hk]
  unfold signedKernelEnergy crossEnergy
  simp_rw [integral_const_mul]
  have he := signedCosEnergy_eq μ ν (fun x : E => ⟪x,v⟫_ℝ) (by fun_prop) 1
  unfold signedKernelEnergy crossEnergy at he
  rw [(charFun_real_imag_moments E μ v).1,(charFun_real_imag_moments E ν v).1,
    (charFun_real_imag_moments E μ v).2,(charFun_real_imag_moments E ν v).2,←he]
  ring

theorem gaussianNorm_signedEnergy_pos (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hne : μ≠ν) {t : ℝ} (ht : 0 < t) :
    0 < signedKernelEnergy μ ν (gaussianNormKernel E t) := by
  let b := (1:ℝ)/(4*t)
  have hb : 0 < b := by dsimp [b]; positivity
  have htb : 1/(4*b)=t := by dsimp [b]; field_simp
  have h := signedEnergy_integral_eq μ ν volume (gaussianCosKernel E b)
    (gaussianCos_expectation_integrable E μ μ hb)
    (gaussianCos_expectation_integrable E ν ν hb)
    (gaussianCos_expectation_integrable E μ ν hb)
  rw [← gaussianCos_expectation_eq E μ μ hb,
    ← gaussianCos_expectation_eq E ν ν hb,
    ← gaussianCos_expectation_eq E μ ν hb,htb] at h
  have hi : Integrable (fun v:E => signedKernelEnergy μ ν (gaussianCosKernel E b v)) :=
    ((gaussianCos_expectation_integrable E μ μ hb).add
      (gaussianCos_expectation_integrable E ν ν hb)).sub
      ((gaussianCos_expectation_integrable E μ ν hb).const_mul 2)
  have hc : Continuous (fun v:E => signedKernelEnergy μ ν (gaussianCosKernel E b v)) := by
    simp_rw [gaussianCos_signedEnergy_charFun E μ ν b]
    have hm : Continuous (charFun μ) := continuous_charFun
    have hn : Continuous (charFun ν) := continuous_charFun
    have hw : Continuous (gaussianWeight E b) := by unfold gaussianWeight; fun_prop
    exact hw.mul (((Complex.continuous_re.comp hm).sub (Complex.continuous_re.comp hn)).pow 2 |>.add
      (((Complex.continuous_im.comp hm).sub (Complex.continuous_im.comp hn)).pow 2))
  have hncf : charFun μ ≠ charFun ν := fun he => hne (Measure.ext_of_charFun he)
  obtain ⟨v,hv⟩ : ∃ v:E, charFun μ v ≠ charFun ν v := by
    by_contra hn
    push Not at hn
    exact hncf (funext hn)
  have hposv : 0 < signedKernelEnergy μ ν (gaussianCosKernel E b v) := by
    rw [gaussianCos_signedEnergy_charFun]
    have hp : 0 < gaussianWeight E b v := by unfold gaussianWeight; positivity
    apply mul_pos hp
    by_contra hnp
    push Not at hnp
    have hr : (charFun μ v).re = (charFun ν v).re := by nlinarith [sq_nonneg ((charFun μ v).im-(charFun ν v).im)]
    have him : (charFun μ v).im = (charFun ν v).im := by nlinarith [sq_nonneg ((charFun μ v).re-(charFun ν v).re)]
    exact hv (Complex.ext hr him)
  have hpos : 0 < ∫ v:E, signedKernelEnergy μ ν (gaussianCosKernel E b v) :=
    integral_pos_of_integrable_nonneg_nonzero hc hi
      (fun v => gaussianCos_signedEnergy_nonneg E μ ν b v) hposv.ne'
  rw [h] at hpos
  have he : crossEnergy ((∫ p, gaussianNormKernel E t p ∂(μ.prod μ))*gaussianMass E b)
    ((∫ p, gaussianNormKernel E t p ∂(ν.prod ν))*gaussianMass E b)
    ((∫ p, gaussianNormKernel E t p ∂(μ.prod ν))*gaussianMass E b) =
      signedKernelEnergy μ ν (gaussianNormKernel E t)*gaussianMass E b := by
    unfold signedKernelEnergy crossEnergy
    ring
  rw [he] at hpos
  exact pos_of_mul_pos_left hpos (gaussianMass_pos E hb).le

#print axioms charFun_real_imag_moments
#print axioms gaussianCos_signedEnergy_charFun
#print axioms gaussianNorm_signedEnergy_pos
end
end PowerDistance
