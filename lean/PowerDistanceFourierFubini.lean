/- SPDX-License-Identifier: MIT -/
import PowerDistanceFourierConvergence
import PowerDistanceEnergyMixture
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set

/-- Positive dilation preserves integrability of the half-line power
kernel; together with evenness this covers every real scalar. -/
theorem halflineKernel_scaled_integrable (K : ℝ → ℝ)
    (hK : ∀ x, K (-x)=K x) (hK0 : K 0=0) (q : ℝ)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun t : ℝ => K (t*x)*t^(-q-1)) (Ioi 0) := by
  have hpos (x : ℝ) (hx : 0 < x) :
      IntegrableOn (fun t : ℝ => K (t*x)*t^(-q-1)) (Ioi 0) := by
    let g := fun t : ℝ => K t*t^(-q-1)
    have hcomp : IntegrableOn (fun t => g (x*t)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff g 0 hx).2 (by simpa only [mul_zero] using hi)
    have hmul : Integrable (fun t => x^(q+1)*g (x*t)) (volume.restrict (Ioi 0)) :=
      hcomp.const_mul _
    apply hmul.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hpow : x^(q+1)*x^(-q-1)=1 := by
      rw [← Real.rpow_add hx,show q+1+(-q-1)=0 by ring,Real.rpow_zero]
    change x^(q+1)*(K (x*t)*(x*t)^(-q-1))=K (t*x)*t^(-q-1)
    rw [Real.mul_rpow hx.le ht'.le,mul_comm t x]
    calc
      _ = (x^(q+1)*x^(-q-1))*(K (x*t)*t^(-q-1)) := by ring
      _ = _ := by rw [hpow,one_mul]
  rcases lt_trichotomy 0 x with hx|hx|hx
  · exact hpos x hx
  · subst x
    simp [hK0]
  · have h := hpos (-x) (neg_pos.mpr hx)
    apply h.congr
    filter_upwards [] with t
    rw [mul_neg,hK]

variable {α : Type*} [MeasurableSpace α]

/-- A nonnegative scalar Fourier kernel on the product of a probability
space and the positive half-line is integrable if the corresponding
scalar power of the measurable random variable is integrable. No
boundedness assumption on the random variable is needed. -/
theorem halflineKernel_product_integrable (μ : Measure α) [SFinite μ]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (w : α → ℝ) (hw : Measurable w) (hpow : Integrable (fun x => |w x|^q) μ) :
    Integrable (fun z : α×ℝ => K (z.2*w z.1)*z.2^(-q-1))
      (μ.prod (volume.restrict (Ioi 0))) := by
  let lam : Measure ℝ := volume.restrict (Ioi 0)
  have hcont : ContinuousOn (fun t : ℝ => t^(-q-1)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))
  have hmeas1 : Measurable (fun z : α×ℝ => K (z.2*w z.1)) :=
    hKcont.measurable.comp (measurable_snd.mul (hw.comp measurable_fst))
  have hmeas2 : AEMeasurable (fun z : α×ℝ => z.2^(-q-1)) (μ.prod lam) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).aemeasurable.comp_snd
  have hm : AEStronglyMeasurable (fun z : α×ℝ => K (z.2*w z.1)*z.2^(-q-1)) (μ.prod lam) :=
    hmeas1.aestronglyMeasurable.mul hmeas2.aestronglyMeasurable
  apply (integrable_prod_iff hm).2
  constructor
  · exact Filter.Eventually.of_forall (fun x => halflineKernel_scaled_integrable K hKeven hK0 q hi (w x))
  · have he : (fun x => ∫ t, ‖K (t*w x)*t^(-q-1)‖ ∂lam) =
      fun x => |w x|^q*halflineKernelIntegral K q := by
      funext x
      calc
        _ = ∫ t, K (t*w x)*t^(-q-1) ∂lam := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hKn _) (Real.rpow_nonneg ht.le _))]
        _ = _ := halflineKernel_scale K hKeven hK0 hq (w x)
    rw [he]
    exact hpow.mul_const _

/-- Actual interchange of scalar Fourier representation and expectation,
with an explicit integrable power moment. -/
theorem halflineKernel_expectation (μ : Measure α) [SFinite μ]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (w : α → ℝ) (hw : Measurable w) (hpow : Integrable (fun x => |w x|^q) μ) :
    (∫ x, |w x|^q ∂μ)*halflineKernelIntegral K q =
      ∫ t in Ioi (0:ℝ), (∫ x, K (t*w x) ∂μ)*t^(-q-1) := by
  let lam : Measure ℝ := volume.restrict (Ioi 0)
  have hF := halflineKernel_product_integrable μ K hKcont hKn hKeven hK0 hq hi w hw hpow
  calc
    _ = ∫ x, |w x|^q*halflineKernelIntegral K q ∂μ := (integral_mul_const _ _).symm
    _ = ∫ x, (∫ t, K (t*w x)*t^(-q-1) ∂lam) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (halflineKernel_scale K hKeven hK0 hq (w x)).symm)
    _ = ∫ t, (∫ x, K (t*w x)*t^(-q-1) ∂μ) ∂lam := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
    change (∫ x, K (t*w x)*t^(-q-1) ∂μ) = (∫ x, K (t*w x) ∂μ)*t^(-q-1)
    exact integral_mul_const _ _)

/-- Integrability of the outer expectation of the weighted Fourier kernel
follows from its actual product-measure integrability. -/
theorem halflineKernel_expectation_integrable (μ : Measure α) [SFinite μ]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (w : α → ℝ) (hw : Measurable w) (hpow : Integrable (fun x => |w x|^q) μ) :
    IntegrableOn (fun t : ℝ => (∫ x, K (t*w x) ∂μ)*t^(-q-1)) (Ioi 0) := by
  have hF := halflineKernel_product_integrable μ K hKcont hKn hKeven hK0 hq hi w hw hpow
  apply hF.integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun t => by
    change (∫ x, K (t*w x)*t^(-q-1) ∂μ) = (∫ x, K (t*w x) ∂μ)*t^(-q-1)
    exact integral_mul_const _ _)

#print axioms halflineKernel_scaled_integrable
#print axioms halflineKernel_product_integrable
#print axioms halflineKernel_expectation
#print axioms halflineKernel_expectation_integrable
end
end PowerDistance
