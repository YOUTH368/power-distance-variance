/- SPDX-License-Identifier: MIT -/
import PowerDistanceFourierScaling
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set

/-- A continuous nonnegative half-line kernel with a power majorant of
order r at zero and s at infinity is integrable against t^(-q-1)
whenever s<q<r. -/
theorem halflineKernel_integrable_of_bounds (K : ℝ → ℝ) (hK : Continuous K)
    {q r s A B : ℝ} (hr : q < r) (hs : s < q)
    (hn : ∀ t > 0, 0 ≤ K t)
    (hnear : ∀ t ∈ Ioc (0:ℝ) 1, K t ≤ A*t^r)
    (hfar : ∀ t ∈ Ioi (1:ℝ), K t ≤ B*t^s) :
    IntegrableOn (fun t => K t*t^(-q-1)) (Ioi (0:ℝ)) := by
  have hc : ContinuousOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0) :=
    hK.continuousOn.mul (continuousOn_id.rpow_const
      (fun t ht => Or.inl (ne_of_gt ht)))
  have hnearPow : IntegrableOn (fun t : ℝ => t^(r-q-1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hfarPow : IntegrableOn (fun t : ℝ => t^(s-q-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hN : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioc 0 1) := by
    have hg : Integrable (fun t : ℝ => A*t^(r-q-1)) (volume.restrict (Ioc 0 1)) :=
      hnearPow.const_mul A
    apply hg.mono'
    · exact (hc.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ Ioc (0:ℝ) 1 := ht
      have hpos : 0 < t := ht'.1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn t hpos) (Real.rpow_nonneg hpos.le _))]
      calc
        K t*t^(-q-1) ≤ (A*t^r)*t^(-q-1) :=
          mul_le_mul_of_nonneg_right (hnear t ht') (Real.rpow_nonneg hpos.le _)
        _ = A*t^(r-q-1) := by
          rw [mul_assoc,← Real.rpow_add hpos]
          congr 2
          ring
  have hF : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 1) := by
    have hg : Integrable (fun t : ℝ => B*t^(s-q-1)) (volume.restrict (Ioi 1)) :=
      hfarPow.const_mul B
    apply hg.mono'
    · exact (hc.mono (show Ioi (1:ℝ) ⊆ Ioi 0 from fun x ht => (show 0 < x from zero_lt_one.trans (show 1 < x from ht)))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 1 < t := ht
      have hpos : 0 < t := zero_lt_one.trans ht'
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn t hpos) (Real.rpow_nonneg hpos.le _))]
      calc
        K t*t^(-q-1) ≤ (B*t^s)*t^(-q-1) :=
          mul_le_mul_of_nonneg_right (hfar t ht) (Real.rpow_nonneg hpos.le _)
        _ = B*t^(s-q-1) := by
          rw [mul_assoc,← Real.rpow_add hpos]
          congr 2
          ring
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor <;> intro h
    · rcases h with h|h <;> linarith
    · by_cases h1 : t ≤ 1
      · exact Or.inl ⟨h,h1⟩
      · exact Or.inr (lt_of_not_ge h1)
  simpa only [hu] using hN.union hF

theorem lowerScalarKernel_integrable {q : ℝ} (h0 : 0 < q) (h2 : q < 2) :
    IntegrableOn (fun t : ℝ => lowerScalarKernel t*t^(-q-1)) (Ioi 0) := by
  apply halflineKernel_integrable_of_bounds lowerScalarKernel
    (continuous_const.sub Real.continuous_cos) (r:=2) (s:=0) (A:=1/2) (B:=2) h2 h0
  · intro t _
    exact (lowerScalarKernel_bounds t).1
  · intro t _
    rw [show t^(2:ℝ)=t^2 by exact Real.rpow_natCast t 2]
    linarith [(lowerScalarKernel_bounds t).2.2]
  · intro t _
    rw [Real.rpow_zero,mul_one]
    exact (lowerScalarKernel_bounds t).2.1

theorem upperScalarKernel_integrable {q : ℝ} (h2 : 2 < q) (h4 : q < 4) :
    IntegrableOn (fun t : ℝ => upperScalarKernel t*t^(-q-1)) (Ioi 0) := by
  have hc : Continuous upperScalarKernel := by unfold upperScalarKernel; fun_prop
  apply halflineKernel_integrable_of_bounds upperScalarKernel hc
    (r:=4) (s:=2) (A:=5/96) (B:=1/2) h4 h2
  · intro t _
    exact (upperScalarKernel_bounds t).1
  · intro t ht
    have ht' : t ∈ Ioc (0:ℝ) 1 := ht
    have ha := upperScalarKernel_near_bound (by rw [abs_of_pos ht'.1]; exact ht'.2)
    rw [abs_of_pos ht'.1] at ha
    rw [show t^(4:ℝ)=t^4 by exact Real.rpow_natCast t 4]
    linarith
  · intro t _
    rw [show t^(2:ℝ)=t^2 by exact Real.rpow_natCast t 2]
    linarith [(upperScalarKernel_bounds t).2]

/-- A continuous nonnegative kernel with a strictly positive value at one
positive point has a strictly positive convergent normalization integral. -/
theorem halflineKernelIntegral_pos (K : ℝ → ℝ) (hK : Continuous K) (q : ℝ)
    (hn : ∀ t > 0, 0 ≤ K t)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    {x : ℝ} (hx : 0 < x) (hKx : 0 < K x) :
    0 < halflineKernelIntegral K q := by
  unfold halflineKernelIntegral
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => K t*t^(-q-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hn t ht) (Real.rpow_nonneg ht.le _)
  apply (integral_pos_iff_support_of_nonneg_ae hn' hi).2
  let U := Ioi (0:ℝ) ∩ K ⁻¹' Ioi (0:ℝ)
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_Ioi.preimage hK)
  have hUne : U.Nonempty := ⟨x,hx,hKx⟩
  have hUpos : 0 < volume U := hU.measure_pos volume hUne
  have hsub : U ⊆ Ioi (0:ℝ) := inter_subset_left
  have hUm : (volume.restrict (Ioi (0:ℝ))) U = volume U := by
    rw [Measure.restrict_apply hU.measurableSet,inter_eq_left.mpr hsub]
  have hs : U ⊆ Function.support (fun t : ℝ => K t*t^(-q-1)) := by
    intro t ht
    exact ne_of_gt (mul_pos ht.2 (Real.rpow_pos_of_pos ht.1 _))
  exact (by rwa [hUm] : 0 < (volume.restrict (Ioi (0:ℝ))) U).trans_le (measure_mono hs)

theorem lowerFourierConstant_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2) :
    0 < halflineKernelIntegral lowerScalarKernel q := by
  apply halflineKernelIntegral_pos lowerScalarKernel (continuous_const.sub Real.continuous_cos) q
    (fun t _ => (lowerScalarKernel_bounds t).1) (lowerScalarKernel_integrable h0 h2)
    Real.pi_pos
  norm_num [lowerScalarKernel,Real.cos_pi]

theorem upperFourierConstant_pos {q : ℝ} (h2 : 2 < q) (h4 : q < 4) :
    0 < halflineKernelIntegral upperScalarKernel q := by
  have hc : Continuous upperScalarKernel := by unfold upperScalarKernel; fun_prop
  apply halflineKernelIntegral_pos upperScalarKernel hc q
    (fun t _ => (upperScalarKernel_bounds t).1) (upperScalarKernel_integrable h2 h4)
    (show 0 < (1:ℝ) by norm_num)
  unfold upperScalarKernel
  have h : 1-(1:ℝ)^2/2 < Real.cos 1 := Real.one_sub_sq_div_two_lt_cos (by norm_num)
  linarith

/-- Exact normalized one-dimensional real power representation, low range. -/
theorem lowerFourierRepresentation {q : ℝ} (h0 : 0 < q) (h2 : q < 2) (x : ℝ) :
    |x|^q = (halflineKernelIntegral lowerScalarKernel q)⁻¹ *
      (∫ t in Ioi (0:ℝ), lowerScalarKernel (t*x)*t^(-q-1)) := by
  rw [lowerScalarKernel_scale h0]
  field_simp [ne_of_gt (lowerFourierConstant_pos h0 h2)]

/-- Exact normalized one-dimensional real power representation, high range. -/
theorem upperFourierRepresentation {q : ℝ} (h2 : 2 < q) (h4 : q < 4) (x : ℝ) :
    |x|^q = (halflineKernelIntegral upperScalarKernel q)⁻¹ *
      (∫ t in Ioi (0:ℝ), upperScalarKernel (t*x)*t^(-q-1)) := by
  rw [upperScalarKernel_scale (by linarith)]
  field_simp [ne_of_gt (upperFourierConstant_pos h2 h4)]

#print axioms halflineKernel_integrable_of_bounds
#print axioms lowerScalarKernel_integrable
#print axioms upperScalarKernel_integrable
#print axioms halflineKernelIntegral_pos
#print axioms lowerFourierConstant_pos
#print axioms upperFourierConstant_pos
#print axioms lowerFourierRepresentation
#print axioms upperFourierRepresentation
end
end PowerDistance
