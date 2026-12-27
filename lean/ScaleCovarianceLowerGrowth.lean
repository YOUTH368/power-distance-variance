/- SPDX-License-Identifier: MIT -/
import ShiftedScaleLowerGrowth
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Real Filter
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual covariance of two shifted powers has a strictly positive linear
lower growth coefficient in squared scale for a nonconstant bounded law. -/
theorem shifted_covariance_linear_growth (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) {C : ℝ} (hC : 0≤C)
    (hbnd : ∀ᵐ x ∂μ, Z x∈Icc 0 C)
    (hnc : 0 < (μ.prod μ) {z : Ω×Ω | Z z.1 ≠ Z z.2})
    {a b s t m n : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : 0<s) (ht : 0<t)
    (hs1 : s≤1) (ht1 : t≤1) (hST : 1≤s+t)
    (hm : 0<m) (hmn : m≤n) :
    let f k := fun x => (a+k*Z x)^s-a^s
    let g k := fun x => (b+k*Z x)^t-b^t
    let cov k := momentCovariance (∫ x,f k x ∂μ) (∫ x,g k x ∂μ) (∫ x,f k x*g k x ∂μ)
    0 < cov m ∧ (n/m)*cov m ≤ cov n := by
  dsimp only
  let f (k:ℝ) := fun x => (a+k*Z x)^s-a^s
  let g (k:ℝ) := fun x => (b+k*Z x)^t-b^t
  have hn := hm.trans_le hmn
  have hBound (A U k : ℝ) (hA : 0≤A) (hU : 0<U) (hk : 0<k) :
      Integrable (fun x => (A+k*Z x)^U-A^U) μ := by
    have hFun : Continuous (fun z:ℝ => (A+k*z)^U-A^U) := by
      exact ((Real.continuous_rpow_const hU.le).comp
        (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const
    apply Integrable.of_bound (hFun.measurable.comp hZ).aestronglyMeasurable ((A+k*C)^U)
    filter_upwards [hbnd] with x hx
    have h0 := Real.rpow_le_rpow hA (le_add_of_nonneg_right (mul_nonneg hk.le hx.1)) hU.le
    change ‖(A+k*Z x)^U-A^U‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h0)]
    exact (sub_le_self _ (Real.rpow_nonneg hA _)).trans
      (Real.rpow_le_rpow (add_nonneg hA (mul_nonneg hk.le hx.1))
        (add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hk.le) A) hU.le)
  have hProd (k : ℝ) (hk : 0<k) : Integrable (fun x=> f k x*g k x) μ := by
    have hFun : Continuous (fun z:ℝ => ((a+k*z)^s-a^s)*((b+k*z)^t-b^t)) := by
      have hL (A U:ℝ) (hU:0<U) : Continuous (fun z:ℝ => (A+k*z)^U-A^U) :=
        ((Real.continuous_rpow_const hU.le).comp
          (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const
      exact (hL a s hs).mul (hL b t ht)
    apply Integrable.of_bound (hFun.measurable.comp hZ).aestronglyMeasurable ((a+k*C)^s*(b+k*C)^t)
    filter_upwards [hbnd] with x hx
    have ha0 := Real.rpow_le_rpow ha (le_add_of_nonneg_right (mul_nonneg hk.le hx.1)) hs.le
    have hb0 := Real.rpow_le_rpow hb (le_add_of_nonneg_right (mul_nonneg hk.le hx.1)) ht.le
    have ha1 := Real.rpow_le_rpow (add_nonneg ha (mul_nonneg hk.le hx.1))
      (add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hk.le) a) hs.le
    have hb1 := Real.rpow_le_rpow (add_nonneg hb (mul_nonneg hk.le hx.1))
      (add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hk.le) b) ht.le
    change ‖((a+k*Z x)^s-a^s)*((b+k*Z x)^t-b^t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha0) (sub_nonneg.mpr hb0))]
    exact mul_le_mul ((sub_le_self _ (Real.rpow_nonneg ha _)).trans ha1)
      ((sub_le_self _ (Real.rpow_nonneg hb _)).trans hb1)
      (sub_nonneg.mpr hb0) (Real.rpow_nonneg (add_nonneg ha (mul_nonneg hk.le hC)) _)
  let H (k : ℝ) := fun z : Ω×Ω => (f k z.1-f k z.2)*(g k z.1-g k z.2)
  let cov (k : ℝ) := momentCovariance (∫ x,f k x ∂μ) (∫ x,g k x ∂μ) (∫ x,f k x*g k x ∂μ)
  have hEq (k:ℝ) (hk:0<k) : Integrable (H k) (μ.prod μ) ∧
      (∫ z,H k z ∂(μ.prod μ))=2*cov k :=
    covariance_difference_integral μ (f k) (g k) (hBound a s k ha hs hk) (hBound b t k hb ht hk) (hProd k hk)
  have hgood : ∀ᵐ z : Ω×Ω ∂(μ.prod μ), 0≤Z z.1 ∧ 0≤Z z.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually hbnd,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually hbnd] with z h1 h2
    exact ⟨h1.1,h2.1⟩
  have hswap (k:ℝ) (x y:Ω) : H k (x,y) = ((a+k*Z y)^s-(a+k*Z x)^s)*
      ((b+k*Z y)^t-(b+k*Z x)^t) := by dsimp [H,f,g]; ring
  have hdirect (k:ℝ) (x y:Ω) : H k (x,y) = ((a+k*Z x)^s-(a+k*Z y)^s)*
      ((b+k*Z x)^t-(b+k*Z y)^t) := by dsimp [H,f,g]; ring
  have hpos (x y:Ω) (hx : 0≤Z x) (hy : 0≤Z y) (hne : Z x≠Z y) : 0 < H m (x,y) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hswap]
      exact mul_pos (shifted_scale_increment_pos ha hs hx h hm) (shifted_scale_increment_pos hb ht hx h hm)
    · rw [hdirect]
      exact mul_pos (shifted_scale_increment_pos ha hs hy h hm) (shifted_scale_increment_pos hb ht hy h hm)
  have hH : ∀ᵐ z : Ω×Ω ∂(μ.prod μ), 0≤H m z := by
    filter_upwards [hgood] with z hz
    by_cases he : Z z.1=Z z.2
    · simp [H,f,g,he]
    · exact (hpos z.1 z.2 hz.1 hz.2 he).le
  have hHpos : 0 < ∫ z,H m z ∂(μ.prod μ) := by
    rw [integral_pos_iff_support_of_nonneg_ae hH (hEq m hm).1]
    apply hnc.trans_le
    apply measure_mono_ae
    filter_upwards [hgood] with z hz hne
    exact (hpos z.1 z.2 hz.1 hz.2 hne).ne'
  have hle : ∀ᵐ z : Ω×Ω ∂(μ.prod μ), (n/m)*H m z ≤ H n z := by
    filter_upwards [hgood] with z hz
    rcases le_total (Z z.1) (Z z.2) with h | h
    · change (n/m)*H m (z.1,z.2) ≤ H n (z.1,z.2)
      rw [hswap,hswap]
      exact shifted_product_scale_lower ha hb hs ht hs1 ht1 hST hm hmn hz.1 h
    · change (n/m)*H m (z.1,z.2) ≤ H n (z.1,z.2)
      rw [hdirect,hdirect]
      exact shifted_product_scale_lower ha hb hs ht hs1 ht1 hST hm hmn hz.2 h
  have hI := integral_mono_ae ((hEq m hm).1.const_mul (n/m)) (hEq n hn).1 hle
  rw [integral_const_mul,(hEq m hm).2,(hEq n hn).2] at hI
  rw [(hEq m hm).2] at hHpos
  change 0<cov m ∧ (n/m)*cov m≤cov n
  constructor
  · linarith
  · linarith only [hI,show (n/m)*(2*cov m)=2*((n/m)*cov m) by ring]

#print axioms shifted_covariance_linear_growth
end
end PowerDistance
