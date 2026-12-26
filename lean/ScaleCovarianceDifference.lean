/- SPDX-License-Identifier: MIT -/
import TransformedPairCovariance
import ShiftedScaleIncrement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
namespace PowerDistance
open MeasureTheory Set Real Filter
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent-copy covariance representation, with actual product measure. -/
theorem covariance_difference_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x*g x) μ) :
    let D := fun z : Ω×Ω => (f z.1-f z.2)*(g z.1-g z.2)
    Integrable D (μ.prod μ) ∧
      (∫ z,D z ∂(μ.prod μ))=2*momentCovariance (∫ x,f x ∂μ) (∫ x,g x ∂μ) (∫ x,f x*g x ∂μ) := by
  dsimp only
  let A : Ω×Ω → ℝ := fun z => f z.1*g z.1
  let B : Ω×Ω → ℝ := fun z => f z.1*g z.2
  let C : Ω×Ω → ℝ := fun z => g z.1*f z.2
  let D : Ω×Ω → ℝ := fun z => f z.2*g z.2
  have hA : Integrable A (μ.prod μ) := hfg.comp_fst μ
  have hB : Integrable B (μ.prod μ) := hf.mul_prod hg
  have hC : Integrable C (μ.prod μ) := hg.mul_prod hf
  have hD : Integrable D (μ.prod μ) := hfg.comp_snd μ
  have hEq : (fun z : Ω×Ω => (f z.1-f z.2)*(g z.1-g z.2)) =
    fun z => A z-B z-C z+D z := by
    funext z
    dsimp [A,B,C,D]
    ring
  rw [hEq]
  refine ⟨((hA.sub hB).sub hC).add hD,?_⟩
  have hIA : (∫ z,A z ∂(μ.prod μ))=∫ x,f x*g x ∂μ := by
    have h := integral_prod_mul (μ:=μ) (ν:=μ) (fun x => f x*g x) (fun _ : Ω => (1:ℝ))
    simpa [A,integral_const,measure_univ] using h
  have hID : (∫ z,D z ∂(μ.prod μ))=∫ x,f x*g x ∂μ := by
    have h := integral_prod_mul (μ:=μ) (ν:=μ) (fun _ : Ω => (1:ℝ)) (fun x => f x*g x)
    simpa [D,integral_const,measure_univ] using h
  have hIB : (∫ z,B z ∂(μ.prod μ)) = (∫ x, f x ∂μ)*(∫ x,g x ∂μ) :=
    integral_prod_mul _ _
  have hIC : (∫ z,C z ∂(μ.prod μ)) = (∫ x, g x ∂μ)*(∫ x,f x ∂μ) :=
    integral_prod_mul _ _
  have h1 := integral_add ((hA.sub hB).sub hC) hD
  change (∫ z, A z-B z-C z+D z ∂(μ.prod μ)) =
    (∫ z, A z-B z-C z ∂(μ.prod μ))+(∫ z,D z ∂(μ.prod μ)) at h1
  have h2 := integral_sub (hA.sub hB) hC
  change (∫ z, A z-B z-C z ∂(μ.prod μ)) =
    (∫ z,A z-B z ∂(μ.prod μ))-(∫ z,C z ∂(μ.prod μ)) at h2
  have h3 := integral_sub hA hB
  change (∫ z,A z-B z ∂(μ.prod μ)) = (∫ z,A z ∂(μ.prod μ))-(∫ z,B z ∂(μ.prod μ)) at h3
  rw [h1,h2,h3,hIA,hIB,hIC,hID]
  unfold momentCovariance
  ring

/-- A generic strictly increasing covariance under pointwise strict growth
of the independent-copy product, on a positive-measure event. -/
theorem covariance_lt_of_diff_growth (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g F G : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x=>f x*g x) μ)
    (hF : Integrable F μ) (hG : Integrable G μ) (hFG : Integrable (fun x=>F x*G x) μ)
    (hle : ∀ᵐ z : Ω×Ω ∂(μ.prod μ),
      (f z.1-f z.2)*(g z.1-g z.2) ≤ (F z.1-F z.2)*(G z.1-G z.2))
    (hstrict : 0 < (μ.prod μ) {z : Ω×Ω |
      (f z.1-f z.2)*(g z.1-g z.2) < (F z.1-F z.2)*(G z.1-G z.2)}) :
    momentCovariance (∫ x,f x ∂μ) (∫ x,g x ∂μ) (∫ x,f x*g x ∂μ) <
      momentCovariance (∫ x,F x ∂μ) (∫ x,G x ∂μ) (∫ x,F x*G x ∂μ) := by
  obtain ⟨hI,hC⟩ := covariance_difference_integral μ f g hf hg hfg
  obtain ⟨hJ,hD⟩ := covariance_difference_integral μ F G hF hG hFG
  let H : Ω×Ω → ℝ := fun z =>
    (F z.1-F z.2)*(G z.1-G z.2)-(f z.1-f z.2)*(g z.1-g z.2)
  have hH : Integrable H (μ.prod μ) := hJ.sub hI
  have hpos : 0 < ∫ z,H z ∂(μ.prod μ) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hle.mono fun _ h=>sub_nonneg.mpr h) hH]
    apply hstrict.trans_le
    apply measure_mono
    intro z hz
    exact (sub_pos.mpr hz).ne'
  change 0 < ∫ z,(F z.1-F z.2)*(G z.1-G z.2)-(f z.1-f z.2)*(g z.1-g z.2) ∂(μ.prod μ) at hpos
  rw [integral_sub hJ hI,hC,hD] at hpos
  linarith only [hpos]

/-- Bounded nonconstant squared-distance-type scalar law: entrywise covariance
strictly increases under positive scaled shifts, for both positive powers. -/
theorem shifted_covariance_strict_of_bounded_nonconstant (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) {C : ℝ} (hC : 0≤C)
    (hbnd : ∀ᵐ x ∂μ, Z x∈Icc 0 C)
    (hnc : 0 < (μ.prod μ) {z : Ω×Ω | Z z.1 ≠ Z z.2})
    {a b s t m n : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : 0<s) (ht : 0<t)
    (hm : 0<m) (hmn : m<n) :
    let f k := fun x => (a+k*Z x)^s-a^s
    let g k := fun x => (b+k*Z x)^t-b^t
    momentCovariance (∫ x,f m x ∂μ) (∫ x,g m x ∂μ) (∫ x,f m x*g m x ∂μ) <
      momentCovariance (∫ x,f n x ∂μ) (∫ x,g n x ∂μ) (∫ x,f n x*g n x ∂μ) := by
  dsimp only
  let f (k:ℝ) := fun x => (a+k*Z x)^s-a^s
  let g (k:ℝ) := fun x => (b+k*Z x)^t-b^t
  have hn := hm.trans hmn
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
  let H₁ : Ω×Ω → ℝ := fun z => (f m z.1-f m z.2)*(g m z.1-g m z.2)
  let H₂ : Ω×Ω → ℝ := fun z => (f n z.1-f n z.2)*(g n z.1-g n z.2)
  have pointwise (x y:Ω) (hx : 0≤Z x) (hy : 0≤Z y) (hne : Z x ≠ Z y) :
      H₁ (x,y) < H₂ (x,y) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := shifted_scale_product_increment_strictMono ha hb hs ht hx h hm hn hmn
      dsimp [H₁,H₂,f,g]
      change ((a+m*Z y)^s-(a+m*Z x)^s)*((b+m*Z y)^t-(b+m*Z x)^t) <
        ((a+n*Z y)^s-(a+n*Z x)^s)*((b+n*Z y)^t-(b+n*Z x)^t) at hh
      calc
        _ = ((a+m*Z y)^s-(a+m*Z x)^s)*((b+m*Z y)^t-(b+m*Z x)^t) := by ring
        _ < _ := hh
        _ = _ := by ring
    · have hh := shifted_scale_product_increment_strictMono ha hb hs ht hy h hm hn hmn
      dsimp [H₁,H₂,f,g]
      change ((a+m*Z x)^s-(a+m*Z y)^s)*((b+m*Z x)^t-(b+m*Z y)^t) <
        ((a+n*Z x)^s-(a+n*Z y)^s)*((b+n*Z x)^t-(b+n*Z y)^t) at hh
      calc
        _ = ((a+m*Z x)^s-(a+m*Z y)^s)*((b+m*Z x)^t-(b+m*Z y)^t) := by ring
        _ < _ := hh
        _ = _ := by ring
  have hgood : ∀ᵐ z : Ω×Ω ∂(μ.prod μ), 0≤Z z.1 ∧ 0≤Z z.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually hbnd,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually hbnd] with z h1 h2
    exact ⟨h1.1,h2.1⟩
  have hle : ∀ᵐ z : Ω×Ω ∂(μ.prod μ), H₁ z ≤ H₂ z := by
    filter_upwards [hgood] with z hz
    by_cases hn : Z z.1 = Z z.2
    · simp [H₁,H₂,f,g,hn]
    · exact (pointwise z.1 z.2 hz.1 hz.2 hn).le
  have hstrict : 0 < (μ.prod μ) {z : Ω×Ω | H₁ z < H₂ z} := by
    apply hnc.trans_le
    apply measure_mono_ae
    filter_upwards [hgood] with z hz hne
    exact pointwise z.1 z.2 hz.1 hz.2 hne
  exact covariance_lt_of_diff_growth μ (f m) (g m) (f n) (g n)
    (hBound a s m ha hs hm) (hBound b t m hb ht hm) (hProd m hm)
    (hBound a s n ha hs hn) (hBound b t n hb ht hn) (hProd n hn) hle hstrict

#print axioms covariance_difference_integral
#print axioms covariance_lt_of_diff_growth
#print axioms shifted_covariance_strict_of_bounded_nonconstant
end PowerDistance
