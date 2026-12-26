/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set

/-- The common part of two measured sets cancels in a difference of integrals. -/
theorem setIntegral_diff_cancel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {K B : Set X} (hK : MeasurableSet K) (hB : MeasurableSet B)
    (f : X → ℝ) (hfK : IntegrableOn f K μ) (hfB : IntegrableOn f B μ) :
    (∫ x in K, f x ∂μ) - (∫ x in B, f x ∂μ) =
      (∫ x in K\B, f x ∂μ) - (∫ x in B\K, f x ∂μ) := by
  have hk := integral_inter_add_sdiff hB hfK
  have hb := integral_inter_add_sdiff hK hfB
  rw [inter_comm B K] at hb
  linarith only [hk,hb]

/-- The local weighted-potential residual estimate, with actual Bochner set
integrals. The deviation g has the correct signs on the excess/missing
regions, and the pointwise Taylor residual is bounded by ε |g| there.
Equal volumes cancel the constant term exactly. -/
theorem weightedPotentialResidual {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {K B : Set X}
    (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hKfin : μ K ≠ ⊤) (hBfin : μ B ≠ ⊤) (hv : μ K = μ B)
    (f g : X → ℝ) (c I ε : ℝ)
    (hfK : IntegrableOn f K μ) (hfB : IntegrableOn f B μ)
    (hgK : IntegrableOn g K μ) (hgB : IntegrableOn g B μ)
    (hfo : ∀ x ∈ K\B, |2*(f x-c)-I*g x|≤ε*g x)
    (hfi : ∀ x ∈ B\K, |2*(f x-c)-I*g x|≤ε*(-g x)) :
    |2*((∫ x in K, f x ∂μ)-(∫ x in B, f x ∂μ))-
      I*((∫ x in K, g x ∂μ)-(∫ x in B, g x ∂μ))| ≤
      ε*((∫ x in K, g x ∂μ)-(∫ x in B, g x ∂μ)) := by
  let R := fun x => 2*(f x-c)-I*g x
  have hkR : IntegrableOn R K μ :=
    ((hfK.sub (integrableOn_const hKfin)).const_mul 2).sub (hgK.const_mul I)
  have hbR : IntegrableOn R B μ :=
    ((hfB.sub (integrableOn_const hBfin)).const_mul 2).sub (hgB.const_mul I)
  have hconst : (∫ _ : X in K, c ∂μ) = (∫ _ : X in B, c ∂μ) := by
    simp only [setIntegral_const,Measure.real,hv]
  have hrk : (∫ x in K, R x ∂μ) =
      2*((∫ x in K, f x ∂μ)-(∫ _ : X in K, c ∂μ))-I*(∫ x in K, g x ∂μ) := by
    dsimp only [R]
    rw [integral_sub,integral_const_mul,integral_sub,integral_const_mul]
    · exact hfK
    · exact integrableOn_const hKfin
    · exact (hfK.sub (integrableOn_const hKfin)).const_mul 2
    · exact (hgK.const_mul I)
  have hrb : (∫ x in B, R x ∂μ) =
      2*((∫ x in B, f x ∂μ)-(∫ _ : X in B, c ∂μ))-I*(∫ x in B, g x ∂μ) := by
    dsimp only [R]
    rw [integral_sub,integral_const_mul,integral_sub,integral_const_mul]
    · exact hfB
    · exact integrableOn_const hBfin
    · exact (hfB.sub (integrableOn_const hBfin)).const_mul 2
    · exact (hgB.const_mul I)
  have ho : |∫ x in K\B, R x ∂μ| ≤ ε * (∫ x in K\B,g x ∂μ) := by
    have hh : (∫ x in K\B, |R x| ∂μ) ≤ ∫ x in K\B, ε*g x ∂μ := by
      apply integral_mono_ae ((hkR.mono_set sdiff_subset).abs) ((hgK.mono_set sdiff_subset).const_mul ε)
      filter_upwards [ae_restrict_mem (hK.diff hB)] with x hx
      exact hfo x hx
    rw [integral_const_mul] at hh
    have hnorm := norm_integral_le_integral_norm (μ:=μ.restrict (K\B)) (f:=R)
    simpa only [Real.norm_eq_abs] using hnorm.trans hh
  have hi : |∫ x in B\K, R x ∂μ| ≤ ε * (-(∫ x in B\K,g x ∂μ)) := by
    have hh : (∫ x in B\K, |R x| ∂μ) ≤ ∫ x in B\K, ε*(-g x) ∂μ := by
      apply integral_mono_ae ((hbR.mono_set sdiff_subset).abs) (((hgB.mono_set sdiff_subset).neg).const_mul ε)
      filter_upwards [ae_restrict_mem (hB.diff hK)] with x hx
      exact hfi x hx
    rw [integral_const_mul,integral_neg] at hh
    have hnorm := norm_integral_le_integral_norm (μ:=μ.restrict (B\K)) (f:=R)
    simpa only [Real.norm_eq_abs] using hnorm.trans hh
  have hR := setIntegral_diff_cancel μ hK hB R hkR hbR
  have hG := setIntegral_diff_cancel μ hK hB g hgK hgB
  have heq : 2*((∫ x in K,f x ∂μ)-(∫ x in B,f x ∂μ))-
      I*((∫ x in K,g x ∂μ)-(∫ x in B,g x ∂μ)) =
      (∫ x in K,R x ∂μ)-(∫ x in B,R x ∂μ) := by
    rw [hrk,hrb,hconst]; ring
  rw [heq,hR,hG]
  have ht := abs_sub (∫ x in K\B,R x ∂μ) (∫ x in B\K,R x ∂μ)
  exact ht.trans (by linarith only [ho,hi])

#print axioms setIntegral_diff_cancel
#print axioms weightedPotentialResidual
end
end PowerDistance
