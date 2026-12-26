/- SPDX-License-Identifier: MIT -/
import TruncatedSquareInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

def truncSquareMixture (μ : Measure ℝ) (l u : ℝ) : ℝ :=
  ∫ c, truncSquareExpectation l c u ∂μ

theorem truncSquareMixture_convex {μ : Measure ℝ} {l : ℝ}
    (hl : 0 < l) (hμ : ∀ᵐ c ∂μ, 0 ≤ c)
    (hi : ∀ u : ℝ, 0 ≤ u → Integrable (fun c => truncSquareExpectation l c u) μ) :
    ConvexOn ℝ (Ici 0) (truncSquareMixture μ l) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change truncSquareMixture μ l (a*x+b*y) ≤
    a*truncSquareMixture μ l x+b*truncSquareMixture μ l y
  have hxy : 0 ≤ a*x+b*y :=
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have haInt := (hi x hx).const_mul a
  have hbInt := (hi y hy).const_mul b
  have hle : ∀ᵐ c ∂μ, truncSquareExpectation l c (a*x+b*y) ≤
      a*truncSquareExpectation l c x+b*truncSquareExpectation l c y := by
    filter_upwards [hμ] with c hc
    exact (truncSquareExpectation_convex hl hc).2 hx hy ha hb hab
  have h := integral_mono_ae (hi _ hxy) (haInt.add hbInt) hle
  change (∫ c, truncSquareExpectation l c (a*x+b*y) ∂μ) ≤
    ∫ c, a*truncSquareExpectation l c x+b*truncSquareExpectation l c y ∂μ at h
  rw [integral_add haInt hbInt, integral_const_mul, integral_const_mul] at h
  exact h

def centeredIntervalMean (l : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ y in -l..l, f (Real.sqrt u-y))/(2*l)

theorem affine_plus_truncSquare_convex {μ : Measure ℝ} {l A B : ℝ}
    {f : ℝ → ℝ} (hl : 0 < l) (hμ : ∀ᵐ c ∂μ, 0 ≤ c)
    (hi : ∀ u : ℝ, 0 ≤ u → Integrable (fun c => truncSquareExpectation l c u) μ)
    (hRep : ∀ u : ℝ, 0 ≤ u →
      centeredIntervalMean l f u = A+B*u+truncSquareMixture μ l u) :
    ConvexOn ℝ (Ici 0) (centeredIntervalMean l f) := by
  have hconv := truncSquareMixture_convex hl hμ hi
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change centeredIntervalMean l f (a*x+b*y) ≤
    a*centeredIntervalMean l f x+b*centeredIntervalMean l f y
  have hxy := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hm : truncSquareMixture μ l (a*x+b*y) ≤
      a*truncSquareMixture μ l x+b*truncSquareMixture μ l y :=
    hconv.2 hx hy ha hb hab
  rw [hRep _ hxy, hRep _ hx, hRep _ hy]
  nlinarith [congrArg (fun z : ℝ => A*z) hab]

theorem affine_minus_truncSquare_concave {μ : Measure ℝ} {l A B : ℝ}
    {f : ℝ → ℝ} (hl : 0 < l) (hμ : ∀ᵐ c ∂μ, 0 ≤ c)
    (hi : ∀ u : ℝ, 0 ≤ u → Integrable (fun c => truncSquareExpectation l c u) μ)
    (hRep : ∀ u : ℝ, 0 ≤ u →
      centeredIntervalMean l f u = A+B*u-truncSquareMixture μ l u) :
    ConcaveOn ℝ (Ici 0) (centeredIntervalMean l f) := by
  have hconv := truncSquareMixture_convex hl hμ hi
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change a*centeredIntervalMean l f x+b*centeredIntervalMean l f y ≤
    centeredIntervalMean l f (a*x+b*y)
  have hxy := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hm : truncSquareMixture μ l (a*x+b*y) ≤
      a*truncSquareMixture μ l x+b*truncSquareMixture μ l y :=
    hconv.2 hx hy ha hb hab
  rw [hRep _ hxy, hRep _ hx, hRep _ hy]
  nlinarith [congrArg (fun z : ℝ => A*z) hab]

#print axioms truncSquareMixture_convex
#print axioms affine_plus_truncSquare_convex
#print axioms affine_minus_truncSquare_concave
end
end PowerDistance
