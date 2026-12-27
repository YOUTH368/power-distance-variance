/- SPDX-License-Identifier: MIT -/
import RadialMomentTaylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
open MeasureTheory Filter
namespace PowerDistance
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- Actual integrated local Taylor estimate for a normalized radial
density g with mean 1 on a probability space. -/
theorem radial_rpow_integral_taylor (μ : Measure X) [IsProbabilityMeasure μ]
    (q : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ (g : X → ℝ)
      (_hg : Integrable g μ) (_hPow : Integrable (fun x => (g x)^q) μ)
      (_hSq : Integrable (fun x => (g x-1)^2) μ)
      (_hmean : (∫ x, g x ∂μ)=1)
      (_hclose : ∀ᵐ x ∂μ, |g x-1|<δ),
      |(∫ x, (g x)^q ∂μ)-1-(q*(q-1)/2)*(∫ x, (g x-1)^2 ∂μ)| ≤
        ε*(∫ x, (g x-1)^2 ∂μ) := by
  obtain ⟨δ,hδ,hTaylor⟩ := radial_rpow_taylor_two q hε
  refine ⟨δ,hδ,?_⟩
  intro g hg hPow hSq hmean hclose
  let k := q*(q-1)/2
  let R : X → ℝ := fun x => (g x)^q-1-q*(g x-1)-k*(g x-1)^2
  have hconst : Integrable (fun _ : X => (1:ℝ)) μ := integrable_const _
  have hlin : Integrable (fun x => g x-1) μ := hg.sub hconst
  have hR : Integrable R μ :=
    ((hPow.sub hconst).sub (hlin.const_mul q)).sub (hSq.const_mul k)
  have hRint : (∫ x,R x ∂μ)=(∫ x,(g x)^q ∂μ)-1-k*(∫ x,(g x-1)^2 ∂μ) := by
    dsimp only [R]
    rw [integral_sub,integral_const_mul,integral_sub,integral_const_mul,integral_sub,
      integral_sub,integral_const,hmean]
    · simp
    · exact hg
    · exact hconst
    · exact hPow
    · exact hconst
    · exact hPow.sub hconst
    · exact hlin.const_mul _
    · exact (hPow.sub hconst).sub (hlin.const_mul _)
    · exact hSq.const_mul _
  have hh : (∫ x, |R x| ∂μ)≤∫ x, ε*(g x-1)^2 ∂μ := by
    apply integral_mono_ae hR.abs (hSq.const_mul ε)
    filter_upwards [hclose] with x hx
    exact hTaylor (g x) hx
  rw [integral_const_mul] at hh
  have hbound := (abs_integral_le_integral_abs (μ:=μ) (f:=R)).trans hh
  rwa [hRint] at hbound

/-- The squared L¹ norm is at most the squared L² norm under an actual
probability law, with the exact saturation residual. -/
theorem radial_abs_square_residual (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Integrable g μ) (hSq : Integrable (fun x => (g x)^2) μ) :
    let m := ∫ x, |g x| ∂μ
    ∫ x, (|g x|-m)^2 ∂μ = (∫ x,(g x)^2 ∂μ)-m^2 := by
  dsimp only
  let m := ∫ x, |g x| ∂μ
  have h1 : Integrable (fun x => |g x|^2) μ := by
    simpa only [sq_abs] using hSq
  have h2 : Integrable (fun x => (2*m)*|g x|) μ := hg.abs.const_mul _
  have h3 : Integrable (fun _ : X => m^2) μ := integrable_const _
  have he : (fun x => (|g x|-m)^2) =
      (fun x => |g x|^2-(2*m)*|g x|+m^2) := by funext x; ring
  change (∫ x,(|g x|-m)^2 ∂μ)=(∫ x,g x^2 ∂μ)-m^2
  have hsum := integral_add (h1.sub h2) h3
  change (∫ x, |g x|^2-2*m*|g x|+m^2 ∂μ) =
    (∫ x, |g x|^2-2*m*|g x| ∂μ)+(∫ _ : X, m^2 ∂μ) at hsum
  have hsub := integral_sub h1 h2
  change (∫ x, |g x|^2-2*m*|g x| ∂μ) =
    (∫ x, |g x|^2 ∂μ)-(∫ x, 2*m*|g x| ∂μ) at hsub
  rw [he,hsum,hsub,integral_const_mul,integral_const]
  simp only [sq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ x,g x^2 ∂μ)-(2*m)*m+m^2=(∫ x,g x^2 ∂μ)-m^2
  ring

theorem radial_abs_integral_sq_le (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Integrable g μ) (hSq : Integrable (fun x => (g x)^2) μ) :
    (∫ x, |g x| ∂μ)^2 ≤ ∫ x,(g x)^2 ∂μ := by
  have h := radial_abs_square_residual μ g hg hSq
  dsimp only at h
  have hn : 0≤∫ x,(|g x|-(∫ y, |g y| ∂μ))^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith only [h,hn]

#print axioms radial_rpow_integral_taylor
#print axioms radial_abs_square_residual
#print axioms radial_abs_integral_sq_le
end
end PowerDistance
