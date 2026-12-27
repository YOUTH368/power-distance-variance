/- SPDX-License-Identifier: MIT -/
import RadialMomentIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
open MeasureTheory
namespace PowerDistance
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- The exact volume-radial normalization cancels the second derivative
factor in every positive real dimension parameter. -/
theorem relativeVolume_taylor_coefficient (d : ℝ) (hd : 0<d) :
    (d/(d+2))*((1+2/d)*((1+2/d)-1)/2)=1/d := by
  field_simp [ne_of_gt hd,show d+2≠0 by linarith]
  ring

/-- Sharp local moment lower bound at the radial-density level.
If g is the volume-normalized radial power on the sphere, then G is
the centered second-moment deficit and δ is the centered one-sided
relative volume mismatch. Here only those explicit probability-law
conditions, not the geometric radial identification, are asserted. -/
theorem relativeVolume_radialMoment_lower (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℝ) (hd : 0<d) {ε : ℝ} (hε : 0<ε) (hεd : ε≤1/d) :
    ∃ ρ>0, ∀ (g : X → ℝ)
      (_hg : Integrable g μ)
      (_hPow : Integrable (fun x => (g x)^(1+2/d)) μ)
      (_hSq : Integrable (fun x => (g x-1)^2) μ)
      (_hmean : (∫ x,g x ∂μ)=1)
      (_hclose : ∀ᵐ x ∂μ, |g x-1|<ρ),
      let D := ∫ x,(g x-1)^2 ∂μ
      let δ := (∫ x, |g x-1| ∂μ)/2
      let G := (d/(d+2))*((∫ x,(g x)^(1+2/d) ∂μ)-1)
      |G-D/d|≤ε*D ∧ (4/d-4*ε)*δ^2≤G := by
  let q : ℝ := 1+2/d
  let c : ℝ := d/(d+2)
  have hc : 0≤c := by dsimp [c]; positivity
  have hc1 : c≤1 := by
    dsimp [c]
    exact (div_le_iff₀ (by positivity : 0<d+2)).2 (by linarith)
  obtain ⟨ρ,hρ,hTaylor⟩ := radial_rpow_integral_taylor μ q hε
  refine ⟨ρ,hρ,?_⟩
  intro g hg hPow hSq hmean hclose
  dsimp only
  let D := ∫ x,(g x-1)^2 ∂μ
  let L := ∫ x, |g x-1| ∂μ
  let A := ∫ x,(g x)^q ∂μ
  let G := c*(A-1)
  have hD : 0≤D := integral_nonneg (fun _ => sq_nonneg _)
  have hεD : 0≤ε*D := mul_nonneg hε.le hD
  have hT := hTaylor g hg hPow hSq hmean hclose
  change |A-1-(q*(q-1)/2)*D|≤ε*D at hT
  have hk : c*(q*(q-1)/2)=1/d := by
    exact relativeVolume_taylor_coefficient d hd
  have hprod : |c*(A-1-(q*(q-1)/2)*D)|≤ε*D := by
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hT hc).trans
      (by simpa using (mul_le_mul_of_nonneg_right hc1 hεD))
  have hEq : c*(A-1-(q*(q-1)/2)*D)=G-D/d := by
    rw [mul_sub,←mul_assoc,hk]
    dsimp only [G]
    ring
  have hbound : |G-D/d|≤ε*D := by rwa [hEq] at hprod
  have hlow : (1/d-ε)*D≤G := by
    have hh := (abs_le.mp hbound).1
    calc
      _ = D/d-ε*D := by ring
      _ ≤ G := by linarith only [hh]
  have hlin : Integrable (fun x => g x-1) μ := hg.sub (integrable_const _)
  have hL : L^2≤D := radial_abs_integral_sq_le μ (fun x => g x-1) hlin hSq
  have hnon : 0≤1/d-ε := sub_nonneg.mpr hεd
  have hmul := mul_le_mul_of_nonneg_left hL hnon
  change |G-D/d|≤ε*D ∧ (4/d-4*ε)*(L/2)^2≤G
  refine ⟨hbound,?_⟩
  have he : (4/d-4*ε)*(L/2)^2=(1/d-ε)*L^2 := by ring
  rw [he]
  exact hmul.trans hlow

#print axioms relativeVolume_taylor_coefficient
#print axioms relativeVolume_radialMoment_lower
end
end PowerDistance
