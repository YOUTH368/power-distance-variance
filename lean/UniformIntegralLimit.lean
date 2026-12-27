/- SPDX-License-Identifier: MIT -/
import RelativeVolumeMoment
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {X ι:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]

/-- A bounded a.e. uniform difference controls the actual integral directly. -/
theorem integral_abs_difference_le (f g:X→ℝ) (hf:Integrable f μ) (hg:Integrable g μ)
    {ε:ℝ} (_hε:0≤ε) (hclose:∀ᵐ x ∂μ, |f x-g x|≤ε) :
    |(∫ x,f x ∂μ)-(∫ x,g x ∂μ)|≤ε := by
  have hh := integral_mono_ae ((hf.sub hg).abs) (integrable_const ε) hclose
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [←integral_sub hf hg]
  exact (abs_integral_le_integral_abs (μ:=μ) (f:=fun x=>f x-g x)).trans hh

/-- Eventual a.e. uniform convergence of integrable profiles implies actual
convergence of their normalized probability integrals. -/
theorem integral_tendsto_of_ae_uniform_error {l:Filter ι} {f:ι→X→ℝ} {g:X→ℝ}
    (hg:Integrable g μ) (hf:∀ᶠ i in l,Integrable (f i) μ)
    (hconv:∀ ε>0, ∀ᶠ i in l,∀ᵐ x ∂μ,|f i x-g x|≤ε) :
    Tendsto (fun i=>∫ x,f i x ∂μ) l (𝓝 (∫ x,g x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf,hconv (ε/2) (by positivity)] with i hfi hi
  rw [Real.dist_eq]
  exact (integral_abs_difference_le μ (f i) g hfi hg (by positivity) hi).trans_lt (by linarith)

/-- The same conclusion applies to the absolute profile and second moment;
a common a.e. bound is needed only for the limiting profile. -/
theorem uniform_profile_abs_sq_integral_limits
    {l:Filter ι} {f:ι→X→ℝ} {g:X→ℝ} {C:ℝ} (hC:0≤C)
    (hgb:∀ᵐ x ∂μ,|g x|≤C) (hg:Integrable g μ)
    (hg2:Integrable (fun x=>(g x)^2) μ)
    (hf:∀ᶠ i in l,Integrable (f i) μ)
    (hf2:∀ᶠ i in l,Integrable (fun x=>(f i x)^2) μ)
    (hconv:∀ ε>0, ∀ᶠ i in l,∀ᵐ x ∂μ,|f i x-g x|≤ε) :
    Tendsto (fun i=>∫ x,|f i x| ∂μ) l (𝓝 (∫ x,|g x| ∂μ)) ∧
    Tendsto (fun i=>∫ x,(f i x)^2 ∂μ) l (𝓝 (∫ x,(g x)^2 ∂μ)) := by
  constructor
  · apply integral_tendsto_of_ae_uniform_error μ hg.abs (hf.mono fun _ h=>h.abs)
    intro ε hε
    filter_upwards [hconv ε hε] with i hi
    filter_upwards [hi] with x hx
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hx
  · apply integral_tendsto_of_ae_uniform_error μ hg2 hf2
    intro ε hε
    let η := min 1 (ε/(2*C+1))
    have hden : 0<2*C+1 := by linarith
    have hη : 0<η := lt_min zero_lt_one (div_pos hε hden)
    have hη1 : η≤1 := min_le_left _ _
    have hηe : η*(2*C+1)≤ε := (le_div_iff₀ hden).mp (min_le_right _ _)
    filter_upwards [hconv η hη] with i hi
    filter_upwards [hi,hgb] with x hx hbx
    have hfx : |f i x|≤ C+1 := by
      calc
        |f i x| = |(f i x-g x)+g x| := by ring_nf
        _ ≤ |f i x-g x|+|g x| := abs_add_le _ _
        _ ≤ C+1 := by linarith only [hx,hbx,hη1]
    have hadd : |f i x+g x|≤2*C+1 := (abs_add_le _ _).trans (by linarith only [hfx,hbx])
    rw [show (f i x)^2-(g x)^2=(f i x-g x)*(f i x+g x) by ring,abs_mul]
    exact (mul_le_mul hx hadd (abs_nonneg _) hη.le).trans hηe
#print axioms integral_abs_difference_le
#print axioms integral_tendsto_of_ae_uniform_error
#print axioms uniform_profile_abs_sq_integral_limits
end
end PowerDistance
