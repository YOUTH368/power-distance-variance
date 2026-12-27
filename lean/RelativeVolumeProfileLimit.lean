/- SPDX-License-Identifier: MIT -/
import UniformIntegralLimit
import ActualSharpWitnessTransfer
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {X ι:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]

/-- Actual mean-one radial density limit at second order, under a.e. uniform
first-order convergence. Both normalized relative-volume mismatch and the
quadratic moment deficit are identified at their natural scales. -/
theorem relativeVolume_radialProfile_limit
    (d:ℝ) (hd:0<d) {l:Filter ι} (t:ι→ℝ) (g:ι→X→ℝ) (f:X→ℝ)
    (ht:Tendsto t l (𝓝 0)) (htp:∀ᶠ i in l,0<t i)
    {C:ℝ} (hC:0≤C) (hfb:∀ᵐ x ∂μ,|f x|≤C)
    (hf:Integrable f μ) (hf2:Integrable (fun x=>(f x)^2) μ)
    (hg:∀ᶠ i in l,Integrable (g i) μ ∧
      Integrable (fun x=>(g i x)^(1+2/d)) μ ∧
      Integrable (fun x=>(g i x-1)^2) μ ∧ (∫ x,g i x ∂μ)=1)
    (hconv:∀ ε>0,∀ᶠ i in l,∀ᵐ x ∂μ,|(g i x-1)/t i-f x|≤ε) :
    Tendsto (fun i=>((∫ x,|g i x-1| ∂μ)/2)/t i) l
      (𝓝 ((∫ x,|f x| ∂μ)/2)) ∧
    Tendsto (fun i=>((d/(d+2))*((∫ x,(g i x)^(1+2/d) ∂μ)-1))/(t i)^2) l
      (𝓝 ((∫ x,(f x)^2 ∂μ)/d)) := by
  let w := fun i x=>(g i x-1)/t i
  let A := fun i=>∫ x,(g i x-1)^2 ∂μ
  let G := fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d) ∂μ)-1)
  have hw : ∀ᶠ i in l,Integrable (w i) μ := by
    filter_upwards [hg] with i hi
    exact (hi.1.sub (integrable_const _)).div_const _
  have hw2 : ∀ᶠ i in l,Integrable (fun x=>(w i x)^2) μ := by
    filter_upwards [hg] with i hi
    simpa only [w,div_pow] using hi.2.2.1.div_const ((t i)^2)
  obtain ⟨hAbs,hSq⟩ := uniform_profile_abs_sq_integral_limits μ hC hfb hf hf2 hw hw2 hconv
  have hAs : Tendsto (fun i=>A i/(t i)^2) l (𝓝 (∫ x,(f x)^2 ∂μ)) := by
    apply hSq.congr'
    filter_upwards [] with i
    dsimp only [w,A]
    simp only [div_pow,integral_div]
  have hAbs' : Tendsto (fun i=>((∫ x,|g i x-1| ∂μ)/2)/t i) l
      (𝓝 ((∫ x,|f x| ∂μ)/2)) := by
    apply (hAbs.div_const 2).congr'
    filter_upwards [htp] with i hi
    dsimp only [w]
    simp only [abs_div,abs_of_pos hi,integral_div]
    ring
  have hClose : ∀ ρ>0,∀ᶠ i in l,∀ᵐ x ∂μ,|g i x-1|<ρ := by
    intro ρ hρ
    have hρ' : 0<ρ/(C+1) := div_pos hρ (by linarith)
    have hsmall := ht.eventually (Iio_mem_nhds hρ')
    filter_upwards [hsmall,htp,hconv 1 zero_lt_one] with i hti hp hi
    have hte := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hti
    filter_upwards [hi,hfb] with x hx hfx
    have hbound : |w i x|≤C+1 := by
      calc
        |w i x|=|(w i x-f x)+f x| := by ring_nf
        _≤|w i x-f x|+|f x| := abs_add_le _ _
        _≤C+1 := by change |w i x-f x|≤1 at hx; linarith only [hx,hfx]
    have he : g i x-1=t i * w i x := by dsimp [w]; field_simp [hp.ne']
    rw [he,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hbound hp.le).trans_lt hte
  have hR : ∀ ε>0,∀ᶠ i in l,|G i-(1/d)*A i|≤ε*A i := by
    intro ε hε
    let τ := min ε (1/d)
    have hτ : 0<τ := lt_min hε (by positivity)
    have hτd : τ≤1/d := min_le_right _ _
    have hτε : τ≤ε := min_le_left _ _
    obtain ⟨ρ,hρ,hB⟩ := relativeVolume_radialMoment_lower μ d hd hτ hτd
    filter_upwards [hg,hClose ρ hρ] with i hi hcl
    have hB' := (hB (g i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hcl).1
    change |G i-A i/d|≤τ*A i at hB'
    have hAi : 0≤A i := integral_nonneg (fun _=>sq_nonneg _)
    have he : (1/d)*A i=A i/d := by ring
    rw [he]
    exact hB'.trans (mul_le_mul_of_nonneg_right hτε hAi)
  have hwPos : ∀ᶠ i in l,0<(t i)^2 := htp.mono fun _ hp=>sq_pos_of_pos hp
  have hZero : Tendsto (fun i=>(0:ℝ)/(t i)^2) l (𝓝 0) := by simpa only [zero_div] using (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ι=>(0:ℝ)) l (𝓝 0))
  have hh := sharpWitness_quotient_transfer (k:=1/d) (D:=G) (G:=A) (E':=fun _=>0)
    (w:=fun i=>(t i)^2) hwPos hAs hZero (by simpa only [add_zero] using hR)
  have hlim : (1/d)*(∫ x,(f x)^2 ∂μ)=(∫ x,(f x)^2 ∂μ)/d := by ring
  rw [hlim] at hh
  exact ⟨hAbs',hh⟩
#print axioms relativeVolume_radialProfile_limit
end
end PowerDistance
