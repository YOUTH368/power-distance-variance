/- SPDX-License-Identifier: MIT -/
import SharpSaturationCorrectionLimit
import RelativeVolumeMoment
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {X ι:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]

/-- Saturating the geometric radial moment lower law forces the normalized
radial signed profile to have asymptotically constant absolute amplitude.
This is an actual probability-integral identity and limit, not a formal
expansion with a missing Taylor error premise. -/
theorem relativeVolume_radialAmplitude_saturation
    (d:ℝ) (hd:0<d) {l:Filter ι} (g:ι→X→ℝ)
    (hg:∀ᶠ i in l,Integrable (g i) μ ∧
      Integrable (fun x=>(g i x)^(1+2/d)) μ ∧
      Integrable (fun x=>(g i x-1)^2) μ ∧ (∫ x,g i x∂μ)=1)
    (hclose:∀ ρ>0,∀ᶠ i in l,∀ᵐ x∂μ,|g i x-1|<ρ)
    (hpos:∀ᶠ i in l,0<(∫ x,|g i x-1|∂μ)/2)
    (hG:Tendsto (fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)/
      ((∫ x,|g i x-1|∂μ)/2)^2) l (𝓝 (4/d))) :
    Tendsto (fun i=>∫ x,(|(g i x-1)/(∫ y,|g i y-1|∂μ)|-1)^2∂μ) l (𝓝 0) := by
  let δ := fun i=>(∫ x,|g i x-1|∂μ)/2
  let Q := fun i=>∫ x,(g i x-1)^2∂μ
  let A := fun i=>Q i/(δ i)^2
  let G := fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)/(δ i)^2
  have hMin : ∀ ε>0,∀ᶠ i in l,4-ε≤A i := by
    intro ε hε
    filter_upwards [hg,hpos] with i hi hp
    have hI := hi.1.sub (integrable_const 1)
    have h := radial_abs_integral_sq_le μ (fun x=>g i x-1) hI hi.2.2.1
    change (∫ x,|g i x-1|∂μ)^2≤Q i at h
    have he : (∫ x,|g i x-1|∂μ)^2=4*(δ i)^2 := by dsimp [δ];ring
    rw [he] at h
    exact (by linarith : 4-ε≤4).trans ((le_div_iff₀ (sq_pos_of_pos hp)).mpr h)
  have hLower : ∀ ε>0,∀ᶠ i in l,(1/d-ε)*A i≤G i := by
    intro ε hε
    let τ:=min ε (1/d)
    have hτ : 0<τ := lt_min hε (by positivity)
    have hτe : τ≤ε := min_le_left _ _
    have hτd : τ≤1/d := min_le_right _ _
    obtain ⟨ρ,hρ,hTaylor⟩ := relativeVolume_radialMoment_lower μ d hd hτ hτd
    filter_upwards [hg,hpos,hclose ρ hρ] with i hi hp hcl
    have h := (hTaylor (g i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hcl).1
    change |(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)-Q i/d|≤τ*Q i at h
    have hQ0 : 0≤Q i := integral_nonneg (fun _=>sq_nonneg _)
    have hq : (1/d-ε)*Q i≤(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1) := by
      have h1 := (abs_le.mp h).1
      have h2 := mul_le_mul_of_nonneg_right hτe hQ0
      calc
        (1/d-ε)*Q i=Q i/d-ε*Q i := by ring
        _≤_ := by linarith only [h1,h2]
    exact (by simpa only [A,G,mul_div_assoc] using div_le_div_of_nonneg_right hq (sq_nonneg (δ i)))
  have hG' : Tendsto G l (𝓝 ((1/d)*4)) := by
    change Tendsto G l (𝓝 (4/d)) at hG
    rwa [show (1/d)*4=4/d by ring]
  have hA := sharpSaturation_moment_limit (show 0<1/d by positivity) (by norm_num : (0:ℝ)≤4) hMin hLower hG'
  have hR : Tendsto (fun i=>A i/4-1) l (𝓝 0) := by
    have h := (hA.div_const 4).sub_const 1
    simpa only [show (4:ℝ)/4-1=0 by norm_num] using h
  apply hR.congr'
  filter_upwards [hg,hpos] with i hi hp
  let v := ∫ x,|g i x-1|∂μ
  let f := fun x=>(g i x-1)/v
  have hv : 0<v := by change 0<v/2 at hp;linarith
  have hfI : Integrable f μ := (hi.1.sub (integrable_const _)).div_const _
  have hf2 : Integrable (fun x=>(f x)^2) μ := by
    simpa only [f,div_pow] using hi.2.2.1.div_const (v^2)
  have hAbs : (∫ x,|f x|∂μ)=1 := by
    dsimp only [f]
    simp only [abs_div,abs_of_pos hv,integral_div]
    exact div_self hv.ne'
  have hSq : (∫ x,(f x)^2∂μ)=A i/4 := by
    dsimp only [f,A,Q,δ]
    simp only [div_pow,integral_div]
    change Q i/v^2=Q i/(v^2/2^2)/4
    field_simp [hv.ne']
    norm_num
  have hJ (x:X) : (|f x|-1)^2=(f x)^2-2*|f x|+1 := by
    rw [←sq_abs (f x)]
    ring
  change A i/4-1=∫ x,(|f x|-1)^2∂μ
  simp_rw [hJ]
  have hIntA := integral_add (hf2.sub (hfI.abs.const_mul 2)) (integrable_const (μ:=μ) (1:ℝ))
  have hIntB := integral_sub hf2 (hfI.abs.const_mul 2)
  simp only [Pi.sub_apply] at hIntA hIntB
  rw [hIntA,hIntB,integral_const_mul,hAbs,hSq,integral_const,probReal_univ,one_smul]
  ring
#print axioms relativeVolume_radialAmplitude_saturation
end
end PowerDistance
