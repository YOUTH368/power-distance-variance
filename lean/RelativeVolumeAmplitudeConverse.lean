/- SPDX-License-Identifier: MIT -/
import RelativeVolumeAmplitudeSaturation
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {X ι:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]

/-- Conversely constant absolute normalized radial amplitude yields
sharp geometric radial moment saturation. -/
theorem relativeVolume_radialAmplitude_converse
    (d:ℝ) (hd:0<d) {l:Filter ι} (g:ι→X→ℝ)
    (hg:∀ᶠ i in l,Integrable (g i) μ ∧
      Integrable (fun x=>(g i x)^(1+2/d)) μ ∧
      Integrable (fun x=>(g i x-1)^2) μ ∧ (∫ x,g i x∂μ)=1)
    (hclose:∀ ρ>0,∀ᶠ i in l,∀ᵐ x∂μ,|g i x-1|<ρ)
    (hpos:∀ᶠ i in l,0<(∫ x,|g i x-1|∂μ)/2)
    (hamp:Tendsto (fun i=>∫ x,(|(g i x-1)/(∫ y,|g i y-1|∂μ)|-1)^2∂μ) l (𝓝 0)) :
    Tendsto (fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)/
      ((∫ x,|g i x-1|∂μ)/2)^2) l (𝓝 (4/d)) := by
  let δ := fun i=>(∫ x,|g i x-1|∂μ)/2
  let Q := fun i=>∫ x,(g i x-1)^2∂μ
  let A := fun i=>Q i/(δ i)^2
  let G := fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)/(δ i)^2
  have hR : Tendsto (fun i=>A i/4-1) l (𝓝 0) := by
    apply hamp.congr'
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
    change (∫ x,(|f x|-1)^2∂μ)=A i/4-1
    simp_rw [hJ]
    have hIntA := integral_add (hf2.sub (hfI.abs.const_mul 2)) (integrable_const (μ:=μ) (1:ℝ))
    have hIntB := integral_sub hf2 (hfI.abs.const_mul 2)
    simp only [Pi.sub_apply] at hIntA hIntB
    rw [hIntA,hIntB,integral_const_mul,hAbs,hSq,integral_const,probReal_univ,one_smul]
    ring
  have hA : Tendsto A l (𝓝 4) := by
    have h := (hR.add_const 1).const_mul 4
    have hf : (fun i=>4*(A i/4-1+1))=A := by funext i; ring
    rw [hf] at h
    norm_num at h
    exact h
  have hR0 : Tendsto (fun i=>G i - (1/d)*A i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let τ:=min (ε/10) (1/d)
    have hτ : 0<τ := lt_min (by positivity) (by positivity)
    obtain ⟨ρ,hρ,hTaylor⟩ := relativeVolume_radialMoment_lower μ d hd hτ (min_le_right _ _)
    have hAb : ∀ᶠ i in l,A i<5 := hA.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hg,hpos,hclose ρ hρ,hAb] with i hi hp hcl hb
    have h := (hTaylor (g i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hcl).1
    change |(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂μ)-1)-Q i/d|≤τ*Q i at h
    have hq := div_le_div_of_nonneg_right h (sq_nonneg (δ i))
    have hc : |G i-(1/d)*A i|≤τ*A i := by
      dsimp only [G,A]
      rw [←mul_div_assoc,←sub_div,abs_div,abs_of_nonneg (sq_nonneg (δ i)),←mul_div_assoc]
      rw [show (1/d)*Q i=Q i/d by ring]
      exact hq
    rw [Real.dist_eq,sub_zero]
    have hτe : τ≤ε/10 := min_le_left _ _
    have he : τ*A i < ε := calc
      τ*A i < τ*5 := mul_lt_mul_of_pos_left hb hτ
      _ ≤ ε/10*5 := mul_le_mul_of_nonneg_right hτe (by norm_num)
      _ < ε := by linarith
    exact hc.trans_lt he
  have h := hR0.add (hA.const_mul (1/d))
  change Tendsto G l (𝓝 (4/d))
  have hfun : (fun i=>G i - (1/d)*A i + (1/d)*A i)=G := by funext i; ring
  rw [hfun,show (0:ℝ)+1/d*4=4/d by ring] at h
  exact h
#print axioms relativeVolume_radialAmplitude_converse
end
end PowerDistance
