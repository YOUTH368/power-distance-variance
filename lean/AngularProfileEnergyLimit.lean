/- SPDX-License-Identifier: MIT -/
import UniformIntegralLimit
import AngularDensityEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual second-order signed angular kernel limit from the uniform
first-order radial density expansion, on the actual angular product law. -/
theorem angularProfileEnergy_limit
    (hd:0<Module.finrank ℝ E) {ι:Type*} {l:Filter ι}
    (t:ι→ℝ) (g:ι→E→ℝ) (f:E→ℝ)
    (hg:∀ᶠ i in l,Measurable (g i)) (hf:Measurable f)
    {C:ℝ} (hC:0≤C) (hfb:∀ᵐ x∂(ballDirectionProb:Measure E), |f x|≤C)
    (hconv:∀ ε>0,∀ᶠ i in l,∀ᵐ x∂(ballDirectionProb:Measure E),|(g i x-1)/t i-f x|≤ε)
    (J:ℝ→ℝ) (hJ:Continuous J) :
    Tendsto (fun i=>(∫ z:E×E,(g i z.1-1)*(g i z.2-1)*J (dist z.1 z.2)
        ∂((ballDirectionProb:Measure E).prod (ballDirectionProb:Measure E)))/(t i)^2) l
      (𝓝 (∫ z:E×E,f z.1*f z.2*J (dist z.1 z.2)
        ∂((ballDirectionProb:Measure E).prod (ballDirectionProb:Measure E)))) := by
  let σ:Measure E:=ballDirectionProb
  let ν:=σ.prod σ
  let w:=fun i x=>(g i x-1)/t i
  let W:=fun i (z:E×E)=>w i z.1*w i z.2*J (dist z.1 z.2)
  let F:=fun z:E×E=>f z.1*f z.2*J (dist z.1 z.2)
  have hσ : ∀ᵐ x∂σ,‖x‖=1 := ballDirectionProb_norm_one hd
  have hBoth : ∀ᵐ z:E×E ∂ν,‖z.1‖=1 ∧ ‖z.2‖=1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ] with z h1 h2
    exact ⟨h1,h2⟩
  have hFB : ∀ᵐ z:E×E ∂ν,|f z.1|≤C ∧ |f z.2|≤C := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hfb,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hfb] with z h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn hJ.continuousOn
  let B:=max D 0
  have hB : 0≤B := le_max_right _ _
  have hJB : ∀ᵐ z:E×E ∂ν,|J (dist z.1 z.2)|≤B := by
    filter_upwards [hBoth] with z hz
    have hD' : dist z.1 z.2≤2 := by rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2,hz.1,hz.2]
    simpa only [Real.norm_eq_abs] using (hD _ ⟨dist_nonneg,hD'⟩).trans (le_max_left _ _)
  have hFI : Integrable F ν := by
    apply Integrable.of_bound ((((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul
      (hJ.measurable.comp continuous_dist.measurable)).aestronglyMeasurable) (C^2*B)
    filter_upwards [hFB,hJB] with z hz hj
    dsimp [F]
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul hz.1 hz.2 (abs_nonneg _) hC) hj (abs_nonneg _) (mul_nonneg hC hC)
  have hW : ∀ᶠ i in l,Integrable (W i) ν := by
    filter_upwards [hg,hconv 1 zero_lt_one] with i hgi hi
    have hwi : Measurable (w i) := (hgi.sub measurable_const).div_const _
    apply Integrable.of_bound ((((hwi.comp measurable_fst).mul (hwi.comp measurable_snd)).mul
      (hJ.measurable.comp continuous_dist.measurable)).aestronglyMeasurable) ((C+1)^2*B)
    filter_upwards [hFB,hJB,
      (Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hi,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hi] with z hz hj h1 h2
    have h1' : |w i z.1|≤C+1 := by
      calc
        _=|(w i z.1-f z.1)+f z.1| := by ring_nf
        _≤|w i z.1-f z.1|+|f z.1| := abs_add_le _ _
        _≤_ := by change |w i z.1-f z.1|≤1 at h1; linarith only [h1,hz.1]
    have h2' : |w i z.2|≤C+1 := by
      calc
        _=|(w i z.2-f z.2)+f z.2| := by ring_nf
        _≤|w i z.2-f z.2|+|f z.2| := abs_add_le _ _
        _≤_ := by change |w i z.2-f z.2|≤1 at h2; linarith only [h2,hz.2]
    change |w i z.1*w i z.2*J (dist z.1 z.2)| ≤ (C+1)^2*B
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul h1' h2' (abs_nonneg _) (by positivity)) hj (abs_nonneg _) (by positivity)
  have hLim : Tendsto (fun i=>∫ z,W i z ∂ν) l (𝓝 (∫ z,F z∂ν)) := by
    apply integral_tendsto_of_ae_uniform_error ν hFI hW
    intro ε hε
    let η:=min 1 (ε/((2*C+1)*(B+1)))
    have hden : 0<(2*C+1)*(B+1) := by positivity
    have hη : 0<η := lt_min zero_lt_one (div_pos hε hden)
    have hη1 : η≤1 := min_le_left _ _
    have hηe : η*((2*C+1)*(B+1))≤ε := (le_div_iff₀ hden).mp (min_le_right _ _)
    filter_upwards [hconv η hη] with i hi
    filter_upwards [hFB,hJB,
      (Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hi,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hi] with z hz hj h1 h2
    change |w i z.1-f z.1|≤η at h1
    change |w i z.2-f z.2|≤η at h2
    have h2' : |w i z.2|≤C+1 := by
      calc
        _=|(w i z.2-f z.2)+f z.2| := by ring_nf
        _≤|w i z.2-f z.2|+|f z.2| := abs_add_le _ _
        _≤_ := by linarith only [h2,hz.2,hη1]
    have hprod : |w i z.1*w i z.2-f z.1*f z.2|≤η*(2*C+1) := by
      rw [show w i z.1*w i z.2-f z.1*f z.2 =
        (w i z.1-f z.1)*w i z.2+f z.1*(w i z.2-f z.2) by ring]
      calc
        _≤|(w i z.1-f z.1)*w i z.2|+|f z.1*(w i z.2-f z.2)| := abs_add_le _ _
        _≤η*(C+1)+C*η := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul h1 h2' (abs_nonneg _) hη.le)
            (mul_le_mul hz.1 h2 (abs_nonneg _) hC)
        _=_ := by ring
    dsimp only [W,F]
    rw [←sub_mul,abs_mul]
    have hMul := mul_le_mul hprod hj (abs_nonneg _) (by positivity : 0≤η*(2*C+1))
    exact hMul.trans (by
      have hnon : 0≤η*(2*C+1) := by positivity
      have h := mul_le_mul_of_nonneg_left (show B≤B+1 by linarith) hnon
      rw [mul_assoc] at h
      exact (by nlinarith only [h,hηe]))
  apply hLim.congr'
  filter_upwards [] with i
  have hEq (z:E×E) : W i z=((g i z.1-1)*(g i z.2-1)*J (dist z.1 z.2))/(t i)^2 := by
    dsimp only [W,w]
    rw [div_mul_div_comm,←pow_two,div_mul_eq_mul_div]
  simp_rw [hEq,integral_div]
  rfl
#print axioms angularProfileEnergy_limit
end
end PowerDistance
