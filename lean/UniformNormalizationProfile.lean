/- SPDX-License-Identifier: MIT -/
import UniformIntegralLimit
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PowerDistance
variable {X:Type*} [MeasurableSpace X]

/-- Uniform first-order profiles survive division by the true mean,
subtracting the limiting mean. The same pointwise support is retained,
not merely an a.e. version. -/
theorem normalize_uniform_first_order
    (μ:Measure X) [IsProbabilityMeasure μ] (S:Set X)
    (hS:∀ᵐ x∂μ,x∈S) (A:ℝ→X→ℝ) (F:X→ℝ)
    (hF:Integrable F μ) {C:ℝ} (hC:0≤C) (hFb:∀ x∈S, |F x|≤C)
    (hAi:∃ δ>0, ∀ t:ℝ, 0<t → t<δ → Integrable (A t) μ)
    (hA:∀ e>0,∃ δ>0,∀ t:ℝ,0<t→t<δ→∀ x∈S, |(A t x-1)/t-F x|<e)
    {η:ℝ} (hη:0<η) :
    ∃ δ>0,∀ t:ℝ, 0<t → t<δ →
      let m:=∫ x,A t x∂μ
      0<m ∧ ∀ x∈S, |(A t x/m-1)/t-(F x-∫ u,F u∂μ)|<η := by
  obtain ⟨δA,hδA,hAI⟩ := hAi
  let e := min 1 (η/8)
  have he : 0<e := lt_min zero_lt_one (by positivity)
  have he1 : e≤1 := min_le_left _ _
  have heη : e≤η/8 := min_le_right _ _
  obtain ⟨δe,hδe,hE⟩ := hA e he
  let δ := min δA (min δe (min (1/(2*(C+1))) (η/(8*(C+1)*(2*C+1)))))
  have hδ : 0<δ := lt_min hδA (lt_min hδe (lt_min (by positivity) (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  dsimp only
  let raw := fun x:X=>(A t x-1)/t
  let m := ∫ x,A t x∂μ
  let b := ∫ x,F x∂μ
  let c := ∫ x,raw x∂μ
  have hAt := hAI t ht (htd.trans_le (min_le_left _ _))
  have hrawI : Integrable raw μ := (hAt.sub (integrable_const 1)).div_const _
  have hclose (x:X) (hx:x∈S) : |raw x-F x|<e := hE t ht (htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))) x hx
  have hcloseAE : ∀ᵐ x∂μ, |raw x-F x|≤e := hS.mono fun x hx=>(hclose x hx).le
  have hmean : |c-b|≤e := integral_abs_difference_le μ raw F hrawI hF he.le hcloseAE
  have hB : |b|≤C := by
    have h := integral_mono_ae hF.abs (integrable_const C) (hS.mono hFb)
    rw [integral_const,probReal_univ,one_smul] at h
    exact (abs_integral_le_integral_abs (μ:=μ) (f:=F)).trans h
  have hCraw : |c|≤C+1 := by
    calc
      |c|=|(c-b)+b| := by rw [sub_add_cancel]
      _ ≤ |c-b|+|b| := abs_add_le _ _
      _ ≤ C+1 := by linarith only [hmean,hB,he1]
  have hmEq : m-1=t*c := by
    unfold c raw
    rw [integral_div,integral_sub hAt (integrable_const 1),integral_const,probReal_univ,one_smul]
    change m-1=t*((m-1)/t)
    field_simp [ht.ne']
  have hmErr : |m-1|≤t*(C+1) := by rw [hmEq,abs_mul,abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hCraw ht.le
  have ht1 := htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htM : t*(C+1)<1/2 := by
    have h := (lt_div_iff₀ (show 0<2*(C+1) by positivity)).1 ht1
    nlinarith only [h]
  have hm : 1/2<m := by linarith only [(abs_le.mp hmErr).1,htM]
  refine ⟨by linarith,?_⟩
  intro x hx
  have hcenter : |F x-b|≤2*C := (abs_sub _ _).trans (by linarith only [hFb x hx,hB])
  have hte := htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : t*(C+1)*(2*C+1)<η/8 := by
    have h := (lt_div_iff₀ (show 0<8*(C+1)*(2*C+1) by positivity)).1 hte
    nlinarith only [h]
  have hmul : |1-m| *|F x-b| <η/8 := by
    rw [abs_sub_comm]
    calc
      _ ≤ (t*(C+1))*(2*C) := mul_le_mul hmErr hcenter (abs_nonneg _) (by positivity)
      _ ≤ t*(C+1)*(2*C+1) := by nlinarith [mul_nonneg ht.le (show 0≤C+1 by positivity)]
      _ < η/8 := hsmall
  have hId : (A t x/m-1)/t-(F x-b)=((raw x-F x)-(c-b)+(1-m)*(F x-b))/m := by
    have hrawx : A t x-1=t*raw x := by unfold raw; field_simp [ht.ne']
    have hm0 : m≠0 := by linarith
    field_simp [hm0,ht.ne']
    nlinarith only [congrArg (fun z:ℝ=>z) hmEq,hrawx]
  change |(A t x/m-1)/t-(F x-b)|<η
  rw [hId,abs_div,abs_of_pos (show 0<m by linarith)]
  apply (div_lt_iff₀ (show 0<m by linarith)).2
  have htr := abs_add_le ((raw x-F x)-(c-b)) ((1-m)*(F x-b))
  have htr2 := abs_sub (raw x-F x) (c-b)
  rw [abs_mul] at htr
  have hnum : |(raw x-F x)-(c-b)+(1-m)*(F x-b)|<3*η/8 := by
    linarith only [htr,htr2,(hclose x hx).le,hmean,hmul,heη]
  nlinarith only [hnum,hm,hη]

#print axioms normalize_uniform_first_order
end PowerDistance
