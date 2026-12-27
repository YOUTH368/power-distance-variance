import MixedInverseEnergy
import ShiftedProductScalar
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftedMixedProductKernel (a b α β : ℝ) (z : E×E) : ℝ :=
  shiftedIncrement a α (squareDistance E z)*shiftedIncrement b β (squareDistance E z)

def shiftedFTCProductKernel (a b α β : ℝ) (p : ℝ×ℝ) (z : E×E) : ℝ :=
  (squareDistance E z)^2*shiftedFTCIntegrand a α (squareDistance E z) p.1*
    shiftedFTCIntegrand b β (squareDistance E z) p.2

theorem shiftedMixedProduct_integrable (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    {a b α β : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hα0 : 0≤α) (hβ0 : 0≤β) (hα1 : α≤1) (hβ1 : β≤1)
    (h2 : Integrable (squareDistance E) ρ)
    (h4 : Integrable (fun z => (squareDistance E z)^2) ρ) :
    Integrable (shiftedMixedProductKernel E a b α β) ρ := by
  have hp : Integrable (fun z => (1+a)*(1+b)+(2+a+b)*squareDistance E z+(squareDistance E z)^2) ρ :=
    ((integrable_const ((1+a)*(1+b))).add (h2.const_mul (2+a+b))).add h4
  apply hp.mono'
  · have hm : Measurable (shiftedMixedProductKernel E a b α β) := by
      unfold shiftedMixedProductKernel shiftedIncrement squareDistance
      exact (((measurable_realRpow_const α).comp (by fun_prop)).sub measurable_const).mul
        (((measurable_realRpow_const β).comp (by fun_prop)).sub measurable_const)
    exact hm.aestronglyMeasurable
  · filter_upwards [] with z
    have hD : 0 ≤ squareDistance E z := sq_nonneg _
    have h1 := shiftedIncrement_nonneg_bound ha hD hα0 hα1
    have h2 := shiftedIncrement_nonneg_bound hb hD hβ0 hβ1
    unfold shiftedMixedProductKernel
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    have h := mul_le_mul h1.2 h2.2 h2.1 (show 0≤1+a+squareDistance E z by linarith)
    nlinarith only [h]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedFTCProduct_point {a b α β : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hα : 0<α) (hβ : 0<β) (hα1 : α≤1) (hβ1 : β≤1) (z:E×E) :
    Integrable (fun p => shiftedFTCProductKernel E a b α β p z)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) ∧
    shiftedMixedProductKernel E a b α β z =
      (∫ p, shiftedFTCProductKernel E a b α β p z
        ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))))*(α*β) := by
  have h := shiftedFTC_product ha hb hα hβ hα1 hβ1 (sq_nonneg (dist z.1 z.2))
  refine ⟨h.1,?_⟩
  unfold shiftedMixedProductKernel shiftedFTCProductKernel squareDistance
  rw [mul_comm _ (α*β)]
  exact h.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedFTCProduct_factor {a b α β : ℝ} (ha : 0≤a) (hb : 0≤b)
    {p : ℝ×ℝ} (hp1 : 0<p.1) (hp2 : 0<p.2) :
    shiftedFTCProductKernel E a b α β p =
      (fun z => mixedInversePairKernel E (1-α) (1-β) (a/p.1) (b/p.2) z*
        (p.1^(α-1)*p.2^(β-1))) := by
  funext z
  let D := squareDistance E z
  have hD : 0≤D := sq_nonneg _
  unfold shiftedFTCProductKernel shiftedFTCIntegrand mixedInversePairKernel
  change D^2*(a+D*p.1)^(α-1)*(b+D*p.2)^(β-1)=
    D^2*(D+a/p.1)^(-(1-α))*(D+b/p.2)^(-(1-β))*(p.1^(α-1)*p.2^(β-1))
  rw [show a+D*p.1=p.1*(D+a/p.1) by field_simp [hp1.ne'];ring,
    show b+D*p.2=p.2*(D+b/p.2) by field_simp [hp2.ne'];ring,
    Real.mul_rpow hp1.le (add_nonneg hD (div_nonneg ha hp1.le)),
    Real.mul_rpow hp2.le (add_nonneg hD (div_nonneg hb hp2.le)),
    show -(1-α)=α-1 by ring,show -(1-β)=β-1 by ring]
  ring

/-- Actual signed energy sign for a product of two shifted power increments
F(r)=(a+r²)^α−a^α, G(r)=(b+r²)^β−b^β, α,β∈[1/2,1].
All positive scalar mixture identities, slice and aggregate integrability,
and product-measure Fubini are proved. The remaining input is exactly
zero squared-distance energy and nonnegative fourth-distance energy,
plus the squared/fourth moments of each of the three pair laws. -/
theorem shiftedMixedProduct_energy_nonneg
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b α β : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hα : 1/2≤α) (hβ : 1/2≤β) (hα1 : α≤1) (hβ1 : β≤1)
    (h2μ : Integrable (squareDistance E) (μ.prod μ))
    (h2ν : Integrable (squareDistance E) (ν.prod ν))
    (h2c : Integrable (squareDistance E) (μ.prod ν))
    (h4μ : Integrable (fun z => (squareDistance E z)^2) (μ.prod μ))
    (h4ν : Integrable (fun z => (squareDistance E z)^2) (ν.prod ν))
    (h4c : Integrable (fun z => (squareDistance E z)^2) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (squareDistance E)=0)
    (hquartic : 0 ≤ signedKernelEnergy μ ν (fun z => (squareDistance E z)^2)) :
    0 ≤ signedKernelEnergy μ ν (shiftedMixedProductKernel E a b α β) := by
  have hα' : 0<α := by linarith
  have hβ' : 0<β := by linarith
  have hαβ : 0<α*β := mul_pos hα' hβ'
  let m := volume.restrict (Ioc (0:ℝ) 1)
  let lam := m.prod m
  let K := shiftedFTCProductKernel E a b α β
  have hm : Measurable (fun p : (E×E)×(ℝ×ℝ) => K p.2 p.1) := by
    dsimp [K,shiftedFTCProductKernel,squareDistance,shiftedFTCIntegrand]
    apply Measurable.mul
    · exact (by fun_prop : Measurable (fun p : (E×E)×(ℝ×ℝ) => (dist p.1.1 p.1.2^2)^2)).mul
        ((measurable_realRpow_const (α-1)).comp (by fun_prop))
    · exact (measurable_realRpow_const (β-1)).comp (by fun_prop)
  have hevent : ∀ᵐ p : ℝ×ℝ ∂lam, p.1∈Ioc 0 1 ∧ p.2∈Ioc 0 1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=m) (ν:=m)).tendsto_ae.eventually
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc),
      (Measure.quasiMeasurePreserving_snd (μ:=m) (ν:=m)).tendsto_ae.eventually
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc)] with p h1 h2
    exact ⟨h1,h2⟩
  have hn : ∀ z, ∀ᵐ p ∂lam, 0 ≤ K p z := by
    intro z
    filter_upwards [hevent] with p hp
    dsimp [K,shiftedFTCProductKernel,shiftedFTCIntegrand]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (add_nonneg ha (mul_nonneg (sq_nonneg _) hp.1.1.le)) _))
      (Real.rpow_nonneg (add_nonneg hb (mul_nonneg (sq_nonneg _) hp.2.1.le)) _)
  have hI : ∀ z, Integrable (fun p => K p z) lam := fun z =>
    (shiftedFTCProduct_point E ha hb hα' hβ' hα1 hβ1 z).1
  have heq : shiftedMixedProductKernel E a b α β =
      (fun z => (∫ p,K p z ∂lam)*(α*β)) :=
    funext fun z => (shiftedFTCProduct_point E ha hb hα' hβ' hα1 hβ1 z).2
  have hEq : (fun z => ∫ p,K p z ∂lam) =
      (fun z => shiftedMixedProductKernel E a b α β z/(α*β)) := by
    funext z
    apply (eq_div_iff hαβ.ne').mpr
    exact (congrFun heq z).symm
  have h1 := (shiftedMixedProduct_integrable E (μ.prod μ) ha hb hα'.le hβ'.le hα1 hβ1 h2μ h4μ).div_const (α*β)
  have h2 := (shiftedMixedProduct_integrable E (ν.prod ν) ha hb hα'.le hβ'.le hα1 hβ1 h2ν h4ν).div_const (α*β)
  have h3 := (shiftedMixedProduct_integrable E (μ.prod ν) ha hb hα'.le hβ'.le hα1 hβ1 h2c h4c).div_const (α*β)
  rw [←hEq] at h1 h2 h3
  have hs : ∀ᵐ p ∂lam, 0 ≤ signedKernelEnergy μ ν (K p) := by
    filter_upwards [hevent] with p hp
    have h := mixedInversePair_energy_nonneg E μ ν
      (A:=1-α) (B:=1-β) (c:=a/p.1) (d:=b/p.2)
      (by linarith) (by linarith) (by linarith) (div_nonneg ha hp.1.1.le)
      (div_nonneg hb hp.2.1.le) h2μ h2ν h2c h4μ h4ν h4c hzero hquartic
    change 0 ≤ signedKernelEnergy μ ν (shiftedFTCProductKernel E a b α β p)
    rw [shiftedFTCProduct_factor E ha hb hp.1.1 hp.2.1,signedEnergy_mul_const]
    exact mul_nonneg h (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
      (Real.rpow_nonneg hp.2.1.le _))
  have h := positiveKernelMixture_energy_nonneg μ ν lam K hm hn hI h1 h2 h3 hs
  rw [heq,signedEnergy_mul_const]
  exact mul_nonneg h hαβ.le

#print axioms shiftedMixedProduct_integrable
#print axioms shiftedFTCProduct_point
#print axioms shiftedFTCProduct_factor
#print axioms shiftedMixedProduct_energy_nonneg
end
end PowerDistance
