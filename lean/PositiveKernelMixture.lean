import PowerDistanceEnergyMixture
import Mathlib.MeasureTheory.Integral.Prod
set_option warningAsError true
namespace PowerDistance
open MeasureTheory
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The integrable positive kernel's mixture is genuinely integrable over
the joint measure; this is a Tonelli/Fubini bridge, not an assumed swap. -/
theorem positiveKernel_joint_integrable {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure γ) (lam : Measure β) [SFinite lam]
    (K : β → γ → ℝ)
    (hm : Measurable (fun p : γ×β => K p.2 p.1))
    (hn : ∀ᵐ z ∂ρ, ∀ᵐ t ∂lam, 0 ≤ K t z)
    (hi : ∀ᵐ z ∂ρ, Integrable (fun t => K t z) lam)
    (hmean : Integrable (fun z => ∫ t, K t z ∂lam) ρ) :
    Integrable (fun p : γ×β => K p.2 p.1) (ρ.prod lam) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hi,?_⟩
  apply hmean.congr
  filter_upwards [hn] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [Real.norm_of_nonneg ht]

/-- Actual signed mixture energy after joint integrability has been derived
from its nonnegative slices and aggregate integrability. -/
theorem positiveKernelMixture_energy_nonneg
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lam : Measure β) [SFinite lam] (K : β → α×α → ℝ)
    (hm : Measurable (fun p : (α×α)×β => K p.2 p.1))
    (hn : ∀ z, ∀ᵐ t ∂lam, 0 ≤ K t z)
    (hi : ∀ z, Integrable (fun t => K t z) lam)
    (h1 : Integrable (fun z => ∫ t, K t z ∂lam) (μ.prod μ))
    (h2 : Integrable (fun z => ∫ t, K t z ∂lam) (ν.prod ν))
    (h3 : Integrable (fun z => ∫ t, K t z ∂lam) (μ.prod ν))
    (hs : ∀ᵐ t ∂lam, 0 ≤ signedKernelEnergy μ ν (K t)) :
    0 ≤ signedKernelEnergy μ ν (fun z => ∫ t, K t z ∂lam) := by
  have j (ρ : Measure (α×α)) (h : Integrable (fun z => ∫ t, K t z ∂lam) ρ) :
      Integrable (fun p : (α×α)×β => K p.2 p.1) (ρ.prod lam) :=
    positiveKernel_joint_integrable ρ lam K hm (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall hi) h
  have j1 := j _ h1
  have j2 := j _ h2
  have j3 := j _ h3
  have h := signedEnergy_mixture_nonneg μ ν lam K
    j1.integral_prod_right j2.integral_prod_right j3.integral_prod_right hs
  unfold signedKernelEnergy
  have hEq1 : (∫ z, ∫ t,K t z ∂lam ∂(μ.prod μ)) =
      ∫ t, ∫ z,K t z ∂(μ.prod μ) ∂lam := integral_integral_swap j1
  have hEq2 : (∫ z, ∫ t,K t z ∂lam ∂(ν.prod ν)) =
      ∫ t, ∫ z,K t z ∂(ν.prod ν) ∂lam := integral_integral_swap j2
  have hEq3 : (∫ z, ∫ t,K t z ∂lam ∂(μ.prod ν)) =
      ∫ t, ∫ z,K t z ∂(μ.prod ν) ∂lam := integral_integral_swap j3
  rw [hEq1,hEq2,hEq3]
  exact h

#print axioms positiveKernel_joint_integrable
#print axioms positiveKernelMixture_energy_nonneg
end
end PowerDistance
