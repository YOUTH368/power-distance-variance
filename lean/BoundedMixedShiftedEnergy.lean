import ShiftedMixedProductEnergy
import BoundedShiftedKernelSigns
import ActualLocalCovariance
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Genuine bounded centered shifted mixed-product signed energy: the moment
and cancellation premises have been eliminated by the bounded-law and quartic
energy theorems. Here p and q are the actual distance-power exponents. -/
theorem boundedCentered_shiftedMixedProduct_nonneg (hd : 2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a b p q : ℝ} (hr : 0≤r) (ht : 0≤t)
    (ha : 0≤a) (hb : 0≤b) (hp0 : 1≤p) (hp1 : p≤2) (hq0 : 1≤q) (hq1 : q≤2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hcμ : (∫ x:E,x ∂μ)=0) (hcν : (∫ x:E,x ∂ν)=0) :
    0 ≤ signedKernelEnergy μ ν
      (fun z : E×E => ((a+dist z.1 z.2^2)^(p/2)-a^(p/2))*
        ((b+dist z.1 z.2^2)^(q/2)-b^(q/2))) := by
  have h2 (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {R T : ℝ}
      (hR : 0≤R) (hT : 0≤T) (hα : ∀ᵐ x ∂α, ‖x‖≤R) (hβ : ∀ᵐ x ∂β, ‖x‖≤T) :
      Integrable (squareDistance E) (α.prod β) := by
    change Integrable (fun z:E×E => dist z.1 z.2^2) (α.prod β)
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using
      boundedLaws_pairPower_integrable α β hR hT (show (0:ℝ)≤2 by norm_num) hα hβ
  have h4 (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {R T : ℝ}
      (hR : 0≤R) (hT : 0≤T) (hα : ∀ᵐ x ∂α, ‖x‖≤R) (hβ : ∀ᵐ x ∂β, ‖x‖≤T) :
      Integrable (fun z:E×E => (squareDistance E z)^2) (α.prod β) := by
    simpa only [squareDistance,←pow_mul,show (2:ℕ)*2=4 by norm_num,
      show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using
      boundedLaws_pairPower_integrable α β hR hT (show (0:ℝ)≤4 by norm_num) hα hβ
  have hz : signedKernelEnergy μ ν (squareDistance E)=0 :=
    boundedCentered_squared_signedEnergy_zero hd μ ν hr ht hμ hν hcμ hcν
  have hq := (boundedCenteredPowerEnergySigns_actual hd (p:=2) (by norm_num) le_rfl
    μ ν r t hr ht hμ hν hcμ hcν).2
  change 0 ≤ signedKernelEnergy μ ν (fun z:E×E => dist z.1 z.2^((2:ℝ)*2)) at hq
  have hquartic : 0 ≤ signedKernelEnergy μ ν (fun z:E×E => (squareDistance E z)^2) := by
    simpa only [squareDistance,←pow_mul,show (2:ℕ)*2=4 by norm_num,
      show (2:ℝ)*2=4 by norm_num,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using hq
  change 0 ≤ signedKernelEnergy μ ν (shiftedMixedProductKernel E a b (p/2) (q/2))
  exact shiftedMixedProduct_energy_nonneg E μ ν ha hb (by linarith) (by linarith)
    (by linarith) (by linarith) (h2 μ μ hr hr hμ hμ) (h2 ν ν ht ht hν hν)
    (h2 μ ν hr ht hμ hν) (h4 μ μ hr hr hμ hμ) (h4 ν ν ht ht hν hν) (h4 μ ν hr ht hμ hν)
    hz hquartic

/-- The actual signed-observable energy comparator now has all three analytic
energy signs for bounded centered probability laws and unequal shifts. -/
theorem boundedCentered_shiftedPair_energySigns (hd : 2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a b p q : ℝ} (hr : 0≤r) (ht : 0≤t)
    (ha : 0≤a) (hb : 0≤b) (hp0 : 1≤p) (hp1 : p≤2) (hq0 : 1≤q) (hq1 : q≤2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hcμ : (∫ x:E,x ∂μ)=0) (hcν : (∫ x:E,x ∂ν)=0) :
    let F := fun d:ℝ => (a+d^2)^(p/2)-a^(p/2)
    let G := fun d:ℝ => (b+d^2)^(q/2)-b^(q/2)
    pairObservableEnergy μ ν F ≤ 0 ∧
      pairObservableEnergy μ ν G ≤ 0 ∧
      0 ≤ pairObservableEnergy μ ν (fun d => F d*G d) := by
  exact ⟨boundedCentered_shiftedObservable_nonpos hd μ ν hr ht ha hp0 hp1 hμ hν hcμ hcν,
    boundedCentered_shiftedObservable_nonpos hd μ ν hr ht hb hq0 hq1 hμ hν hcμ hcν,
    boundedCentered_shiftedMixedProduct_nonneg hd μ ν hr ht ha hb hp0 hp1 hq0 hq1 hμ hν hcμ hcν⟩

#print axioms boundedCentered_shiftedMixedProduct_nonneg
#print axioms boundedCentered_shiftedPair_energySigns
end
end PowerDistance
