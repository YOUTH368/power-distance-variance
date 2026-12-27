/- SPDX-License-Identifier: MIT -/
import WeakShiftedEnergy
import CovarianceLocalTransfer
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rigidity for the combined normalized correction at a weak limiting pair.
The three signs are assumed along the sequence, generally supplied by the
centered original distributions and exact positive mismatch normalization.
If either low exponent is genuinely below two, the two limit laws coincide. -/
theorem weakCorrection_saturation_rigidity {ι : Type*} {l : Filter ι} [l.NeBot]
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    {R a b p q M N : ℝ} (hR : 0≤R) (ha : 0≤a) (hb : 0≤b)
    (hp0 : 0<p) (_hp2 : p≤2) (hq0 : 0<q) (_hq2 : q≤2)
    (hactive : p<2 ∨ q<2) (hM : 0<M) (hN : 0<N)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E), ‖x‖≤R)
    (hν : ∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E), ‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E), ‖x‖≤R)
    (hν₀ : ∀ᵐ x ∂(ν₀:Measure E), ‖x‖≤R)
    (hsigns :
      let F := fun d:ℝ => (a+d^2)^(p/2)-a^(p/2)
      let G := fun d:ℝ => (b+d^2)^(q/2)-b^(q/2)
      ∀ᶠ i in l, pairObservableEnergy (μ i:Measure E) (ν i:Measure E) F ≤ 0 ∧
        pairObservableEnergy (μ i:Measure E) (ν i:Measure E) G ≤ 0 ∧
        0 ≤ pairObservableEnergy (μ i:Measure E) (ν i:Measure E) (fun d=>F d*G d))
    (hzero :
      let F := fun d:ℝ => (a+d^2)^(p/2)-a^(p/2)
      let G := fun d:ℝ => (b+d^2)^(q/2)-b^(q/2)
      Tendsto (fun i=>covarianceEnergyCorrection M N
        (pairObservableEnergy (μ i:Measure E) (ν i:Measure E) F)
        (pairObservableEnergy (μ i:Measure E) (ν i:Measure E) G)
        (pairObservableEnergy (μ i:Measure E) (ν i:Measure E) (fun d=>F d*G d))) l (𝓝 0)) :
    μ₀ = ν₀ := by
  let F := fun d:ℝ => (a+d^2)^(p/2)-a^(p/2)
  let G := fun d:ℝ => (b+d^2)^(q/2)-b^(q/2)
  let eF := fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) F
  let eG := fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) G
  let eH := fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) (fun d=>F d*G d)
  let f := pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) F
  let g := pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) G
  let h := pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) (fun d=>F d*G d)
  have hcF : Continuous F := ((Real.continuous_rpow_const (show 0≤p/2 by linarith)).comp
    (continuous_const.add (continuous_id.pow 2))).sub continuous_const
  have hcG : Continuous G := ((Real.continuous_rpow_const (show 0≤q/2 by linarith)).comp
    (continuous_const.add (continuous_id.pow 2))).sub continuous_const
  have hF : Tendsto eF l (𝓝 f) := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn hR F hcF hμ hν hμ₀ hν₀
  have hG : Tendsto eG l (𝓝 g) := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn hR G hcG hμ hν hμ₀ hν₀
  have hH : Tendsto eH l (𝓝 h) := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn hR
    (fun d=>F d*G d) (hcF.mul hcG) hμ hν hμ₀ hν₀
  have hsF : f≤0 := le_of_tendsto hF (hsigns.mono fun i hi=>hi.1)
  have hsG : g≤0 := le_of_tendsto hG (hsigns.mono fun i hi=>hi.2.1)
  have hsH : 0≤h := ge_of_tendsto hH (hsigns.mono fun i hi=>hi.2.2)
  have hc : Tendsto (fun i=>covarianceEnergyCorrection M N (eF i) (eG i) (eH i)) l
      (𝓝 (covarianceEnergyCorrection M N f g h)) :=
    (hH.sub (tendsto_const_nhds.mul hF)).sub (tendsto_const_nhds.mul hG)
  have hz := tendsto_nhds_unique hc hzero
  change h-N*f-M*g=0 at hz
  have hf0 : f=0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le hsF,
    mul_nonpos_of_nonneg_of_nonpos hM.le hsG]
  have hg0 : g=0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le hsF,
    mul_nonpos_of_nonneg_of_nonpos hM.le hsG]
  rcases hactive with hpa | hqa
  · rw [hf0] at hF
    exact shiftedEnergy_weak_saturation μ ν μ₀ ν₀ hm hn hR ha hp0 hpa hμ hν hμ₀ hν₀ hF
  · rw [hg0] at hG
    exact shiftedEnergy_weak_saturation μ ν μ₀ ν₀ hm hn hR hb hq0 hqa hμ hν hμ₀ hν₀ hG

#print axioms weakCorrection_saturation_rigidity
end
end PowerDistance
