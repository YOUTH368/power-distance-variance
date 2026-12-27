/- SPDX-License-Identifier: MIT -/
import ActualLocalCovariance
import Mathlib.Tactic.Linarith
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

/-- Derive the needed O(G) bound for an actual first-moment increment
from the normalized mismatch energy estimate and the geometric inequality
δ²≤LG. No assumed differentiability of the body is needed at this layer. -/
theorem pairObservableLocalMoment_control
    (μ ν : Measure E) (f : ℝ → ℝ) {I G C ε δ L : ℝ}
    (hG : 0≤G) (hC : 0≤C) (hδ : δ^2≤L*G)
    (hE : |pairObservableEnergy μ ν f|≤4*C*δ^2)
    (hR : |pairObservableLocalResidual μ ν f I G|≤ε*G) :
    |pairObservableMoment μ f-pairObservableMoment ν f|≤
      (|I|+4*C*L+ε)*G := by
  rw [pairObservableLocalMoment_eq μ ν f I G]
  have h1 : |I*G|≤|I| * G := by rw [abs_mul,abs_of_nonneg hG]
  have h2 : |pairObservableEnergy μ ν f|≤4*C*(L*G) :=
    hE.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  calc
    _ ≤ |I*G+pairObservableEnergy μ ν f|+|pairObservableLocalResidual μ ν f I G| :=
      abs_add_le _ _
    _ ≤ |I*G|+|pairObservableEnergy μ ν f|+|pairObservableLocalResidual μ ν f I G| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by nlinarith only [h1,h2,hR]

/-- The actual pair covariance expansion reduces the local lower bound to
three radial-potential residuals and two true quadratic mismatch bounds.
The assumed signs are made explicit (for shifted powers, proved separately).
This does not infer the sharp geometric coefficient without those bounds. -/
theorem pairObservableLocalCovariance_lower_from_mismatch
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : ℝ → ℝ) (iF iG iH G CF CG ε δ L : ℝ)
    (hf : ∀ r, 0≤r → 0≤f r) (hg : ∀ r, 0≤r → 0≤g r)
    (hG : 0≤G) (hCF : 0≤CF) (hCG : 0≤CG) (hδ : δ^2≤L*G)
    (hL : 0≤L) (hε : 0≤ε)
    (hfμ : Integrable (fun z : E×E => f (dist z.1 z.2)) (μ.prod μ))
    (hgμ : Integrable (fun z : E×E => g (dist z.1 z.2)) (μ.prod μ))
    (hfgμ : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (μ.prod μ))
    (hfν : Integrable (fun z : E×E => f (dist z.1 z.2)) (ν.prod ν))
    (hgν : Integrable (fun z : E×E => g (dist z.1 z.2)) (ν.prod ν))
    (hfgν : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (ν.prod ν))
    (hEF : |pairObservableEnergy μ ν f|≤4*CF*δ^2)
    (hEG : |pairObservableEnergy μ ν g|≤4*CG*δ^2)
    (heF : pairObservableEnergy μ ν f≤0)
    (heG : pairObservableEnergy μ ν g≤0)
    (heH : 0≤pairObservableEnergy μ ν (fun r => f r*g r))
    (hrF : |pairObservableLocalResidual μ ν f iF G|≤ε*G)
    (hrG : |pairObservableLocalResidual μ ν g iG G|≤ε*G)
    (hrH : |pairObservableLocalResidual μ ν (fun r => f r*g r) iH G|≤ε*G) :
    let M := pairObservableMoment ν f
    let N := pairObservableMoment ν g
    let k := covarianceLocalFactor M N iF iG iH
    let C := max (|iF|+4*CF*L+ε) (|iG|+4*CG*L+ε)
    (k-(ε*(1+M+N)+C^2*G))*G≤
      pairObservableCovariance μ f g-pairObservableCovariance ν f g := by
  dsimp only
  let M := pairObservableMoment ν f
  let N := pairObservableMoment ν g
  let k := covarianceLocalFactor M N iF iG iH
  let C := max (|iF|+4*CF*L+ε) (|iG|+4*CG*L+ε)
  let E₀ := covarianceEnergyCorrection M N (pairObservableEnergy μ ν f)
    (pairObservableEnergy μ ν g) (pairObservableEnergy μ ν (fun r => f r*g r))
  have hC : 0≤C := (by positivity : 0≤|iF|+4*CF*L+ε).trans (le_max_left _ _)
  have hF := pairObservableLocalMoment_control μ ν f hG hCF hδ hEF hrF
  have hG' := pairObservableLocalMoment_control μ ν g hG hCG hδ hEG hrG
  have hF' : |pairObservableMoment μ f-pairObservableMoment ν f|≤C*G :=
    hF.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG)
  have hG'' : |pairObservableMoment μ g-pairObservableMoment ν g|≤C*G :=
    hG'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hG)
  have hErr := pairObservableLocalCovariance_error μ ν f g iF iG iH G C ε
    hf hg hG hC hfμ hgμ hfgμ hfν hgν hfgν hrF hrG hrH hF' hG''
  change |pairObservableCovariance μ f g-pairObservableCovariance ν f g-(k*G+E₀)| ≤
    (ε*(1+M+N)+C^2*G)*G at hErr
  have he : 0≤E₀ := covarianceEnergyCorrection_nonneg
    (pairObservableMoment_nonneg ν f hf) (pairObservableMoment_nonneg ν g hg) heF heG heH
  exact sharpTransfer_lower he hErr

#print axioms pairObservableLocalMoment_control
#print axioms pairObservableLocalCovariance_lower_from_mismatch
end
end PowerDistance
