/- SPDX-License-Identifier: MIT -/
import TransformedPairCovariance
import CovarianceLocalTransfer
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

def pairObservableEnergy (μ ν : Measure E) (f : ℝ → ℝ) : ℝ :=
  observableEnergy (pairObservableMoment μ f) (pairObservableMoment ν f)
    (pairObservableCross μ ν f)

def pairObservableLocalResidual (μ ν : Measure E) (f : ℝ → ℝ) (I G : ℝ) : ℝ :=
  2*(pairObservableCross μ ν f-pairObservableMoment ν f)-I*G

theorem pairObservableLocalMoment_eq (μ ν : Measure E) (f : ℝ → ℝ) (I G : ℝ) :
    pairObservableMoment μ f-pairObservableMoment ν f =
      I*G+pairObservableEnergy μ ν f+pairObservableLocalResidual μ ν f I G := by
  unfold pairObservableEnergy pairObservableLocalResidual observableEnergy
  ring

/-- Actual mixed covariance expansion from the pair moments. Every energy
and residual denotes its genuine product-measure integral combination;
the only assumptions are the six integrabilities required by covariance. -/
theorem pairObservableLocalCovariance_eq
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : ℝ → ℝ) (iF iG iH G : ℝ)
    (hfμ : Integrable (fun z : E×E => f (dist z.1 z.2)) (μ.prod μ))
    (hgμ : Integrable (fun z : E×E => g (dist z.1 z.2)) (μ.prod μ))
    (hfgμ : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (μ.prod μ))
    (hfν : Integrable (fun z : E×E => f (dist z.1 z.2)) (ν.prod ν))
    (hgν : Integrable (fun z : E×E => g (dist z.1 z.2)) (ν.prod ν))
    (hfgν : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (ν.prod ν)) :
    let H := fun r => f r*g r
    let M := pairObservableMoment ν f
    let N := pairObservableMoment ν g
    let A := pairObservableMoment μ f-M
    let B := pairObservableMoment μ g-N
    let eF := pairObservableEnergy μ ν f
    let eG := pairObservableEnergy μ ν g
    let eH := pairObservableEnergy μ ν H
    let rF := pairObservableLocalResidual μ ν f iF G
    let rG := pairObservableLocalResidual μ ν g iG G
    let rH := pairObservableLocalResidual μ ν H iH G
    pairObservableCovariance μ f g-pairObservableCovariance ν f g =
      covarianceLocalFactor M N iF iG iH*G+
      covarianceEnergyCorrection M N eF eG eH+
      (rH-N*rF-M*rG-A*B) := by
  dsimp only
  rw [pairObservableCovariance_eq μ f g hfμ hgμ hfgμ,
    pairObservableCovariance_eq ν f g hfν hgν hfgν]
  unfold momentCovariance covarianceLocalFactor covarianceEnergyCorrection
    pairObservableLocalResidual pairObservableEnergy observableEnergy
  ring

/-- Actual mixed covariance remainder under the pointwise-integral
residual and moment-increment bounds. In applications the former comes
from boundary derivatives and the latter from bounded signed energies. -/
theorem pairObservableLocalCovariance_error
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : ℝ → ℝ) (iF iG iH G C ε : ℝ)
    (hf : ∀ r, 0≤r → 0≤f r) (hg : ∀ r, 0≤r → 0≤g r)
    (hG : 0≤G) (hC : 0≤C)
    (hfμ : Integrable (fun z : E×E => f (dist z.1 z.2)) (μ.prod μ))
    (hgμ : Integrable (fun z : E×E => g (dist z.1 z.2)) (μ.prod μ))
    (hfgμ : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (μ.prod μ))
    (hfν : Integrable (fun z : E×E => f (dist z.1 z.2)) (ν.prod ν))
    (hgν : Integrable (fun z : E×E => g (dist z.1 z.2)) (ν.prod ν))
    (hfgν : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (ν.prod ν))
    (hrF : |pairObservableLocalResidual μ ν f iF G|≤ε*G)
    (hrG : |pairObservableLocalResidual μ ν g iG G|≤ε*G)
    (hrH : |pairObservableLocalResidual μ ν (fun r => f r*g r) iH G|≤ε*G)
    (hdF : |pairObservableMoment μ f-pairObservableMoment ν f|≤C*G)
    (hdG : |pairObservableMoment μ g-pairObservableMoment ν g|≤C*G) :
    let M := pairObservableMoment ν f
    let N := pairObservableMoment ν g
    let k := covarianceLocalFactor M N iF iG iH
    let E₀ := covarianceEnergyCorrection M N (pairObservableEnergy μ ν f)
      (pairObservableEnergy μ ν g) (pairObservableEnergy μ ν (fun r => f r*g r))
    |pairObservableCovariance μ f g-pairObservableCovariance ν f g-(k*G+E₀)| ≤
      (ε*(1+M+N)+C^2*G)*G := by
  dsimp only
  rw [pairObservableLocalCovariance_eq μ ν f g iF iG iH G hfμ hgμ hfgμ hfν hgν hfgν]
  rw [add_sub_cancel_left]
  exact covarianceLocal_error_bound
    (pairObservableMoment_nonneg ν f hf) (pairObservableMoment_nonneg ν g hg)
    hG hC hrF hrG hrH hdF hdG

#print axioms pairObservableLocalMoment_eq
#print axioms pairObservableLocalCovariance_eq
#print axioms pairObservableLocalCovariance_error
end
end PowerDistance
