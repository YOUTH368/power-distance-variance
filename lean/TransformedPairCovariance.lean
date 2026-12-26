/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory

/-- Exact covariance algebra for two nonnegative observables. -/
def momentCovariance (A B C : ℝ) : ℝ := C-A*B

def observableEnergy (A B C : ℝ) : ℝ := A+B-2*C

theorem observable_low_compare {A B C : ℝ} (hC : C ≤ B)
    (hE : observableEnergy A B C ≤ 0) : A ≤ B := by
  unfold observableEnergy at hE
  linarith

theorem observable_high_compare {A B C : ℝ} (hC : B ≤ C)
    (hE : 0 ≤ observableEnergy A B C) : B ≤ A := by
  unfold observableEnergy at hE
  linarith

theorem momentCovariance_sub_eq (Aa Ba Ca Ab Bb Cb : ℝ) :
    momentCovariance Aa Ba Ca - momentCovariance Ab Bb Cb =
      (Ca-Cb)+(Ab-Aa)*Bb+Aa*(Bb-Ba) := by
  unfold momentCovariance
  ring

theorem momentCovariance_compare {Aa Ba Ca Ab Bb Cb : ℝ}
    (hna : 0 ≤ Aa) (hnb : 0 ≤ Ba) (hA : Aa ≤ Ab) (hB : Ba ≤ Bb)
    (hC : Cb ≤ Ca) : momentCovariance Ab Bb Cb ≤ momentCovariance Aa Ba Ca := by
  have hprod : Aa*Ba ≤ Ab*Bb := mul_le_mul hA hB hnb (hna.trans hA)
  unfold momentCovariance
  linarith

/-- Signed-energy and cross-moment reduction for a pair of distinct
observables and their product. -/
theorem momentCovariance_compare_cross {Aa Ba Ca Ab Bb Cb X Y Z : ℝ}
    (hna : 0 ≤ Aa) (hnb : 0 ≤ Ba)
    (hX : X ≤ Ab) (hEX : observableEnergy Aa Ab X ≤ 0)
    (hY : Y ≤ Bb) (hEY : observableEnergy Ba Bb Y ≤ 0)
    (hZ : Cb ≤ Z) (hEZ : 0 ≤ observableEnergy Ca Cb Z) :
    momentCovariance Ab Bb Cb ≤ momentCovariance Aa Ba Ca :=
  momentCovariance_compare hna hnb (observable_low_compare hX hEX)
    (observable_low_compare hY hEY) (observable_high_compare hZ hEZ)

section Measure
variable {α : Type*} [MeasurableSpace α]

/-- The actual covariance equals the mixed moment minus the product of
means for ordinary probability integration. -/
theorem integral_centered_product_eq (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x*g x) μ) :
    (∫ x, (f x-(∫ y, f y ∂μ))*(g x-(∫ y, g y ∂μ)) ∂μ) =
      momentCovariance (∫ y, f y ∂μ) (∫ y, g y ∂μ)
         (∫ y, f y*g y ∂μ) := by
  let a := ∫ y, f y ∂μ
  let b := ∫ y, g y ∂μ
  change (∫ x, (f x-a)*(g x-b) ∂μ)=momentCovariance a b (∫ x, f x*g x ∂μ)
  have hfb : Integrable (fun x => b*f x) μ := hf.const_mul b
  have hga : Integrable (fun x => a*g x) μ := hg.const_mul a
  have hab : Integrable (fun _ : α => a*b) μ := integrable_const _
  have he : (fun x => (f x-a)*(g x-b)) = fun x => f x*g x-b*f x-a*g x+a*b := by
    funext x
    ring
  rw [he]
  have hadd := integral_add ((hfg.sub hfb).sub hga) hab
  change (∫ x, f x*g x-b*f x-a*g x+a*b ∂μ) =
    (∫ x, f x*g x-b*f x-a*g x ∂μ)+(∫ _ : α, a*b ∂μ) at hadd
  rw [hadd]
  have hsub := integral_sub (hfg.sub hfb) hga
  change (∫ x, f x*g x-b*f x-a*g x ∂μ) =
    (∫ x, f x*g x-b*f x ∂μ)-(∫ x, a*g x ∂μ) at hsub
  rw [hsub]
  have hsub2 := integral_sub hfg hfb
  change (∫ x, f x*g x-b*f x ∂μ) =
    (∫ x, f x*g x ∂μ)-(∫ x, b*f x ∂μ) at hsub2
  rw [hsub2,integral_const_mul,integral_const_mul,integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  unfold momentCovariance
  change (∫ x, f x*g x ∂μ)-b*a-a*b+a*b=(∫ x, f x*g x ∂μ)-a*b
  ring
end Measure

section Distance
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

def pairObservableMoment (μ : Measure E) (f : ℝ → ℝ) : ℝ :=
  ∫ z : E×E, f (dist z.1 z.2) ∂(μ.prod μ)

def pairObservableCross (μ ν : Measure E) (f : ℝ → ℝ) : ℝ :=
  ∫ z : E×E, f (dist z.1 z.2) ∂(μ.prod ν)

def pairObservableCovariance (μ : Measure E) (f g : ℝ → ℝ) : ℝ :=
  ∫ z : E×E, (f (dist z.1 z.2)-pairObservableMoment μ f)*
             (g (dist z.1 z.2)-pairObservableMoment μ g) ∂(μ.prod μ)

theorem pairObservableMoment_nonneg (μ : Measure E) (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r) : 0 ≤ pairObservableMoment μ f :=
  integral_nonneg (fun z => hf (dist z.1 z.2) dist_nonneg)

theorem pairObservableCovariance_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (f g : ℝ → ℝ)
    (hf : Integrable (fun z : E×E => f (dist z.1 z.2)) (μ.prod μ))
    (hg : Integrable (fun z : E×E => g (dist z.1 z.2)) (μ.prod μ))
    (hfg : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (μ.prod μ)) :
    pairObservableCovariance μ f g = momentCovariance (pairObservableMoment μ f)
      (pairObservableMoment μ g) (pairObservableMoment μ (fun r => f r*g r)) := by
  unfold pairObservableCovariance pairObservableMoment
  exact integral_centered_product_eq (μ.prod μ) (fun z => f (dist z.1 z.2))
    (fun z => g (dist z.1 z.2)) hf hg hfg

/-- Actual covariance monotonicity of two radial observables under the
three signed-energy and the three cross-moment premises. No kernel sign
or radial potential property is asserted here. -/
theorem pairObservableCovariance_compare_cross (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f g : ℝ → ℝ)
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) (hg : ∀ r, 0 ≤ r → 0 ≤ g r)
    (ha1 : Integrable (fun z : E×E => f (dist z.1 z.2)) (μ.prod μ))
    (ha2 : Integrable (fun z : E×E => g (dist z.1 z.2)) (μ.prod μ))
    (ha3 : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (μ.prod μ))
    (hb1 : Integrable (fun z : E×E => f (dist z.1 z.2)) (ν.prod ν))
    (hb2 : Integrable (fun z : E×E => g (dist z.1 z.2)) (ν.prod ν))
    (hb3 : Integrable (fun z : E×E => f (dist z.1 z.2)*g (dist z.1 z.2)) (ν.prod ν))
    (hX : pairObservableCross μ ν f ≤ pairObservableMoment ν f)
    (hEX : observableEnergy (pairObservableMoment μ f) (pairObservableMoment ν f)
      (pairObservableCross μ ν f) ≤ 0)
    (hY : pairObservableCross μ ν g ≤ pairObservableMoment ν g)
    (hEY : observableEnergy (pairObservableMoment μ g) (pairObservableMoment ν g)
      (pairObservableCross μ ν g) ≤ 0)
    (hZ : pairObservableMoment ν (fun r => f r*g r) ≤ pairObservableCross μ ν (fun r => f r*g r))
    (hEZ : 0 ≤ observableEnergy (pairObservableMoment μ (fun r => f r*g r))
      (pairObservableMoment ν (fun r => f r*g r)) (pairObservableCross μ ν (fun r => f r*g r))) :
    pairObservableCovariance ν f g ≤ pairObservableCovariance μ f g := by
  rw [pairObservableCovariance_eq μ f g ha1 ha2 ha3,
    pairObservableCovariance_eq ν f g hb1 hb2 hb3]
  exact momentCovariance_compare_cross (pairObservableMoment_nonneg μ f hf)
    (pairObservableMoment_nonneg μ g hg) hX hEX hY hEY hZ hEZ
end Distance

#print axioms momentCovariance_sub_eq
#print axioms momentCovariance_compare
#print axioms momentCovariance_compare_cross
#print axioms integral_centered_product_eq
#print axioms pairObservableMoment_nonneg
#print axioms pairObservableCovariance_eq
#print axioms pairObservableCovariance_compare_cross
end
end PowerDistance
