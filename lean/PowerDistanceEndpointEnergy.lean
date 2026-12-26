/- SPDX-License-Identifier: MIT -/
import PowerDistanceFourierEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
theorem projectedPowerKernel_two (f : α → ℝ) :
    projectedPowerKernel f (2:ℝ) = quadDiff f := by
  funext z
  unfold projectedPowerKernel quadDiff
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,sq_abs]

/-- Quadratic endpoint is exactly zero for common means. -/
theorem projectedPowerEnergy_two_zero (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν)
    (hm : (∫ x, f x ∂μ)=(∫ x, f x ∂ν)) :
    signedKernelEnergy μ ν (projectedPowerKernel f 2)=0 := by
  rw [projectedPowerKernel_two,signedQuadEnergy_eq μ ν f hμ hν hμ2 hν2,hm,sub_self]
  norm_num

/-- Bundle exactly the integrable scalar powers needed by the quartic
endpoint expansion. Bounded measurable scalar projections satisfy this. -/
def FourthMoments (μ : Measure α) (f : α → ℝ) : Prop :=
  Integrable f μ ∧ Integrable (fun x => f x^2) μ ∧
    Integrable (fun x => f x^3) μ ∧ Integrable (fun x => f x^4) μ

def quarticDiff (f : α → ℝ) (z : α×α) := (f z.1-f z.2)^4

theorem quarticDiff_integral (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : FourthMoments μ f) (hν : FourthMoments ν f) :
    ∫ z, quarticDiff f z ∂(μ.prod ν) =
      (∫ x, f x^4 ∂μ)+(∫ x, f x^4 ∂ν)+6*(∫ x, f x^2 ∂μ)*(∫ x, f x^2 ∂ν)-
      4*(∫ x, f x^3 ∂μ)*(∫ x, f x ∂ν)-4*(∫ x, f x ∂μ)*(∫ x, f x^3 ∂ν) := by
  let a : α×α → ℝ := fun z => f z.1^4*1
  let b : α×α → ℝ := fun z => 1*f z.2^4
  let c : α×α → ℝ := fun z => 6*(f z.1^2*f z.2^2)
  let d : α×α → ℝ := fun z => 4*(f z.1^3*f z.2)
  let e : α×α → ℝ := fun z => 4*(f z.1*f z.2^3)
  have ha : Integrable a (μ.prod ν) :=
    hμ.2.2.2.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) ν)
  have hb : Integrable b (μ.prod ν) :=
    (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) μ).mul_prod hν.2.2.2
  have hc : Integrable c (μ.prod ν) := (hμ.2.1.mul_prod hν.2.1).const_mul 6
  have hd : Integrable d (μ.prod ν) := (hμ.2.2.1.mul_prod hν.1).const_mul 4
  have he : Integrable e (μ.prod ν) := (hμ.1.mul_prod hν.2.2.1).const_mul 4
  have hpoly : quarticDiff f = a+b+c-d-e := by
    funext z
    simp only [quarticDiff,a,b,c,d,e,Pi.add_apply,Pi.sub_apply]
    ring
  have hs1 := integral_sub (((ha.add hb).add hc).sub hd) he
  change (∫ z, (a+b+c-d-e) z ∂(μ.prod ν)) =
    (∫ z, (a+b+c-d) z ∂(μ.prod ν))-(∫ z, e z ∂(μ.prod ν)) at hs1
  have hs2 := integral_sub ((ha.add hb).add hc) hd
  change (∫ z, (a+b+c-d) z ∂(μ.prod ν)) =
    (∫ z, (a+b+c) z ∂(μ.prod ν))-(∫ z, d z ∂(μ.prod ν)) at hs2
  have hs3 := integral_add (ha.add hb) hc
  change (∫ z, (a+b+c) z ∂(μ.prod ν)) =
    (∫ z, (a+b) z ∂(μ.prod ν))+(∫ z, c z ∂(μ.prod ν)) at hs3
  have hs4 := integral_add ha hb
  change (∫ z, (a+b) z ∂(μ.prod ν)) = (∫ z, a z ∂(μ.prod ν))+(∫ z, b z ∂(μ.prod ν)) at hs4
  rw [hpoly,hs1,hs2,hs3,hs4]
  have hia : ∫ z, a z ∂(μ.prod ν) = ∫ x, f x^4 ∂μ := by
    change (∫ z : α×α, f z.1^4*1 ∂(μ.prod ν)) = _
    have h := integral_prod_mul (μ:=μ) (ν:=ν) (fun x=>f x^4) (fun _ : α=>(1:ℝ))
    rw [h]
    simp [integral_const,measureReal_def,measure_univ]
  have hib : ∫ z, b z ∂(μ.prod ν) = ∫ x, f x^4 ∂ν := by
    change (∫ z : α×α, 1*f z.2^4 ∂(μ.prod ν)) = _
    have h := integral_prod_mul (μ:=μ) (ν:=ν) (fun _ : α=>(1:ℝ)) (fun x=>f x^4)
    rw [h]
    simp [integral_const,measureReal_def,measure_univ]
  have hic : ∫ z, c z ∂(μ.prod ν) = 6*(∫ x, f x^2 ∂μ)*(∫ x, f x^2 ∂ν) := by
    change (∫ z : α×α, 6*(f z.1^2*f z.2^2) ∂(μ.prod ν)) = _
    rw [integral_const_mul]
    rw [show (∫ z : α×α, f z.1^2*f z.2^2 ∂(μ.prod ν)) =
      (∫ x, f x^2 ∂μ)*(∫ x, f x^2 ∂ν) from
        integral_prod_mul (fun x=>f x^2) (fun x=>f x^2)]
    ring
  have hid : ∫ z, d z ∂(μ.prod ν) = 4*(∫ x, f x^3 ∂μ)*(∫ x, f x ∂ν) := by
    change (∫ z : α×α, 4*(f z.1^3*f z.2) ∂(μ.prod ν)) = _
    rw [integral_const_mul]
    rw [show (∫ z : α×α, f z.1^3*f z.2 ∂(μ.prod ν)) =
      (∫ x, f x^3 ∂μ)*(∫ x, f x ∂ν) from integral_prod_mul (fun x=>f x^3) f]
    ring
  have hie : ∫ z, e z ∂(μ.prod ν) = 4*(∫ x, f x ∂μ)*(∫ x, f x^3 ∂ν) := by
    change (∫ z : α×α, 4*(f z.1*f z.2^3) ∂(μ.prod ν)) = _
    rw [integral_const_mul]
    rw [show (∫ z : α×α, f z.1*f z.2^3 ∂(μ.prod ν)) =
      (∫ x, f x ∂μ)*(∫ x, f x^3 ∂ν) from integral_prod_mul f (fun x=>f x^3)]
    ring
  rw [hia,hib,hic,hid,hie]

/-- Quartic signed energy with equal means equals six times the squared
difference of second moments. -/
theorem signedQuarticEnergy_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : FourthMoments μ f) (hν : FourthMoments ν f)
    (hm : (∫ x, f x ∂μ)=(∫ x, f x ∂ν)) :
    signedKernelEnergy μ ν (quarticDiff f) =
      6*((∫ x, f x^2 ∂μ)-(∫ x, f x^2 ∂ν))^2 := by
  unfold signedKernelEnergy crossEnergy
  rw [quarticDiff_integral μ μ f hμ hμ,quarticDiff_integral ν ν f hν hν,
    quarticDiff_integral μ ν f hμ hν,hm]
  ring

omit [MeasurableSpace α] in
theorem projectedPowerKernel_four (f : α → ℝ) :
    projectedPowerKernel f (4:ℝ) = quarticDiff f := by
  funext z
  unfold projectedPowerKernel quarticDiff
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ = (|f z.1-f z.2|^2)^2 := by ring
    _ = ((f z.1-f z.2)^2)^2 := by rw [sq_abs]
    _ = _ := by ring

theorem projectedPowerEnergy_four_nonneg (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : FourthMoments μ f) (hν : FourthMoments ν f)
    (hm : (∫ x, f x ∂μ)=(∫ x, f x ∂ν)) :
    0 ≤ signedKernelEnergy μ ν (projectedPowerKernel f 4) := by
  rw [projectedPowerKernel_four,signedQuarticEnergy_eq μ ν f hμ hν hm]
  positivity

#print axioms projectedPowerEnergy_two_zero
#print axioms quarticDiff_integral
#print axioms signedQuarticEnergy_eq
#print axioms projectedPowerEnergy_four_nonneg
end
end PowerDistance
