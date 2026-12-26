/- SPDX-License-Identifier: MIT -/
import PowerDistanceGaussianEnergy
import PowerDistanceFourierFubini
import PowerDistanceAmbientEndpoint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Begin PowerDistanceLaplaceScalar body. -/
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter
noncomputable section

def lowerLaplaceKernel (x : ℝ) : ℝ := 1 - Real.exp (-|x|)
def upperLaplaceKernel (x : ℝ) : ℝ := Real.exp (-|x|) - 1 + |x|

theorem lowerLaplaceKernel_bounds (x : ℝ) :
    0 ≤ lowerLaplaceKernel x ∧ lowerLaplaceKernel x ≤ 1 ∧
      lowerLaplaceKernel x ≤ |x| := by
  unfold lowerLaplaceKernel
  have h1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h2 := Real.exp_pos (-|x|)
  have h3 := Real.add_one_le_exp (-|x|)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem upperLaplaceKernel_bounds (x : ℝ) :
    0 ≤ upperLaplaceKernel x ∧ upperLaplaceKernel x ≤ |x| := by
  unfold upperLaplaceKernel
  have h1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h2 := Real.add_one_le_exp (-|x|)
  exact ⟨by linarith,by linarith⟩

theorem upperLaplaceKernel_near {x : ℝ} (hx : |x|≤1) :
    upperLaplaceKernel x ≤ |x|^2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x:=-|x|) (by simpa using hx)
  unfold upperLaplaceKernel
  have h' : Real.exp (-|x|)-1+|x| ≤ |Real.exp (-|x|)-1-(-|x|)| := by
    rw [sub_neg_eq_add]; exact le_abs_self _
  exact h'.trans (by simpa using h)

theorem lowerLaplaceKernel_integrable {q : ℝ} (h0 : 0<q) (h1 : q<1) :
    IntegrableOn (fun t : ℝ => lowerLaplaceKernel t*t^(-q-1)) (Ioi 0) := by
  apply halflineKernel_integrable_of_bounds lowerLaplaceKernel
    (by unfold lowerLaplaceKernel; fun_prop) (r:=1) (s:=0) (A:=1) (B:=1) h1 h0
  · intro t _; exact (lowerLaplaceKernel_bounds t).1
  · intro t ht
    simpa [Real.rpow_one,abs_of_pos ht.1] using (lowerLaplaceKernel_bounds t).2.2
  · intro t _; simpa using (lowerLaplaceKernel_bounds t).2.1

theorem upperLaplaceKernel_integrable {q : ℝ} (h1 : 1<q) (h2 : q<2) :
    IntegrableOn (fun t : ℝ => upperLaplaceKernel t*t^(-q-1)) (Ioi 0) := by
  apply halflineKernel_integrable_of_bounds upperLaplaceKernel
    (by unfold upperLaplaceKernel; fun_prop) (r:=2) (s:=1) (A:=1) (B:=1) h2 h1
  · intro t _; exact (upperLaplaceKernel_bounds t).1
  · intro t ht
    have hh := upperLaplaceKernel_near (x:=t) (by rw [abs_of_pos ht.1]; exact ht.2)
    simpa [Real.rpow_natCast,abs_of_pos ht.1] using hh
  · intro t ht
    simpa [Real.rpow_one,abs_of_pos (zero_lt_one.trans (show 1<t from ht))] using (upperLaplaceKernel_bounds t).2

theorem lowerLaplaceConstant_pos {q : ℝ} (h0 : 0<q) (h1 : q<1) :
    0<halflineKernelIntegral lowerLaplaceKernel q := by
  apply halflineKernelIntegral_pos lowerLaplaceKernel (by unfold lowerLaplaceKernel; fun_prop) q
    (fun t _ => (lowerLaplaceKernel_bounds t).1) (lowerLaplaceKernel_integrable h0 h1) zero_lt_one
  unfold lowerLaplaceKernel
  have h := Real.exp_lt_one_iff.mpr (show -(1:ℝ)<0 by norm_num)
  norm_num

theorem upperLaplaceConstant_pos {q : ℝ} (h1 : 1<q) (h2 : q<2) :
    0<halflineKernelIntegral upperLaplaceKernel q := by
  apply halflineKernelIntegral_pos upperLaplaceKernel (by unfold upperLaplaceKernel; fun_prop) q
    (fun t _ => (upperLaplaceKernel_bounds t).1) (upperLaplaceKernel_integrable h1 h2) zero_lt_one
  unfold upperLaplaceKernel
  norm_num; positivity

#print axioms lowerLaplaceKernel_bounds
#print axioms upperLaplaceKernel_bounds
#print axioms upperLaplaceKernel_near
#print axioms lowerLaplaceKernel_integrable
#print axioms upperLaplaceKernel_integrable
#print axioms lowerLaplaceConstant_pos
#print axioms upperLaplaceConstant_pos
end
end PowerDistance

/- Begin PowerDistanceLaplaceEnergy body. -/
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

theorem signedEnergy_mul_const (μ ν : Measure α) (K : α×α → ℝ) (c : ℝ) :
    signedKernelEnergy μ ν (fun z => K z*c)=signedKernelEnergy μ ν K*c := by
  unfold signedKernelEnergy crossEnergy
  simp_rw [integral_mul_const]
  ring

theorem signedEnergy_const (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) :
    signedKernelEnergy μ ν (fun _ => c)=0 := by
  unfold signedKernelEnergy crossEnergy
  simp [integral_const,measureReal_def,measure_univ]
  ring

theorem signedEnergy_add (μ ν : Measure α) (K L : α×α → ℝ)
    (hK1 : Integrable K (μ.prod μ)) (hK2 : Integrable K (ν.prod ν))
    (hK3 : Integrable K (μ.prod ν))
    (hL1 : Integrable L (μ.prod μ)) (hL2 : Integrable L (ν.prod ν))
    (hL3 : Integrable L (μ.prod ν)) :
    signedKernelEnergy μ ν (fun z => K z+L z)=
      signedKernelEnergy μ ν K+signedKernelEnergy μ ν L := by
  unfold signedKernelEnergy crossEnergy
  rw [integral_add hK1 hL1,integral_add hK2 hL2,integral_add hK3 hL3]
  ring

theorem signedEnergy_sub (μ ν : Measure α) (K L : α×α → ℝ)
    (hK1 : Integrable K (μ.prod μ)) (hK2 : Integrable K (ν.prod ν))
    (hK3 : Integrable K (μ.prod ν))
    (hL1 : Integrable L (μ.prod μ)) (hL2 : Integrable L (ν.prod ν))
    (hL3 : Integrable L (μ.prod ν)) :
    signedKernelEnergy μ ν (fun z => K z-L z)=
      signedKernelEnergy μ ν K-signedKernelEnergy μ ν L := by
  unfold signedKernelEnergy crossEnergy
  rw [integral_sub hK1 hL1,integral_sub hK2 hL2,integral_sub hK3 hL3]
  ring

theorem signedLaplaceEnergy_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0≤K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0<q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (w : α×α → ℝ) (hw : Measurable w)
    (h1 : Integrable (fun z => |w z|^q) (μ.prod μ))
    (h2 : Integrable (fun z => |w z|^q) (ν.prod ν))
    (h3 : Integrable (fun z => |w z|^q) (μ.prod ν)) :
    signedKernelEnergy μ ν (fun z => |w z|^q)*halflineKernelIntegral K q =
      ∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν (fun z => K (t*w z))*t^(-q-1) := by
  have hFw (ρ : Measure (α×α)) [SFinite ρ]
      (h : Integrable (fun z => |w z|^q) ρ) :
      Integrable (fun t => ∫ z, K (t*w z)*t^(-q-1) ∂ρ) (volume.restrict (Ioi 0)) := by
    have hh := halflineKernel_expectation_integrable ρ K hKcont hKn hKeven hK0 hq hi w hw h
    apply hh.congr
    filter_upwards [] with t
    exact (integral_mul_const _ _).symm
  have hEq (ρ : Measure (α×α)) [SFinite ρ]
      (h : Integrable (fun z => |w z|^q) ρ) :
      (∫ z, |w z|^q ∂ρ)*halflineKernelIntegral K q =
        ∫ t in Ioi (0:ℝ), ∫ z, K (t*w z)*t^(-q-1) ∂ρ := by
    rw [halflineKernel_expectation ρ K hKcont hKn hKeven hK0 hq hi w hw h]
    apply integral_congr_ae
    filter_upwards [] with t
    exact (integral_mul_const _ _).symm
  calc
    _ = ∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν (fun z => K (t*w z)*t^(-q-1)) := by
      rw [signedEnergy_integral_eq μ ν (volume.restrict (Ioi 0))
        (fun t z => K (t*w z)*t^(-q-1)) (hFw _ h1) (hFw _ h2) (hFw _ h3)]
      rw [← hEq _ h1,← hEq _ h2,← hEq _ h3]
      unfold signedKernelEnergy crossEnergy
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact signedEnergy_mul_const μ ν _ _

#print axioms signedEnergy_mul_const
#print axioms signedEnergy_const
#print axioms signedEnergy_add
#print axioms signedEnergy_sub
#print axioms signedLaplaceEnergy_eq
end
end PowerDistance

/- Begin PowerDistanceShiftedEnergy body. -/
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftedSquare (a : ℝ) (z : E×E) : ℝ := a+dist z.1 z.2^2

def shiftedPowerKernel (a q : ℝ) (z : E×E) : ℝ := (shiftedSquare E a z)^q

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftedSquare_nonneg {a : ℝ} (ha : 0≤a) (z:E×E) :
    0 ≤ shiftedSquare E a z := by unfold shiftedSquare; positivity

theorem gaussianNorm_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0≤t) :
    Integrable (gaussianNormKernel E t) (μ.prod ν) := by
  apply Integrable.of_bound (show Continuous (gaussianNormKernel E t) by
    unfold gaussianNormKernel; fun_prop).aestronglyMeasurable 1
  filter_upwards [] with z
  unfold gaussianNormKernel
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

theorem shiftedExp_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : ℝ) {t : ℝ} (ht : 0≤t) :
    Integrable (fun z => gaussianNormKernel E t z*Real.exp (-t*a)) (μ.prod ν) :=
  (gaussianNorm_integrable E μ ν ht).mul_const _

theorem lowerLaplace_shifted_energy_nonpos (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : ℝ} (ha : 0≤a) {t : ℝ} (ht : 0<t) :
    signedKernelEnergy μ ν (fun z => lowerLaplaceKernel (t*shiftedSquare E a z))≤0 := by
  have hk : (fun z => lowerLaplaceKernel (t*shiftedSquare E a z)) =
      (fun z => (1:ℝ)-gaussianNormKernel E t z*Real.exp (-t*a)) := by
    funext z
    unfold lowerLaplaceKernel
    rw [abs_of_nonneg (mul_nonneg ht.le (shiftedSquare_nonneg E ha z))]
    unfold shiftedSquare gaussianNormKernel
    rw [show - (t*(a+dist z.1 z.2^2)) = -t*dist z.1 z.2^2 + -t*a by ring, Real.exp_add]
  rw [hk,signedEnergy_sub μ ν _ _ (integrable_const _) (integrable_const _) (integrable_const _)
    (shiftedExp_integrable E μ μ a ht.le) (shiftedExp_integrable E ν ν a ht.le)
    (shiftedExp_integrable E μ ν a ht.le),signedEnergy_const,signedEnergy_mul_const]
  have h := mul_nonneg (gaussianNorm_signedEnergy_nonneg E μ ν ht) (Real.exp_pos (-t*a)).le
  linarith

theorem upperLaplace_shifted_energy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : ℝ} (ha : 0≤a) {t : ℝ} (ht : 0<t)
    (h1 : Integrable (shiftedSquare E a) (μ.prod μ))
    (h2 : Integrable (shiftedSquare E a) (ν.prod ν))
    (h3 : Integrable (shiftedSquare E a) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (shiftedSquare E a)=0) :
    0 ≤ signedKernelEnergy μ ν (fun z => upperLaplaceKernel (t*shiftedSquare E a z)) := by
  let K : E×E→ℝ := fun z => gaussianNormKernel E t z*Real.exp (-t*a)
  have hk : (fun z => upperLaplaceKernel (t*shiftedSquare E a z)) =
      (fun z => K z-1+shiftedSquare E a z*t) := by
    funext z
    unfold upperLaplaceKernel
    rw [abs_of_nonneg (mul_nonneg ht.le (shiftedSquare_nonneg E ha z))]
    dsimp [K,gaussianNormKernel,shiftedSquare]
    rw [show -(t*(a+dist z.1 z.2^2)) = -t*dist z.1 z.2^2 + -t*a by ring,Real.exp_add]
    ring
  have hK1 : Integrable K (μ.prod μ) := shiftedExp_integrable E μ μ a ht.le
  have hK2 : Integrable K (ν.prod ν) := shiftedExp_integrable E ν ν a ht.le
  have hK3 : Integrable K (μ.prod ν) := shiftedExp_integrable E μ ν a ht.le
  rw [hk,signedEnergy_add μ ν (fun z => K z-1) (fun z => shiftedSquare E a z*t) (hK1.sub (integrable_const 1))
    (hK2.sub (integrable_const 1)) (hK3.sub (integrable_const 1))
    (h1.mul_const t) (h2.mul_const t) (h3.mul_const t),
    signedEnergy_sub μ ν _ _ hK1 hK2 hK3 (integrable_const _) (integrable_const _) (integrable_const _),
    signedEnergy_const]
  dsimp only [K]
  rw [signedEnergy_mul_const μ ν (gaussianNormKernel E t),
    signedEnergy_mul_const μ ν (shiftedSquare E a) t,hzero,zero_mul,sub_zero,add_zero]
  exact mul_nonneg (gaussianNorm_signedEnergy_nonneg E μ ν ht) (Real.exp_pos _).le

theorem shiftedPowerEnergy_nonpos (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0≤a) (h0 : 0<q) (h1 : q<1)
    (hi1 : Integrable (shiftedPowerKernel E a q) (μ.prod μ))
    (hi2 : Integrable (shiftedPowerKernel E a q) (ν.prod ν))
    (hi3 : Integrable (shiftedPowerKernel E a q) (μ.prod ν)) :
    signedKernelEnergy μ ν (shiftedPowerKernel E a q)≤0 := by
  have heq : (fun z => |shiftedSquare E a z|^q)=shiftedPowerKernel E a q := by
    funext z; unfold shiftedPowerKernel; rw [abs_of_nonneg (shiftedSquare_nonneg E ha z)]
  have h := signedLaplaceEnergy_eq μ ν lowerLaplaceKernel
    (by unfold lowerLaplaceKernel; fun_prop) (fun x => (lowerLaplaceKernel_bounds x).1)
    (by intro x; simp [lowerLaplaceKernel]) (by simp [lowerLaplaceKernel])
    h0 (lowerLaplaceKernel_integrable h0 h1) (shiftedSquare E a)
    (by unfold shiftedSquare; fun_prop) (heq.symm ▸ hi1) (heq.symm ▸ hi2) (heq.symm ▸ hi3)
  rw [heq] at h
  have hn : (∫ t in Ioi (0:ℝ),
      signedKernelEnergy μ ν (fun z => lowerLaplaceKernel (t*shiftedSquare E a z))*t^(-q-1))≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonpos_of_nonpos_of_nonneg (lowerLaplace_shifted_energy_nonpos E μ ν ha ht)
      (Real.rpow_nonneg ht.le _)
  rw [← h] at hn
  exact nonpos_of_mul_nonpos_left hn (lowerLaplaceConstant_pos h0 h1)

theorem shiftedPowerEnergy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0≤a) (h1 : 1<q) (h2 : q<2)
    (hi1 : Integrable (shiftedPowerKernel E a q) (μ.prod μ))
    (hi2 : Integrable (shiftedPowerKernel E a q) (ν.prod ν))
    (hi3 : Integrable (shiftedPowerKernel E a q) (μ.prod ν))
    (hs1 : Integrable (shiftedSquare E a) (μ.prod μ))
    (hs2 : Integrable (shiftedSquare E a) (ν.prod ν))
    (hs3 : Integrable (shiftedSquare E a) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (shiftedSquare E a)=0) :
    0 ≤ signedKernelEnergy μ ν (shiftedPowerKernel E a q) := by
  have heq : (fun z => |shiftedSquare E a z|^q)=shiftedPowerKernel E a q := by
    funext z; unfold shiftedPowerKernel; rw [abs_of_nonneg (shiftedSquare_nonneg E ha z)]
  have h := signedLaplaceEnergy_eq μ ν upperLaplaceKernel
    (by unfold upperLaplaceKernel; fun_prop) (fun x => (upperLaplaceKernel_bounds x).1)
    (by intro x; simp [upperLaplaceKernel]) (by simp [upperLaplaceKernel])
    (show 0<q by linarith) (upperLaplaceKernel_integrable h1 h2) (shiftedSquare E a)
    (by unfold shiftedSquare; fun_prop) (heq.symm ▸ hi1) (heq.symm ▸ hi2) (heq.symm ▸ hi3)
  rw [heq] at h
  have hn : 0 ≤ (∫ t in Ioi (0:ℝ),
      signedKernelEnergy μ ν (fun z => upperLaplaceKernel (t*shiftedSquare E a z))*t^(-q-1)) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (upperLaplace_shifted_energy_nonneg E μ ν ha ht hs1 hs2 hs3 hzero)
      (Real.rpow_nonneg ht.le _)
  rw [← h] at hn
  exact nonneg_of_mul_nonneg_left hn (upperLaplaceConstant_pos h1 h2)

#print axioms shiftedSquare_nonneg
#print axioms gaussianNorm_integrable
#print axioms shiftedExp_integrable
#print axioms lowerLaplace_shifted_energy_nonpos
#print axioms upperLaplace_shifted_energy_nonneg
#print axioms shiftedPowerEnergy_nonpos
#print axioms shiftedPowerEnergy_nonneg
end
end PowerDistance

/- Begin PowerDistanceReciprocalEnergy body. -/
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def reciprocalDistanceKernel (w : ℝ) (z : E×E) : ℝ := 1/(dist z.1 z.2^2+w)

def reciprocalLaplaceKernel (w t : ℝ) (z : E×E) : ℝ :=
  Real.exp (-t*w)*gaussianNormKernel E t z

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reciprocalLaplace_integral {w : ℝ} (hw : 0<w) (z:E×E) :
    ∫ t in Ioi (0:ℝ), reciprocalLaplaceKernel E w t z = reciprocalDistanceKernel E w z := by
  have h : 0<dist z.1 z.2^2+w := by positivity
  unfold reciprocalLaplaceKernel gaussianNormKernel reciprocalDistanceKernel
  simp_rw [← Real.exp_add, show ∀ t:ℝ, -t*w + -t*dist z.1 z.2^2=-(dist z.1 z.2^2+w)*t by intro t; ring]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr h)]
  simp
  simp only [neg_div,one_div]
  rw [show -w + -dist z.1 z.2^2 = -(dist z.1 z.2^2+w) by ring,inv_neg,neg_neg]

theorem reciprocalLaplace_product_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0<w) :
    Integrable (fun x :(E×E)×ℝ => reciprocalLaplaceKernel E w x.2 x.1)
      ((μ.prod ν).prod (volume.restrict (Ioi 0))) := by
  have hweight : IntegrableOn (fun t:ℝ => Real.exp (-t*w)) (Ioi 0) := by
    simpa only [neg_mul,mul_comm w] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0)
  have hdom := (integrable_const (1:ℝ) : Integrable (fun _ : E×E => (1:ℝ)) (μ.prod ν)).mul_prod hweight
  apply hdom.mono' (show Continuous (fun x :(E×E)×ℝ =>
    reciprocalLaplaceKernel E w x.2 x.1) by unfold reciprocalLaplaceKernel gaussianNormKernel; fun_prop).aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ.prod ν) (ν:=volume.restrict (Ioi (0:ℝ)))).ae
    (ae_restrict_mem measurableSet_Ioi)] with x hx
  have ht : 0<x.2 := hx
  change ‖reciprocalLaplaceKernel E w x.2 x.1‖ ≤ 1*Real.exp (-x.2*w)
  unfold reciprocalLaplaceKernel gaussianNormKernel
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))

theorem reciprocalLaplace_expectation (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0<w) :
    ∫ z, reciprocalDistanceKernel E w z ∂(μ.prod ν) =
      ∫ t in Ioi (0:ℝ), ∫ z, reciprocalLaplaceKernel E w t z ∂(μ.prod ν) := by
  calc
    _ = ∫ z, (∫ t in Ioi (0:ℝ), reciprocalLaplaceKernel E w t z) ∂(μ.prod ν) := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact (reciprocalLaplace_integral E hw z).symm
    _ = _ := integral_integral_swap (reciprocalLaplace_product_integrable E μ ν hw)

theorem reciprocalDistance_energy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0<w) :
    0 ≤ signedKernelEnergy μ ν (reciprocalDistanceKernel E w) := by
  have h := signedEnergy_integral_eq μ ν (volume.restrict (Ioi 0)) (reciprocalLaplaceKernel E w)
    (reciprocalLaplace_product_integrable E μ μ hw).integral_prod_right
    (reciprocalLaplace_product_integrable E ν ν hw).integral_prod_right
    (reciprocalLaplace_product_integrable E μ ν hw).integral_prod_right
  rw [← reciprocalLaplace_expectation E μ μ hw,← reciprocalLaplace_expectation E ν ν hw,
    ← reciprocalLaplace_expectation E μ ν hw] at h
  have hp : 0 ≤ ∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν (reciprocalLaplaceKernel E w t) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : signedKernelEnergy μ ν (reciprocalLaplaceKernel E w t) =
        Real.exp (-t*w)*signedKernelEnergy μ ν (gaussianNormKernel E t) := by
      unfold reciprocalLaplaceKernel signedKernelEnergy crossEnergy
      simp_rw [integral_const_mul]
      ring
    rw [he]
    exact mul_nonneg (Real.exp_pos _).le (gaussianNorm_signedEnergy_nonneg E μ ν ht)
  rw [h] at hp
  exact hp

#print axioms reciprocalLaplace_integral
#print axioms reciprocalLaplace_product_integrable
#print axioms reciprocalLaplace_expectation
#print axioms reciprocalDistance_energy_nonneg
end
end PowerDistance

/- Begin PowerDistanceReciprocalProductAux body. -/
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def reciprocalProductKernel (w : ℝ) (z : E×E) : ℝ :=
  if w=0 then dist z.1 z.2^2 else (dist z.1 z.2^2)^2/(dist z.1 z.2^2+w)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reciprocalProductKernel_eq {w : ℝ} (hw : 0<w) (z:E×E) :
    reciprocalProductKernel E w z =
      dist z.1 z.2^2-w+reciprocalDistanceKernel E w z*w^2 := by
  unfold reciprocalProductKernel reciprocalDistanceKernel
  rw [if_neg hw.ne']
  have h : 0 < dist z.1 z.2^2+w := by positivity
  field_simp
  ring

theorem reciprocalDistance_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0<w) :
    Integrable (reciprocalDistanceKernel E w) (μ.prod ν) := by
  have hc : Continuous (reciprocalDistanceKernel E w) := by
    unfold reciprocalDistanceKernel
    exact continuous_const.div (continuous_dist.pow 2 |>.add continuous_const) (fun z => by positivity)
  apply Integrable.of_bound hc.aestronglyMeasurable (1/w)
  filter_upwards [] with z
  unfold reciprocalDistanceKernel
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hw (by linarith [sq_nonneg (dist z.1 z.2)])

theorem reciprocalProduct_energy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0≤w)
    (h1 : Integrable (fun z:E×E => dist z.1 z.2^2) (μ.prod μ))
    (h2 : Integrable (fun z:E×E => dist z.1 z.2^2) (ν.prod ν))
    (h3 : Integrable (fun z:E×E => dist z.1 z.2^2) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (fun z:E×E => dist z.1 z.2^2)=0) :
    0 ≤ signedKernelEnergy μ ν (reciprocalProductKernel E w) := by
  rcases eq_or_lt_of_le hw with he|hw'
  · subst w
    have hk0 : reciprocalProductKernel E 0 = fun z:E×E => dist z.1 z.2^2 := by funext z; simp [reciprocalProductKernel]
    rw [hk0,hzero]
  · have hk : reciprocalProductKernel E w =
      fun z => dist z.1 z.2^2-w+reciprocalDistanceKernel E w z*w^2 := funext
        (reciprocalProductKernel_eq E hw')
    rw [hk,signedEnergy_add μ ν (fun z:E×E => dist z.1 z.2^2-w) (fun z => reciprocalDistanceKernel E w z*w^2) (h1.sub (integrable_const w)) (h2.sub (integrable_const w))
      (h3.sub (integrable_const w))
      ((reciprocalDistance_integrable E μ μ hw').mul_const _)
      ((reciprocalDistance_integrable E ν ν hw').mul_const _)
      ((reciprocalDistance_integrable E μ ν hw').mul_const _),
      signedEnergy_sub μ ν _ _ h1 h2 h3 (integrable_const _) (integrable_const _) (integrable_const _),
      signedEnergy_const,hzero,sub_zero,zero_add,signedEnergy_mul_const]
    exact mul_nonneg (reciprocalDistance_energy_nonneg E μ ν hw') (sq_nonneg _)

#print axioms reciprocalProductKernel_eq
#print axioms reciprocalDistance_integrable
#print axioms reciprocalProduct_energy_nonneg
end
end PowerDistance
