/- SPDX-License-Identifier: MIT -/
import UniformIntervalPotential
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Real Set MeasureTheory

/-- For a projected uniform ball density proportional to (1-z²)^k,
k>0, its superlevel set of height t∈[0,1] is the symmetric interval
of this radius. -/
def layerRadius (k t : ℝ) : ℝ := √(1-t^(1/k))

theorem layerRadius_mem_unit {k t : ℝ} (_hk : 0<k) (ht : t∈Icc (0:ℝ) 1) :
    layerRadius k t ∈ Icc (0:ℝ) 1 := by
  have h0 := Real.rpow_nonneg ht.1 (1/k)
  refine ⟨Real.sqrt_nonneg _,?_⟩
  unfold layerRadius
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩

theorem layerRadius_continuous {k : ℝ} (hk : 0<k) :
    Continuous (layerRadius k) :=
  Real.continuous_sqrt.comp (continuous_const.sub
    (Real.continuous_rpow_const (one_div_nonneg.mpr hk.le)))

/-- Exact superlevel inversion, including t=0 and t=1. This avoids
differentiating a possibly singular density at the unit endpoint. -/
theorem projectDensity_superlevel_iff {k t z : ℝ} (hk : 0<k)
    (ht : t∈Icc (0:ℝ) 1) (hz : z∈Icc (-1:ℝ) 1) :
    t  ≤  (1-z^2)^k ↔ |z|  ≤  layerRadius k t := by
  have hsq : z^2  ≤  1 := by
    nlinarith [mul_nonneg (show 0 ≤ z+1 by linarith [hz.1]) (show 0 ≤ 1-z by linarith [hz.2])]
  have hz0 : 0 ≤ 1-z^2 := sub_nonneg.mpr hsq
  have htp : 0  ≤  1/k := one_div_nonneg.mpr hk.le
  have htk : t^(1/k) ≤ 1 := Real.rpow_le_one ht.1 ht.2 htp
  have hFix : ((1-z^2)^k)^(1/k) = 1-z^2 := by
    rw [←Real.rpow_mul hz0,show k*(1/k)=1 by field_simp [hk.ne'],Real.rpow_one]
  have hInv := Real.rpow_le_rpow_iff ht.1 (Real.rpow_nonneg hz0 k) (one_div_pos.mpr hk)
  rw [hFix] at hInv
  rw [←hInv,layerRadius,Real.le_sqrt (abs_nonneg z) (sub_nonneg.mpr htk),sq_abs]
  constructor <;> intro h <;> linarith

theorem projectDensity_mem_unit {k z : ℝ} (hk : 0<k)
    (hz : z∈Icc (-1:ℝ) 1) : (1-z^2)^k ∈ Icc (0:ℝ) 1 := by
  have hsq : z^2  ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ z+1 by linarith [hz.1]) (show 0 ≤ 1-z by linarith [hz.2])]
  have h0 : 0 ≤ 1-z^2 := sub_nonneg.mpr hsq
  exact ⟨Real.rpow_nonneg h0 k,Real.rpow_le_one h0 (by nlinarith [sq_nonneg z]) hk.le⟩

/-- Indicator sliced under a projection density and its bounded range. -/
def layerIntegrand (k q u z t : ℝ) : ℝ :=
  if t  ≤  (1-z^2)^k then |√u-z|^q else 0

/-- The exact vertical integral recovers the projected density times
the absolute power kernel. -/
theorem layerIntegrand_vertical {k q u z : ℝ} (hk : 0<k)
    (hz : z∈Icc (-1:ℝ) 1) :
    (∫ t in Icc (0:ℝ) 1, layerIntegrand k q u z t) =
      |√u-z|^q*(1-z^2)^k := by
  let h : ℝ := (1-z^2)^k
  have hh : h∈Icc (0:ℝ) 1 := projectDensity_mem_unit hk hz
  have hFun : (fun t : ℝ => layerIntegrand k q u z t) =
      (Iic h).indicator (fun _ => |√u-z|^q) := by
    funext t
    simp only [layerIntegrand,Set.indicator,Set.mem_Iic,h]
  rw [hFun,MeasureTheory.integral_indicator_const _ measurableSet_Iic]
  rw [measureReal_restrict_apply measurableSet_Iic]
  have hI : Iic h ∩ Icc (0:ℝ) 1 = Icc 0 h := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · rintro ⟨ht,ht0,_⟩;exact ⟨ht0,ht⟩
    · rintro ⟨ht0,ht⟩;exact ⟨ht,ht0,ht.trans hh.2⟩
  rw [hI,measureReal_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hh.1,smul_eq_mul]
  ring

/-- The exact horizontal integral recovers the interval of radius a(t),
including the degenerate endpoint. -/
theorem layerIntegrand_horizontal {k q u t : ℝ} (hk : 0<k)
    (ht : t∈Icc (0:ℝ) 1) :
    (∫ z in Icc (-1:ℝ) 1, layerIntegrand k q u z t) =
      ∫ z in Icc (-(layerRadius k t)) (layerRadius k t), |√u-z|^q := by
  let a := layerRadius k t
  have ha : a∈Icc (0:ℝ) 1 := layerRadius_mem_unit hk ht
  have hFun : ∀ z∈Icc (-1:ℝ) 1, layerIntegrand k q u z t =
      (Icc (-a) a).indicator (fun z => |√u-z|^q) z := by
    intro z hz
    have h := projectDensity_superlevel_iff hk ht hz
    unfold layerIntegrand
    simp only [Set.indicator,mem_Icc]
    have h' : t ≤ (1-z^2)^k ↔ -a ≤ z ∧ z ≤ a := h.trans abs_le
    exact if_congr h' rfl rfl
  rw [setIntegral_congr_fun measurableSet_Icc hFun,
    integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have hI : Icc (-a) a ∩ Icc (-1:ℝ) 1 = Icc (-a) a :=
    inter_eq_left.mpr (Icc_subset_Icc (by linarith [ha.2]) ha.2)
  rw [hI]

/-- Layer-cake identity with Fubini made explicit. The only additional
hypothesis is integrability of the bounded rectangular indicator
integrand; this follows for q ≥ 0,k>0 from compact-support boundedness,
to be discharged separately. -/
theorem projection_layerCake_of_integrable {k q u : ℝ} (hk : 0<k)
    (hInt : Integrable (Function.uncurry (layerIntegrand k q u))
      ((volume.restrict (Icc (-1:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))) :
    (∫ z in Icc (-1:ℝ) 1, |√u-z|^q*(1-z^2)^k) =
      ∫ t in Icc (0:ℝ) 1, ∫ z in Icc (-(layerRadius k t)) (layerRadius k t), |√u-z|^q := by
  calc
    _ = ∫ z in Icc (-1:ℝ) 1, ∫ t in Icc (0:ℝ) 1, layerIntegrand k q u z t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      exact (layerIntegrand_vertical hk hz).symm
    _ = ∫ t in Icc (0:ℝ) 1, ∫ z in Icc (-1:ℝ) 1, layerIntegrand k q u z t :=
      integral_integral_swap hInt
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact layerIntegrand_horizontal hk ht


/-- The rectangular layer-cake integrand is measurable and bounded
on the compact support: no improper integration at t=1 is needed. -/
theorem layerIntegrand_integrable {k q u : ℝ} (hk : 0<k) (hq : 0 ≤ q) :
    Integrable (Function.uncurry (layerIntegrand k q u))
      ((volume.restrict (Icc (-1:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  have hc : Continuous (fun p : ℝ×ℝ => (1-p.1^2)^k) :=
    (Real.continuous_rpow_const hk.le).comp (continuous_const.sub (continuous_fst.pow 2))
  have hF : Continuous (fun p : ℝ×ℝ => |√u-p.1|^q) :=
    (Real.continuous_rpow_const hq).comp ((continuous_const.sub continuous_fst).abs)
  have hm : Measurable (Function.uncurry (layerIntegrand k q u)) := by
    exact Measurable.ite (measurableSet_le continuous_snd.measurable hc.measurable)
      hF.measurable measurable_const
  have hAE : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc (-1:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with z hz
        exact ae_of_all _ (fun t => hz))
  apply Integrable.of_bound hm.aestronglyMeasurable ((√u+1)^q)
  filter_upwards [hAE] with p hp
  unfold Function.uncurry layerIntegrand
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq
    have hz : |p.1| ≤ 1 := abs_le.mpr hp
    calc
      |√u-p.1|  ≤  |√u|+|p.1| := abs_sub _ _
      _  ≤  √u+1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)];linarith
  · simp [Real.rpow_nonneg (by positivity : 0 ≤ √u+1) q]

theorem projection_layerCake {k q u : ℝ} (hk : 0<k) (hq : 0 ≤ q) :
    (∫ z in Icc (-1:ℝ) 1, |√u-z|^q*(1-z^2)^k) =
      ∫ t in Icc (0:ℝ) 1, ∫ z in Icc (-(layerRadius k t)) (layerRadius k t), |√u-z|^q :=
  projection_layerCake_of_integrable hk (layerIntegrand_integrable hk hq)

def projectedPowerPotential (k q u : ℝ) : ℝ :=
  ∫ z in Icc (-1:ℝ) 1, |√u-z|^q*(1-z^2)^k

/-- The weighted interval integral is exactly twice the interval radius
times its normalized expectation; at radius zero both are zero. -/
theorem layerWeighted_eq_integral {a q u : ℝ} (ha : 0 ≤ a) :
    (∫ z in Icc (-a) a, |√u-z|^q) = 2*a*uniformIntervalExpectation a q u := by
  by_cases h0 : a=0
  · subst a;simp [uniformIntervalExpectation]
  · rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    unfold uniformIntervalExpectation
    field_simp [h0]

theorem layerWeighted_integrable {k q u : ℝ} (hk : 0<k) (hq : 0 ≤ q) :
    Integrable (fun t => 2*(layerRadius k t)*uniformIntervalExpectation (layerRadius k t) q u)
      (volume.restrict (Icc (0:ℝ) 1)) := by
  have hInt := layerIntegrand_integrable (u:=u) hk hq
  have h := hInt.integral_prod_right
  apply h.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) 1) measurableSet_Icc] with t ht
  change (∫ z in Icc (-1:ℝ) 1, layerIntegrand k q u z t) = _
  rw [layerIntegrand_horizontal hk ht,layerWeighted_eq_integral (layerRadius_mem_unit hk ht).1]

theorem projectedPowerPotential_eq_mixture (k q u : ℝ) (hk : 0<k) (hq : 0 ≤ q) :
    projectedPowerPotential k q u =
      ∫ t in Icc (0:ℝ) 1, 2*(layerRadius k t)*uniformIntervalExpectation (layerRadius k t) q u := by
  unfold projectedPowerPotential
  rw [projection_layerCake hk hq]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact layerWeighted_eq_integral (layerRadius_mem_unit hk ht).1

/-- Actual unnormalized projected-ball polynomial-density potential is
concave in squared radius for real 1 ≤ q ≤ 2 and every positive k. -/
theorem projectedPowerPotential_concave {k q : ℝ} (hk : 0<k) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (projectedPowerPotential k q) := by
  have hFun : projectedPowerPotential k q =
      (fun u => ∫ t in Icc (0:ℝ) 1,
        2*(layerRadius k t)*uniformIntervalExpectation (layerRadius k t) q u) :=
    funext (fun u => projectedPowerPotential_eq_mixture k q u hk (by linarith))
  rw [hFun]
  apply integral_concaveOn_of_integrand_ae (convex_Ici 0) _ (fun u _ => layerWeighted_integrable hk (by linarith))
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) 1) measurableSet_Icc] with t ht
  have ha := (layerRadius_mem_unit hk ht).1
  by_cases h0 : layerRadius k t=0
  · simpa [h0] using (concaveOn_const (c:=(0:ℝ)) (convex_Ici (0:ℝ)))
  · have ha' : 0<layerRadius k t := lt_of_le_of_ne ha (Ne.symm h0)
    exact (uniformIntervalExpectation_concave ha' hq1 hq2).smul (by positivity)

theorem projectedPowerPotential_convex {k q : ℝ} (hk : 0<k) (hq : 2 ≤ q) :
    ConvexOn ℝ (Ici 0) (projectedPowerPotential k q) := by
  have hFun : projectedPowerPotential k q =
      (fun u => ∫ t in Icc (0:ℝ) 1,
        2*(layerRadius k t)*uniformIntervalExpectation (layerRadius k t) q u) :=
    funext (fun u => projectedPowerPotential_eq_mixture k q u hk (by linarith))
  rw [hFun]
  apply integral_convexOn_of_integrand_ae (convex_Ici 0) _ (fun u _ => layerWeighted_integrable hk (by linarith))
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) 1) measurableSet_Icc] with t ht
  have ha := (layerRadius_mem_unit hk ht).1
  by_cases h0 : layerRadius k t=0
  · simpa [h0] using (convexOn_const (c:=(0:ℝ)) (convex_Ici (0:ℝ)))
  · have ha' : 0<layerRadius k t := lt_of_le_of_ne ha (Ne.symm h0)
    exact (uniformIntervalExpectation_convex ha' hq).smul (by positivity)

#print axioms layerRadius_mem_unit
#print axioms projectDensity_superlevel_iff
#print axioms layerIntegrand_vertical
#print axioms layerIntegrand_horizontal
#print axioms projection_layerCake_of_integrable
#print axioms layerIntegrand_integrable
#print axioms projection_layerCake
#print axioms projectedPowerPotential_eq_mixture
#print axioms projectedPowerPotential_concave
#print axioms projectedPowerPotential_convex
end PowerDistance
