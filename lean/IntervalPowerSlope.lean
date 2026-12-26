/- SPDX-License-Identifier: MIT -/
import IntervalPowerSigns
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Real Set MeasureTheory intervalIntegral

/-- Unscaled squared-radius potential slopes in the two radial regimes. -/
def insideSlope (a q r : ℝ) : ℝ := ((a+r)^q-(a-r)^q)/r
def outsideSlope (a q r : ℝ) : ℝ := ((r+a)^q-(r-a)^q)/r

def uniformSlope (a q r : ℝ) : ℝ := ((a+r)^q - |a-r|^q)/r

/-- The interior slope equals a symmetric power average, by exact affine
integration; no quadrature or numerical estimates. -/
theorem insideSlope_eq_integral (a q r : ℝ) (hq : 1 ≤ q) (hr : 0 < r) :
    insideSlope a q r = q * ∫ t in (0:ℝ)..1,
      ((a+r*t)^(q-1)+(a-r*t)^(q-1)) := by
  have hp := intervalIntegral.integral_comp_mul_add
    (f:=fun x : ℝ => x^(q-1)) (a:=0) (b:=1) (c:=r) hr.ne' a
  have hm := intervalIntegral.integral_comp_mul_add
    (f:=fun x : ℝ => x^(q-1)) (a:=0) (b:=1) (c:=-r) (neg_ne_zero.mpr hr.ne') a
  simp only [mul_zero,mul_one,zero_add,smul_eq_mul] at hp hm
  rw [integral_rpow (Or.inl (by linarith : -1 < q-1))] at hp hm
  rw [sub_add_cancel] at hp hm
  have hplus : (∫ t in (0:ℝ)..1, (a+r*t)^(q-1)) =
      r⁻¹*((a+r)^q-a^q)/q := by
    have hf : (fun t : ℝ => (a+r*t)^(q-1)) = (fun t : ℝ => (r*t+a)^(q-1)) := by
      funext t; rw [add_comm a]
    rw [hf,hp,add_comm r a]
    ring
  have hminus : (∫ t in (0:ℝ)..1, (a-r*t)^(q-1)) =
      (-r)⁻¹*((a-r)^q-a^q)/q := by
    have hf : (fun t : ℝ => (a-r*t)^(q-1)) = (fun t : ℝ => ((-r)*t+a)^(q-1)) := by
      funext t;congr 1;ring
    rw [hf,hm,show -r+a=a-r by ring]
    ring
  have hc : Continuous (fun x : ℝ => x^(q-1)) := Real.continuous_rpow_const (by linarith)
  have hpC : Continuous (fun t : ℝ => (a+r*t)^(q-1)) :=
    hc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hmC : Continuous (fun t : ℝ => (a-r*t)^(q-1)) :=
    hc.comp (continuous_const.sub (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add (hpC.intervalIntegrable _ _) (hmC.intervalIntegrable _ _),
    hplus,hminus,insideSlope]
  field_simp [hr.ne',show q ≠ 0 by linarith]
  ring

theorem insideSlope_antitone {a q s r : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hs : 0 < s) (hsr : s ≤ r) (hra : r ≤ a) :
    insideSlope a q r ≤ insideSlope a q s := by
  have hr := lt_of_lt_of_le hs hsr
  rw [insideSlope_eq_integral a q r hq1 hr,insideSlope_eq_integral a q s hq1 hs]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hc : Continuous (fun x : ℝ => x^(q-1)) := Real.continuous_rpow_const (by linarith)
  have hi (t : ℝ) : IntervalIntegrable
      (fun x : ℝ => (a+t*x)^(q-1)+(a-t*x)^(q-1)) volume 0 1 :=
    ((hc.comp (continuous_const.add (continuous_const.mul continuous_id))).add
      (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (hi r) (hi s)
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  apply symmetric_rpow_nonincreasing (by linarith : 0 ≤ q-1) (by linarith : q-1 ≤ 1)
    (mul_nonneg hs.le ht0) (mul_le_mul_of_nonneg_right hsr ht0)
  exact (mul_le_of_le_one_right hr.le ht1).trans hra

theorem insideSlope_monotone {a q s r : ℝ} (hq : 2 ≤ q)
    (hs : 0 < s) (hsr : s ≤ r) (hra : r ≤ a) :
    insideSlope a q s ≤ insideSlope a q r := by
  have hr := lt_of_lt_of_le hs hsr
  rw [insideSlope_eq_integral a q s (by linarith) hs,
    insideSlope_eq_integral a q r (by linarith) hr]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hc : Continuous (fun x : ℝ => x^(q-1)) := Real.continuous_rpow_const (by linarith)
  have hi (t : ℝ) : IntervalIntegrable
      (fun x : ℝ => (a+t*x)^(q-1)+(a-t*x)^(q-1)) volume 0 1 :=
    ((hc.comp (continuous_const.add (continuous_const.mul continuous_id))).add
      (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (hi s) (hi r)
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  apply symmetric_rpow_nondecreasing (by linarith : 1 ≤ q-1)
    (mul_nonneg hs.le ht0) (mul_le_mul_of_nonneg_right hsr ht0)
  exact (mul_le_of_le_one_right hr.le ht1).trans hra

def outsideDerivative (a q r : ℝ) : ℝ :=
  (q*((r+a)^(q-1)-(r-a)^(q-1))*r-((r+a)^q-(r-a)^q))/r^2

theorem outsideSlope_hasDerivAt {a q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    HasDerivAt (outsideSlope a q) (outsideDerivative a q r) r := by
  have hp := ((hasDerivAt_id r).add_const a).rpow_const (p:=q) (Or.inr hq)
  have hm := ((hasDerivAt_id r).sub_const a).rpow_const (p:=q) (Or.inr hq)
  have hE : outsideDerivative a q r =
      ((1*q*(r+a)^(q-1)-1*q*(r-a)^(q-1))*r-
      ((r+a)^q-(r-a)^q)*1)/r^2 := by unfold outsideDerivative;ring
  rw [hE]
  exact (hp.sub hm).div (hasDerivAt_id r) hr.ne' 

/-- Dimensionless exterior sign formula after differentiating the exact
unscaled squared-radius slope. -/
theorem outsideDerivative_eq (a q r : ℝ) (ha : 0 < a) (har : a < r) :
    outsideDerivative a q r =
      (r^(q-1)*r/r^2)*exteriorNumerator (q-1) (a/r) := by
  have hr : 0 < r := ha.trans har
  have hp : 0 < r+a := by linarith
  have hm : 0 < r-a := by linarith
  have hP : r+a=r*(1+a/r) := by field_simp [hr.ne']
  have hM : r-a=r*(1-a/r) := by field_simp [hr.ne']
  have hpos : 0 ≤ 1+a/r := by positivity
  have hneg : 0 ≤ 1-a/r := sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith))
  have hpq : (r+a)^q = (r+a)^(q-1)*(r+a) := by
    calc
      (r+a)^q = (r+a)^((q-1)+1) := by congr 1;ring
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_one]
  have hmq : (r-a)^q = (r-a)^(q-1)*(r-a) := by
    calc
      (r-a)^q = (r-a)^((q-1)+1) := by congr 1;ring
      _ = _ := by rw [Real.rpow_add hm,Real.rpow_one]
  unfold outsideDerivative exteriorNumerator
  rw [hpq,hmq,hP,hM,Real.mul_rpow hr.le hpos,Real.mul_rpow hr.le hneg]
  field_simp [hr.ne']
  ring

theorem outsideDerivative_nonpos {a q r : ℝ} (ha : 0 < a) (har : a < r)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    outsideDerivative a q r ≤ 0 := by
  have hr := ha.trans har
  rw [outsideDerivative_eq a q r ha har]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (exteriorNumerator_nonpos (by linarith) (by linarith)
      (div_nonneg ha.le hr.le) ((div_lt_iff₀ hr).mpr (by linarith)))

theorem outsideDerivative_nonneg {a q r : ℝ} (ha : 0 < a) (har : a < r)
    (hq : 2 ≤ q) :
    0 ≤ outsideDerivative a q r := by
  have hr := ha.trans har
  rw [outsideDerivative_eq a q r ha har]
  exact mul_nonneg (by positivity)
    (exteriorNumerator_nonneg (by linarith) (div_nonneg ha.le hr.le)
      ((div_lt_iff₀ hr).mpr (by linarith)))

theorem outsideSlope_continuousOn {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) :
    ContinuousOn (outsideSlope a q) (Ici a) := by
  have hc : Continuous (fun x : ℝ => x^q) := Real.continuous_rpow_const (by linarith)
  exact ((hc.comp (continuous_id.add continuous_const)).sub
    (hc.comp (continuous_id.sub continuous_const))).continuousOn.div
    continuous_id.continuousOn (fun x hx => (ha.trans_le hx).ne')

theorem outsideSlope_antitone {a q : ℝ} (ha : 0 < a) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    AntitoneOn (outsideSlope a q) (Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a) (outsideSlope_continuousOn ha hq1)
  · intro r hr
    rw [interior_Ici] at hr
    exact (outsideSlope_hasDerivAt hq1 (ha.trans hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(outsideSlope_hasDerivAt hq1 (ha.trans hr)).deriv]
    exact outsideDerivative_nonpos ha hr hq1 hq2

theorem outsideSlope_monotone {a q : ℝ} (ha : 0 < a) (hq : 2 ≤ q) :
    MonotoneOn (outsideSlope a q) (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a) (outsideSlope_continuousOn ha (by linarith))
  · intro r hr
    rw [interior_Ici] at hr
    exact (outsideSlope_hasDerivAt (by linarith : 1 ≤ q) (ha.trans hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(outsideSlope_hasDerivAt (by linarith : 1 ≤ q) (ha.trans hr)).deriv]
    exact outsideDerivative_nonneg ha hr hq

theorem uniformSlope_inside {a q r : ℝ} (h : r ≤ a) :
    uniformSlope a q r = insideSlope a q r := by
  unfold uniformSlope insideSlope
  rw [abs_of_nonneg (sub_nonneg.mpr h)]

theorem uniformSlope_outside {a q r : ℝ} (h : a ≤ r) :
    uniformSlope a q r = outsideSlope a q r := by
  unfold uniformSlope outsideSlope
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  rw [show -(a-r)=r-a by ring,add_comm a r]

/-- Global monotonicity across the touching point r=a, not only
within one branch. The unscaled slope is proportional to F'_q(r²). -/
theorem uniformSlope_antitone {a q : ℝ} (ha : 0 < a) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    AntitoneOn (uniformSlope a q) (Ioi 0) := by
  intro s hs r hr hsr
  by_cases hra : r ≤ a
  · rw [uniformSlope_inside hra,uniformSlope_inside (hsr.trans hra)]
    exact insideSlope_antitone hq1 hq2 hs hsr hra
  · have har : a ≤ r := le_of_not_ge hra
    by_cases has : a ≤ s
    · rw [uniformSlope_outside har,uniformSlope_outside has]
      exact outsideSlope_antitone ha hq1 hq2 has har hsr
    · have hsa := le_of_not_ge has
      calc
        uniformSlope a q r = outsideSlope a q r := uniformSlope_outside har
        _ ≤ outsideSlope a q a := outsideSlope_antitone ha hq1 hq2 (mem_Ici.mpr (le_refl a)) har har
        _ = uniformSlope a q a := (uniformSlope_outside le_rfl).symm
        _ = insideSlope a q a := uniformSlope_inside le_rfl
        _ ≤ insideSlope a q s := insideSlope_antitone hq1 hq2 hs hsa le_rfl
        _ = uniformSlope a q s := (uniformSlope_inside hsa).symm

theorem uniformSlope_monotone {a q : ℝ} (ha : 0 < a) (hq : 2 ≤ q) :
    MonotoneOn (uniformSlope a q) (Ioi 0) := by
  intro s hs r hr hsr
  by_cases hra : r ≤ a
  · rw [uniformSlope_inside hra,uniformSlope_inside (hsr.trans hra)]
    exact insideSlope_monotone hq hs hsr hra
  · have har : a ≤ r := le_of_not_ge hra
    by_cases has : a ≤ s
    · rw [uniformSlope_outside har,uniformSlope_outside has]
      exact outsideSlope_monotone ha hq has har hsr
    · have hsa := le_of_not_ge has
      calc
        uniformSlope a q s = insideSlope a q s := uniformSlope_inside hsa
        _ ≤ insideSlope a q a := insideSlope_monotone hq hs hsa le_rfl
        _ = uniformSlope a q a := (uniformSlope_inside le_rfl).symm
        _ = outsideSlope a q a := uniformSlope_outside le_rfl
        _ ≤ outsideSlope a q r := outsideSlope_monotone ha hq (mem_Ici.mpr (le_refl a)) har har
        _ = uniformSlope a q r := (uniformSlope_outside har).symm

#print axioms insideSlope_eq_integral
#print axioms insideSlope_antitone
#print axioms insideSlope_monotone
#print axioms outsideSlope_hasDerivAt
#print axioms outsideDerivative_eq
#print axioms outsideDerivative_nonpos
#print axioms outsideDerivative_nonneg
#print axioms uniformSlope_antitone
#print axioms uniformSlope_monotone
end PowerDistance
