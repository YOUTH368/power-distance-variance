import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace PowerDistance

def stieltjesIntegrand (q s w : ℝ) : ℝ := w^(-q)/(s+w)
def stieltjesConstant (q : ℝ) : ℝ := ∫ w in Ioi 0, stieltjesIntegrand q 1 w

theorem stieltjes_integrable {q s : ℝ} (hq0 : 0<q) (hq1 : q<1) (hs : 0<s) :
    IntegrableOn (stieltjesIntegrand q s) (Ioi 0) := by
  have hcont : ContinuousOn (stieltjesIntegrand q s) (Ioi 0) := by
    unfold stieltjesIntegrand
    exact (ContinuousOn.rpow_const continuousOn_id fun w hw => Or.inl (mem_Ioi.mp hw).ne').div
      (continuousOn_const.add continuousOn_id) (fun w hw => (add_pos hs hw).ne')
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hb : IntegrableOn (fun w : ℝ => w^(-q)/s) (Ioc 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (r:= -q) (by linarith)
      exact h.1.div_const s
    apply hb.mono'
    · exact (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      unfold stieltjesIntegrand
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw.1.le _) (add_pos hs hw.1).le)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hw.1.le _) hs (by linarith [hw.1])
  · have hb := integrableOn_Ioi_rpow_of_lt (a:= -q-1) (c:=1) (by linarith) zero_lt_one
    apply hb.mono'
    · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0<w := zero_lt_one.trans hw
      unfold stieltjesIntegrand
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw0.le _) (add_pos hs hw0).le),Real.rpow_sub_one hw0.ne']
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hw0.le _) hw0 (by linarith)

theorem stieltjesConstant_pos {q : ℝ} (hq0 : 0<q) (hq1 : q<1) :
    0<stieltjesConstant q := by
  unfold stieltjesConstant
  have hi := stieltjes_integrable hq0 hq1 zero_lt_one
  have h0 : ∀ᵐ w ∂volume.restrict (Ioi (0:ℝ)), 0≤stieltjesIntegrand q 1 w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    unfold stieltjesIntegrand
    exact div_nonneg (Real.rpow_nonneg hw.le _) (add_pos zero_lt_one hw).le
  rw [integral_pos_iff_support_of_nonneg_ae h0 hi]
  have heq : (Function.support (stieltjesIntegrand q 1)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro w hw
    exact div_ne_zero (Real.rpow_pos_of_pos hw _).ne' (add_pos zero_lt_one (mem_Ioi.mp hw)).ne'
  rw [Measure.restrict_apply' measurableSet_Ioi, heq]
  rw [Real.volume_Ioi]; simp

theorem stieltjes_scale {q s : ℝ} (hs : 0<s) :
    (∫ w in Ioi 0, stieltjesIntegrand q s w) = s^(-q)*stieltjesConstant q := by
  have h := integral_comp_mul_left_Ioi' (stieltjesIntegrand q s) 0 hs
  simp only [mul_zero,smul_eq_mul] at h
  rw [←h,←integral_const_mul]
  unfold stieltjesConstant
  rw [←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  dsimp [stieltjesIntegrand]
  rw [Real.mul_rpow hs.le hw.le, show s+s*w=s*(1+w) by ring]
  field_simp [hs.ne', (add_pos zero_lt_one (mem_Ioi.mp hw)).ne']

#print axioms stieltjes_integrable
#print axioms stieltjesConstant_pos
#print axioms stieltjes_scale
end PowerDistance
