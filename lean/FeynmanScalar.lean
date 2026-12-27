import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace PowerDistance
def betaWeight (A B v : ℝ) : ℝ := v^(A-1)*(1-v)^(B-1)
def gammaKernel (A x t : ℝ) : ℝ := t^(A-1)*Real.exp (-(x*t))
def gammaMix (A B x y s v : ℝ) : ℝ :=
  s^(A+B-1)*Real.exp (-(s*(x*v+y*(1-v))))*betaWeight A B v

theorem gammaKernel_integrable {A x : ℝ} (hA : 0<A) (hx : 0<x) :
    IntegrableOn (gammaKernel A x) (Ioi 0) := by
  unfold gammaKernel
  simpa only [Real.rpow_one,neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=A-1) (p:=1) (b:=x)
      (by linarith) zero_lt_one hx)

theorem gammaKernel_integral {A x : ℝ} (hA : 0<A) (hx : 0<x) :
    (∫ s in Ioi 0, gammaKernel A x s) = x^(-A)*Real.Gamma A := by
  unfold gammaKernel
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hA hx, one_div,Real.inv_rpow hx.le,Real.rpow_neg hx.le]

theorem betaWeight_integrable {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    IntegrableOn (betaWeight A B) (Ioc 0 1) := by
  have h := Complex.betaIntegral_convergent (u:=(A:ℂ)) (v:=(B:ℂ))
    (by simpa using hA) (by simpa using hB)
  have h' := h.1.norm
  refine h'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  dsimp [betaWeight]
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hv.1]
  have hv' : 0≤1-v := sub_nonneg.mpr hv.2
  have heq : ((1:ℂ) - (v:ℂ))=((1-v:ℝ):ℂ) := by push_cast; rfl
  rw [heq, ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hv',Complex.norm_real]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hv' _)]
  simp

theorem gammaMix_integrable {A B x y : ℝ} (hA : 0<A) (hB : 0<B) (hx : 0<x) (hy : 0<y) :
    Integrable (fun p : ℝ×ℝ => gammaMix A B x y p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  let m := min x y
  have hm : 0<m := lt_min hx hy
  have hK := gammaKernel_integrable (show 0<A+B by linarith) hm
  have hW := betaWeight_integrable hA hB
  have hprod := hK.mul_prod hW
  apply hprod.mono'
  · unfold gammaMix betaWeight
    fun_prop
  · filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi (0:ℝ))) (ν:=volume.restrict (Ioc (0:ℝ) 1))).tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Ioi),
      (Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Ioi (0:ℝ))) (ν:=volume.restrict (Ioc (0:ℝ) 1))).tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Ioc)] with p hs hv
    have hw : 0≤betaWeight A B p.2 := by
      unfold betaWeight
      exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)
    have hmle : m≤x*p.2+y*(1-p.2) := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left x y) hv.1.le
      have h2 := mul_le_mul_of_nonneg_right (min_le_right x y) (sub_nonneg.mpr hv.2)
      dsimp [m]; nlinarith only [h1,h2]
    have hExp : Real.exp (-(p.1*(x*p.2+y*(1-p.2))))≤Real.exp (-(m*p.1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hmle hs.le]
    dsimp [gammaMix,gammaKernel]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le) hw)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg hs.le _)) hw

theorem gammaMix_scaled {A B x y s : ℝ} (hs : 0<s) :
    (∫ t in 0..s, gammaKernel A x t*gammaKernel B y (s-t)) =
      ∫ v in 0..1, gammaMix A B x y s v := by
  let f := fun t => gammaKernel A x t*gammaKernel B y (s-t)
  change (∫ t in 0..s, f t) = _
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) f s
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  rw [←he,←intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  dsimp [f,gammaKernel,gammaMix,betaWeight]
  rw [show s-s*v=s*(1-v) by ring, Real.mul_rpow hs.le hv.1.le,
    Real.mul_rpow hs.le (sub_nonneg.mpr hv.2)]
  have hp : s*s^(A-1)*s^(B-1)=s^(A+B-1) := by
    nth_rewrite 1 [← Real.rpow_one s]
    rw [←Real.rpow_add hs,←Real.rpow_add hs]
    congr 1
    ring
  have he : Real.exp (-(x*(s*v)))*Real.exp (-(y*(s*(1-v))))=
      Real.exp (-(s*(x*v+y*(1-v)))) := by rw [←Real.exp_add]; congr 1; ring
  calc
    _ = (s*s^(A-1)*s^(B-1))*(Real.exp (-(x*(s*v)))*Real.exp (-(y*(s*(1-v)))))*(v^(A-1)*(1-v)^(B-1)) := by ring
    _ = _ := by rw [hp,he]

/-- Actual positive Feynman parameter representation, without an assumed
integral identity or joint integrability premise. -/
theorem positiveFeynman {A B x y : ℝ} (hA : 0<A) (hB : 0<B) (hx : 0<x) (hy : 0<y) :
    (x^(-A)*y^(-B))*(Real.Gamma A*Real.Gamma B) =
      Real.Gamma (A+B)*(∫ v in Ioc 0 1, betaWeight A B v*(x*v+y*(1-v))^(-(A+B))) := by
  have hcv := integral_posConvolution (gammaKernel_integrable hA hx)
    (gammaKernel_integrable hB hy) (ContinuousLinearMap.mul ℝ ℝ)
  simp_rw [ContinuousLinearMap.mul_apply'] at hcv
  rw [gammaKernel_integral hA hx,gammaKernel_integral hB hy] at hcv
  calc
    _ = (x^(-A)*Real.Gamma A)*(y^(-B)*Real.Gamma B) := by ring
    _ = ∫ s in Ioi 0, ∫ t in 0..s, gammaKernel A x t*gammaKernel B y (s-t) := hcv.symm
    _ = ∫ s in Ioi 0, ∫ v in Ioc 0 1, gammaMix A B x y s v := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro s hs
      change (∫ t in 0..s, gammaKernel A x t*gammaKernel B y (s-t)) = _
      rw [gammaMix_scaled hs,intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ v in Ioc 0 1, ∫ s in Ioi 0, gammaMix A B x y s v :=
      integral_integral_swap (gammaMix_integrable hA hB hx hy)
    _ = _ := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc; intro v hv
      have hc : 0<x*v+y*(1-v) := add_pos_of_pos_of_nonneg (mul_pos hx hv.1) (mul_nonneg hy.le (sub_nonneg.mpr hv.2))
      change (∫ s in Ioi 0, gammaMix A B x y s v) = _
      unfold gammaMix
      rw [integral_mul_const]
      simp_rw [show ∀ s : ℝ, s*(x*v+y*(1-v))=(x*v+y*(1-v))*s by intro s; ring]
      change (∫ s in Ioi 0, gammaKernel (A+B) (x*v+y*(1-v)) s)*betaWeight A B v = _
      rw [gammaKernel_integral (by linarith) hc]
      ring

#print axioms gammaKernel_integrable
#print axioms gammaKernel_integral
#print axioms betaWeight_integrable
#print axioms gammaMix_integrable
#print axioms gammaMix_scaled
#print axioms positiveFeynman
end PowerDistance
