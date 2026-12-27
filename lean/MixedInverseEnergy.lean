import FeynmanScalar
import InversePowerEnergy
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def mixedInversePairKernel (A B c d : ℝ) (z : E×E) : ℝ :=
  (squareDistance E z)^2*(squareDistance E z+c)^(-A)*(squareDistance E z+d)^(-B)

def feynmanBetaPairKernel (A B c d v : ℝ) (z : E×E) : ℝ :=
  inversePowerPairKernel E (A+B) (c*v+d*(1-v)) z*betaWeight A B v

theorem mixedInverse_scalar_bound {A B c d D : ℝ} (hD : 0≤D) (hc : 0≤c) (hd : 0≤d)
    (hA : 0≤A) (hB : 0≤B) (hs : A+B≤1) :
    0 ≤ D^2*(D+c)^(-A)*(D+d)^(-B) ∧
      D^2*(D+c)^(-A)*(D+d)^(-B)≤D+D^2 := by
  refine ⟨by positivity,?_⟩
  rcases eq_or_lt_of_le hD with h0|h0
  · simp [←h0]
  have h1 := Real.rpow_le_rpow_of_nonpos h0 (by linarith : D≤D+c) (neg_nonpos.mpr hA)
  have h2 := Real.rpow_le_rpow_of_nonpos h0 (by linarith : D≤D+d) (neg_nonpos.mpr hB)
  have hh := mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith : 0≤D+d) _)
    (Real.rpow_nonneg h0.le _)
  rw [←Real.rpow_add h0,show -A+ -B=-(A+B) by ring] at hh
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg D)
  have hh' := (inversePower_scalar_bound hD (c:=0) le_rfl (add_nonneg hA hB) hs).2
  rw [add_zero] at hh'
  rw [mul_assoc]
  exact h.trans hh'

theorem mixedInversePair_integrable (ρ : Measure (E×E)) {A B c d : ℝ}
    (hc : 0≤c) (hd : 0≤d) (hA : 0≤A) (hB : 0≤B) (hs : A+B≤1)
    (h2 : Integrable (squareDistance E) ρ)
    (h4 : Integrable (fun z => (squareDistance E z)^2) ρ) :
    Integrable (mixedInversePairKernel E A B c d) ρ := by
  apply (h2.add h4).mono'
  · have hm : Measurable (mixedInversePairKernel E A B c d) := by
      unfold mixedInversePairKernel squareDistance
      exact ((continuous_dist.pow 2 |>.pow 2).measurable.mul
        ((measurable_realRpow_const (-A)).comp ((continuous_dist.pow 2 |>.add continuous_const).measurable))).mul
        ((measurable_realRpow_const (-B)).comp ((continuous_dist.pow 2 |>.add continuous_const).measurable))
    exact hm.aestronglyMeasurable
  · filter_upwards [] with z
    have h := mixedInverse_scalar_bound (sq_nonneg (dist z.1 z.2)) hc hd hA hB hs
    unfold mixedInversePairKernel squareDistance
    rw [Real.norm_of_nonneg h.1]
    exact h.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem feynmanBetaPair_point {A B c d : ℝ} (hA : 0<A) (hB : 0<B)
    (hc : 0≤c) (hd : 0≤d) (z:E×E) :
    (∫ v in Ioc 0 1, feynmanBetaPairKernel E A B c d v z) =
      mixedInversePairKernel E A B c d z*(Real.Gamma A*Real.Gamma B/Real.Gamma (A+B)) := by
  let D := squareDistance E z
  have hD : 0≤D := sq_nonneg _
  rcases eq_or_lt_of_le hD with hzero|hpos
  · simp [feynmanBetaPairKernel,inversePowerPairKernel,mixedInversePairKernel,show squareDistance E z=0 from hzero.symm]
  have he := positiveFeynman hA hB (add_pos_of_pos_of_nonneg hpos hc)
    (add_pos_of_pos_of_nonneg hpos hd)
  have hGamma := Real.Gamma_pos_of_pos (add_pos hA hB)
  have hβ : (∫ v in Ioc (0:ℝ) 1, betaWeight A B v*((D+c)*v+(D+d)*(1-v))^(-(A+B))) =
      ((D+c)^(-A)*(D+d)^(-B))*(Real.Gamma A*Real.Gamma B/Real.Gamma (A+B)) := by
    field_simp [hGamma.ne']
    nlinarith only [he]
  change (∫ v in Ioc (0:ℝ) 1,
    D^2*(D+(c*v+d*(1-v)))^(-(A+B))*betaWeight A B v) = _
  have heq (v:ℝ) :
      D^2*(D+(c*v+d*(1-v)))^(-(A+B))*betaWeight A B v =
        D^2*(betaWeight A B v*((D+c)*v+(D+d)*(1-v))^(-(A+B))) := by
    rw [show (D+c)*v+(D+d)*(1-v)=D+(c*v+d*(1-v)) by ring]
    ring
  simp_rw [heq,integral_const_mul,hβ]
  unfold mixedInversePairKernel
  change D^2*(((D+c)^(-A)*(D+d)^(-B))*(Real.Gamma A*Real.Gamma B/Real.Gamma (A+B))) =
      D^2*(D+c)^(-A)*(D+d)^(-B)*(Real.Gamma A*Real.Gamma B/Real.Gamma (A+B))
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem feynmanBetaPair_fiber_integrable {A B c d : ℝ} (hA : 0<A) (hB : 0<B)
    (hs : A+B≤1) (hc : 0≤c) (hd : 0≤d) (z:E×E) :
    IntegrableOn (fun v => feynmanBetaPairKernel E A B c d v z) (Ioc 0 1) := by
  let D := squareDistance E z
  have hD : 0≤D := sq_nonneg _
  apply ((betaWeight_integrable hA hB).const_mul (D+D^2)).mono'
  · have hm : Measurable (fun v => feynmanBetaPairKernel E A B c d v z) := by
      unfold feynmanBetaPairKernel inversePowerPairKernel betaWeight
      apply Measurable.mul
      · exact measurable_const.mul ((measurable_realRpow_const (-(A+B))).comp
          (by fun_prop : Measurable (fun v:ℝ => squareDistance E z+(c*v+d*(1-v)))))
      · exact (measurable_realRpow_const (A-1)).mul
          ((measurable_realRpow_const (B-1)).comp (by fun_prop : Measurable (fun v:ℝ => 1-v)))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hshift : 0≤c*v+d*(1-v) :=
      add_nonneg (mul_nonneg hc hv.1.le) (mul_nonneg hd (sub_nonneg.mpr hv.2))
    have h := inversePower_scalar_bound hD hshift (add_nonneg hA.le hB.le) hs
    have hw : 0≤betaWeight A B v :=
      mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)
    unfold feynmanBetaPairKernel inversePowerPairKernel
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (add_nonneg hD hshift) _)) hw)]
    exact mul_le_mul_of_nonneg_right h.2 hw

theorem mixedInversePair_energy_nonneg
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B c d : ℝ} (hA : 0≤A) (hB : 0≤B) (hs : A+B≤1) (hc : 0≤c) (hd : 0≤d)
    (h2μ : Integrable (squareDistance E) (μ.prod μ))
    (h2ν : Integrable (squareDistance E) (ν.prod ν))
    (h2c : Integrable (squareDistance E) (μ.prod ν))
    (h4μ : Integrable (fun z => (squareDistance E z)^2) (μ.prod μ))
    (h4ν : Integrable (fun z => (squareDistance E z)^2) (ν.prod ν))
    (h4c : Integrable (fun z => (squareDistance E z)^2) (μ.prod ν))
    (hzero : signedKernelEnergy μ ν (squareDistance E)=0)
    (hquartic : 0 ≤ signedKernelEnergy μ ν (fun z => (squareDistance E z)^2)) :
    0 ≤ signedKernelEnergy μ ν (mixedInversePairKernel E A B c d) := by
  have hSingle (q w : ℝ) (hq0 : 0≤q) (hq1 : q≤1) (hw : 0≤w) :
      0 ≤ signedKernelEnergy μ ν (inversePowerPairKernel E q w) :=
    inversePowerPair_energy_nonneg E μ ν hq0 hq1 hw h2μ h2ν h2c h4μ h4ν h4c hzero hquartic
  rcases eq_or_lt_of_le hA with he|hA'
  · subst A
    have heq : mixedInversePairKernel E 0 B c d=inversePowerPairKernel E B d := by
      funext z
      simp [mixedInversePairKernel,inversePowerPairKernel]
    rw [heq]
    exact hSingle B d hB (by linarith) hd
  rcases eq_or_lt_of_le hB with he|hB'
  · subst B
    have heq : mixedInversePairKernel E A 0 c d=inversePowerPairKernel E A c := by
      funext z
      simp [mixedInversePairKernel,inversePowerPairKernel]
    rw [heq]
    exact hSingle A c hA (by linarith) hc
  let lam := volume.restrict (Ioc (0:ℝ) 1)
  let K := feynmanBetaPairKernel E A B c d
  let M := Real.Gamma A*Real.Gamma B/Real.Gamma (A+B)
  have hM : 0<M := div_pos (mul_pos (Real.Gamma_pos_of_pos hA') (Real.Gamma_pos_of_pos hB'))
    (Real.Gamma_pos_of_pos (add_pos hA' hB'))
  have hm : Measurable (fun p : (E×E)×ℝ => K p.2 p.1) := by
    dsimp [K,feynmanBetaPairKernel,inversePowerPairKernel,betaWeight,squareDistance]
    apply Measurable.mul
    · apply Measurable.mul
      · fun_prop
      · exact (measurable_realRpow_const (-(A+B))).comp (by fun_prop)
    · exact ((measurable_realRpow_const (A-1)).comp measurable_snd).mul
        ((measurable_realRpow_const (B-1)).comp (by fun_prop))
  have hn : ∀ z:E×E, ∀ᵐ v ∂lam, 0 ≤ K v z := by
    intro z
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
    have hshift : 0≤c*v+d*(1-v) :=
      add_nonneg (mul_nonneg hc hv.1.le) (mul_nonneg hd (sub_nonneg.mpr hv.2))
    have h := inversePower_scalar_bound (sq_nonneg (dist z.1 z.2)) hshift (add_nonneg hA hB) hs
    have hw := mul_nonneg (Real.rpow_nonneg hv.1.le (A-1)) (Real.rpow_nonneg (sub_nonneg.mpr hv.2) (B-1))
    exact mul_nonneg h.1 hw
  have hI : ∀ z:E×E, Integrable (fun v => K v z) lam := fun z =>
    feynmanBetaPair_fiber_integrable E hA' hB' hs hc hd z
  have hEq : (fun z:E×E => ∫ v,K v z ∂lam) = (fun z => mixedInversePairKernel E A B c d z*M) :=
    funext (feynmanBetaPair_point E hA' hB' hc hd)
  have h1 := (mixedInversePair_integrable E (μ.prod μ) hc hd hA hB hs h2μ h4μ).mul_const M
  have h2 := (mixedInversePair_integrable E (ν.prod ν) hc hd hA hB hs h2ν h4ν).mul_const M
  have h3 := (mixedInversePair_integrable E (μ.prod ν) hc hd hA hB hs h2c h4c).mul_const M
  rw [←hEq] at h1 h2 h3
  have hs' : ∀ᵐ v ∂lam, 0 ≤ signedKernelEnergy μ ν (K v) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
    have hshift : 0≤c*v+d*(1-v) :=
      add_nonneg (mul_nonneg hc hv.1.le) (mul_nonneg hd (sub_nonneg.mpr hv.2))
    have h := hSingle (A+B) (c*v+d*(1-v)) (add_nonneg hA hB) hs hshift
    have heq : K v=(fun z => inversePowerPairKernel E (A+B) (c*v+d*(1-v)) z*betaWeight A B v) := rfl
    rw [heq,signedEnergy_mul_const]
    exact mul_nonneg h (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _))
  have h := positiveKernelMixture_energy_nonneg μ ν lam K hm hn hI h1 h2 h3 hs'
  rw [hEq,signedEnergy_mul_const] at h
  exact nonneg_of_mul_nonneg_left h hM

#print axioms mixedInverse_scalar_bound
#print axioms mixedInversePair_integrable
#print axioms feynmanBetaPair_point
#print axioms feynmanBetaPair_fiber_integrable
#print axioms mixedInversePair_energy_nonneg
end
end PowerDistance
