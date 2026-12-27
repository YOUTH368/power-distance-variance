/- SPDX-License-Identifier: MIT -/
import ScaleCovarianceDifference
import PowerBallVariancePositive
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Shifted positive-power distance observable, with the zero-distance baseline removed. -/
def shiftedBallObservable (a s : ℝ) (r : ℝ) : ℝ := (a+r^2)^s-a^s

theorem shiftedBallObservable_continuous (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (shiftedBallObservable a s) := by
  unfold shiftedBallObservable
  exact ((Real.continuous_rpow_const hs.le).comp
    (continuous_const.add (continuous_id.pow 2))).sub continuous_const

/-- Pair observables of two bounded probability laws are integrable whenever
the scalar observable is continuous. -/
theorem boundedLaws_pairObservable_integrable
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {r t : ℝ}
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ r) (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun z : E×E => f (dist z.1 z.2)) (α.prod β) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=r+t)).exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound (hf.comp continuous_dist).aestronglyMeasurable C
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=α) (ν:=β)).tendsto_ae.eventually hα,
    (Measure.quasiMeasurePreserving_snd (μ:=α) (ν:=β)).tendsto_ae.eventually hβ] with z hz hz'
  exact hC _ ⟨dist_nonneg,by change dist z.1 z.2 ≤ r+t; rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add hz hz')⟩

/-- Unit-ball squared distance is essentially bounded by 4. -/
theorem powerUnitBall_squaredDistance_bound :
    ∀ᵐ z : E×E ∂((powerUnitBallProb : Measure E).prod powerUnitBallProb),
      dist z.1 z.2^2 ∈ Icc (0:ℝ) 4 := by
  let η : Measure E := powerUnitBallProb
  change ∀ᵐ z : E×E ∂(η.prod η), _
  have hη : ∀ᵐ x ∂η, ‖x‖≤1 := powerUnitBallProb_norm_bound
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=η) (ν:=η)).tendsto_ae.eventually hη,
    (Measure.quasiMeasurePreserving_snd (μ:=η) (ν:=η)).tendsto_ae.eventually hη] with z hz hz'
  have h : dist z.1 z.2 ≤ 2 := by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith only [hz,hz'])
  exact ⟨sq_nonneg _,by nlinarith only [h, dist_nonneg (x:=z.1) (y:=z.2)]⟩

/-- The actual unit-ball squared-distance law has a positive-measure unequal
independent-copy event. This is derived from the proven positive variance,
not from an extra nondegeneracy assumption. -/
theorem powerUnitBall_squaredDistance_unequal_pos (hd : 0<Module.finrank ℝ E) :
    0 < (((powerUnitBallProb : Measure E).prod powerUnitBallProb).prod
      ((powerUnitBallProb : Measure E).prod powerUnitBallProb))
      {w : (E×E)×(E×E) | dist w.1.1 w.1.2^2 ≠ dist w.2.1 w.2.2^2} := by
  let η : Measure E := powerUnitBallProb
  let μ := η.prod η
  let Z : E×E → ℝ := fun z => dist z.1 z.2^2
  have hη : ∀ᵐ x ∂η, ‖x‖ ≤ 1 := powerUnitBallProb_norm_bound
  have hZ : Integrable Z μ := boundedLaws_pairObservable_integrable η η hη hη
    (fun r=>r^2) (continuous_id.pow 2)
  have hZZ : Integrable (fun z => Z z*Z z) μ :=
    boundedLaws_pairObservable_integrable η η hη hη (fun r=>r^2*r^2)
      ((continuous_id.pow 2).mul (continuous_id.pow 2))
  obtain ⟨hI,hEq⟩ := covariance_difference_integral μ Z Z hZ hZ hZZ
  have hv := powerUnitBall_variance_pos (E:=E) hd (p:=2) (by norm_num)
  have he := integral_centered_product_eq μ Z Z hZ hZ hZZ
  have he' : (∫ z, (Z z-(∫ x,Z x ∂μ))*(Z z-(∫ x,Z x ∂μ)) ∂μ)
      = pairPowerVariance η 2 := by
    unfold pairPowerVariance pairPowerMoment
    have hpow (r : ℝ) : r^(2:ℝ)=r^(2:ℕ) := Real.rpow_natCast r 2
    simp only [hpow, Z, μ, pow_two] 
  rw [he'] at he
  have hcov : 0 < momentCovariance (∫ x,Z x ∂μ) (∫ x,Z x ∂μ)
        (∫ x,Z x*Z x ∂μ) := by rw [←he]; exact hv
  have hpos : 0 < ∫ w,(Z w.1-Z w.2)*(Z w.1-Z w.2) ∂(μ.prod μ) := by
    rw [hEq]; positivity
  rw [integral_pos_iff_support_of_nonneg (fun _ => mul_self_nonneg _) hI] at hpos
  apply hpos.trans_le
  apply measure_mono
  intro w hw
  change Z w.1 ≠ Z w.2
  intro h
  exact hw (by simp [h])

/-- Under actual homothety of probability balls, a continuous distance
observable integrates against the scaled distance of the unit-ball law. -/
theorem pairObservableMoment_ball_dilation (r : ℝ) (hr : 0≤r)
    (f : ℝ→ℝ) (hf : Continuous f) :
    pairObservableMoment (powerDilationBallProb r : Measure E) f =
      ∫ z : E×E, f (r*dist z.1 z.2) ∂((powerUnitBallProb : Measure E).prod powerUnitBallProb) := by
  let η : Measure E := powerUnitBallProb
  let T : E→E := fun x => r•x
  have hT : Measurable T := measurable_const.smul measurable_id
  unfold pairObservableMoment powerDilationBallProb
  change ∫ z : E×E, f (dist z.1 z.2) ∂((η.map T).prod (η.map T)) = _
  have hcont : Continuous (fun z : E×E => f (dist z.1 z.2)) := hf.comp continuous_dist
  rw [Measure.map_prod_map η η hT hT,integral_map (hT.prodMap hT).aemeasurable
    hcont.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  change f (dist (r•z.1) (r•z.2))=_
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,←dist_eq_norm]

/-- Actual covariance on centered Euclidean probability balls increases
strictly with the positive squared radius, for a pair of shifted positive
power observables with independent nonnegative shifts and positive exponents. -/
theorem shiftedCovariance_ball_strict (hd : 0<Module.finrank ℝ E)
    {a b s t m n : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hs : 0 < s) (ht : 0 < t)
    (hm : 0 < m) (hmn : m < n) :
    pairObservableCovariance (powerDilationBallProb (Real.sqrt m) : Measure E)
      (shiftedBallObservable a s) (shiftedBallObservable b t) <
    pairObservableCovariance (powerDilationBallProb (Real.sqrt n) : Measure E)
      (shiftedBallObservable a s) (shiftedBallObservable b t) := by
  let η : Measure E := powerUnitBallProb
  let μ := η.prod η
  let Z : E×E → ℝ := fun z => dist z.1 z.2^2
  have hcF := shiftedBallObservable_continuous a hs
  have hcG := shiftedBallObservable_continuous b ht
  have hn := hm.trans hmn
  have hme : Measurable Z := (continuous_dist.pow 2).measurable
  have hbound : ∀ᵐ z ∂μ, Z z ∈ Icc 0 4 := powerUnitBall_squaredDistance_bound
  have hneq : 0 < (μ.prod μ) {z | Z z.1 ≠ Z z.2} :=
    powerUnitBall_squaredDistance_unequal_pos hd
  have h := shifted_covariance_strict_of_bounded_nonconstant μ Z hme
    (by norm_num : (0:ℝ)≤4) hbound hneq ha hb hs ht hm hmn
  let F := shiftedBallObservable a s
  let G := shiftedBallObservable b t
  have hcov_eq (k:ℝ) (hk:0 < k) :
      pairObservableCovariance (powerDilationBallProb (Real.sqrt k) : Measure E) F G =
        momentCovariance (∫ z, (a+k*Z z)^s-a^s ∂μ)
          (∫ z, (b+k*Z z)^t-b^t ∂μ)
          (∫ z, ((a+k*Z z)^s-a^s)*((b+k*Z z)^t-b^t) ∂μ) := by
    let β : Measure E := powerDilationBallProb (Real.sqrt k)
    have hβ : ∀ᵐ x ∂β, ‖x‖ ≤ Real.sqrt k :=
      powerDilationBallProb_norm_bound (Real.sqrt_nonneg _)
    have hFG : Continuous (fun r => F r*G r) := hcF.mul hcG
    have hI := pairObservableCovariance_eq β F G
      (boundedLaws_pairObservable_integrable β β hβ hβ F hcF)
      (boundedLaws_pairObservable_integrable β β hβ hβ G hcG)
      (boundedLaws_pairObservable_integrable β β hβ hβ (fun r=>F r*G r) hFG)
    have hF (z:E×E) : F (Real.sqrt k*dist z.1 z.2)=(a+k*Z z)^s-a^s := by
      dsimp [F,shiftedBallObservable,Z]
      rw [mul_pow,Real.sq_sqrt hk.le]
    have hG (z:E×E) : G (Real.sqrt k*dist z.1 z.2)=(b+k*Z z)^t-b^t := by
      dsimp [G,shiftedBallObservable,Z]
      rw [mul_pow,Real.sq_sqrt hk.le]
    change pairObservableCovariance β F G = _
    rw [hI]
    change momentCovariance (pairObservableMoment (powerDilationBallProb (Real.sqrt k)) F)
      (pairObservableMoment (powerDilationBallProb (Real.sqrt k)) G)
      (pairObservableMoment (powerDilationBallProb (Real.sqrt k)) (fun r=>F r*G r))=_
    rw [pairObservableMoment_ball_dilation _ (Real.sqrt_nonneg _) F hcF,
      pairObservableMoment_ball_dilation _ (Real.sqrt_nonneg _) G hcG,
      pairObservableMoment_ball_dilation _ (Real.sqrt_nonneg _) _ hFG]
    simp only [hF,hG]
    rfl
  change pairObservableCovariance (powerDilationBallProb (Real.sqrt m) : Measure E) F G <
    pairObservableCovariance (powerDilationBallProb (Real.sqrt n) : Measure E) F G
  rw [hcov_eq m hm,hcov_eq n hn]
  exact h

/-- Actual normalized-volume version: no abstract law or geometry input
is assumed beyond positive dimension and positive squared scales. -/
theorem shiftedCovariance_normalizedBall_strict (hd : 0<Module.finrank ℝ E)
    {a b s t m n : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hs : 0 < s) (ht : 0 < t)
    (hm : 0 < m) (hmn : m < n) :
    pairObservableCovariance (ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt m)))
      (shiftedBallObservable a s) (shiftedBallObservable b t) <
    pairObservableCovariance (ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt n)))
      (shiftedBallObservable a s) (shiftedBallObservable b t) := by
  have hm' := Real.sqrt_pos_of_pos hm
  have hn' := Real.sqrt_pos_of_pos (hm.trans hmn)
  have hEqm : (powerDilationBallProb (Real.sqrt m) : Measure E) =
      ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt m)) :=
    ConvexDistancePolar.map_smul_unitBallProb _ hm'
  have hEqn : (powerDilationBallProb (Real.sqrt n) : Measure E) =
      ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt n)) :=
    ConvexDistancePolar.map_smul_unitBallProb _ hn'
  rw [←hEqm,←hEqn]
  exact shiftedCovariance_ball_strict hd ha hb hs ht hm hmn

#print axioms shiftedBallObservable_continuous
#print axioms boundedLaws_pairObservable_integrable
#print axioms powerUnitBall_squaredDistance_bound
#print axioms powerUnitBall_squaredDistance_unequal_pos
#print axioms pairObservableMoment_ball_dilation
#print axioms shiftedCovariance_ball_strict
#print axioms shiftedCovariance_normalizedBall_strict
end PowerDistance
end
