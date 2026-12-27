/- SPDX-License-Identifier: MIT -/
import ScaleCovarianceLowerGrowth
import ActualBallScaleCovariance
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual ball covariance has positive linear growth in the squared radius. -/
theorem shiftedCovariance_ball_linear_growth (hd : 0 < Module.finrank ℝ E)
    {a b s t m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t)
    (hs1 : s ≤ 1) (ht1 : t ≤ 1) (hST : 1  ≤  s + t)
    (hm : 0 < m) (hmn : m ≤ n) :
    let cov k := pairObservableCovariance (powerDilationBallProb (Real.sqrt k) : Measure E)
      (shiftedBallObservable a s) (shiftedBallObservable b t)
    0  <  cov m ∧ (n/m)*cov m  ≤  cov n := by
  dsimp only
  let η : Measure E := powerUnitBallProb
  let μ := η.prod η
  let Z : E×E → ℝ := fun z => dist z.1 z.2^2
  have hcF := shiftedBallObservable_continuous a hs
  have hcG := shiftedBallObservable_continuous b ht
  have hn := hm.trans_le hmn
  have hme : Measurable Z := (continuous_dist.pow 2).measurable
  have hbound : ∀ᵐ z ∂μ, Z z ∈ Icc 0 4 := powerUnitBall_squaredDistance_bound
  have hneq : 0  <  (μ.prod μ) {z | Z z.1 ≠ Z z.2} :=
    powerUnitBall_squaredDistance_unequal_pos hd
  have h := shifted_covariance_linear_growth μ Z hme
    (by norm_num : (0:ℝ) ≤ 4) hbound hneq ha hb hs ht hs1 ht1 hST hm hmn
  let F := shiftedBallObservable a s
  let G := shiftedBallObservable b t
  have hcov_eq (k:ℝ) (hk:0  <  k) :
      pairObservableCovariance (powerDilationBallProb (Real.sqrt k) : Measure E) F G =
        momentCovariance (∫ z, (a+k*Z z)^s-a^s ∂μ)
          (∫ z, (b+k*Z z)^t-b^t ∂μ)
          (∫ z, ((a+k*Z z)^s-a^s)*((b+k*Z z)^t-b^t) ∂μ) := by
    let β : Measure E := powerDilationBallProb (Real.sqrt k)
    have hβ : ∀ᵐ x ∂β, ‖x‖  ≤  Real.sqrt k :=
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
  change 0  <  pairObservableCovariance (powerDilationBallProb (Real.sqrt m) : Measure E) F G ∧
    (n/m)*pairObservableCovariance (powerDilationBallProb (Real.sqrt m) : Measure E) F G  ≤ 
      pairObservableCovariance (powerDilationBallProb (Real.sqrt n) : Measure E) F G
  rw [hcov_eq m hm,hcov_eq n hn]
  exact h

/-- Genuine normalized-volume ball linear growth: no nondegeneracy or
abstract scale assumption. -/
theorem shiftedCovariance_normalizedBall_linear_growth (hd : 0 < Module.finrank ℝ E)
    {a b s t m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t)
    (hs1 : s ≤ 1) (ht1 : t ≤ 1) (hST : 1  ≤  s + t)
    (hm : 0 < m) (hmn : m ≤ n) :
    let cov k := pairObservableCovariance
      (ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt k)))
      (shiftedBallObservable a s) (shiftedBallObservable b t)
    0  <  cov m ∧ (n/m)*cov m  ≤  cov n := by
  dsimp only
  have hm' := Real.sqrt_pos_of_pos hm
  have hn' := Real.sqrt_pos_of_pos (hm.trans_le hmn)
  have hEqm : (powerDilationBallProb (Real.sqrt m) : Measure E) =
      ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt m)) :=
    ConvexDistancePolar.map_smul_unitBallProb _ hm'
  have hEqn : (powerDilationBallProb (Real.sqrt n) : Measure E) =
      ConvexDistancePolar.normalizedVolume (closedBall (0:E) (Real.sqrt n)) :=
    ConvexDistancePolar.map_smul_unitBallProb _ hn'
  rw [←hEqm,←hEqn]
  exact shiftedCovariance_ball_linear_growth hd ha hb hs ht hs1 ht1 hST hm hmn

#print axioms shiftedCovariance_ball_linear_growth
#print axioms shiftedCovariance_normalizedBall_linear_growth
end
end PowerDistance
