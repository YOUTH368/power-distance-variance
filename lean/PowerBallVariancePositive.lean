/- SPDX-License-Identifier: MIT -/
import PowerVolumeMatch
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unitBallProb_subball_pos (x : E) {r : ℝ} (hr : 0<r)
    (hsub : closedBall x r ⊆ closedBall (0:E) 1) :
    0 < (powerUnitBallProb : Measure E) (closedBall x r) := by
  unfold powerUnitBallProb
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_closedBall,inter_eq_left.mpr hsub,smul_eq_mul]
  have hvol : (volume : Measure E) (closedBall (0:E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol) (measure_closedBall_pos volume x hr).ne'

#print axioms unitBallProb_subball_pos

/-- Strictly positive variance for every positive power of the distance
between two independent points sampled uniformly from the actual unit ball. -/
theorem powerUnitBall_variance_pos (hd : 0<Module.finrank ℝ E) {p : ℝ} (hp : 0<p) :
    0 < pairPowerVariance (powerUnitBallProb : Measure E) p := by
  let η : Measure E := powerUnitBallProb
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨e,he⟩ := exists_norm_eq (E:=E) (show 0≤(1:ℝ) from zero_le_one)
  let x₀ := (1/2:ℝ) • e
  let y₀ := (-1/2:ℝ) • e
  have hx₀ : ‖x₀‖=1/2 := by dsimp [x₀]; rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  have hy₀ : ‖y₀‖=1/2 := by dsimp [y₀]; rw [norm_smul,he,mul_one,Real.norm_eq_abs]; norm_num
  have hxy : dist x₀ y₀=1 := by
    dsimp [x₀,y₀]
    rw [dist_eq_norm,←sub_smul,show (1/2:ℝ)-(-1/2)=1 by norm_num,one_smul,he]
  let L : Set E := closedBall 0 (1/8)
  let A : Set E := closedBall x₀ (1/8)
  let B : Set E := closedBall y₀ (1/8)
  have hL : L ⊆ closedBall (0:E) 1 := closedBall_subset_closedBall (by norm_num)
  have hA : A ⊆ closedBall (0:E) 1 := by
    intro x hx
    have hx' := mem_closedBall.1 hx
    have ht := dist_triangle x x₀ 0
    simp only [dist_zero_right] at ht
    rw [hx₀] at ht
    exact mem_closedBall.2 (by rw [dist_zero_right]; linarith only [hx',ht])
  have hB : B ⊆ closedBall (0:E) 1 := by
    intro x hx
    have hx' := mem_closedBall.1 hx
    have ht := dist_triangle x y₀ 0
    simp only [dist_zero_right] at ht
    rw [hy₀] at ht
    exact mem_closedBall.2 (by rw [dist_zero_right]; linarith only [hx',ht])
  have hLm : 0<η L := unitBallProb_subball_pos _ (by norm_num) hL
  have hAm : 0<η A := unitBallProb_subball_pos _ (by norm_num) hA
  have hBm : 0<η B := unitBallProb_subball_pos _ (by norm_num) hB
  have hη : ∀ᵐ x ∂η, ‖x‖ ≤ 1 := powerUnitBallProb_norm_bound
  refine pairPowerVariance_pos_of_events η p
    (boundedLaws_pairPower_integrable η η zero_le_one zero_le_one hp.le hη hη)
    (boundedLaws_pairPower_integrable η η zero_le_one zero_le_one (by positivity) hη hη)
    (a:=(1/4:ℝ)^p) (b:=(3/4:ℝ)^p)
    (Real.rpow_lt_rpow (by norm_num) (by norm_num) hp) ?_ ?_
  · have hsub : L ×ˢ L ⊆ {z:E×E | dist z.1 z.2^p ≤ (1/4:ℝ)^p} := by
      intro z hz
      have hx := mem_closedBall.1 hz.1
      have hy := mem_closedBall.1 hz.2
      have ht := dist_triangle z.1 0 z.2
      rw [dist_comm (0:E) z.2] at ht
      exact Real.rpow_le_rpow dist_nonneg (by linarith only [hx,hy,ht]) hp.le
    have hpos : 0 < (η.prod η) (L ×ˢ L) := by rw [Measure.prod_prod]; exact ENNReal.mul_pos hLm.ne' hLm.ne'
    exact hpos.trans_le (measure_mono hsub)
  · have hsub : A ×ˢ B ⊆ {z:E×E | (3/4:ℝ)^p ≤ dist z.1 z.2^p} := by
      intro z hz
      have hx := mem_closedBall.1 hz.1
      have hy := mem_closedBall.1 hz.2
      have ht := dist_triangle x₀ z.1 y₀
      have ht' := dist_triangle z.1 z.2 y₀
      rw [hxy,dist_comm x₀ z.1] at ht
      exact Real.rpow_le_rpow (by norm_num) (by linarith only [hx,hy,ht,ht']) hp.le
    have hpos : 0 < (η.prod η) (A ×ˢ B) := by rw [Measure.prod_prod]; exact ENNReal.mul_pos hAm.ne' hBm.ne'
    exact hpos.trans_le (measure_mono hsub)

#print axioms powerUnitBall_variance_pos

theorem powerBall_variance_pos (hd : 0<Module.finrank ℝ E) {r p : ℝ}
    (hr : 0<r) (hp : 0<p) :
    0 < pairPowerVariance (ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)) p := by
  have hEq : (powerDilationBallProb r : Measure E) = ConvexDistancePolar.normalizedVolume (closedBall (0:E) r) :=
    ConvexDistancePolar.map_smul_unitBallProb r hr
  rw [←hEq]
  rw [powerDilationBall_variance _ _ hr.le hp.le]
  exact mul_pos (Real.rpow_pos_of_pos hr _) (powerUnitBall_variance_pos hd hp)

#print axioms powerBall_variance_pos
end PowerDistance
