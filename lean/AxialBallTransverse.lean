/- SPDX-License-Identifier: MIT -/
import AxialBallPowerProjection
import ShiftedSliceIntervalCurvature
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def axialTransverseIntegral (f : ℝ×F → ℝ) (w : F) : ℝ :=
  ∫ s : ℝ, (axialProductBall F).indicator f (s,w)

theorem axialProductBall_indicator_integrable (f : ℝ×F → ℝ) (hf : Continuous f) :
    Integrable ((axialProductBall F).indicator f)
      ((volume : Measure ℝ).prod (volume : Measure F)) := by
  let T := axialProductBall F
  let I := Icc (-1:ℝ) 1
  let μ := (volume:Measure ℝ).prod (volume:Measure F)
  have hT : MeasurableSet T := measurableSet_axialProductBall
  have hsub : T ⊆ I ×ˢ closedBall (0:F) 1 := by
    intro p hp
    change p.1∈I ∧ p.1^2+‖p.2‖^2≤1 at hp
    refine ⟨hp.1,?_⟩
    rw [mem_closedBall,dist_zero_right]
    nlinarith [hp.2,sq_nonneg p.1,norm_nonneg p.2]
  have hfin : μ T ≠ ∞ := by
    apply measure_ne_top_of_subset hsub
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_closedBall (0:F) 1)).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_indicator_iff hT).2
  change Integrable f (μ.restrict T)
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hT] with p hp
  exact hC p (hsub hp)

theorem axialTransverseIntegral_integrable (f : ℝ×F → ℝ) (hf : Continuous f) :
    Integrable (axialTransverseIntegral f) (volume:Measure F) :=
  (axialProductBall_indicator_integrable f hf).integral_prod_right

theorem axialProductBall_transverse_eq (f : ℝ×F → ℝ) (hf : Continuous f) :
    (∫ p : ℝ×F in axialProductBall F, f p ∂((volume:Measure ℝ).prod (volume:Measure F))) =
      ∫ w : F, axialTransverseIntegral f w := by
  rw [←integral_indicator measurableSet_axialProductBall,
    integral_prod_symm _ (axialProductBall_indicator_integrable f hf)]
  rfl

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialProductBall_section (w : F) (hw : ‖w‖≤1) (s : ℝ) :
    (s,w)∈axialProductBall F ↔ s∈Icc (-√(1-‖w‖^2)) (√(1-‖w‖^2)) := by
  let l := √(1-‖w‖^2)
  have hsq : l^2=1-‖w‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hl : 0≤l := Real.sqrt_nonneg _
  have hl1 : l≤1 := by nlinarith [sq_nonneg ‖w‖]
  change (s∈Icc (-1:ℝ) 1 ∧ s^2+‖w‖^2≤1) ↔ s∈Icc (-l) l
  constructor
  · rintro ⟨_, hs⟩
    have h : |s|^2≤l^2 := by rw [sq_abs,hsq]; linarith
    exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hl).mp h)
  · intro hs
    have h : |s|≤l := abs_le.mpr hs
    have h1 : |s|≤1 := h.trans hl1
    refine ⟨abs_le.mp h1,?_⟩
    have ht := (sq_le_sq₀ (abs_nonneg _) hl).mpr h
    rw [sq_abs,hsq] at ht
    linarith

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialTransverseIntegral_eq_interval (f : ℝ×F → ℝ) (w : F)
    (hw : ‖w‖≤1) :
    axialTransverseIntegral f w =
      ∫ s in -√(1-‖w‖^2)..√(1-‖w‖^2), f (s,w) := by
  let l := √(1-‖w‖^2)
  have hEq (s : ℝ) : (axialProductBall F).indicator f (s,w) =
      (Icc (-l) l).indicator (fun t => f (t,w)) s := by
    have hs := axialProductBall_section w hw s
    change (s,w)∈axialProductBall F ↔ s∈Icc (-l) l at hs
    by_cases h : s∈Icc (-l) l
    · rw [indicator_of_mem (hs.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun H => h (hs.mp H)),indicator_of_notMem h]
  unfold axialTransverseIntegral
  simp_rw [hEq]
  change (∫ s : ℝ, (Icc (-l) l).indicator (fun t => f (t,w)) s) =
    ∫ s in -l..l, f (s,w)
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (show -l≤l by exact neg_le_self (Real.sqrt_nonneg _))]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialTransverseIntegral_zero_outside (f : ℝ×F → ℝ) (w : F)
    (hw : 1<‖w‖) : axialTransverseIntegral f w=0 := by
  have hzero (s : ℝ) : (axialProductBall F).indicator f (s,w)=0 := by
    apply indicator_of_notMem
    intro hp
    change s∈Icc (-1:ℝ) 1 ∧ s^2+‖w‖^2≤1 at hp
    nlinarith [sq_nonneg s,sq_nonneg (‖w‖-1)]
  unfold axialTransverseIntegral
  simp_rw [hzero]
  exact integral_zero ℝ ℝ

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialTransverseIntegral_zero_boundary (f : ℝ×F → ℝ) (w : F)
    (hw : ‖w‖=1) : axialTransverseIntegral f w=0 := by
  rw [axialTransverseIntegral_eq_interval f w hw.le,hw]
  norm_num

#print axioms axialProductBall_indicator_integrable
#print axioms axialTransverseIntegral_integrable
#print axioms axialProductBall_transverse_eq
#print axioms axialProductBall_section
#print axioms axialTransverseIntegral_eq_interval
#print axioms axialTransverseIntegral_zero_outside
#print axioms axialTransverseIntegral_zero_boundary
end
end PowerDistance
