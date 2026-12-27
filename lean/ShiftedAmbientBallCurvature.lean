/- SPDX-License-Identifier: MIT -/
import ShiftedAxialBallCurvature
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transport the true squared-distance radial ball potential to its
orthogonal transverse product coordinates, with no assumed marginal law. -/
theorem ambientBall_squaredKernel_eq_axial (e : E) (he : ‖e‖=1)
    (J : ℝ→ℝ) (hJ : Continuous J) (u : ℝ) :
    let L : Submodule ℝ E := ℝ ∙ e
    (∫ x : E in closedBall (0:E) 1, J (‖√u • e-x‖^2)) =
      axialBallKernelPotential (fun v (z : ℝ×Lᗮ) => J ((√v-z.1)^2+‖z.2‖^2)) u := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨F,hF,hax,hN⟩ := exists_axial_power_coordinates e he
  change MeasurePreserving F (volume : Measure E)
    ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) at hF
  let T := axialProductBall Lᗮ
  have hpre : F ⁻¹' T = closedBall (0:E) 1 := by
    ext x
    change ((F x).1 ∈ Icc (-1:ℝ) 1 ∧ (F x).1^2+‖(F x).2‖^2 ≤ 1) ↔
      x∈closedBall (0:E) 1
    rw [hN,hax,mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨_,hb⟩
      nlinarith [norm_nonneg x]
    · intro hn
      have hAbs : |⟪e,x⟫_ℝ| ≤ 1 := by
        calc
          _ ≤ ‖e‖*‖x‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 := by simpa [he] using hn
      exact ⟨abs_le.mp hAbs,by nlinarith [norm_nonneg x]⟩
  let f : ℝ×Lᗮ → ℝ := fun z => J ((√u-z.1)^2+‖z.2‖^2)
  have hc : Continuous f := hJ.comp (by fun_prop)
  have hf : AEStronglyMeasurable f ((volume : Measure E).map F) := hc.aestronglyMeasurable
  have hmap := setIntegral_map (μ:=(volume : Measure E))
    (measurableSet_axialProductBall (F:=Lᗮ)) hf hF.measurable.aemeasurable
  rw [hF.map_eq,hpre] at hmap
  have hfun (x:E) : f (F x)=J (‖√u • e-x‖^2) := by
    unfold f
    congr 1
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),he,mul_one,real_inner_smul_left,←hax,←hN]
    ring
  simp_rw [hfun] at hmap
  exact hmap.symm

def shiftedSquaredProfile (a p z : ℝ) : ℝ := (a+z)^p-a^p

def ambientShiftedBallPotential (e : E) (a p u : ℝ) : ℝ :=
  ∫ y : E in closedBall (0:E) 1, shiftedSquaredProfile a p (‖√u • e-y‖^2)

def ambientMixedBallPotential (e : E) (a b p q u : ℝ) : ℝ :=
  ∫ y : E in closedBall (0:E) 1,
    shiftedSquaredProfile a p (‖√u • e-y‖^2)*
    shiftedSquaredProfile b q (‖√u • e-y‖^2)

theorem shiftedSquaredProfile_continuous (a p : ℝ) (hp : 0≤p) :
    Continuous (shiftedSquaredProfile a p) :=
  ((Real.continuous_rpow_const hp).comp (continuous_const.add continuous_id)).sub continuous_const

theorem ambientShiftedBallPotential_eq_axial (e : E) (he : ‖e‖=1)
    (a p u : ℝ) (hp : 0≤p) :
    let L : Submodule ℝ E := ℝ ∙ e
    ambientShiftedBallPotential e a p u =
      axialBallKernelPotential (axialShiftedKernel (F:=Lᗮ) a p) u := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  have h := ambientBall_squaredKernel_eq_axial e he (shiftedSquaredProfile a p)
    (shiftedSquaredProfile_continuous a p hp) u
  change ambientShiftedBallPotential e a p u =
    axialBallKernelPotential
      (fun v (z : ℝ×Lᗮ) => shiftedSquaredProfile a p ((√v-z.1)^2+‖z.2‖^2)) u at h
  rw [h]
  unfold axialBallKernelPotential
  apply setIntegral_congr_fun measurableSet_axialProductBall
  intro z _
  unfold shiftedSquaredProfile axialShiftedKernel shiftedSlice sliceQuad
  dsimp only
  rw [show a+((√u-z.1)^2+‖z.2‖^2)=a+‖z.2‖^2+(√u-z.1)^2 by ring]

theorem ambientMixedBallPotential_eq_axial (e : E) (he : ‖e‖=1)
    (a b p q u : ℝ) (hp : 0≤p) (hq : 0≤q) :
    let L : Submodule ℝ E := ℝ ∙ e
    ambientMixedBallPotential e a b p q u =
      axialBallKernelPotential (axialMixedKernel (F:=Lᗮ) a b p q) u := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  have h := ambientBall_squaredKernel_eq_axial e he
    (fun z => shiftedSquaredProfile a p z*shiftedSquaredProfile b q z)
    ((shiftedSquaredProfile_continuous a p hp).mul (shiftedSquaredProfile_continuous b q hq)) u
  change ambientMixedBallPotential e a b p q u =
    axialBallKernelPotential (fun v (z : ℝ×Lᗮ) =>
      shiftedSquaredProfile a p ((√v-z.1)^2+‖z.2‖^2)*
      shiftedSquaredProfile b q ((√v-z.1)^2+‖z.2‖^2)) u at h
  rw [h]
  unfold axialBallKernelPotential
  apply setIntegral_congr_fun measurableSet_axialProductBall
  intro z _
  unfold shiftedSquaredProfile axialMixedKernel axialShiftedKernel shiftedSlice sliceQuad
  dsimp only
  rw [show a+((√u-z.1)^2+‖z.2‖^2)=a+‖z.2‖^2+(√u-z.1)^2 by ring,
    show b+((√u-z.1)^2+‖z.2‖^2)=b+‖z.2‖^2+(√u-z.1)^2 by ring]

theorem ambientShiftedBallPotential_concave (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {a p : ℝ}
    (ha : 0≤a) (hp1 : 1/2≤p) (hp2 : p≤1) :
    ConcaveOn ℝ (Ici 0) (ambientShiftedBallPotential e a p) := by
  let L : Submodule ℝ E := ℝ ∙ e
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : 0<Module.finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  apply (axialShiftedBall_concave (F:=Lᗮ) hperp ha hp1 hp2).congr
  intro u _
  exact (ambientShiftedBallPotential_eq_axial e he a p u (by linarith)).symm

theorem ambientMixedBallPotential_convex (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1) :
    ConvexOn ℝ (Ici 0) (ambientMixedBallPotential e a b p q) := by
  let L : Submodule ℝ E := ℝ ∙ e
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : 0<Module.finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  apply (axialMixedBall_convex (F:=Lᗮ) hperp ha hb hp1 hp2 hq1 hq2).congr
  intro u _
  exact (ambientMixedBallPotential_eq_axial e he a b p q u (by linarith) (by linarith)).symm

#print axioms ambientBall_squaredKernel_eq_axial
#print axioms shiftedSquaredProfile_continuous
#print axioms ambientShiftedBallPotential_eq_axial
#print axioms ambientMixedBallPotential_eq_axial
#print axioms ambientShiftedBallPotential_concave
#print axioms ambientMixedBallPotential_convex
end
end PowerDistance
