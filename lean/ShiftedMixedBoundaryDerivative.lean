/- SPDX-License-Identifier: MIT -/
import ShiftedBallBoundaryDerivative
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def mixedBoundaryDeriv (e y : E) (a b p q r : ℝ) : ℝ :=
  shiftedBoundaryDeriv e y a p r * shiftedSquaredProfile b q (‖r•e-y‖^2) +
    shiftedSquaredProfile a p (‖r•e-y‖^2) * shiftedBoundaryDeriv e y b q r

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mixedBoundaryDeriv_hasDerivAt (e y : E) {a b p q r : ℝ}
    (ha : 0<a+‖r•e-y‖^2) (hb : 0<b+‖r•e-y‖^2) :
    HasDerivAt (fun s : ℝ => shiftedSquaredProfile a p (‖s•e-y‖^2)*
      shiftedSquaredProfile b q (‖s•e-y‖^2))
      (mixedBoundaryDeriv e y a b p q r) r :=
  (shiftedBoundaryDeriv_hasDerivAt e y ha).mul (shiftedBoundaryDeriv_hasDerivAt e y hb)

theorem shiftedSquaredProfile_norm_bound {a p z B : ℝ} (ha : 0≤a) (hp : 0≤p)
    (hz : 0≤z) (hB : a+z≤B) :
    ‖shiftedSquaredProfile a p z‖≤B^p+a^p := by
  unfold shiftedSquaredProfile
  calc
    _ ≤ ‖(a+z)^p‖+‖a^p‖ := norm_sub_le _ _
    _ = (a+z)^p+a^p := by
      simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (add_nonneg ha hz) _),
        abs_of_nonneg (Real.rpow_nonneg ha _)]
    _ ≤ _ := add_le_add_left (Real.rpow_le_rpow (add_nonneg ha hz) hB hp) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mixedBoundaryDeriv_bound (e y : E) (he : ‖e‖=1) {a b p q r A B : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1)
    (hpa : 0<a+‖r•e-y‖^2) (hpb : 0<b+‖r•e-y‖^2)
    (hA : a+‖r•e-y‖^2≤A) (hB : b+‖r•e-y‖^2≤B) :
    ‖mixedBoundaryDeriv e y a b p q r‖≤
      (2*p*A^(p-1/2))*(B^q+b^q) + (A^p+a^p)*(2*q*B^(q-1/2)) := by
  unfold mixedBoundaryDeriv
  calc
    _ ≤ ‖shiftedBoundaryDeriv e y a p r*shiftedSquaredProfile b q (‖r•e-y‖^2)‖+
      ‖shiftedSquaredProfile a p (‖r•e-y‖^2)*shiftedBoundaryDeriv e y b q r‖ :=
        norm_add_le _ _
    _ = _ := by rw [norm_mul,norm_mul]
    _ ≤ _ := by
      have ha' := shiftedBoundaryDeriv_bound e y he ha hp1 hp2 hpa hA
      have hb' := shiftedBoundaryDeriv_bound e y he hb hq1 hq2 hpb hB
      have hA' := shiftedSquaredProfile_norm_bound ha (by linarith : 0≤p) (sq_nonneg ‖r•e-y‖) hA
      have hB' := shiftedSquaredProfile_norm_bound hb (by linarith : 0≤q) (sq_nonneg ‖r•e-y‖) hB
      gcongr <;> exact (norm_nonneg _).trans (by assumption)

theorem mixedRawBallPotential_hasDerivAt (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a b p q : ℝ} (hR : 0<R) (ha : 0≤a) (hb : 0≤b)
    (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1) (r : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ y : E in closedBall (0:E) 1,
        shiftedSquaredProfile a p (‖s•e-R•y‖^2)*shiftedSquaredProfile b q (‖s•e-R•y‖^2))
      (∫ y : E in closedBall (0:E) 1, mixedBoundaryDeriv e (R•y) a b p q r) r := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let F := fun (s : ℝ) (y : E) => shiftedSquaredProfile a p (‖s•e-R•y‖^2)*
    shiftedSquaredProfile b q (‖s•e-R•y‖^2)
  let G := fun (s : ℝ) (y : E) => mixedBoundaryDeriv e (R•y) a b p q s
  have hFa (s : ℝ) : Continuous (fun y : E => shiftedSquaredProfile a p (‖s•e-R•y‖^2)) :=
    (shiftedSquaredProfile_continuous a p (by linarith)).comp (by fun_prop)
  have hFb (s : ℝ) : Continuous (fun y : E => shiftedSquaredProfile b q (‖s•e-R•y‖^2)) :=
    (shiftedSquaredProfile_continuous b q (by linarith)).comp (by fun_prop)
  have hF (s : ℝ) : Continuous (F s) := (hFa s).mul (hFb s)
  have hG : AEStronglyMeasurable (G r) μ :=
    ((shiftedBoundaryDeriv_aeMeasurable e he hd hR ha).mul (hFb r).aestronglyMeasurable).add
      ((hFa r).aestronglyMeasurable.mul (shiftedBoundaryDeriv_aeMeasurable e he hd hR hb))
  have hAE : ∀ᵐ y ∂μ, y ∉ Submodule.span ℝ ({e}:Set E) :=
    ae_restrict_of_ae (ae_off_axis e he hd)
  have hDiff : ∀ᵐ y ∂μ, ∀ s ∈ ball r 1, HasDerivAt (F · y) (G s y) s := by
    filter_upwards [hAE] with y hy
    intro s _
    exact mixedBoundaryDeriv_hasDerivAt e (R•y)
      (axis_base_pos e y hR ha hy s) (axis_base_pos e y hR hb hy s)
  let A := a+(|r|+1+|R|)^2
  let B := b+(|r|+1+|R|)^2
  let C := (2*p*A^(p-1/2))*(B^q+b^q)+(A^p+a^p)*(2*q*B^(q-1/2))
  have hBound : ∀ᵐ y ∂μ, ∀ s ∈ ball r 1, ‖G s y‖≤C := by
    filter_upwards [hAE,ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1)
      measurableSet_closedBall] with y haxis hy
    intro s hs
    have hyN : ‖y‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hy
    exact mixedBoundaryDeriv_bound e (R•y) he ha hb hp1 hp2 hq1 hq2
      (axis_base_pos e y hR ha haxis s) (axis_base_pos e y hR hb haxis s)
      (boundary_base_local_bound e y he hyN hs) (boundary_base_local_bound e y he hyN hs)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds r (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hG hBound (integrable_const C) hDiff).2

#print axioms mixedBoundaryDeriv_hasDerivAt
#print axioms shiftedSquaredProfile_norm_bound
#print axioms mixedBoundaryDeriv_bound
#print axioms mixedRawBallPotential_hasDerivAt
end
end PowerDistance
