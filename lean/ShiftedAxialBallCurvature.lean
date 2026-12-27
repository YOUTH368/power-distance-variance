/- SPDX-License-Identifier: MIT -/
import AxialBallTransverse
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def axialBallKernelPotential (g : ℝ → ℝ×F → ℝ) (u : ℝ) : ℝ :=
  ∫ p : ℝ×F in axialProductBall F, g u p ∂((volume:Measure ℝ).prod (volume:Measure F))

theorem axialBallKernelPotential_convex (g : ℝ → ℝ×F → ℝ)
    (hd : 0<Module.finrank ℝ F) (hcont : ∀ u:ℝ, Continuous (g u))
    (hs : ∀ w : F, w≠0 → ConvexOn ℝ (Ici 0) (fun u => axialTransverseIntegral (g u) w)) :
    ConvexOn ℝ (Ici 0) (axialBallKernelPotential g) := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos hd
  have hAE : ∀ᵐ w : F ∂volume, w≠0 := by
    rw [ae_iff]
    simp
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p q hp hq hpq
  have hI (u:ℝ) : Integrable (axialTransverseIntegral (g u)) (volume:Measure F) :=
    axialTransverseIntegral_integrable _ (hcont u)
  have hineq : ∀ᵐ w : F ∂volume, axialTransverseIntegral (g (p*x+q*y)) w ≤
      p*axialTransverseIntegral (g x) w+q*axialTransverseIntegral (g y) w := by
    filter_upwards [hAE] with w hw
    exact (hs w hw).2 hx hy hp hq hpq
  have h := integral_mono_ae (hI _) (((hI x).const_mul p).add ((hI y).const_mul q)) hineq
  change (∫ w:F, axialTransverseIntegral (g (p*x+q*y)) w) ≤
    ∫ w:F, p*axialTransverseIntegral (g x) w+q*axialTransverseIntegral (g y) w at h
  rw [integral_add ((hI x).const_mul p) ((hI y).const_mul q),
    integral_const_mul,integral_const_mul] at h
  simp only [axialBallKernelPotential,smul_eq_mul]
  rw [axialProductBall_transverse_eq _ (hcont _),axialProductBall_transverse_eq _ (hcont _),
    axialProductBall_transverse_eq _ (hcont _)]
  exact h

theorem axialBallKernelPotential_concave (g : ℝ → ℝ×F → ℝ)
    (hd : 0<Module.finrank ℝ F) (hcont : ∀ u:ℝ, Continuous (g u))
    (hs : ∀ w : F, w≠0 → ConcaveOn ℝ (Ici 0) (fun u => axialTransverseIntegral (g u) w)) :
    ConcaveOn ℝ (Ici 0) (axialBallKernelPotential g) := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos hd
  have hAE : ∀ᵐ w : F ∂volume, w≠0 := by
    rw [ae_iff]
    simp
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p q hp hq hpq
  have hI (u:ℝ) : Integrable (axialTransverseIntegral (g u)) (volume:Measure F) :=
    axialTransverseIntegral_integrable _ (hcont u)
  have hineq : ∀ᵐ w : F ∂volume,
      p*axialTransverseIntegral (g x) w+q*axialTransverseIntegral (g y) w ≤
        axialTransverseIntegral (g (p*x+q*y)) w := by
    filter_upwards [hAE] with w hw
    exact (hs w hw).2 hx hy hp hq hpq
  have h := integral_mono_ae (((hI x).const_mul p).add ((hI y).const_mul q)) (hI _) hineq
  change (∫ w:F, p*axialTransverseIntegral (g x) w+q*axialTransverseIntegral (g y) w) ≤
    ∫ w:F, axialTransverseIntegral (g (p*x+q*y)) w at h
  rw [integral_add ((hI x).const_mul p) ((hI y).const_mul q),
    integral_const_mul,integral_const_mul] at h
  simp only [axialBallKernelPotential,smul_eq_mul]
  rw [axialProductBall_transverse_eq _ (hcont _),axialProductBall_transverse_eq _ (hcont _),
    axialProductBall_transverse_eq _ (hcont _)]
  exact h

def axialShiftedKernel (a p u : ℝ) (z : ℝ×F) : ℝ :=
  shiftedSlice a (a+‖z.2‖^2) p (√u-z.1)

def axialMixedKernel (a b p q u : ℝ) (z : ℝ×F) : ℝ :=
  axialShiftedKernel a p u z*axialShiftedKernel b q u z

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialShiftedKernel_continuous (a p u : ℝ) (hp : 0≤p) :
    Continuous (axialShiftedKernel (F:=F) a p u) := by
  unfold axialShiftedKernel shiftedSlice sliceQuad
  have hc : Continuous (fun z : ℝ×F => a+‖z.2‖^2+(√u-z.1)^2) := by fun_prop
  exact ((Real.continuous_rpow_const hp).comp hc).sub continuous_const

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialMixedKernel_continuous (a b p q u : ℝ) (hp : 0≤p) (hq : 0≤q) :
    Continuous (axialMixedKernel (F:=F) a b p q u) :=
  (axialShiftedKernel_continuous a p u hp).mul (axialShiftedKernel_continuous b q u hq)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialShiftedSlice_concave {a p : ℝ} (ha : 0≤a) (hp1 : 1/2≤p) (hp2 : p≤1)
    (w : F) (hw0 : w≠0) :
    ConcaveOn ℝ (Ici 0) (fun u => axialTransverseIntegral (axialShiftedKernel a p u) w) := by
  rcases lt_trichotomy ‖w‖ 1 with hw | hw | hw
  · let l := √(1-‖w‖^2)
    have hl : 0<l := Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])
    have hC : 0<‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hc := shiftedSlice_interval_concave ha hC hp1 hp2 hl
    apply (ConcaveOn.smul (c:=2*l) (by positivity) hc).congr
    intro u _hu
    change (2*l)*centeredIntervalMean l (shiftedSlice a (a+‖w‖^2) p) u =
      axialTransverseIntegral (axialShiftedKernel a p u) w
    rw [axialTransverseIntegral_eq_interval _ w hw.le]
    change (2*l)*centeredIntervalMean l (shiftedSlice a (a+‖w‖^2) p) u =
      ∫ s in -l..l, shiftedSlice a (a+‖w‖^2) p (√u-s)
    unfold centeredIntervalMean
    field_simp [hl.ne']
  · have hEq : (fun u => axialTransverseIntegral (axialShiftedKernel a p u) w) = fun _ : ℝ => 0 :=
      funext fun u => axialTransverseIntegral_zero_boundary _ w hw
    rw [hEq]
    exact concaveOn_const _ (convex_Ici _)
  · have hEq : (fun u => axialTransverseIntegral (axialShiftedKernel a p u) w) = fun _ : ℝ => 0 :=
      funext fun u => axialTransverseIntegral_zero_outside _ w hw
    rw [hEq]
    exact concaveOn_const _ (convex_Ici _)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem axialMixedSlice_convex {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1) (w : F) (hw0 : w≠0) :
    ConvexOn ℝ (Ici 0) (fun u => axialTransverseIntegral (axialMixedKernel a b p q u) w) := by
  rcases lt_trichotomy ‖w‖ 1 with hw | hw | hw
  · let l := √(1-‖w‖^2)
    have hl : 0<l := Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])
    have hC : 0<‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hc := mixedSlice_interval_convex ha hb hC hp1 hp2 hq1 hq2 hl
    apply (ConvexOn.smul (c:=2*l) (by positivity) hc).congr
    intro u _hu
    change (2*l)*centeredIntervalMean l
      (fun y => shiftedSlice a (a+‖w‖^2) p y * shiftedSlice b (b+‖w‖^2) q y) u =
      axialTransverseIntegral (axialMixedKernel a b p q u) w
    rw [axialTransverseIntegral_eq_interval _ w hw.le]
    change (2*l)*centeredIntervalMean l
      (fun y => shiftedSlice a (a+‖w‖^2) p y * shiftedSlice b (b+‖w‖^2) q y) u =
      ∫ s in -l..l, shiftedSlice a (a+‖w‖^2) p (√u-s)*shiftedSlice b (b+‖w‖^2) q (√u-s)
    unfold centeredIntervalMean
    field_simp [hl.ne']
  · have hEq : (fun u => axialTransverseIntegral (axialMixedKernel a b p q u) w) = fun _ : ℝ => 0 :=
      funext fun u => axialTransverseIntegral_zero_boundary _ w hw
    rw [hEq]
    exact convexOn_const _ (convex_Ici _)
  · have hEq : (fun u => axialTransverseIntegral (axialMixedKernel a b p q u) w) = fun _ : ℝ => 0 :=
      funext fun u => axialTransverseIntegral_zero_outside _ w hw
    rw [hEq]
    exact convexOn_const _ (convex_Ici _)
    
theorem axialShiftedBall_concave (hd : 0<Module.finrank ℝ F) {a p : ℝ}
    (ha : 0≤a) (hp1 : 1/2≤p) (hp2 : p≤1) :
    ConcaveOn ℝ (Ici 0) (axialBallKernelPotential (axialShiftedKernel (F:=F) a p)) :=
  axialBallKernelPotential_concave _ hd (fun u => axialShiftedKernel_continuous a p u (by linarith))
    (axialShiftedSlice_concave ha hp1 hp2)

theorem axialMixedBall_convex (hd : 0<Module.finrank ℝ F) {a b p q : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hp1 : 1/2≤p) (hp2 : p≤1)
    (hq1 : 1/2≤q) (hq2 : q≤1) :
    ConvexOn ℝ (Ici 0) (axialBallKernelPotential (axialMixedKernel (F:=F) a b p q)) :=
  axialBallKernelPotential_convex _ hd
    (fun u => axialMixedKernel_continuous a b p q u (by linarith) (by linarith))
    (axialMixedSlice_convex ha hb hp1 hp2 hq1 hq2)

#print axioms axialBallKernelPotential_convex
#print axioms axialBallKernelPotential_concave
#print axioms axialShiftedKernel_continuous
#print axioms axialMixedKernel_continuous
#print axioms axialShiftedSlice_concave
#print axioms axialMixedSlice_convex
#print axioms axialShiftedBall_concave
#print axioms axialMixedBall_convex
end
end PowerDistance
