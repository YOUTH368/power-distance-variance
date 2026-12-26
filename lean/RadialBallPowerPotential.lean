/- SPDX-License-Identifier: MIT -/
import BallDirectionMoment
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Set Metric MeasureTheory Real
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def signedAxialPowerPotential (e : E) (q r : ℝ) : ℝ :=
  ∫ y : E in closedBall (0:E) 1, |r-⟪e,y⟫_ℝ|^q

/-- Symmetry of the actual Haar ball removes the sign of a projected
displacement. -/
theorem signedAxialPowerPotential_neg (e : E) (q r : ℝ) (hq : 0  ≤  q) :
    signedAxialPowerPotential e q (-r) = signedAxialPowerPotential e q r := by
  let f : E → ℝ := fun y => |r-⟪e,y⟫_ℝ|^q
  have hf : Continuous f :=
    (Real.continuous_rpow_const hq).comp ((continuous_const.sub
      (by fun_prop : Continuous (fun y : E => ⟪e,y⟫_ℝ))).abs)
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hpre : L ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext y
    simp [mem_closedBall,dist_zero_right]
  have hmap := setIntegral_map (μ:=(volume : Measure E))
    (show MeasurableSet (closedBall (0:E) 1) from measurableSet_closedBall)
    hf.aestronglyMeasurable L.continuous.measurable.aemeasurable
  rw [L.measurePreserving.map_eq,hpre] at hmap
  have hfun (y : E) : f (L y)=|-r-⟪e,y⟫_ℝ|^q := by
    change |r-⟪e,-y⟫_ℝ|^q=|-r-⟪e,y⟫_ℝ|^q
    rw [inner_neg_right,sub_neg_eq_add]
    rw [show -r-⟪e,y⟫_ℝ=-(r+⟪e,y⟫_ℝ) by ring,abs_neg]
  simp_rw [hfun] at hmap
  exact hmap.symm

theorem signedAxialPowerPotential_eq_squared (e : E) (q r : ℝ) (hq : 0  ≤  q) :
    signedAxialPowerPotential e q r = ambientAxialPowerPotential e q (r^2) := by
  have h : ambientAxialPowerPotential e q (r^2) = signedAxialPowerPotential e q |r| := by
    unfold ambientAxialPowerPotential signedAxialPowerPotential
    rw [Real.sqrt_sq_eq_abs]
  rw [h]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr,signedAxialPowerPotential_neg e q r hq]

/-- Generic positive scaling of a function of squared radius preserves
concavity/convexity. -/
theorem concaveOn_nonneg_scaled {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {c w : ℝ} (hc : 0  ≤  c) (hw : 0  ≤  w) :
    ConcaveOn ℝ (Ici 0) (fun u => w*f (c*u)) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p t hp ht hpt
  have h := hf.2 (show c*x∈Ici (0:ℝ) from mul_nonneg hc hx)
    (show c*y∈Ici (0:ℝ) from mul_nonneg hc hy) hp ht hpt
  simp only [smul_eq_mul] at h ⊢
  rw [show c*(p*x+t*y)=p*(c*x)+t*(c*y) by ring]
  calc
    p*(w*f (c*x))+t*(w*f (c*y)) = w*(p*f (c*x)+t*f (c*y)) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left h hw

theorem convexOn_nonneg_scaled {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {c w : ℝ} (hc : 0  ≤  c) (hw : 0  ≤  w) :
    ConvexOn ℝ (Ici 0) (fun u => w*f (c*u)) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p t hp ht hpt
  have h := hf.2 (show c*x∈Ici (0:ℝ) from mul_nonneg hc hx)
    (show c*y∈Ici (0:ℝ) from mul_nonneg hc hy) hp ht hpt
  simp only [smul_eq_mul] at h ⊢
  rw [show c*(p*x+t*y)=p*(c*x)+t*(c*y) by ring]
  calc
    _  ≤  w*(p*f (c*x)+t*f (c*y)) := mul_le_mul_of_nonneg_left h hw
    _ = _ := by ring

def directionalBallKernel (e : E) (q : ℝ) (z : E) (u : ℝ) : ℝ :=
  ∫ y : E in closedBall (0:E) 1, |⟪√u • e-y,z⟫_ℝ|^q

/-- Each nonzero ball-direction kernel is exactly a nonnegative
multiple of the actual unit-direction axial potential at a
nonnegative scaled squared radius. -/
theorem directionalBallKernel_eq_scaled (e : E) (q : ℝ) {z : E}
    (hz : z ≠ 0) (hq : 0  ≤  q) {u : ℝ} (hu : 0  ≤  u) :
    let w : E := (‖z‖⁻¹:ℝ) • z
    directionalBallKernel e q z u =
      ‖z‖^q * ambientAxialPowerPotential w q (⟪e,w⟫_ℝ^2*u) := by
  dsimp only
  let w : E := (‖z‖⁻¹:ℝ) • z
  have hzScale : ‖z‖ • w = z := by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  have hEq (y : E) :
      |⟪√u • e-y,z⟫_ℝ|^q =
        ‖z‖^q * |√u*⟪e,w⟫_ℝ-⟪w,y⟫_ℝ|^q := by
    conv_lhs =>
      rw [←hzScale,real_inner_smul_right,inner_sub_left,real_inner_smul_left,real_inner_comm w y]
    rw [abs_mul,abs_of_nonneg (norm_nonneg z),Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  unfold directionalBallKernel
  simp_rw [hEq]
  rw [integral_const_mul]
  change ‖z‖^q * signedAxialPowerPotential w q (√u*⟪e,w⟫_ℝ) = _
  rw [signedAxialPowerPotential_eq_squared w q _ hq]
  congr 2
  rw [mul_pow,Real.sq_sqrt hu]
  ring

theorem directionalBallKernel_concave (e : E) (z : E) {q : ℝ}
    (hd : 2  ≤  Module.finrank ℝ E) (hq1 : 1  ≤  q) (hq2 : q  ≤  2) :
    ConcaveOn ℝ (Ici 0) (directionalBallKernel e q z) := by
  by_cases hz : z=0
  · subst z
    have hfun : directionalBallKernel e q (0:E) = fun _ => 0 := by
      funext u
      simp [directionalBallKernel,Real.zero_rpow (show q≠0 by linarith)]
    rw [hfun]
    exact concaveOn_const (0:ℝ) (convex_Ici (0:ℝ))
  · let w : E := (‖z‖⁻¹:ℝ) • z
    have hw : ‖w‖=1 := norm_smul_inv_norm hz
    have hC := concaveOn_nonneg_scaled (ambientAxialPowerPotential_concave w hw hd hq1 hq2)
      (sq_nonneg ⟪e,w⟫_ℝ) (Real.rpow_nonneg (norm_nonneg z) q)
    apply hC.congr
    intro u hu
    exact (directionalBallKernel_eq_scaled e q hz (by linarith) hu).symm

theorem directionalBallKernel_convex (e : E) (z : E) {q : ℝ}
    (hd : 2  ≤  Module.finrank ℝ E) (hq : 2  ≤  q) :
    ConvexOn ℝ (Ici 0) (directionalBallKernel e q z) := by
  by_cases hz : z=0
  · subst z
    have hfun : directionalBallKernel e q (0:E) = fun _ => 0 := by
      funext u
      simp [directionalBallKernel,Real.zero_rpow (show q≠0 by linarith)]
    rw [hfun]
    exact convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
  · let w : E := (‖z‖⁻¹:ℝ) • z
    have hw : ‖w‖=1 := norm_smul_inv_norm hz
    have hC := convexOn_nonneg_scaled (ambientAxialPowerPotential_convex w hw hd hq)
      (sq_nonneg ⟪e,w⟫_ℝ) (Real.rpow_nonneg (norm_nonneg z) q)
    apply hC.congr
    intro u hu
    exact (directionalBallKernel_eq_scaled e q hz (by linarith) hu).symm

/-- The actual pair projection kernel is integrable over the product
of two restricted unit-ball Haar measures. -/
theorem directionalBallPair_integrable (e : E) (he : ‖e‖=1) {q : ℝ} (hq : 0  ≤  q) (u : ℝ) :
    Integrable (fun p : E×E => |⟪√u • e-p.1,p.2⟫_ℝ|^q)
      (((volume:Measure E).restrict (closedBall (0:E) 1)).prod
        ((volume:Measure E).restrict (closedBall (0:E) 1))) := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hc : Continuous (fun p : E×E => |⟪√u • e-p.1,p.2⟫_ℝ|^q) :=
    (Real.continuous_rpow_const hq).comp
      ((by fun_prop : Continuous (fun p : E×E => ⟪√u • e-p.1,p.2⟫_ℝ)).abs)
  have hAE : ∀ᵐ p ∂μ.prod μ, p.1∈closedBall (0:E) 1 ∧ p.2∈closedBall (0:E) 1 :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_closedBall.preimage measurable_fst).inter
      (measurableSet_closedBall.preimage measurable_snd))).mpr (by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with x hx
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with y hy
        exact ⟨hx,hy⟩)
  apply Integrable.of_bound hc.aestronglyMeasurable ((√u+1)^q)
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  apply Real.rpow_le_rpow (abs_nonneg _) _ hq
  have h1 : ‖p.1‖  ≤  1 := by simpa [mem_closedBall,dist_zero_right] using hp.1
  have h2 : ‖p.2‖  ≤  1 := by simpa [mem_closedBall,dist_zero_right] using hp.2
  have h3 : ‖√u • e-p.1‖  ≤  √u+1 := by
    calc
      _  ≤  ‖√u • e‖+‖p.1‖ := norm_sub_le _ _
      _  ≤  √u+1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),he,mul_one];linarith
  calc
    _  ≤  ‖√u • e-p.1‖*‖p.2‖ := abs_real_inner_le_norm _ _
    _  ≤  ‖√u • e-p.1‖ := mul_le_of_le_one_right (norm_nonneg _) h2
    _  ≤  _ := h3

def radialBallPowerPotential (e : E) (q u : ℝ) : ℝ :=
  ∫ y : E in closedBall (0:E) 1, ‖√u • e-y‖^q

/-- Exact Fubini projection representation of the genuine norm-power
ball potential. Its directional normalization constant is positive. -/
theorem radialBallPowerPotential_mul_moment (e : E) (he : ‖e‖=1) {q : ℝ}
    (hq : 0<q) (u : ℝ) :
    radialBallPowerPotential e q u * ballDirectionMoment q e =
      ∫ z : E in closedBall (0:E) 1, directionalBallKernel e q z u := by
  have hInt := directionalBallPair_integrable e he hq.le u
  have hswap := integral_integral_swap (f:=fun y z : E => |⟪√u • e-y,z⟫_ℝ|^q) hInt
  change (∫ y : E in closedBall (0:E) 1, ballDirectionMoment q (√u • e-y)) =
    ∫ z : E in closedBall (0:E) 1, directionalBallKernel e q z u at hswap
  have hFormula (y : E) : ballDirectionMoment q (√u • e-y) =
      ‖√u • e-y‖^q * ballDirectionMoment q e := ballDirectionMoment_formula e he q hq _
  simp_rw [hFormula] at hswap
  rw [integral_mul_const] at hswap
  exact hswap

theorem directionalBallKernel_integrable (e : E) (he : ‖e‖=1) {q : ℝ} (hq : 0  ≤  q) (u : ℝ) :
    Integrable (fun z => directionalBallKernel e q z u)
      ((volume:Measure E).restrict (closedBall (0:E) 1)) :=
  (directionalBallPair_integrable e he hq u).integral_prod_right

/-- Full actual norm-power potential of the unit ball, convexity in
squared radius for p ≥ 2 and concavity for 1 ≤ p ≤ 2.
No density or rotational projection hypotheses are left. -/
theorem radialBallPowerPotential_concave (e : E) (he : ‖e‖=1)
    (hd : 2  ≤  Module.finrank ℝ E) {q : ℝ} (hq1 : 1  ≤  q) (hq2 : q  ≤  2) :
    ConcaveOn ℝ (Ici 0) (radialBallPowerPotential e q) := by
  let C := ballDirectionMoment q e
  have hC : 0<C := ballDirectionMoment_pos e he hd q (by linarith)
  have hFun : radialBallPowerPotential e q =
      (fun u => C⁻¹ * ∫ z : E in closedBall (0:E) 1, directionalBallKernel e q z u) := by
    funext u
    have h := radialBallPowerPotential_mul_moment e he (by linarith : 0<q) u
    change radialBallPowerPotential e q u * C = _ at h
    rw [←h]
    field_simp [hC.ne']
  rw [hFun]
  have hConc : ConcaveOn ℝ (Ici 0) (fun u => ∫ z : E in closedBall (0:E) 1,
      directionalBallKernel e q z u) :=
    integral_concaveOn_of_integrand_ae (convex_Ici 0)
      (ae_of_all _ (fun z => directionalBallKernel_concave e z hd hq1 hq2))
      (fun u _ => directionalBallKernel_integrable e he (by linarith) u)
  exact hConc.smul (inv_nonneg.mpr hC.le)

theorem radialBallPowerPotential_convex (e : E) (he : ‖e‖=1)
    (hd : 2  ≤  Module.finrank ℝ E) {q : ℝ} (hq : 2  ≤  q) :
    ConvexOn ℝ (Ici 0) (radialBallPowerPotential e q) := by
  let C := ballDirectionMoment q e
  have hC : 0<C := ballDirectionMoment_pos e he hd q (by linarith)
  have hFun : radialBallPowerPotential e q =
      (fun u => C⁻¹ * ∫ z : E in closedBall (0:E) 1, directionalBallKernel e q z u) := by
    funext u
    have h := radialBallPowerPotential_mul_moment e he (by linarith : 0<q) u
    change radialBallPowerPotential e q u * C = _ at h
    rw [←h]
    field_simp [hC.ne']
  rw [hFun]
  have hConv : ConvexOn ℝ (Ici 0) (fun u => ∫ z : E in closedBall (0:E) 1,
      directionalBallKernel e q z u) :=
    integral_convexOn_of_integrand_ae (convex_Ici 0)
      (ae_of_all _ (fun z => directionalBallKernel_convex e z hd hq))
      (fun u _ => directionalBallKernel_integrable e he (by linarith) u)
  exact hConv.smul (inv_nonneg.mpr hC.le)

#print axioms signedAxialPowerPotential_neg
#print axioms signedAxialPowerPotential_eq_squared
#print axioms directionalBallKernel_eq_scaled
#print axioms directionalBallKernel_concave
#print axioms directionalBallKernel_convex
#print axioms directionalBallPair_integrable
#print axioms radialBallPowerPotential_mul_moment
#print axioms directionalBallKernel_integrable
#print axioms radialBallPowerPotential_concave
#print axioms radialBallPowerPotential_convex
end PowerDistance
