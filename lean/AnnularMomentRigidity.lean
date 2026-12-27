/- SPDX-License-Identifier: MIT -/
import R78SymmetricMomentRigidity
import OutwardAnnularAmbientResidual
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SharpMomentGeometry
open ConvexDistancePolar OutwardTopGraph InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The symmetric half-budget gives the doubled quantitative annular
residual bound, and the single-tip bound holds without symmetry. -/
theorem geometry_annular_moment_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:geometryAdmissible K)
    {c:ℝ} (hMode:c=1 ∨ c=2 ∧ originSymmetric K)
    {h R:ℝ} (hh:0<h) (hh1:h≤1/2)
    (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R)
    (hsafe:h*R^2<(1-h)^2) (herr:h*(1+2*R^2)≤1/2)
    (hH:geometryHausdorffHeight K=h)
    (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈K) :
    c*(outwardSharpMomentCoefficient e₀+axisTopResidual K e he h+
        axisAnnularResidual K e he h R-h*axisAnnularErrorCoefficient e₀ R)≤geometryMomentRatio K := by
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  have hT : 0<T := by dsimp [T,calibratedRadius]; positivity
  have hsafeT : h*T^2<(1-h)^2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hR 2) hh.le).trans_lt hsafe
  have hPos : 0<geometryHausdorffHeight K := hH.symm ▸ hh
  obtain ⟨hi,ho,_⟩ := compact_convex_hausdorff_annulus_dichotomy K hAdm.1 hAdm.2.1 ⟨_,hApex⟩ hPos
  change closedBall (0:E) (1-geometryHausdorffHeight K)⊆K at hi
  change K⊆closedBall (0:E) (1+geometryHausdorffHeight K) at ho
  rw [hH] at hi ho
  have hErr : axisAnnularErrorCoefficient e R=axisAnnularErrorCoefficient e₀ R := by
    unfold axisAnnularErrorCoefficient outwardVolumeRatio
    rw [transverse_volume_independent e e₀ he he₀]
  rcases hMode with hc | ⟨hc,hsym⟩
  · subst c
    rw [one_mul]
    have hl := actual_outward_annular_moment_residual_lower K hAdm.1 hAdm.2.1 hd hAdm.2.2 e he hh hh1 hR hsafe herr hi ho hApex
    rw [outward_coefficient_direction_independent e e₀ he he₀,hErr] at hl
    unfold geometryMomentRatio
    rw [hH]
    exact hl
  · subst c
    have hBig := actual_symmetric_axis_disk_energy_upper K hAdm.1 hAdm.2.1 hd hsym hAdm.2.2 e he
      hh hh1 (hT.trans_le hR) hsafe herr hi ho hApex
    have hInner := actual_axis_calibrated_disk_energy_lower K hAdm.1 hAdm.2.1 hd e he hh hh1 hsafeT hi ho hApex
    have hSplit := axis_disk_energy_split K hAdm.1 hAdm.2.1 e he hh hh1 hR hsafe hi ho hApex
    change axisAnnularResidual K e he h R=axisTopDiskEnergy K e he h R-axisTopDiskEnergy K e he h T at hSplit
    change 2*(axisTopDiskEnergy K e he h R-h*axisAnnularErrorCoefficient e R)≤_ at hBig
    rw [outward_coefficient_direction_independent e e₀ he he₀] at hInner
    rw [hErr] at hBig
    unfold geometryMomentRatio
    rw [hH]
    linarith only [hInner,hBig,hSplit]

/-- Any actual outward axis of an asymptotically sharp moment family
has vanishing paraboloid L² residual on every fixed larger disk.
The same statement holds in the centrally symmetric class with c=2. -/
theorem geometry_moment_optimal_annular_axis_L2
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    {c:ℝ} (hc:0<c) (hMode:∀ᶠ i in l,c=1 ∨ c=2 ∧ originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>geometryMomentRatio (K i)) l (𝓝 (c*outwardSharpMomentCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i)
    {R:ℝ} (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    Tendsto (fun i=>axisAnnularResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i)) R) l (𝓝 0) := by
  let H:=fun i=>geometryHausdorffHeight (K i)
  let A:=fun i=>axisAnnularResidual (K i) (e i) (he i) (H i) R
  let D:=outwardSharpMomentCoefficient e₀
  let C:=axisAnnularErrorCoefficient e₀ R
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : Tendsto (fun i=>H i*C) l (𝓝 0) := by simpa using hH.mul_const C
  have hEs := hE.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))
  have hClose := hRatio.eventually (Iio_mem_nhds (show c*D<c*D+c*ε/2 by nlinarith only [mul_pos hc hε]))
  have hsmall := hH.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hRlim : Tendsto (fun i=>H i*R^2) l (𝓝 0) := by simpa using hH.mul_const (R^2)
  have hRs := hRlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have hErrlim : Tendsto (fun i=>H i*(1+2*R^2)) l (𝓝 0) := by simpa using hH.mul_const (1+2*R^2)
  have hErrs := hErrlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hAdm,hMode,hPos,hApex,hEs,hClose,hsmall,hRs,hErrs] with i ha hmode hp hap heps hclose hs hrs herr
  have hs' : H i≤1/2 := hs.le
  have hsafe : H i*R^2<(1-H i)^2 := by nlinarith only [hrs,hs,sq_nonneg (H i-1/2)]
  have hl := geometry_annular_moment_budget e₀ he₀ hd (K i) ha hmode hp hs' hR hsafe herr.le rfl (e i) (he i) hap
  change c*(D+axisTopResidual (K i) (e i) (he i) (H i)+A i-H i*C)≤geometryMomentRatio (K i) at hl
  have hA0 : 0≤A i := axisAnnularResidual_nonneg _ _ _ _ _
  have hI0 := axisTopResidual_nonneg (K i) (e i) (he i) (H i)
  change dist (A i) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hA0]
  have hE' : c*(H i*C)<c*(ε/2) := mul_lt_mul_of_pos_left heps hc
  have hI' : 0≤c*axisTopResidual (K i) (e i) (he i) (H i) := mul_nonneg hc.le hI0
  have hclose' : geometryMomentRatio (K i)<c*D+c*ε/2 := hclose
  have hfinal : c*A i<c*ε := by linarith only [hl,hE',hI',hclose']
  exact lt_of_mul_lt_mul_left hfinal hc.le

#print axioms geometry_annular_moment_budget
#print axioms geometry_moment_optimal_annular_axis_L2
end SharpMomentGeometry
