/- SPDX-License-Identifier: MIT -/
import OutwardAmbientResidual
import OutwardAnnularProductResidual
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Outward upper height graph's Haar L² difference from the paraboloid
on any finite transverse annulus outside the calibrated inner disk. -/
def axisAnnularResidual (K:Set E) (e:E) (he:‖e‖=1) (h R:ℝ) : ℝ :=
  let P := (ℝ∙e)ᗮ
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  (∫ x:P in closedBall 0 R \ closedBall 0 T,
    normalizedTopEnergy (axisProductBody K e he) h x) /
    (volume:Measure E).real (closedBall (0:E) 1)

def axisAnnularErrorCoefficient (e:E) (R:ℝ) : ℝ :=
  6*(1+2*R^2)^3*R^(Module.finrank ℝ E-1)*outwardVolumeRatio e

theorem axisAnnularResidual_nonneg (K:Set E) (e:E) (he:‖e‖=1) (h R:ℝ) :
    0≤axisAnnularResidual K e he h R := by
  unfold axisAnnularResidual
  exact div_nonneg (integral_nonneg fun _=>sq_nonneg _) measureReal_nonneg
/-- Quantitative actual outward-cap stability at the sharp moment scale:
the moment excess over the sharp leading coefficient controls the
entire normalized top profile L² residual, with an explicit O(h) error.
The coordinate system is fixed by the actual outward axis; no
existential unrelated profile is used. -/
theorem actual_outward_annular_moment_residual_lower
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) (he:‖e‖=1) {h R:ℝ} (hh:0<h) (hh1:h≤1/2)
    (hR : calibratedRadius (Module.finrank ℝ E:ℝ)≤R)
    (hsafe:h*R^2<(1-h)^2) (herr:h*(1+2*R^2)≤1/2)
    (hinner:closedBall (0:E) (1-h)⊆K)
    (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    outwardSharpMomentCoefficient e + axisTopResidual K e he h +
      axisAnnularResidual K e he h R - h*axisAnnularErrorCoefficient e R ≤
      ((∫ x:E,‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
        (∫ x:E,‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ Lᗮ
  let G := (∫ x:E,‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
    (∫ x:E,‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1))
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let Kp := axisProductBody K e he
  let I := ∫ x:Lᗮ in closedBall 0 T,normalizedTopResidual Kp h T x
  let J := ∫ x:Lᗮ in closedBall 0 R \ closedBall 0 T,normalizedTopEnergy Kp h x
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hbase : 0≤2*(d+2)/d := by positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt hbase
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have h := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
  have hcal : T^2/2=ConeCalibration.b (m:ℝ) := by
    rw [hT2]
    unfold ConeCalibration.b
    have hm3 : (m:ℝ)+3=d+2 := by linarith
    rw [hmc,hm3]
    ring
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have hCoord := ambient_apex_transport_of_coordinates K hc hcv e (canonicalAxisCoordinates e he) hF hFe hN
    hh hh1 hinner houter hapex
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,hEq⟩ := hCoord
  have hRaw := actual_product_annular_residual_lower Kp hcP hcvP hm hh hh1 hT hR hsafe herr hcal hiP hoP hapP
  change (∫ x:E in (K\closedBall 0 1)∪(closedBall 0 1\K),|‖x‖^2-1|)=
    ∫ x:ℝ×Lᗮ in (Kp\ballSquared 1)∪(ballSquared 1\Kp),|x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)) at hEq
  rw [←hEq,weighted_symmdiff_eq_normalized_defect K hc.isClosed.measurableSet hc.isBounded hV] at hRaw
  change h^(((m:ℝ)+4)/2) *
    (W*(8*T^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))+I+J-
      (6*h*(1+2*R^2)^3)*R^m*W)≤A*G at hRaw
  have hm2 : (m:ℝ)+2=d+1 := by linarith
  have hm4 : (m:ℝ)+4=d+3 := by linarith
  rw [hmc,hm2,hm4] at hRaw
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change outwardSharpMomentCoefficient e+I/A+J/A-h*axisAnnularErrorCoefficient e R≤G/P
  apply (le_div_iff₀ hP).2
  apply le_of_mul_le_mul_left _ hA
  have heq : A*((outwardSharpMomentCoefficient e+I/A+J/A-h*axisAnnularErrorCoefficient e R)*P)=
      P*(W*(8*T^m/(d^2*(d+1)*(d+3)))+I+J-(6*h*(1+2*R^2)^3)*R^m*W) := by
    unfold outwardSharpMomentCoefficient axisAnnularErrorCoefficient outwardVolumeRatio
    change A*((W/A*(8*T^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))+I/A+J/A-
      h*(6*(1+2*R^2)^3*R^(Module.finrank ℝ E-1)*(W/A)))*P)=_
    rw [←hmn]
    field_simp
  rw [heq]
  exact hRaw
end OutwardTopGraph
#print axioms OutwardTopGraph.axisAnnularResidual_nonneg
#print axioms OutwardTopGraph.actual_outward_annular_moment_residual_lower
