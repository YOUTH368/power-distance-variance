/- SPDX-License-Identifier: MIT -/
import StarRadialMismatch
import RelativeVolumeMoment
import ConvexVarianceStability
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

/-- Real-power algebra needed for the actual volume radial density. -/
theorem radial_power_normalization {r a : ℝ} (hr : 0≤r) (ha : 0<a)
    {n : ℕ} (hn : 0<n) :
    ((r^n)/(a^n))^(1+2/(n:ℝ))=r^(n+2)/a^(n+2) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hq : (n:ℝ)*(1+2/(n:ℝ))=((n+2:ℕ):ℝ) := by push_cast; field_simp
  rw [Real.div_rpow (pow_nonneg hr _) (pow_nonneg ha.le _),
    ←Real.rpow_natCast_mul hr,←Real.rpow_natCast_mul ha.le,hq,
    Real.rpow_natCast,Real.rpow_natCast]

/-- All three geometric radial identifications for a unit-contained
closed star body of the same positive volume as a centered ball a≤1:
mean-one radial density, exact normalized mismatch, and exact
dimensionless second-moment deficit. Integrability is proved. -/
theorem actualRelativeVolumeRadialData
    (K:Set E) (hK:IsClosed K) (h0:0∈K) (hstar:StarConvex ℝ 0 K)
    (hsub:K⊆closedBall (0:E) 1) (hd:0<Module.finrank ℝ E)
    (hvol:(volume:Measure E) K≠0) {a:ℝ} (ha:0<a) (ha1:a≤1)
    (hv:(unitBallProb:Measure E) K=unitBallProb (closedBall (0:E) a)) :
    let n:=Module.finrank ℝ E
    let σ:Measure E:=ballDirectionProb
    let g:=fun u:E => (starRayLength K u)^n/a^n
    let μ:Measure E:=unitBallProb
    let B:=closedBall (0:E) a
    let δ:=μ.real (K\B)/μ.real B
    let G:=(∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2-(∫ x:E,‖x‖^2 ∂μ)
    Integrable g σ ∧ Integrable (fun u => (g u)^(1+2/(n:ℝ))) σ ∧
      Integrable (fun u => (g u-1)^2) σ ∧
      (∫ u,g u ∂σ)=1 ∧
      (∫ u,|g u-1| ∂σ)/2=δ ∧
      G=((n:ℝ)/((n:ℝ)+2))*((∫ u,(g u)^(1+2/(n:ℝ)) ∂σ)-1) := by
  dsimp only
  let n:=Module.finrank ℝ E
  let σ:Measure E:=ballDirectionProb
  let ρ:=starRayLength K
  let g:=fun u:E => (ρ u)^n/a^n
  let μ:Measure E:=unitBallProb
  let B:=closedBall (0:E) a
  let δ:=μ.real (K\B)/μ.real B
  let G:=(∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2-(∫ x:E,‖x‖^2 ∂μ)
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρ0 (u:E) : 0≤ρ u := (starRayLength_mem K hK h0 u).1.1
  have hρ1 (u:E) : ρ u≤1 := (starRayLength_mem K hK h0 u).1.2
  have haN : 0<a^n := pow_pos ha _
  have hμBall := unitBallProb_smallBall_real (E:=E) ha.le ha1 hd
  change μ.real B=a^n at hμBall
  have hKmass : μ.real K=a^n := (congrArg ENNReal.toReal hv).trans hμBall
  obtain ⟨hVol,hMom⟩ := starRadial_volume_moment K hK h0 hstar hsub hd hvol
  change μ.real K=∫ u, (ρ u)^n ∂σ at hVol
  change (∫ x:E,‖x‖^2 ∂normalizedVolume K)=
    ((∫ u,(ρ u)^(n+2) ∂σ)/μ.real K)*(∫ x:E,‖x‖^2 ∂μ) at hMom
  have hPow (m:ℕ) : Integrable (fun u => (ρ u)^m) σ := by
    apply Integrable.of_bound (hρ.pow_const m).aestronglyMeasurable 1
    filter_upwards [] with u
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hρ0 u) _)]
    exact pow_le_one₀ (hρ0 u) (hρ1 u)
  have hg : Integrable g σ := (hPow n).div_const _
  have hgp (u:E) : (g u)^(1+2/(n:ℝ))=(ρ u)^(n+2)/a^(n+2) :=
    radial_power_normalization (hρ0 u) ha hd
  have hGPow : Integrable (fun u => (g u)^(1+2/(n:ℝ))) σ := by
    simp_rw [hgp]
    exact (hPow (n+2)).div_const _
  have hgMeas : Measurable g := (hρ.pow_const n).div_const _
  have hSq : Integrable (fun u => (g u-1)^2) σ := by
    apply Integrable.of_bound ((hgMeas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((1/a^n+1)^2)
    filter_upwards [] with u
    have hg0 : 0≤g u := div_nonneg (pow_nonneg (hρ0 u) _) haN.le
    have hg1 : g u≤1/a^n := div_le_div_of_nonneg_right (pow_le_one₀ (hρ0 u) (hρ1 u)) haN.le
    change ‖(g u-1)^2‖≤(1/a^n+1)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (g u-1)]
    have hb : |g u-1|≤1/a^n+1 := (abs_sub _ _).trans
      (by rw [abs_of_nonneg hg0,abs_one]; linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  have hmean : (∫ u,g u ∂σ)=1 := by
    dsimp only [g]
    rw [integral_div,←hVol,hKmass,div_self haN.ne']
  have hmismatch := starRadial_mismatch_exact K hK h0 hstar hsub hd ha ha1 hv
  change (∫ u,|(ρ u)^n-a^n| ∂σ)=2*μ.real (K\B) at hmismatch
  have habs (u:E) : |g u-1|=|(ρ u)^n-a^n|/a^n := by
    dsimp only [g]
    rw [show (ρ u)^n/a^n-1=((ρ u)^n-a^n)/a^n by field_simp [haN.ne'],
      abs_div,abs_of_pos haN]
  have hδ : (∫ u,|g u-1| ∂σ)/2=δ := by
    simp_rw [habs]
    rw [integral_div,hmismatch]
    dsimp only [δ]
    rw [hμBall]
    ring
  have hQB : (∫ x:E, ‖x‖^2 ∂μ)= (n:ℝ)/((n:ℝ)+2) := by
    simpa only [dist_zero_right,haarUniform,μ,unitBallProb,n,one_pow,mul_one] using
      haarUniform_closedBall_dist_sq (0:E) 1 zero_lt_one hd
  have hIntegralPow : (∫ u,(g u)^(1+2/(n:ℝ)) ∂σ)=
      (∫ u,(ρ u)^(n+2) ∂σ)/a^(n+2) := by simp_rw [hgp]; rw [integral_div]
  have hG : G=((n:ℝ)/((n:ℝ)+2))*((∫ u,(g u)^(1+2/(n:ℝ)) ∂σ)-1) := by
    dsimp only [G]
    rw [hMom,hQB,hKmass,hIntegralPow,pow_add]
    field_simp [ha.ne',haN.ne',show (n:ℝ)+2≠0 by positivity]
  exact ⟨hg,hGPow,hSq,hmean,hδ,hG⟩

/-- Actual geometric second-moment lower coefficient for equal-volume
unit-contained star bodies under locally close normalized radial density.
The radial uniform-closeness hypothesis is explicit; no assumed moment
identity or mismatch identity remains. -/
theorem actualRelativeVolumeMoment_lower
    (d : ℕ) (hd : 0<d) {ε : ℝ} (hε : 0<ε) (hεd : ε≤1/(d:ℝ)) :
    ∃ η>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hsub:K⊆closedBall (0:E) 1) (_hdim:Module.finrank ℝ E=d)
      (_hvol:(volume:Measure E) K≠0) {a:ℝ} (_ha:0<a) (_ha1:a≤1)
      (_hv:(unitBallProb:Measure E) K=unitBallProb (closedBall (0:E) a))
      (_hclose:∀ᵐ u:E ∂(ballDirectionProb:Measure E),
        |(starRayLength K u)^d/a^d-1|<η),
      (4/(d:ℝ)-4*ε)*((unitBallProb:Measure E).real (K\closedBall (0:E) a)/
        unitBallProb.real (closedBall (0:E) a))^2 ≤
       (∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨η,hη,hBound⟩ := relativeVolume_radialMoment_lower
    (ballDirectionProb:Measure E) (d:ℝ) hd' hε hεd
  refine ⟨η,hη,?_⟩
  intro K hK h0 hstar hsub hdim hvol a ha ha1 hv hclose
  have hdN : 0<Module.finrank ℝ E := hdim.symm ▸ hd
  have hData := actualRelativeVolumeRadialData K hK h0 hstar hsub hdN hvol ha ha1 hv
  dsimp only at hData
  rw [hdim] at hData
  obtain ⟨hg,hPower,hSq,hmean,hδ,hG⟩ := hData
  have h := (hBound (fun u:E => (starRayLength K u)^d/a^d) hg hPower hSq hmean hclose).2
  rw [hδ,←hG] at h
  exact h

#print axioms radial_power_normalization
#print axioms actualRelativeVolumeRadialData
#print axioms actualRelativeVolumeMoment_lower
end
end PowerDistance
