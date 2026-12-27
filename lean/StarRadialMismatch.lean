/- SPDX-License-Identifier: MIT -/
import StarRadialVolumeMoment
import Mathlib.Tactic.Linarith
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

def ballDirectionProb : Measure E := (unitBallProb : Measure E).map rayDirection
instance ballDirectionProb_probability : IsProbabilityMeasure (ballDirectionProb : Measure E) :=
  Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable

theorem ballDirectionProb_norm_one (hd : 0<Module.finrank ℝ E) :
    ∀ᵐ u:E ∂(ballDirectionProb : Measure E), ‖u‖=1 := by
  unfold ballDirectionProb
  rw [ae_map_iff measurable_rayDirection.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  have hn : ∀ᵐ x:E ∂(unitBallProb : Measure E), x≠0 := by
    rw [ae_iff]
    simpa using unitBallProb_zero_singleton (E:=E) hd
  filter_upwards [hn] with x hx
  unfold rayDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Actual relative radial volume, including zero-volume closed star sets. -/
theorem starRadial_relativeVolume (K : Set E) (hK : IsClosed K) (h0 : 0∈K)
    (hstar : StarConvex ℝ 0 K) (hsub : K⊆closedBall (0:E) 1)
    (hd : 0<Module.finrank ℝ E) :
    (unitBallProb : Measure E).real K =
      ∫ u, (starRayLength K u)^(Module.finrank ℝ E) ∂(ballDirectionProb : Measure E) := by
  let μ := (unitBallProb : Measure E)
  let σ := (ballDirectionProb : Measure E)
  let ν := μ.map (fun x:E => ‖x‖)
  let n := Module.finrank ℝ E
  let ρ := starRayLength K
  let c := ((volume:Measure E) (closedBall (0:E) 1))⁻¹
  let w : E → ℝ≥0∞ := fun u => ENNReal.ofReal ((ρ u)^n)
  have hμ : μ=(c • (volume:Measure E)).restrict (closedBall (0:E) 1) := by
    dsimp only [μ,c,unitBallProb]; rw [Measure.restrict_smul]
  have hz : μ {0}=0 := unitBallProb_zero_singleton hd
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρnon : ∀ u, 0≤ρ u := fun u => (starRayLength_mem K hK h0 u).1.1
  have hw : Measurable w := (hρ.pow_const n).ennreal_ofReal
  have hwfin : ∀ᵐ u ∂σ, w u<∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwr (u:E) : (w u).toReal=(ρ u)^n := ENNReal.toReal_ofReal (pow_nonneg (hρnon u) _)
  have hmix := lintegral_starBody_radius_scale_mixture c μ hμ hz hd K hK h0 hstar hsub
    (fun _ => 1) measurable_const
  change (∫⁻ x in K, (1:ℝ≥0∞) ∂μ) =
    ∫⁻ u, ∫⁻ t, (1:ℝ≥0∞) ∂ν ∂(σ.withDensity w) at hmix
  simp only [lintegral_const,measure_univ,one_mul,Measure.restrict_apply_univ] at hmix
  have hmass : μ K=(σ.withDensity w) univ := hmix
  have hmassR : (μ.real K)=(σ.withDensity w).real univ := congrArg ENNReal.toReal hmass
  have hvolInt := integral_withDensity_eq_integral_toReal_smul hw hwfin (fun _ : E => (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,hwr] at hvolInt
  exact hmassR.trans hvolInt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On an actual unit direction, truncating a star body by a centered ball
truncates its radial length by the minimum of the two radii. -/
theorem starRayLength_inter_ball_min (K : Set E) (hK : IsClosed K) (h0 : 0∈K)
    (hstar : StarConvex ℝ 0 K) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (u:E) (hu : ‖u‖=1) :
    starRayLength (K∩closedBall (0:E) a) u=min (starRayLength K u) a := by
  let B := closedBall (0:E) a
  have h0B : (0:E)∈B := mem_closedBall_self ha
  have hBstar : StarConvex ℝ 0 B := (convex_closedBall 0 a).starConvex h0B
  have hI := starRayLength_mem (K∩B) (hK.inter isClosed_closedBall) ⟨h0,h0B⟩ u
  have hρ := starRayLength_mem K hK h0 u
  have hball : ∀ t:ℝ, 0≤t → (t • u ∈ B ↔ t≤a) := by
    intro t ht
    simp only [B,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hu,mul_one]
  apply le_antisymm
  · exact le_min ((le_starRayLength_iff K hK h0 hstar u _ hI.1.1 hI.1.2).2 hI.2.1)
      ((hball _ hI.1.1).1 hI.2.2)
  · have hmin0 : 0≤min (starRayLength K u) a := le_min hρ.1.1 ha
    have hmin1 : min (starRayLength K u) a≤1 := (min_le_right _ _).trans ha1
    exact (le_starRayLength_iff (K∩B) (hK.inter isClosed_closedBall) ⟨h0,h0B⟩
      (hstar.inter hBstar) u _ hmin0 hmin1).2
      ⟨(le_starRayLength_iff K hK h0 hstar u _ hmin0 hmin1).1 (min_le_left _ _),
      (hball _ hmin0).2 (min_le_right _ _)⟩

/-- A ball of radius a≤1 has relative volume a^d in the actual unit-ball law. -/
theorem unitBallProb_smallBall_real {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (hd : 0<Module.finrank ℝ E) :
    (unitBallProb : Measure E).real (closedBall (0:E) a)=a^Module.finrank ℝ E := by
  let μ := (unitBallProb : Measure E)
  let c := ((volume:Measure E) (closedBall (0:E) 1))⁻¹
  have hμ : μ=(c • (volume:Measure E)).restrict (closedBall (0:E) 1) := by
    dsimp only [μ,c,unitBallProb]; rw [Measure.restrict_smul]
  have h := unitBall_radius_cdf c μ hμ (unitBallProb_zero_singleton hd) hd a
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic] at h
  have hs : (fun x:E => ‖x‖) ⁻¹' Iic a=closedBall (0:E) a := by ext x; simp [dist_zero_right]
  rw [hs,min_eq_right ha1,max_eq_right ha] at h
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal (pow_nonneg ha _))

/-- Exact actual one-sided mismatch mass equals half the L¹ difference of
the directional radial powers at equal volumes. -/
theorem starRadial_mismatch_exact (K : Set E) (hK : IsClosed K) (h0 : 0∈K)
    (hstar : StarConvex ℝ 0 K) (hsub : K⊆closedBall (0:E) 1)
    (hd : 0<Module.finrank ℝ E) {a : ℝ} (ha : 0<a) (ha1 : a≤1)
    (hv : (unitBallProb : Measure E) K=unitBallProb (closedBall (0:E) a)) :
    let n := Module.finrank ℝ E
    let σ := (ballDirectionProb : Measure E)
    ∫ u, |(starRayLength K u)^n-a^n| ∂σ =
      2*(unitBallProb : Measure E).real (K\closedBall (0:E) a) := by
  dsimp only
  let μ := (unitBallProb : Measure E)
  let B := closedBall (0:E) a
  let σ := (ballDirectionProb : Measure E)
  let n := Module.finrank ℝ E
  let ρ := starRayLength K
  let ρI := starRayLength (K∩B)
  have h0B : (0:E)∈B := mem_closedBall_self ha.le
  have hBstar : StarConvex ℝ 0 B := (convex_closedBall 0 a).starConvex h0B
  have hIclosed : IsClosed (K∩B) := hK.inter isClosed_closedBall
  have hIstar : StarConvex ℝ 0 (K∩B) := hstar.inter hBstar
  have hvolK := starRadial_relativeVolume K hK h0 hstar hsub hd
  have hvolI := starRadial_relativeVolume (K∩B) hIclosed ⟨h0,h0B⟩ hIstar
    (inter_subset_left.trans hsub) hd
  change μ.real K=∫ u,(ρ u)^n ∂σ at hvolK
  change μ.real (K∩B)=∫ u,(ρI u)^n ∂σ at hvolI
  have hBall := unitBallProb_smallBall_real (E:=E) ha.le ha1 hd
  change μ.real B=a^n at hBall
  have hKBall : μ.real K=μ.real B := congrArg ENNReal.toReal hv
  have hIae : ∀ᵐ u:E ∂σ, ρI u=min (ρ u) a := by
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    exact starRayLength_inter_ball_min K hK h0 hstar ha.le ha1 u hu
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρI : Measurable ρI := measurable_starRayLength (K∩B) hIclosed ⟨h0,h0B⟩ hIstar
  have hInt : Integrable (fun u => (ρ u)^n) σ := by
    apply Integrable.of_bound (hρ.pow_const n).aestronglyMeasurable 1
    filter_upwards [] with u
    have h := (starRayLength_mem K hK h0 u).1
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1 _)]
    exact pow_le_one₀ h.1 h.2
  have hIntI : Integrable (fun u => (ρI u)^n) σ := by
    apply Integrable.of_bound (hρI.pow_const n).aestronglyMeasurable 1
    filter_upwards [] with u
    have h := (starRayLength_mem (K∩B) hIclosed ⟨h0,h0B⟩ u).1
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1 _)]
    exact pow_le_one₀ h.1 h.2
  have hpoint : ∀ᵐ u:E ∂σ, |(ρ u)^n-a^n|=(ρ u)^n+a^n-2*(ρI u)^n := by
    filter_upwards [hIae] with u hu
    have hρ0 := (starRayLength_mem K hK h0 u).1.1
    rw [hu]
    by_cases h : ρ u≤a
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hρ0 h n))]
      ring
    · have h' := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le h' n))]
      ring
  have hsplit := measure_inter_add_sdiff (μ:=μ) (t:=B) K (show MeasurableSet B from isClosed_closedBall.measurableSet)
  change μ (K∩B)+μ (K\B)=μ K at hsplit
  have hsplitR := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsplitR
  change μ.real (K∩B)+μ.real (K\B)=μ.real K at hsplitR
  change (∫ u, |(ρ u)^n-a^n| ∂σ)=2*μ.real (K\B)
  have hsubInt := integral_sub (hInt.add (integrable_const (a^n))) (hIntI.const_mul 2)
  change (∫ u, ρ u ^ n+a^n-2*ρI u^n ∂σ) =
    (∫ u,ρ u^n+a^n ∂σ)-(∫ u,2*ρI u^n ∂σ) at hsubInt
  have haddInt := integral_add hInt (integrable_const (a^n))
  change (∫ u,ρ u^n+a^n ∂σ)=(∫ u,ρ u^n ∂σ)+(∫ _ : E,a^n ∂σ) at haddInt
  rw [integral_congr_ae hpoint,hsubInt,haddInt,integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [←hvolK,←hvolI,←hBall,←hKBall]
  change μ.real K+μ.real K-2*μ.real (K∩B)=2*μ.real (K\B)
  linarith only [hsplitR]

#print axioms ballDirectionProb_norm_one
#print axioms starRadial_relativeVolume
#print axioms starRayLength_inter_ball_min
#print axioms unitBallProb_smallBall_real
#print axioms starRadial_mismatch_exact
end
end PowerDistance
