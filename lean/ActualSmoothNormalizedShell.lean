/- SPDX-License-Identifier: MIT -/
import ActualSmoothNormalizedProfile
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Radius power closeness translates to the actual geometric shell after
volume matching normalization; all rays are used, not merely a.e. ones. -/
theorem normalized_star_shell_of_density_bounds
    (K:Set E) (hK:IsClosed K) (h0:0∈K) (hstar:StarConvex ℝ 0 K)
    (hsub:K⊆closedBall (0:E) 1) (hd:0<Module.finrank ℝ E)
    {a h:ℝ} (ha:0<a) (hh:0<h) (hh1:h≤ 1)
    (hprof:∀ u:E,‖u‖=1→ (1-h)^Module.finrank ℝ E≤(starRayLength K u)^Module.finrank ℝ E/a^Module.finrank ℝ E ∧
      (starRayLength K u)^Module.finrank ℝ E/a^Module.finrank ℝ E≤(1+h)^Module.finrank ℝ E) :
    let N := (fun x:E=>a•x) ⁻¹' K
    closedBall (0:E) (1-h)⊆N ∧ N⊆closedBall (0:E) (1+h) := by
  dsimp only
  let N := (fun x:E=>a•x) ⁻¹' K
  let d := Module.finrank ℝ E
  have hCut := starRayLength_cutoff K hK h0 hstar hsub
  have hdir (x:E) (hx:x≠0) : ‖rayDirection x‖=1 := by
    unfold rayDirection
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hrad (u:E) (hu:‖u‖=1) : 1-h≤ starRayLength K u/a ∧ starRayLength K u/a≤ 1+h := by
    obtain ⟨hl,hu'⟩ := hprof u hu
    have hnon : 0≤ starRayLength K u/a := div_nonneg (starRayLength_mem K hK h0 u).1.1 ha.le
    have hlow : 0≤ 1-h := by linarith
    have hu0 : 0≤ 1+h := by linarith
    have hleft := (pow_le_pow_iff_left₀ hlow hnon hd.ne').1 (by rw [div_pow]; exact hl)
    have hright := (pow_le_pow_iff_left₀ hnon hu0 hd.ne').1 (by rw [div_pow]; exact hu')
    exact ⟨hleft,hright⟩
  constructor
  · intro x hx
    by_cases hz:x=0
    · subst x
      show a•(0:E)∈K
      simpa only [smul_zero] using h0
    · have hn : ‖x‖≤ 1-h := by simpa only [mem_closedBall,dist_zero_right] using hx
      have hh := hn.trans (hrad (rayDirection x) (hdir x hz)).1
      have hle : a*‖x‖≤ starRayLength K (rayDirection x) := by
        have h := (le_div_iff₀ ha).1 hh
        simpa only [mul_comm] using h
      change a•x∈K
      rw [hCut]
      change ‖a•x‖≤ starRayLength K (rayDirection (a•x))
      rw [rayDirection_pos_smul x a ha,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact hle
  · intro x hx
    by_cases hz:x=0
    · subst x
      exact mem_closedBall_self (by linarith)
    · change a•x∈K at hx
      have hmem := hx
      rw [hCut] at hmem
      change ‖a•x‖≤ starRayLength K (rayDirection (a•x)) at hmem
      rw [rayDirection_pos_smul x a ha,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hmem
      have hn : ‖x‖≤ starRayLength K (rayDirection x)/a := by
        apply (le_div_iff₀ ha).2
        simpa only [mul_comm] using hmem
      exact mem_closedBall.2 (by rw [dist_zero_right]; exact hn.trans (hrad (rayDirection x) (hdir x hz)).2)

/-- The actual equal-volume, centered smooth perturbation eventually lies
between the two concentric balls of radii 1±h for every h>0. -/
theorem actual_smoothNormalized_shell_shrinking
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) {h:ℝ} (hh:0<h) (hh1:h≤ 1) :
    ∃ ε>0, ∀ t:ℝ,0<t→t<ε→
      let L := smoothPerturbationHalfBody f t
      let v := (unitBallProb:Measure E).real L
      let a := √(v^(2/(Module.finrank ℝ E:ℝ)))
      let N := (fun x:E=>a•x) ⁻¹' L
      closedBall (0:E) (1-h)⊆N ∧ N⊆closedBall (0:E) (1+h) := by
  let d := Module.finrank ℝ E
  let q := (d:ℝ)/2
  let σ:Measure E := ballDirectionProb
  have hlow : (1-h)^d<1 := by
    have hp := pow_lt_pow_left₀ (show 1-h<1 by linarith) (show 0≤ 1-h by linarith) hd.ne'
    simpa only [one_pow] using hp
  have hhigh : 1<(1+h)^d := by
    have hp := pow_lt_pow_left₀ (show 1<1+h by linarith) (show (0:ℝ)≤ 1 by norm_num) hd.ne'
    simpa only [one_pow] using hp
  let κ := min (1-(1-h)^d) ((1+h)^d-1)
  have hκ : 0<κ := lt_min (sub_pos.2 hlow) (sub_pos.2 hhigh)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M := max D 0
  have hM : 0≤ M := le_max_right _ _
  have hfBd (u:E) (hu:‖u‖=1) : |f u|≤ M := by
    have hu' : u∈closedBall (0:E) 1 := by simp [dist_zero_right,hu]
    simpa only [Real.norm_eq_abs] using (hD u hu').trans (le_max_left _ _)
  have hfAe : ∀ᵐ u:E ∂σ, |f u|≤ M := (ballDirectionProb_norm_one hd).mono hfBd
  have hfI : Integrable f σ := by
    apply Integrable.of_bound hf.continuous.aestronglyMeasurable M
    filter_upwards [hfAe] with u hu
    simpa only [Real.norm_eq_abs] using hu
  have hmeanB : |∫ u,f u∂σ|≤ M := by
    have h := integral_mono_ae hfI.abs (integrable_const M) hfAe
    rw [integral_const,probReal_univ,one_smul] at h
    exact (abs_integral_le_integral_abs (μ:=σ) (f:=f)).trans h
  have hq : 0≤ q := by unfold q; positivity
  let T := 1+2*q*M
  have hT : 0<T := by unfold T; positivity
  obtain ⟨δ1,hδ1,hprof⟩ := smoothNormalizedProfile_uniform_first_order f hf heven hd (by norm_num : (0:ℝ)<1)
  obtain ⟨δ2,hδ2,hD⟩ := smoothPerturbationHalfBody_volume_moment f hf heven hd
  obtain ⟨δ3,hδ3,M3,hM3,hbody⟩ := smoothPerturbationBody_actual f hf heven
  let ε := min δ1 (min δ2 (min δ3 (κ/T)))
  have hε : 0<ε := lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (div_pos hκ hT)))
  refine ⟨ε,hε,?_⟩
  intro t ht hte
  dsimp only
  let K := smoothPerturbationBody f t
  let L := smoothPerturbationHalfBody f t
  let v := (unitBallProb:Measure E).real L
  let a := √(v^(2/(d:ℝ)))
  obtain ⟨hL,hLcv,hL0,hLsub,hLvol,_,_,_⟩ := hD t ht.le (hte.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_,_,_,_,hIn,_⟩ := hbody t ht.le
    (hte.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hK0 : (0:E)∈K := hIn (mem_closedBall_self (Real.sqrt_nonneg _))
  obtain ⟨hμK,_⟩ := unitBallProb_restrict_normalize L hL.measurableSet hLsub hLvol
  have hv : 0<v := ENNReal.toReal_pos hμK (measure_ne_top _ _)
  obtain ⟨ha0,_,had⟩ := relative_volume_matching_scale d hd v hv
  have ha : 0<a := Real.sqrt_pos.2 ha0
  apply normalized_star_shell_of_density_bounds L hL hL0 (hLcv.starConvex hL0) hLsub hd ha hh hh1
  intro u hu
  have hProfile := hprof t ht (hte.trans_le (min_le_left _ _)) u hu
  let g := smoothNormalizedProfile f t u
  change |(g-1)/t+q*(f u-∫ z,f z∂σ)|<1 at hProfile
  have hcent : |f u-∫ z,f z∂σ|≤ 2*M := (abs_sub _ _).trans (by linarith only [hfBd u hu,hmeanB])
  have hbound : |(g-1)/t|≤ T := by
    have hh' := abs_sub ((g-1)/t+q*(f u-∫ z,f z∂σ)) (q*(f u-∫ z,f z∂σ))
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hq] at hh'
    unfold T
    linarith only [hh',hProfile,mul_le_mul_of_nonneg_left hcent hq]
  have hgδ : |g-1| <κ := by
    rw [abs_div,abs_of_pos ht] at hbound
    have hu' := (div_le_iff₀ ht).1 hbound
    have ht' := hte.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hκ' := (lt_div_iff₀ hT).1 ht'
    nlinarith only [hu',hκ']
  have hgEq : g=(starRayLength L u)^d/a^d := by
    unfold g smoothNormalizedProfile
    rw [had]
    change (smoothPerturbationRadius f t u/2)^d/v=(starRayLength L u)^d/v
    rw [smoothPerturbationRadius_eq_twice_starRayLength f hf.continuous t hK0]
    change (2*starRayLength L u/2)^d/v=(starRayLength L u)^d/v
    ring
  rw [hgEq] at hgδ
  have hlowδ := min_le_left (1-(1-h)^d) ((1+h)^d-1)
  have hhighδ := min_le_right (1-(1-h)^d) ((1+h)^d-1)
  have hhg := abs_le.mp hgδ.le
  change (1-h)^d≤(starRayLength L u)^d/a^d ∧ (starRayLength L u)^d/a^d≤(1+h)^d
  exact ⟨by linarith only [hhg.1,hlowδ],by linarith only [hhg.2,hhighδ]⟩

#print axioms normalized_star_shell_of_density_bounds
#print axioms actual_smoothNormalized_shell_shrinking
end PowerDistance
