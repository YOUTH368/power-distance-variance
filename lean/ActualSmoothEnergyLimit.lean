/- SPDX-License-Identifier: MIT -/
import ActualSmoothGeometricMomentLimit
import AngularProfileEnergyLimit
import ActualAnnularMismatchProjection
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric Real ConvexDistancePolar
open scoped Topology ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact angular marginal energy of the actual normalized smooth body. -/
theorem actual_smoothNormalized_angular_energy_eq
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) (J:ℝ→ℝ) (hJ:Continuous J) :
    ∀ᶠ t:ℝ in 𝓝[>] 0,
    pairObservableEnergy ((normalizedVolume (smoothNormalizedBody f t)).map rayDirection)
      (ballDirectionProb:Measure E) J =
      ∫ z:E×E,(smoothNormalizedProfile f t z.1-1)*(smoothNormalizedProfile f t z.2-1)*
        J (dist z.1 z.2) ∂((ballDirectionProb:Measure E).prod (ballDirectionProb:Measure E)) := by
  obtain ⟨ε,hε,hD⟩ := smoothPerturbationHalfBody_volume_moment f hf heven hd
  obtain ⟨ε',hε',hData⟩ := actual_smoothNormalized_radialData f hf heven hd
  have hp : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  filter_upwards [hp,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hε').filter_mono nhdsWithin_le_nhds] with t ht hs hs'
  obtain ⟨hL,hcv,h0,hsub,hvol,hr,hv,_⟩ := hD t ht.le hs.le
  obtain ⟨ha,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hData t ht.le hs'.le
  let L:=smoothPerturbationHalfBody f t
  let v:ℝ := (unitBallProb:Measure E).real L
  let a:=√(v^(2/(Module.finrank ℝ E:ℝ)))
  let N:=smoothNormalizedBody f t
  have hNmap : (normalizedVolume N).map rayDirection=(normalizedVolume L).map rayDirection :=
    normalizedVolume_direction_dilation L hL.measurableSet a ha
  have hmarg := starBody_normalized_direction_map L hL h0 (hcv.starConvex h0) hsub hd hvol
  let g:=fun u:E=>(starRayLength L u)^Module.finrank ℝ E/v
  have ha0 : 0<a := ha
  have hv0 : 0<v := ENNReal.toReal_pos (unitBallProb_restrict_normalize L hL.measurableSet hsub hvol).1 (measure_ne_top _ _)
  have hgm : Measurable g := ((measurable_starRayLength L hL h0 (hcv.starConvex h0)).pow_const _).div_const _
  have hg0 (u:E) : 0≤g u := div_nonneg (pow_nonneg (starRayLength_mem L hL h0 u).1.1 _) hv0.le
  have hg1 (u:E) : g u≤1/v := div_le_div_of_nonneg_right
    (pow_le_one₀ (starRayLength_mem L hL h0 u).1.1 (starRayLength_mem L hL h0 u).1.2) hv0.le
  have hK0 : (0:E)∈smoothPerturbationBody f t := by
    -- the half-body contains zero, so the raw sublevel body contains zero
    simpa [L,smoothPerturbationHalfBody] using h0
  have hrq (u:E) : smoothPerturbationRadius f t u/2=starRayLength L u := by
    rw [smoothPerturbationRadius_eq_twice_starRayLength f hf.continuous t hK0]
    change 2*starRayLength L u/2=starRayLength L u
    ring
  have hgeq (u:E) : g u=smoothNormalizedProfile f t u := by
    dsimp [g,smoothNormalizedProfile,v]
    rw [hrq]
  rw [hNmap,hmarg]
  have h := angularDensityEnergy_eq hd g hgm (by positivity : 0≤1/v) hg0 hg1 J hJ
  change pairObservableEnergy ((ballDirectionProb:Measure E).withDensity (fun u=>ENNReal.ofReal (g u))) ballDirectionProb J = _
  simp_rw [hgeq] at h ⊢
  exact h

/-- Actual projected angular energy has its exact second-order limit for a
smooth even profile. Mean subtraction is part of the volume normalization. -/
theorem actual_smoothNormalized_angular_energy_limit
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) (J:ℝ→ℝ) (hJ:Continuous J) :
    let σ:Measure E:=ballDirectionProb
    let F:=smoothNormalizedProfileLimit f
    Tendsto (fun t:ℝ=>pairObservableEnergy ((normalizedVolume (smoothNormalizedBody f t)).map rayDirection) σ J/t^2)
      (𝓝[>] 0) (𝓝 (∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))) := by
  dsimp only
  let σ : Measure E:=ballDirectionProb
  let F:=smoothNormalizedProfileLimit f
  let g:=smoothNormalizedProfile f
  have hp : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (show Continuous F from (continuous_const.mul (hf.continuous.sub continuous_const))).continuousOn
  have hFB : ∀ᵐ u:E∂σ, |F u| ≤ max D 0 := by
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    have hmem : u∈closedBall (0:E) 1 := by simp [mem_closedBall,dist_zero_right,hu]
    simpa only [Real.norm_eq_abs] using (hD u hmem).trans (le_max_left _ _)
  obtain ⟨ε,hε,hData⟩ := actual_smoothNormalized_radialData f hf heven hd
  have hg : ∀ᶠ t:ℝ in 𝓝[>] 0,Measurable (g t) := by
    filter_upwards [hp,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with t ht hs
    obtain ⟨_,_,_,_,_,_,_,_,hr,_,_,_,_,_,_,_⟩ := hData t ht.le hs.le
    exact ((hr.div_const 2).pow_const _).div_const _
  have hconv : ∀ e>0,∀ᶠ t:ℝ in 𝓝[>] 0,∀ᵐ u:E∂σ,|(g t u-1)/t-F u|≤e := by
    intro e he
    obtain ⟨δ,hδ,h⟩ := smoothNormalizedProfile_uniform_first_order f hf heven hd he
    filter_upwards [hp,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht hs
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    have h' := (h t ht hs u hu).le
    unfold g F smoothNormalizedProfileLimit
    rw [neg_mul,sub_neg_eq_add]
    exact h'
  have hFl : Measurable F := (continuous_const.mul (hf.continuous.sub continuous_const)).measurable
  have h := angularProfileEnergy_limit hd id g F hg hFl (le_max_right _ _) hFB hconv J hJ
  apply h.congr'
  filter_upwards [actual_smoothNormalized_angular_energy_eq f hf heven hd J hJ] with t hh
  rw [hh]
  rfl

/-- Physical signed kernel energy agrees at second order with the signed
angular profile energy. The actual annular mismatch projection estimate
controls the error, and no weak compactness hypothesis is needed. -/
theorem actual_smoothNormalized_energy_limit
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) (J:ℝ→ℝ) (hJ:Continuous J)
    (hFpos:0<∫ u,|smoothNormalizedProfileLimit f u|∂(ballDirectionProb:Measure E)) :
    let σ:Measure E:=ballDirectionProb
    let F:=smoothNormalizedProfileLimit f
    Tendsto (fun t:ℝ=>pairObservableEnergy (normalizedVolume (smoothNormalizedBody f t))
      (unitBallProb:Measure E) J/t^2) (𝓝[>] 0)
      (𝓝 (∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))) := by
  dsimp only
  let σ:Measure E:=ballDirectionProb
  let F:=smoothNormalizedProfileLimit f
  let N:=smoothNormalizedBody f
  let A := fun t=>pairObservableEnergy (normalizedVolume (N t)) (unitBallProb:Measure E) J
  let B := fun t=>pairObservableEnergy ((normalizedVolume (N t)).map rayDirection) σ J
  let δ := fun t=>geometryMismatch (N t)
  let c:ℝ := (∫ u, |F u|∂σ)/2
  have hc:0<c := by dsimp [c,F,σ];linarith
  have hδ := (actual_smoothNormalized_moment_mismatch_limit f hf heven hd).1
  change Tendsto (fun t=>δ t/t) (𝓝[>] 0) (𝓝 c) at hδ
  have hδsq : Tendsto (fun t=>(δ t)^2/t^2) (𝓝[>] 0) (𝓝 (c^2)) := by
    simpa only [div_pow] using hδ.pow 2
  have hp : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have hδpos : ∀ᶠ t in 𝓝[>] 0,0<δ t := by
    filter_upwards [hp,hδ.eventually (Ioi_mem_nhds hc)] with t ht he
    exact ((div_pos_iff.mp he).resolve_right (fun h=> (not_lt_of_ge ht.le) h.2)).1
  obtain ⟨ε,hε,hData⟩ := actual_smoothNormalized_radialData f hf heven hd
  have hGeo : ∀ᶠ t in 𝓝[>] 0, IsClosed (N t) ∧ (volume:Measure E) (N t)=volume (closedBall (0:E) 1) := by
    filter_upwards [hp,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with t ht hs
    obtain ⟨_,_,_,hNc,_,_,hv,_,_,_,_,_,_,_,_,_⟩ := hData t ht.le hs.le
    exact ⟨hNc.isClosed,hv⟩
  have hR : ∀ e>0,∀ᶠ t in 𝓝[>] 0, |A t-B t|≤e*(δ t)^2 := by
    intro e he
    obtain ⟨h₀,hh₀,hProj⟩ := actualAnnularMismatchProjection_error (E:=E) J hJ he
    let h:=min h₀ 1
    obtain ⟨e₀,he₀,hShell⟩ := actual_smoothNormalized_shell_shrinking f hf heven hd
      (show 0<h from lt_min hh₀ zero_lt_one) (min_le_right _ _)
    filter_upwards [hp,hδpos,hGeo,(eventually_lt_nhds he₀).filter_mono nhdsWithin_le_nhds] with t ht hdp hg he'
    obtain ⟨hin,hout⟩ := hShell t ht he'
    have hh : h≤h₀ := min_le_left _ _
    have hmiss : (volume:Measure E) (N t\closedBall (0:E) 1)≠0 := by
      intro hz
      have hz' : δ t=0 := by simp [δ,geometryMismatch,Measure.real,hz]
      linarith only [hdp,hz']
    exact hProj (N t) hg.1.measurableSet hg.2 hmiss
      ((closedBall_subset_closedBall (by linarith)).trans hin) (hout.trans (closedBall_subset_closedBall (by linarith)))
  have hZero : Tendsto (fun t:ℝ=>(0:ℝ)/t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0))
  have hdiff := sharpWitness_quotient_transfer (D:=fun t=>A t-B t) (G:=fun t=>(δ t)^2)
    (E':=fun _=>0) (w:=fun t=>t^2) (k:=0)
    (hp.mono fun _ h=>sq_pos_of_pos h) hδsq hZero (by simpa only [zero_mul,zero_add,sub_zero] using hR)
  have hB := actual_smoothNormalized_angular_energy_limit f hf heven hd J hJ
  change Tendsto (fun t=>B t/t^2) (𝓝[>] 0)
    (𝓝 (∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))) at hB
  have h := hdiff.add hB
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [hp] with t ht
  field_simp [ht.ne']
  ring
#print axioms actual_smoothNormalized_angular_energy_eq
#print axioms actual_smoothNormalized_angular_energy_limit
#print axioms actual_smoothNormalized_energy_limit
end
end PowerDistance
