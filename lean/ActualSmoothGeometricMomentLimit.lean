/- SPDX-License-Identifier: MIT -/
import ActualSmoothNormalizedShell
import RelativeVolumeProfileLimit
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def smoothNormalizedBody (f:E→ℝ) (t:ℝ) : Set E :=
  let L := smoothPerturbationHalfBody f t
  let a := √(((unitBallProb:Measure E).real L)^(2/(Module.finrank ℝ E:ℝ)))
  (fun x:E=>a•x) ⁻¹' L

def smoothNormalizedProfileLimit (f:E→ℝ) (u:E) : ℝ :=
  -((Module.finrank ℝ E:ℝ)/2)*(f u-∫ z,f z∂(ballDirectionProb:Measure E))

/-- Actual normalized smooth geometry has the exact mismatch and quadratic
moment limits supplied by its first-order directional density. This theorem
instantiates the separately proved generic scalar second-order limit;
no geometric moments or integrability are assumed. -/
theorem actual_smoothNormalized_moment_mismatch_limit
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) :
    let σ:Measure E := ballDirectionProb
    let F := smoothNormalizedProfileLimit f
    Tendsto (fun t:ℝ=>geometryMismatch (smoothNormalizedBody f t)/t) (𝓝[>] 0)
      (𝓝 ((∫ u,|F u|∂σ)/2)) ∧
    Tendsto (fun t:ℝ=>((∫ x:E,‖x‖^2 ∂normalizedVolume (smoothNormalizedBody f t))-
      (∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)))/t^2) (𝓝[>] 0)
      (𝓝 ((∫ u,(F u)^2∂σ)/(Module.finrank ℝ E:ℝ))) := by
  dsimp only
  let σ:Measure E := ballDirectionProb
  let F := smoothNormalizedProfileLimit f
  let d := Module.finrank ℝ E
  let g := smoothNormalizedProfile f
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hpos : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M := max D 0
  have hM : 0≤ M := le_max_right _ _
  have hfBd : ∀ᵐ u:E ∂σ, |f u|≤ M := by
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    have hm : u∈closedBall (0:E) 1 := by simp [mem_closedBall,dist_zero_right,hu]
    simpa only [Real.norm_eq_abs] using (hD u hm).trans (le_max_left _ _)
  have hfI : Integrable f σ := by
    apply Integrable.of_bound hf.continuous.aestronglyMeasurable M
    simpa only [Real.norm_eq_abs] using hfBd
  have hmeanB : |∫ u,f u∂σ|≤ M := by
    have h := integral_mono_ae hfI.abs (integrable_const M) hfBd
    rw [integral_const,probReal_univ,one_smul] at h
    exact (abs_integral_le_integral_abs (μ:=σ) (f:=f)).trans h
  let C := ((d:ℝ)/2)*(2*M)
  have hC : 0≤ C := by unfold C; positivity
  have hFB : ∀ᵐ u:E∂σ, |F u|≤ C := by
    filter_upwards [hfBd] with u hu
    have hcent : |f u-∫ z,f z∂σ|≤ 2*M := (abs_sub _ _).trans (by linarith only [hu,hmeanB])
    unfold F smoothNormalizedProfileLimit C
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤(Module.finrank ℝ E:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left hcent (by positivity)
  have hFI : Integrable F σ := (hfI.sub (integrable_const _)).const_mul _
  have hFI2 : Integrable (fun u=>(F u)^2) σ := by
    apply Integrable.of_bound ((hFI.aestronglyMeasurable.pow 2)) (C^2)
    filter_upwards [hFB] with u hu
    change ‖(F u)^2‖≤C^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (F u)]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  obtain ⟨δ,hδ,hData⟩ := actual_smoothNormalized_radialData f hf heven hd
  have hsmall : ∀ᶠ t:ℝ in 𝓝[>] 0,t<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hgi : ∀ᶠ t:ℝ in 𝓝[>] 0, Integrable (g t) σ ∧
      Integrable (fun u=>(g t u)^(1+2/(d:ℝ))) σ ∧
      Integrable (fun u=>(g t u-1)^2) σ ∧ (∫ u,g t u∂σ)=1 := by
    filter_upwards [hpos,hsmall] with t ht hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hg,hgp,hSq,hmean,_,_⟩ := hData t ht.le hs.le
    exact ⟨hg,hgp,hSq,hmean⟩
  have hconv : ∀ e>0,∀ᶠ t:ℝ in 𝓝[>] 0,∀ᵐ u:E ∂σ, |(g t u-1)/t-F u|≤ e := by
    intro e he
    obtain ⟨ε,hε,h⟩ := smoothNormalizedProfile_uniform_first_order f hf heven hd he
    filter_upwards [hpos,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with t ht hs
    filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
    have h' := (h t ht hs u hu).le
    unfold g F smoothNormalizedProfileLimit
    rw [neg_mul,sub_neg_eq_add]
    exact h'
  obtain ⟨hδlim,hGlim⟩ := relativeVolume_radialProfile_limit σ (d:ℝ) hd' (fun t:ℝ=>t) g F
    (show Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    hpos hC hFB hFI hFI2 hgi hconv
  refine ⟨?_,?_⟩
  · apply hδlim.congr'
    filter_upwards [hpos,hsmall] with t ht hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hδ,_⟩ := hData t ht.le hs.le
    congr 1
    exact hδ.symm
  · apply hGlim.congr'
    filter_upwards [hpos,hsmall] with t ht hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hG⟩ := hData t ht.le hs.le
    congr 1
    exact hG.symm

#print axioms actual_smoothNormalized_moment_mismatch_limit
end PowerDistance
