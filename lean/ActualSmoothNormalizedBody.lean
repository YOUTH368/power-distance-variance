/- SPDX-License-Identifier: MIT -/
import ActualSmoothRadialBridge
import ActualNormalizedRadialData
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All actual geometric data of the volume-normalized smooth perturbation.
The normalized directional power density is the true maximal radius power
relative to its mean, not a merely proposed model. -/
theorem actual_smoothNormalized_radialData
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) : ∃ ε>0, ∀ t:ℝ, 0≤t → t≤ε →
      let L := smoothPerturbationHalfBody f t
      let μ:Measure E := unitBallProb
      let σ:Measure E := ballDirectionProb
      let d := Module.finrank ℝ E
      let v := μ.real L
      let a := √(v^(2/(d:ℝ)))
      let N := (fun x:E=>a•x) ⁻¹' L
      let r := smoothPerturbationRadius f t
      let g := fun u:E=>(r u/2)^d/v
      0<a ∧ a≤1 ∧ a^d=v ∧ IsCompact N ∧ Convex ℝ N ∧
      (∀ x∈N,-x∈N) ∧ (volume:Measure E) N=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume N)=0 ∧
      Measurable r ∧ v=(∫ u,(r u/2)^d ∂σ) ∧
      Integrable g σ ∧ Integrable (fun u=>(g u)^(1+2/(d:ℝ))) σ ∧
      Integrable (fun u=>(g u-1)^2) σ ∧ (∫ u,g u ∂σ)=1 ∧
      geometryMismatch N=(∫ u,|g u-1| ∂σ)/2 ∧
      ((∫ x:E,‖x‖^2 ∂normalizedVolume N)-(∫ x:E,‖x‖^2 ∂μ))=
        ((d:ℝ)/((d:ℝ)+2))*((∫ u,(g u)^(1+2/(d:ℝ)) ∂σ)-1) := by
  obtain ⟨ε1,hε1,hD⟩ := smoothPerturbationHalfBody_volume_moment f hf heven hd
  obtain ⟨ε2,hε2,M,hM,hK⟩ := smoothPerturbationBody_actual f hf heven
  let ε := min ε1 ε2
  refine ⟨ε,lt_min hε1 hε2,?_⟩
  intro t ht hte
  dsimp only
  let L := smoothPerturbationHalfBody f t
  let K := smoothPerturbationBody f t
  let μ:Measure E := unitBallProb
  let σ:Measure E := ballDirectionProb
  let d := Module.finrank ℝ E
  let v := μ.real L
  let a := √(v^(2/(d:ℝ)))
  let N := (fun x:E=>a•x) ⁻¹' L
  let r := smoothPerturbationRadius f t
  let g := fun u:E=>(r u/2)^d/v
  obtain ⟨hL,hLcv,hL0,hLsub,hLvol,hr,hv,_⟩ := hD t ht (hte.trans (min_le_left _ _))
  obtain ⟨_,_,hKsym,_,hIn,_⟩ := hK t ht (hte.trans (min_le_right _ _))
  have hK0 : (0:E)∈K := hIn (mem_closedBall_self (Real.sqrt_nonneg _))
  have hrq (u:E) : r u/2=starRayLength L u := by
    change smoothPerturbationRadius f t u/2=starRayLength (smoothPerturbationHalfBody f t) u
    rw [smoothPerturbationRadius_eq_twice_starRayLength f hf.continuous t hK0]; ring
  obtain ⟨ha,ha1,had,hN,hNvol,hg,hgp,hSq,hmean,hδ,hG⟩ :=
    actual_unitNormalized_starRadialData L hL hL0 (hLcv.starConvex hL0) hLsub hd hLvol
  have hNcv : Convex ℝ N := hLcv.smul_preimage a
  have hNsub : N⊆closedBall (0:E) a⁻¹ := by
    intro x hx
    have hh : a•x∈L := hx
    have h := hLsub hh
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
    rw [mem_closedBall,dist_zero_right,inv_eq_one_div,le_div_iff₀ ha,mul_comm]
    exact h
  have hNc : IsCompact N := (isCompact_closedBall _ _).of_isClosed_subset hN hNsub
  have hNsym : ∀ x∈N,-x∈N := by
    intro x hx
    change (2:ℝ)•(a•x)∈K at hx
    change (2:ℝ)•(a•(-x))∈K
    rw [smul_neg,smul_neg]
    exact hKsym _ hx
  have hcenter : (∫ x:E,x ∂normalizedVolume N)=0 := centrally_symmetric_centroid_zero N hN.measurableSet hNsym
  change Integrable (fun u:E=>(starRayLength L u)^d/v) σ at hg
  change Integrable (fun u:E=>((starRayLength L u)^d/v)^(1+2/(d:ℝ))) σ at hgp
  change Integrable (fun u:E=>((starRayLength L u)^d/v-1)^2) σ at hSq
  change (∫ u:E,(starRayLength L u)^d/v ∂σ)=1 at hmean
  change geometryMismatch N=(∫ u:E,|(starRayLength L u)^d/v-1| ∂σ)/2 at hδ
  change ((∫ x:E,‖x‖^2 ∂normalizedVolume N)-(∫ x:E,‖x‖^2 ∂μ))=
    ((d:ℝ)/((d:ℝ)+2))*((∫ u:E,((starRayLength L u)^d/v)^(1+2/(d:ℝ)) ∂σ)-1) at hG
  have hgeq : g=(fun u:E=>(starRayLength L u)^d/v) := funext fun u=>by dsimp only [g]; rw [hrq]
  change 0<a ∧ a≤1 ∧ a^d=v ∧ IsCompact N ∧ Convex ℝ N ∧
      (∀ x∈N,-x∈N) ∧ (volume:Measure E) N=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume N)=0 ∧ Measurable r ∧ v=(∫ u,(r u/2)^d ∂σ) ∧
      Integrable g σ ∧ Integrable (fun u=>(g u)^(1+2/(d:ℝ))) σ ∧
      Integrable (fun u=>(g u-1)^2) σ ∧ (∫ u,g u ∂σ)=1 ∧
      geometryMismatch N=(∫ u,|g u-1| ∂σ)/2 ∧
      ((∫ x:E,‖x‖^2 ∂normalizedVolume N)-(∫ x:E,‖x‖^2 ∂μ))=
        ((d:ℝ)/((d:ℝ)+2))*((∫ u,(g u)^(1+2/(d:ℝ)) ∂σ)-1)
  rw [hgeq]
  exact ⟨ha,ha1,had,hNc,hNcv,hNsym,hNvol,hcenter,hr,hv,hg,hgp,hSq,hmean,hδ,hG⟩

#print axioms actual_smoothNormalized_radialData
end PowerDistance
