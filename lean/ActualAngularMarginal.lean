/- SPDX-License-Identifier: MIT -/
import StarRadialMismatch
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Metric Filter ConvexDistancePolar
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual angular marginal of restricted unit-ball volume: integration
over each ray gives its d-th radial power as the angular density. -/
theorem starBody_restrict_direction_map (K:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 1)
    (hd:0<Module.finrank ℝ E) :
    ((unitBallProb:Measure E).restrict K).map rayDirection =
      (ballDirectionProb:Measure E).withDensity (fun u=>ENNReal.ofReal ((starRayLength K u)^Module.finrank ℝ E)) := by
  let μ : Measure E := unitBallProb
  let σ : Measure E := ballDirectionProb
  let ν := μ.map (fun x:E=>‖x‖)
  let ρ := starRayLength K
  let n := Module.finrank ℝ E
  let c := ((volume:Measure E) (closedBall (0:E) 1))⁻¹
  let w := fun u:E=>ENNReal.ofReal ((ρ u)^n)
  have hμ : μ=(c • (volume:Measure E)).restrict (closedBall (0:E) 1) := by
    dsimp only [μ,c,unitBallProb]
    rw [Measure.restrict_smul]
  have hz : μ {0}=0 := unitBallProb_zero_singleton hd
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hw : Measurable w := (hρ.pow_const n).ennreal_ofReal
  let T := fun x:E=>(rayDirection x,‖x‖)
  have hT : Measurable T := measurable_rayDirection.prodMk continuous_norm.measurable
  have hmap : μ.map T=σ.prod ν := unitBall_direction_radius_map_prod c μ hμ hz
  have hCDF (u:E) : ν (Iic (ρ u))=w u := by
    have hm := unitBall_radius_cdf c μ hμ hz hd (ρ u)
    have h0u : 0≤ρ u := (starRayLength_mem K hK h0 u).1.1
    have h1u : ρ u≤1 := (starRayLength_mem K hK h0 u).1.2
    simpa only [ν,w,n,min_eq_right h1u,max_eq_right h0u] using hm
  change (μ.restrict K).map rayDirection = σ.withDensity w
  ext S hS
  rw [Measure.map_apply measurable_rayDirection hS,Measure.restrict_apply (measurable_rayDirection hS),
    withDensity_apply _ hS]
  let D : Set (E×ℝ) := {z | z.1∈S ∧ z.2≤ρ z.1}
  have hD : MeasurableSet D := (measurable_fst hS).inter (measurableSet_le measurable_snd (hρ.comp measurable_fst))
  have hpre : T ⁻¹' D = rayDirection ⁻¹' S ∩ K := by
    rw [starRayLength_cutoff K hK h0 hstar hsub]
    rfl
  rw [←hpre,←Measure.map_apply hT hD,hmap,Measure.prod_apply hD]
  rw [←lintegral_indicator hS]
  apply lintegral_congr
  intro u
  by_cases hu : u∈S
  · have h : Prod.mk u ⁻¹' D=Iic (ρ u) := by ext r; simp [D,hu]
    rw [h,hCDF,Set.indicator_of_mem hu]
  · have h : Prod.mk u ⁻¹' D=∅ := by ext r; simp [D,hu]
    rw [h,measure_empty,Set.indicator_of_notMem hu]

/-- Actual angular marginal of the normalized star body, as mean-one
density on the canonical angular probability. -/
theorem starBody_normalized_direction_map (K:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 1)
    (hd:0<Module.finrank ℝ E) (hvol:(volume:Measure E) K≠0) :
    let μ : Measure E:=unitBallProb
    let g:=fun u:E=>(starRayLength K u)^Module.finrank ℝ E/μ.real K
    (normalizedVolume K).map rayDirection =
      (ballDirectionProb:Measure E).withDensity (fun u=>ENNReal.ofReal (g u)) := by
  dsimp only
  let μ : Measure E:=unitBallProb
  let σ : Measure E:=ballDirectionProb
  let w := fun u:E=>ENNReal.ofReal ((starRayLength K u)^Module.finrank ℝ E)
  have hw : Measurable w := ((measurable_starRayLength K hK h0 hstar).pow_const _).ennreal_ofReal
  obtain ⟨hμK,hαK⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  change μ K≠0 at hμK
  change (μ K)⁻¹ • μ.restrict K=normalizedVolume K at hαK
  have hmap := starBody_restrict_direction_map K hK h0 hstar hsub hd
  change (μ.restrict K).map rayDirection=σ.withDensity w at hmap
  rw [←hαK,Measure.map_smul,hmap,←withDensity_smul _ hw]
  congr 1
  funext u
  have h0u : 0≤starRayLength K u := (starRayLength_mem K hK h0 u).1.1
  have hK0 : 0<μ.real K := ENNReal.toReal_pos hμK (measure_ne_top _ _)
  change (μ K)⁻¹ * ENNReal.ofReal ((starRayLength K u)^Module.finrank ℝ E) =
    ENNReal.ofReal ((starRayLength K u)^Module.finrank ℝ E/μ.real K)
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hK0.le),ENNReal.ofReal_inv_of_pos hK0]
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Positive dilation leaves the angular marginal of uniform volume
unchanged. The geometry is explicit through the dilation preimage. -/
theorem normalizedVolume_direction_dilation (N:Set E) (hN:MeasurableSet N)
    (r:ℝ) (hr:0<r) :
    (normalizedVolume ((fun x:E=>r•x) ⁻¹' N)).map rayDirection =
      (normalizedVolume N).map rayDirection := by
  have hmap : (normalizedVolume ((fun x:E=>r•x) ⁻¹' N)).map (fun x:E=>r•x) = normalizedVolume N := by
    simpa only [zero_add] using normalizedVolume_map_affinity N hN (0:E) r hr
  rw [←hmap,Measure.map_map measurable_rayDirection (by fun_prop : Measurable (fun x:E=>r•x))]
  congr 1
  funext x
  exact (rayDirection_pos_smul x r hr).symm

/-- In particular the actual volume-normalized dilation has the radial
density of the original unit-contained body, divided by its relative volume. -/
theorem normalizedDilation_direction_density
    (K N:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 1)
    (hd:0<Module.finrank ℝ E) (hvol:(volume:Measure E) K≠0)
    (hN:MeasurableSet N) (r:ℝ) (hr:0<r)
    (hpre:K=(fun x:E=>r•x) ⁻¹' N) :
    (normalizedVolume N).map rayDirection =
      (ballDirectionProb:Measure E).withDensity (fun u=>ENNReal.ofReal
        ((starRayLength K u)^Module.finrank ℝ E/(unitBallProb:Measure E).real K)) := by
  rw [←normalizedVolume_direction_dilation N hN r hr,←hpre]
  exact starBody_normalized_direction_map K hK h0 hstar hsub hd hvol

#print axioms starBody_restrict_direction_map
#print axioms starBody_normalized_direction_map
#print axioms normalizedVolume_direction_dilation
#print axioms normalizedDilation_direction_density
end
end PowerDistance
