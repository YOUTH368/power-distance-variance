/- SPDX-License-Identifier: MIT -/
import SmoothPerturbationRadial
import StarRadialVolumeMoment
import BoundedClosedStarPowerVariance
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def smoothPerturbationHalfBody (f:E→ℝ) (t:ℝ) : Set E :=
  (fun x:E=>(2:ℝ)•x) ⁻¹' smoothPerturbationBody f t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The genuine radius-two perturbation radial coordinate is exactly twice
the historical radius-one star cutoff on the halved actual body. -/
theorem smoothPerturbationRadius_eq_twice_starRayLength
    (f:E→ℝ) (hf:Continuous f) (t:ℝ) (h0:(0:E)∈smoothPerturbationBody f t)
    (u:E) : smoothPerturbationRadius f t u=2*starRayLength (smoothPerturbationHalfBody f t) u := by
  let K := smoothPerturbationBody f t
  let L := smoothPerturbationHalfBody f t
  let S := Icc (0:ℝ) 2 ∩ {s:ℝ | s•u∈K}
  let r := smoothPerturbationRadius f t u
  let q := starRayLength L u
  have hK : IsClosed K := by
    unfold K smoothPerturbationBody
    exact isClosed_closedBall.inter (isClosed_le (continuous_norm.pow 2 |>.add (continuous_const.mul hf)) continuous_const)
  have hL : IsClosed L := hK.preimage (continuous_const.smul continuous_id)
  have hL0 : (0:E)∈L := by show (2:ℝ)•(0:E)∈K; simpa only [smul_zero] using h0
  have hSc : IsCompact S := isCompact_Icc.inter_right (hK.preimage (continuous_id.smul continuous_const))
  have hr : r∈S := hSc.sSup_mem ⟨0,⟨⟨le_rfl,by norm_num⟩,by simpa using h0⟩⟩
  have hq := starRayLength_mem L hL hL0 u
  have hrq : r/2≤q := by
    apply le_csSup ⟨1,fun s hs=>hs.1.2⟩
    refine ⟨⟨by linarith [hr.1.1],by linarith [hr.1.2]⟩,?_⟩
    change (2:ℝ)•((r/2)•u)∈K
    rw [smul_smul,show 2*(r/2)=r by ring]
    exact hr.2
  have hqr : 2*q≤r := by
    apply le_csSup ⟨2,fun s hs=>hs.1.2⟩
    refine ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,?_⟩
    have hqmem := hq.2
    change (2:ℝ)•(q•u)∈K at hqmem
    rwa [smul_smul] at hqmem
  change r=2*q
  linarith

/-- The actual halved perturbation has exactly the existing star body law.
This packages all volume and quadratic-moment integration hypotheses from
its genuine compact convex geometry; the radial profile is measurable. -/
theorem smoothPerturbationHalfBody_volume_moment
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hd:0<Module.finrank ℝ E) :
    ∃ ε>0, ∀ t:ℝ, 0≤t → t≤ε →
      let K := smoothPerturbationBody f t
      let L := smoothPerturbationHalfBody f t
      let μ := (unitBallProb : Measure E)
      let σ := μ.map rayDirection
      let r := smoothPerturbationRadius f t
      let d := Module.finrank ℝ E
      IsClosed L ∧ Convex ℝ L ∧ 0∈L ∧ L⊆closedBall (0:E) 1 ∧
      (volume:Measure E) L≠0 ∧ Measurable r ∧
      μ.real L = (∫ u,(r u/2)^d ∂σ) ∧
      (∫ x:E,‖x‖^2 ∂normalizedVolume K) = 4*
        ((∫ u,(r u/2)^(d+2) ∂σ)/μ.real L)*(∫ x:E,‖x‖^2 ∂μ) := by
  obtain ⟨ε,hε,M,hM,hKdata⟩ := smoothPerturbationBody_actual f hf heven
  refine ⟨ε,hε,?_⟩
  intro t ht hte
  dsimp only
  let K := smoothPerturbationBody f t
  let L := smoothPerturbationHalfBody f t
  let μ := (unitBallProb : Measure E)
  let σ := μ.map rayDirection
  let r := smoothPerturbationRadius f t
  let q := starRayLength L
  let d := Module.finrank ℝ E
  obtain ⟨hc,hcv,_,hPos,hIn,hOut⟩ := hKdata t ht hte
  have hL : IsClosed L := hc.isClosed.preimage (continuous_const.smul continuous_id)
  have hLconv : Convex ℝ L := hcv.smul_preimage (2:ℝ)
  have hK0 : (0:E)∈K := hIn (mem_closedBall_self (Real.sqrt_nonneg _))
  have hL0 : (0:E)∈L := by show (2:ℝ)•(0:E)∈K; simpa only [smul_zero] using hK0
  have hLsub : L⊆closedBall (0:E) 1 := by
    intro x hx
    have hh := hx
    change (2:ℝ)•x∈K at hh
    have hbound := hh.1
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ))] at hbound
    exact mem_closedBall.2 (by rw [dist_zero_right]; linarith)
  have hLvol : (volume:Measure E) L≠0 := by
    have hin : closedBall (0:E) (√(1-t*M)/2)⊆L := by
      intro x hx
      change (2:ℝ)•x∈K
      apply hIn
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ))]
      rw [mem_closedBall,dist_zero_right] at hx
      linarith
    have hp : 0<√(1-t*M)/2 := div_pos (Real.sqrt_pos.2 hPos) (by norm_num)
    exact (ne_of_gt ((measure_closedBall_pos volume (0:E) hp).trans_le (measure_mono hin)))
  have hq : Measurable q := measurable_starRayLength L hL hL0 (hLconv.starConvex hL0)
  have hEq (u:E) : r u=2*q u := smoothPerturbationRadius_eq_twice_starRayLength f hf.continuous t hK0 u
  have hr : Measurable r := by
    have he : r=(fun u=>2*q u) := funext hEq
    rw [he]
    exact measurable_const.mul hq
  obtain ⟨hvol,hmom⟩ := starRadial_volume_moment L hL hL0 (hLconv.starConvex hL0) hLsub hd hLvol
  have hdiv (u:E) : r u/2=q u := by rw [hEq]; ring
  have hV : μ.real L=∫ u,(r u/2)^d ∂σ := by simpa only [hdiv] using hvol
  have hmap : (normalizedVolume L).map (fun x:E=>(2:ℝ)•x)=normalizedVolume K := by
    simpa only [zero_add,L,smoothPerturbationHalfBody,K] using normalizedVolume_map_affinity K hc.isClosed.measurableSet (0:E) 2 (by norm_num)
  have hscale : (∫ x:E,‖x‖^2 ∂normalizedVolume K)=4*(∫ x:E,‖x‖^2 ∂normalizedVolume L) := by
    rw [←hmap,secondMoment_map_dilation _ (by norm_num : (0:ℝ)<2)]
    norm_num
  refine ⟨hL,hLconv,hL0,hLsub,hLvol,hr,hV,?_⟩
  change (∫ x:E,‖x‖^2 ∂normalizedVolume K)=4*((∫ u,(r u/2)^(d+2) ∂σ)/μ.real L)*(∫ x:E,‖x‖^2 ∂μ)
  rw [hscale,hmom]
  simp only [hdiv]
  ring

#print axioms smoothPerturbationRadius_eq_twice_starRayLength
#print axioms smoothPerturbationHalfBody_volume_moment
end PowerDistance
