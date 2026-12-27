/- SPDX-License-Identifier: MIT -/
import ActualNormalizedRadialData
import ActualUnitBallRelativeVolume
import R78SharpGeometryWitness
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def unitRadialHalf (K : Set E) : Set E := (fun x:E => (2:ℝ)•x) ⁻¹' K

def unitRadialProfile (K : Set E) (u : E) : ℝ :=
  (starRayLength (unitRadialHalf K) u)^Module.finrank ℝ E /
    (unitBallProb : Measure E).real (unitRadialHalf K)

theorem unitRadialHalf_data (K:Set E) (hK:IsClosed K) (h0 : 0∈K)
    (hstar : StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    (hd:0<Module.finrank ℝ E) :
    IsClosed (unitRadialHalf K) ∧ 0∈unitRadialHalf K ∧
    StarConvex ℝ 0 (unitRadialHalf K) ∧ unitRadialHalf K⊆closedBall (0:E) 1 ∧
    (volume:Measure E) (unitRadialHalf K)≠0 ∧
    (unitBallProb:Measure E) (unitRadialHalf K)=unitBallProb (closedBall (0:E) (1/2)) ∧
    (unitBallProb:Measure E).real (unitRadialHalf K)=(1/2:ℝ)^Module.finrank ℝ E := by
  let B := closedBall (0:E) 1
  let B₀ := closedBall (0:E) (1/2)
  let f : E→E := fun x=> (2:ℝ)•x
  let L := unitRadialHalf K
  have hf : Continuous f := continuous_const.smul continuous_id
  have hL : IsClosed L := hK.preimage hf
  have hL0 : 0∈L := by simpa [L,unitRadialHalf] using h0
  have hLs : StarConvex ℝ 0 L := by
    unfold L unitRadialHalf
    apply StarConvex.preimage_smul
    simpa only [smul_zero] using hstar
  have hLsub : L⊆closedBall (0:E) 1 := by
    intro x hx
    have hx' := hsub (show (2:ℝ)•x∈K from hx)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hx'
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hLB : f ⁻¹' B=B₀ := by
    have := affinity_preimage_closedBall (0:E) 2 (1/2) (by norm_num)
    simpa only [zero_add,show (2:ℝ)*(1/2)=1 by norm_num] using this
  let J := ENNReal.ofReal (((2:ℝ)^Module.finrank ℝ E)⁻¹)
  have hJ : J≠0 := ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by norm_num) _)) |>.ne'
  have hLV : (volume:Measure E) L=J*(volume:Measure E) K := by
    simpa only [zero_add,L,unitRadialHalf] using volume_affinity_preimage K hK.measurableSet (0:E) 2 (by norm_num)
  have hBV : (volume:Measure E) B₀=J*(volume:Measure E) B := by
    rw [←hLB]
    simpa only [zero_add] using volume_affinity_preimage B measurableSet_closedBall (0:E) 2 (by norm_num)
  have hV : (volume:Measure E) B≠0 := (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLV0 : (volume:Measure E) L≠0 := by rw [hLV,hv]; exact mul_ne_zero hJ hV
  have hBsub : B₀⊆closedBall (0:E) 1 := closedBall_subset_closedBall (by norm_num)
  have hηL := unitBallProb_apply_eq_relative_volume L hL.measurableSet hLsub
  have hηB := unitBallProb_apply_eq_relative_volume B₀ measurableSet_closedBall hBsub
  have hηeq : (unitBallProb:Measure E) L=unitBallProb B₀ := by rw [hηL,hηB,hLV,hBV,hv]
  have hReal := (congrArg ENNReal.toReal hηeq).trans
    (unitBallProb_smallBall_real (E:=E) (show (0:ℝ)≤1/2 by norm_num) (by norm_num) hd)
  exact ⟨hL,hL0,hLs,hLsub,hLV0,hηeq,hReal⟩

theorem actual_unitRadialProfile_data (K:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1)) (hd:0<Module.finrank ℝ E) :
    let σ : Measure E := ballDirectionProb
    let g := unitRadialProfile K
    let d := Module.finrank ℝ E
    Measurable g ∧ (∀ u,0≤g u) ∧
    Integrable g σ ∧ Integrable (fun u=>(g u)^(1+2/(d:ℝ))) σ ∧
    Integrable (fun u=>(g u-1)^2) σ ∧ (∫ u,g u ∂σ)=1 ∧
    geometryMismatch K=(∫ u,|g u-1| ∂σ)/2 ∧
    geometryQuadraticRadialDefect K=((d:ℝ)/((d:ℝ)+2))*((∫ u,(g u)^(1+2/(d:ℝ)) ∂σ)-1) := by
  dsimp only
  let L:=unitRadialHalf K
  let v := (unitBallProb:Measure E).real L
  let d:=Module.finrank ℝ E
  let a := √(v^(2/(d:ℝ)))
  obtain ⟨hL,hL0,hLs,hLsub,hLvol,hLeq,hLv⟩ := unitRadialHalf_data K hK h0 hstar hsub hv hd
  obtain ⟨ha,ha1,had,_,_,hg,hgp,hSq,hmean,hδ,hG⟩ :=
    actual_unitNormalized_starRadialData L hL hL0 hLs hLsub hd hLvol
  have haHalf : a=1/2 := by
    apply (pow_left_inj₀ ha.le (by norm_num : (0:ℝ)≤1/2) hd.ne').1
    exact had.trans hLv
  have hNorm : (fun x:E=>a•x) ⁻¹' L=K := by
    rw [haHalf]
    ext x
    change (2:ℝ)•((1/2:ℝ)•x)∈K ↔ x∈K
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  change geometryMismatch ((fun x:E=>a•x) ⁻¹' L)=_ at hδ
  rw [hNorm] at hδ
  change geometryQuadraticRadialDefect ((fun x:E=>a•x) ⁻¹' L)=_ at hG
  rw [hNorm] at hG
  refine ⟨(measurable_starRayLength L hL hL0 hLs).pow_const d |>.div_const _,?_,hg,hgp,hSq,hmean,hδ,hG⟩
  intro u
  apply div_nonneg (pow_nonneg (starRayLength_mem L hL hL0 u).1.1 _)
  exact ENNReal.toReal_nonneg

theorem actual_unitRadialProfile_shell_closeness
    (hd:0<Module.finrank ℝ E) {η:ℝ} (hη:0<η) :
    ∃ h>0, h≤1 ∧ ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      ∀ᵐ u:E ∂(ballDirectionProb:Measure E), |unitRadialProfile K u-1|<η := by
  obtain ⟨h₀,hh₀,hShell⟩ := starRadial_closeness_of_shell (E:=E)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num) hd hη
  let h:=min 1 h₀
  refine ⟨h,lt_min zero_lt_one hh₀,min_le_left _ _,?_⟩
  intro K hK h0 hstar hv hIn hOut
  have hh1 : h≤1 := min_le_left _ _
  have hh0 : h≤h₀ := min_le_right _ _
  have hsub : K⊆closedBall (0:E) 2 := hOut.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨hL,hL0,hLs,hLsub,hLvol,hLeq,hLv⟩ := unitRadialHalf_data K hK h0 hstar hsub hv hd
  have hLIn : closedBall (0:E) (1/2-h₀)⊆unitRadialHalf K := by
    intro x hx
    change (2:ℝ)•x∈K
    apply hIn
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [mem_closedBall,dist_zero_right] at hx
    linarith
  have hLOut : unitRadialHalf K⊆closedBall (0:E) (1/2+h₀) := by
    intro x hx
    have hx' := hOut (show (2:ℝ)•x∈K from hx)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hx'
    rw [mem_closedBall,dist_zero_right]
    linarith
  filter_upwards [hShell (unitRadialHalf K) hL hL0 hLs hLIn hLOut] with u hu
  simpa only [unitRadialProfile,hLv] using hu

#print axioms unitRadialHalf_data
#print axioms actual_unitRadialProfile_data
#print axioms actual_unitRadialProfile_shell_closeness
end
end PowerDistance
