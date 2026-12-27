/- SPDX-License-Identifier: MIT -/
import ActualRelativeVolumeMoment
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

/-- Geometric concentric inner/outer ball bounds imply uniform local
closeness of the actual normalized directional radial density. -/
theorem starRadial_closeness_of_shell
    {a : ℝ} (ha:0<a) (ha1:a≤1) (hd:0<Module.finrank ℝ E)
    {η:ℝ} (hη:0<η) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K)
      (_hstar:StarConvex ℝ 0 K)
      (_hIn:closedBall (0:E) (a-h)⊆K)
      (_hOut:K⊆closedBall (0:E) (a+h)),
      ∀ᵐ u:E ∂(ballDirectionProb:Measure E),
        |(starRayLength K u)^(Module.finrank ℝ E)/a^(Module.finrank ℝ E)-1|<η := by
  let n:=Module.finrank ℝ E
  let F:ℝ→ℝ:=fun r => r^n/a^n
  have hF : Continuous F := (continuous_id.pow n).div_const _
  have hFa : F a=1 := div_self (pow_ne_zero _ ha.ne')
  have ht := hF.continuousAt (x:=a)
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp ht η hη
  let h := min (δ/2) (a/2)
  have hh : 0<h := lt_min (by positivity) (by positivity)
  refine ⟨h,hh,?_⟩
  intro K hK h0 hstar hIn hOut
  have hha : h≤a/2 := min_le_right _ _
  have hhδ : h≤δ/2 := min_le_left _ _
  have ha0 : 0≤a-h := by linarith
  have h1 : a-h≤1 := by linarith
  filter_upwards [ballDirectionProb_norm_one (E:=E) hd] with u hu
  have hmem := starRayLength_mem K hK h0 u
  have hlow : a-h ≤ starRayLength K u := by
    apply (le_starRayLength_iff K hK h0 hstar u _ ha0 h1).2
    apply hIn
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ha0,hu,mul_one]
  have hhigh : starRayLength K u ≤ a+h := by
    have hm := hOut hmem.2
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hmem.1.1,hu,mul_one] at hm
  have hdist : dist (starRayLength K u) a<δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have h := hnear hdist
  change dist (F (starRayLength K u)) (F a)<η at h
  rw [hFa,Real.dist_eq] at h
  exact h

/-- Actual relative volume moment lower bound under geometric concentric
shell proximity to the matching ball. The normalized radial law,
integrability, mean, mismatch, and moment identity are all derived. -/
theorem actualRelativeVolumeMoment_shell_lower
    {a : ℝ} (ha:0<a) (ha1:a≤1) (hd:0<Module.finrank ℝ E)
    {ε : ℝ} (hε:0<ε) (hεd:ε≤1/(Module.finrank ℝ E:ℝ)) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hsub:K⊆closedBall (0:E) 1) (_hvol:(volume:Measure E) K≠0)
      (_hv:(unitBallProb:Measure E) K=unitBallProb (closedBall (0:E) a))
      (_hIn:closedBall (0:E) (a-h)⊆K) (_hOut:K⊆closedBall (0:E) (a+h)),
      (4/(Module.finrank ℝ E:ℝ)-4*ε)*
        ((unitBallProb:Measure E).real (K\closedBall (0:E) a)/
          unitBallProb.real (closedBall (0:E) a))^2 ≤
       (∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)) := by
  obtain ⟨η,hη,hBound⟩ := actualRelativeVolumeMoment_lower
    (E:=E) (Module.finrank ℝ E) hd hε hεd
  obtain ⟨h,hh,hShell⟩ := starRadial_closeness_of_shell ha ha1 hd hη
  refine ⟨h,hh,?_⟩
  intro K hK h0 hstar hsub hvol hv hIn hOut
  exact hBound K hK h0 hstar hsub rfl hvol ha ha1 hv
    (hShell K hK h0 hstar hIn hOut)

#print axioms starRadial_closeness_of_shell
#print axioms actualRelativeVolumeMoment_shell_lower
end
end PowerDistance
