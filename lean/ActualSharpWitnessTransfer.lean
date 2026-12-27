/- SPDX-License-Identifier: MIT -/
import ActualShiftedLocalExpansion
set_option warningAsError true
set_option maxHeartbeats 600000
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The full signed correction, including the high product kernel, is
uniformly bounded in absolute value by a constant times squared normalized
symmetric mismatch (one side of the equal-volume discrepancy). -/
theorem actualShiftedMixedCorrection_uniform_bound
    {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ C ≥ 0, ∀ K : Set E, MeasurableSet K →
      K ⊆ closedBall (0:E) 2 →
      (volume : Measure E) K = volume (closedBall (0:E) 1) →
      |shiftedMixedEnergyCorrection (normalizedVolume K) a b s t|  ≤ 
        C*((volume : Measure E).real (K\closedBall (0:E) 1)/
          (volume : Measure E).real (closedBall (0:E) 1))^2 := by
  let β : Measure E := unitBallProb
  let F := shiftedBallObservable a s
  let H := shiftedBallObservable b t
  let M := pairObservableMoment β F
  let N := pairObservableMoment β H
  have hFc : Continuous F := shiftedBallObservable_continuous a hs
  have hHc : Continuous H := shiftedBallObservable_continuous b ht
  obtain ⟨CF,hCF,hEF⟩ := actualUnitBallEnergy_uniform_bound (E:=E) F hFc
  obtain ⟨CH,hCH,hEH⟩ := actualUnitBallEnergy_uniform_bound (E:=E) H hHc
  obtain ⟨CP,hCP,hEP⟩ := actualUnitBallEnergy_uniform_bound (E:=E) (fun d=>F d*H d) (hFc.mul hHc)
  let C := 4*CP+|N| *(4*CF)+|M| *(4*CH)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro K hK hsub hv
  let α := normalizedVolume K
  let δ := (volume : Measure E).real (K\closedBall (0:E) 1)/
          (volume : Measure E).real (closedBall (0:E) 1)
  have hF := hEF K hK hsub hv
  have hH := hEH K hK hsub hv
  have hP := hEP K hK hsub hv
  change |pairObservableEnergy α β F| ≤ 4*CF*δ^2 at hF
  change |pairObservableEnergy α β H| ≤ 4*CH*δ^2 at hH
  change |pairObservableEnergy α β (fun d=>F d*H d)| ≤ 4*CP*δ^2 at hP
  change |pairObservableEnergy α β (fun d=>F d*H d)-N*pairObservableEnergy α β F-M*pairObservableEnergy α β H| ≤ C*δ^2
  calc
    _  ≤  |pairObservableEnergy α β (fun d=>F d*H d)-N*pairObservableEnergy α β F| +
          |M*pairObservableEnergy α β H| := abs_sub _ _
    _  ≤  |pairObservableEnergy α β (fun d=>F d*H d)| +|N*pairObservableEnergy α β F| +
          |M*pairObservableEnergy α β H| := add_le_add_left (abs_sub _ _) _
    _  ≤  4*CP*δ^2+|N| *(4*CF*δ^2)+|M| *(4*CH*δ^2) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add hP (mul_le_mul_of_nonneg_left hF (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
    _ = C*δ^2 := by dsimp [C]; ring

/-- Numeric filter transfer with a genuine positive denominator. No
geometric or analytic assumption other than stated error and limits. -/
theorem sharpWitness_quotient_transfer {ι : Type*} {l : Filter ι}
    {D G E' w : ι→ℝ} {k c : ℝ}
    (hw : ∀ᶠ i in l, 0  <  w i)
    (hG : Tendsto (fun i=>G i/w i) l (𝓝 c))
    (hE : Tendsto (fun i=>E' i/w i) l (𝓝 0))
    (hR : ∀ ε>0, ∀ᶠ i in l, |D i-(k*G i+E' i)| ≤ ε*G i) :
    Tendsto (fun i=>D i/w i) l (𝓝 (k*c)) := by
  have hGUpper : ∀ᶠ i in l, G i/w i  <  |c| +1 :=
    hG.eventually (gt_mem_nhds (by linarith [le_abs_self c]))
  have hR0 : Tendsto (fun i=>(D i-(k*G i+E' i))/w i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε/(2*(|c| +1))
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hw,hGUpper,hR η hη] with i hwi hGi hRi
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hwi]
    have hh := div_le_div_of_nonneg_right hRi hwi.le
    have hh' : η*(G i/w i)  <  η*(|c| +1) := mul_lt_mul_of_pos_left hGi hη
    have he : η*(|c| +1)=ε/2 := by dsimp [η]; field_simp
    rw [mul_div_assoc] at hh
    linarith only [hh,hh',he,hε]
  -- separate constant multiple limit and use eventual algebraic equality
  have hrhs : Tendsto (fun i=>k*(G i/w i)+E' i/w i+(D i-(k*G i+E' i))/w i) l (𝓝 (k*c)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.mul hG).add hE).add hR0
  apply hrhs.congr'
  filter_upwards [hw] with i hi
  field_simp [hi.ne']
  ring

/-- Actual sequence/filter transfer for equal-volume thin-shell witnesses:
the covariance quotient converges to the boundary coefficient times the
moment-gap quotient when the squared mismatch is of lower order. -/
theorem actualShifted_covariance_sharpWitness_transfer {ι : Type*} {l : Filter ι}
    (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {a b s t : ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hs1 : 1/2 ≤ s) (hs2:s ≤ 1)
    (ht1 : 1/2 ≤ t) (ht2:t ≤ 1)
    (K : ι→Set E) (h w : ι→ℝ)
    (hh : Tendsto h l (𝓝 0)) (hw : ∀ᶠ i in l, 0 < w i)
    (hgeom : ∀ᶠ i in l, IsClosed (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      closedBall (0:E) (1-h i)⊆K i ∧ K i⊆closedBall (0:E) (1+h i))
    {c:ℝ}
    (hG : Tendsto (fun i=>((∫ x:E, ‖x‖^2 ∂normalizedVolume (K i))-
      (∫ x:E, ‖x‖^2 ∂(unitBallProb:Measure E)))/w i) l (𝓝 c))
    (hδ : Tendsto (fun i=>((volume:Measure E).real (K i\closedBall (0:E) 1)/
      (volume:Measure E).real (closedBall (0:E) 1))^2/w i) l (𝓝 0)) :
    Tendsto (fun i=>(pairObservableCovariance (normalizedVolume (K i))
      (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E)
      (shiftedBallObservable a s) (shiftedBallObservable b t))/w i) l
      (𝓝 (shiftedMixedLocalFactor e a b s t*c)) := by
  let β : Measure E := unitBallProb
  let F := shiftedBallObservable a s
  let H := shiftedBallObservable b t
  let D := fun i=>pairObservableCovariance (normalizedVolume (K i)) F H-pairObservableCovariance β F H
  let G := fun i=> (∫ x:E, ‖x‖^2 ∂normalizedVolume (K i))-(∫ x:E, ‖x‖^2 ∂β)
  let E' := fun i=>shiftedMixedEnergyCorrection (normalizedVolume (K i)) a b s t
  let δ := fun i=>(volume:Measure E).real (K i\closedBall (0:E) 1)/
      (volume:Measure E).real (closedBall (0:E) 1)
  let k := shiftedMixedLocalFactor e a b s t
  obtain ⟨C,hC,hbound⟩ := actualShiftedMixedCorrection_uniform_bound (E:=E) (a:=a) (b:=b)
    (show 0 < s by linarith) (show 0 < t by linarith)
  have hE : Tendsto (fun i=>E' i/w i) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hbd : ∀ᶠ i in l, |E' i/w i| ≤ C*(δ i^2/w i) := by
      filter_upwards [hgeom,hw,hh.eventually (gt_mem_nhds zero_lt_one)] with i hi hwi hhi
      have hsub := hi.2.2.2.trans (closedBall_subset_closedBall (by linarith : 1+h i ≤ 2))
      have he := hbound (K i) hi.1.measurableSet hsub hi.2.1
      rw [abs_div,abs_of_pos hwi,←mul_div_assoc]
      exact div_le_div_of_nonneg_right he hwi.le
    have hc : Tendsto (fun _ : ι => C) l (𝓝 C) := tendsto_const_nhds
    have hlim : Tendsto (fun i=>C*(δ i^2/w i)) l (𝓝 0) := by
      simpa only [mul_zero] using hc.mul hδ
    exact squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) hbd hlim
  change Tendsto (fun i=>D i/w i) l (𝓝 (k*c))
  refine sharpWitness_quotient_transfer (D:=D) (G:=G) (E':=E') (w:=w) (k:=k) (c:=c) hw hG hE ?_
  intro ε hε
  obtain ⟨v,hv,hlocal⟩ := actualShiftedLocalCovariance_expansion e he hd ha hb hs1 hs2 ht1 ht2 hε
  filter_upwards [hgeom,hh.eventually (gt_mem_nhds hv)] with i hi hhi
  exact hlocal (K i) hi.1 hi.2.1
    ((closedBall_subset_closedBall (by linarith : 1-v ≤ 1-h i)).trans hi.2.2.1)
    (hi.2.2.2.trans (closedBall_subset_closedBall (by linarith : 1+h i ≤ 1+v)))

#print axioms actualShiftedMixedCorrection_uniform_bound
#print axioms sharpWitness_quotient_transfer
#print axioms actualShifted_covariance_sharpWitness_transfer
end
end PowerDistance
