/- SPDX-License-Identifier: MIT -/
import UniformShiftedMixtureEnergyBound
import ActualSharpWitnessTransfer
set_option warningAsError true
set_option maxHeartbeats 600000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transfer of actual local sharpness to a finite positive shifted-power
mixture. Thin-shell witnesses need only their geometric second-moment
quotient and vanishing squared discrepancy quotient. -/
theorem actualShiftedMixture_sharpWitness_transfer {ι : Type*} {l : Filter ι}
    (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {L:ℝ} (hL:0 ≤ L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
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
      (shiftMixture lam) (shiftMixture lam)-
      pairObservableCovariance (unitBallProb:Measure E)
      (shiftMixture lam) (shiftMixture lam))/w i) l
      (𝓝 (shiftedMixtureLocalFactor e lam*c)) := by
  let β : Measure E := unitBallProb
  let F := shiftMixture lam
  let D := fun i=>pairObservableCovariance (normalizedVolume (K i)) F F-pairObservableCovariance β F F
  let G := fun i=> (∫ x:E, ‖x‖^2 ∂normalizedVolume (K i))-(∫ x:E, ‖x‖^2 ∂β)
  let E' := fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam
  let δ := fun i=>(volume:Measure E).real (K i\closedBall (0:E) 1)/
      (volume:Measure E).real (closedBall (0:E) 1)
  let k := shiftedMixtureLocalFactor e lam
  let C := 12*(2*(1+L+16))^2*((lam.prod lam) univ).toReal
  have hE : Tendsto (fun i=>E' i/w i) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hbd : ∀ᶠ i in l, |E' i/w i| ≤ C*(δ i^2/w i) := by
      filter_upwards [hgeom,hw,hh.eventually (gt_mem_nhds zero_lt_one)] with i hi hwi hhi
      have hsub := hi.2.2.2.trans (closedBall_subset_closedBall (by linarith : 1+h i ≤ 2))
      have he := shiftedMixtureEnergyCorrection_mismatch_bound (K i) hi.1.measurableSet hsub hi.2.1 hL lam
      have hb : |E' i| ≤ C*δ i^2 := by
        change |E' i| ≤ 12*(2*(1+L+16))^2*((lam.prod lam) univ).toReal*δ i^2
        calc
          _ ≤ 12*(2*(1+L+16))^2*δ i^2*((lam.prod lam) univ).toReal := he
          _ = _ := by ring
      rw [abs_div,abs_of_pos hwi,←mul_div_assoc]
      exact div_le_div_of_nonneg_right hb hwi.le
    have hc : Tendsto (fun _ : ι => C) l (𝓝 C) := tendsto_const_nhds
    have hlim : Tendsto (fun i=>C*(δ i^2/w i)) l (𝓝 0) := by
      simpa only [mul_zero] using hc.mul hδ
    exact squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) hbd hlim
  change Tendsto (fun i=>D i/w i) l (𝓝 (k*c))
  refine sharpWitness_quotient_transfer (D:=D) (G:=G) (E':=E') (w:=w) (k:=k) (c:=c) hw hG hE ?_
  intro ε hε
  obtain ⟨v,hv,hlocal⟩ := actualShiftedMixtureLocalExpansion e he hd hL lam hε
  filter_upwards [hgeom,hh.eventually (gt_mem_nhds hv)] with i hi hhi
  exact hlocal (K i) hi.1 hi.2.1
    ((closedBall_subset_closedBall (by linarith : 1-v ≤ 1-h i)).trans hi.2.2.1)
    (hi.2.2.2.trans (closedBall_subset_closedBall (by linarith : 1+h i ≤ 1+v)))

#print axioms actualShiftedMixture_sharpWitness_transfer
end
end PowerDistance
