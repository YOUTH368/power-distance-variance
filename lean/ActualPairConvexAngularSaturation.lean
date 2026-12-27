/- SPDX-License-Identifier: MIT -/
import ActualConvexAngularSaturation
import ActualPairAngularSaturation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The full angular saturation criterion for actual centered convex
bodies with vanishing relative-volume defect: the shell condition and
origin star-convexity are derived, never supplied. -/
theorem actualPairConvexAngularSaturation_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha0:0≤a) (hb0:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ Convex ℝ (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hδ:Tendsto (fun i=>geometryMismatch (K i)) l (𝓝 0))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i)) :
    let Sat:=Tendsto (fun i=>shiftedPairCovarianceDeficit (K i) a b s t/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixedLocalFactor e a b s t/(Module.finrank ℝ E:ℝ)))
    let Amp:=Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2∂(ballDirectionProb:Measure E)) l (𝓝 0)
    (s<1 ∨ t<1 →
      (Sat ↔ Amp ∧ ∀ T:BoundedContinuousFunction E ℝ, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*T u
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) ∧
    ((s=1 ∧ t=1) →
      (Sat ↔ Amp ∧ ∀ v:E, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*⟪u,v⟫_ℝ^2
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) := by
  have hShell := actualConvexMismatch_shell_trigger K
    (hAdm.mono fun i hi=>⟨hi.1,hi.2.1,hi.2.2.1⟩) hδ
  have hStar : ∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0 := by
    filter_upwards [hAdm,hShell (1/2) (by norm_num)] with i ha hs
    have hi0:0∈K i := hs.1 (mem_closedBall_self (by norm_num))
    exact ⟨ha.1,hi0,ha.2.1.starConvex hi0,ha.2.2.1,ha.2.2.2⟩
  exact actualPairRelativeVolume_angularSaturation_iff e he hd ha0 hb0 hs0 hs1 ht0 ht1 K hStar hShell hPos

#print axioms actualPairConvexAngularSaturation_iff
end
end PowerDistance
