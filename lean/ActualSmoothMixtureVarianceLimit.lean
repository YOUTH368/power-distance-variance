/- SPDX-License-Identifier: MIT -/
import ActualSmoothEnergyLimit
import ActualShiftedMixtureEffectiveEnergy
import ActualShiftedMixtureLocalLower
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual physical variance deficit of an equal-volume smooth even
perturbation has its complete second-order limit. The same formula holds
for an arbitrary finite positive compact parameter mixture. -/
theorem actual_smoothNormalized_mixture_variance_limit
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hFpos:0<∫ u,|smoothNormalizedProfileLimit f u|∂(ballDirectionProb:Measure E)) :
    let σ:Measure E:=ballDirectionProb
    let F:=smoothNormalizedProfileLimit f
    let J:=shiftedMixtureEffectiveKernel (E:=E) lam
    Tendsto (fun t:ℝ=>shiftedMixtureVarianceDeficit (smoothNormalizedBody f t) lam/t^2) (𝓝[>] 0)
      (𝓝 (shiftedMixtureLocalFactor e lam*((∫ u,(F u)^2∂σ)/(Module.finrank ℝ E:ℝ))+
         ∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))) := by
  dsimp only
  let σ:Measure E:=ballDirectionProb
  let F:=smoothNormalizedProfileLimit f
  let J:=shiftedMixtureEffectiveKernel (E:=E) lam
  let N:=smoothNormalizedBody f
  let k:=shiftedMixtureLocalFactor e lam
  let D:=fun t=>shiftedMixtureVarianceDeficit (N t) lam
  let G:=fun t=>geometryQuadraticRadialDefect (N t)
  let E':=fun t=>shiftedMixtureEnergyCorrection (normalizedVolume (N t)) lam
  let c:= (∫ u,(F u)^2∂σ)/(Module.finrank ℝ E:ℝ)
  let j:=∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ)
  have hd1 : 0<Module.finrank ℝ E := by omega
  have hp : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have hQ : Tendsto (fun t=>G t/t^2) (𝓝[>] 0) (𝓝 c) :=
    (actual_smoothNormalized_moment_mismatch_limit f hf heven hd1).2
  obtain ⟨ε,hε,hData⟩ := actual_smoothNormalized_radialData f hf heven hd1
  have hGeo : ∀ᶠ t:ℝ in 𝓝[>] 0, IsCompact (N t) ∧
      (volume:Measure E) (N t)=volume (closedBall (0:E) 1) := by
    filter_upwards [hp,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with t ht hs
    obtain ⟨_,_,_,hc,_,_,hv,_,_,_,_,_,_,_,_,_⟩ := hData t ht.le hs.le
    exact ⟨hc,hv⟩
  obtain ⟨ε₁,hε₁,hS⟩ := actual_smoothNormalized_shell_shrinking f hf heven hd1 zero_lt_one le_rfl
  have hShell2 : ∀ᶠ t:ℝ in 𝓝[>] 0,N t⊆closedBall (0:E) 2 := by
    filter_upwards [hp,(eventually_lt_nhds hε₁).filter_mono nhdsWithin_le_nhds] with t ht hs
    have h := (hS t ht hs).2
    exact h.trans (closedBall_subset_closedBall (by norm_num))
  have hJ : Continuous J := shiftedMixtureEffectiveKernel_continuous lam
  have hEraw := actual_smoothNormalized_energy_limit f hf heven hd1 J hJ hFpos
  have hE : Tendsto (fun t=>E' t/t^2) (𝓝[>] 0) (𝓝 j) := by
    apply hEraw.congr'
    filter_upwards [hGeo,hShell2] with t hgeo hsub
    let α:=normalizedVolume (N t)
    have hvol0 : (volume:Measure E) (N t)≠0 := hgeo.2.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hvolfin : (volume:Measure E) (N t)≠⊤ := hgeo.1.isBounded.measure_lt_top.ne
    let _ : IsProbabilityMeasure α := normalizedVolume_probability _ hvol0 hvolfin
    have hα : ∀ᵐ x:E∂α,‖x‖≤2 :=
      normalizedVolume_norm_bound_of_subset _ hgeo.1.isClosed.measurableSet hsub
    have h := shiftedMixtureEnergyCorrection_eq_effective α hα lam
    change pairObservableEnergy α (unitBallProb:Measure E) J/t^2=E' t/t^2
    exact congrArg (fun x:ℝ=>x/t^2) h.symm
  have hR : ∀ η>0,∀ᶠ t:ℝ in 𝓝[>] 0, |D t-(k*G t+E' t)|≤η*G t := by
    intro η hη
    obtain ⟨h₀,hh₀,hExp⟩ := actualShiftedMixtureLocalExpansion e he hd hL lam hη
    let h:=min h₀ 1
    obtain ⟨δ,hδ,hShell⟩ := actual_smoothNormalized_shell_shrinking f hf heven hd1
      (show 0<h from lt_min hh₀ zero_lt_one) (min_le_right _ _)
    filter_upwards [hp,hGeo,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht hgeo hs
    obtain ⟨hin,hout⟩ := hShell t ht hs
    have hh : h≤h₀ := min_le_left _ _
    exact hExp (N t) hgeo.1.isClosed hgeo.2
      ((closedBall_subset_closedBall (by linarith)).trans hin) (hout.trans (closedBall_subset_closedBall (by linarith)))
  have hR' : ∀ η>0,∀ᶠ t:ℝ in 𝓝[>] 0, |(D t-E' t)-k*G t|≤η*G t := by
    intro η hη
    filter_upwards [hR η hη] with t ht
    rw [show (D t-E' t)-k*G t=D t-(k*G t+E' t) by ring]
    exact ht
  have hZero : Tendsto (fun t:ℝ=>(0:ℝ)/t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0))
  have hCore := sharpWitness_quotient_transfer (D:=fun t=>D t-E' t) (G:=G)
    (E':=fun _=>0) (w:=fun t=>t^2) (k:=k) (hp.mono fun _ h=>sq_pos_of_pos h)
    hQ hZero (by simpa only [add_zero] using hR')
  have h := hCore.add hE
  apply h.congr'
  filter_upwards [hp] with t ht
  field_simp [ht.ne']
  ring
#print axioms actual_smoothNormalized_mixture_variance_limit
end
end PowerDistance
