/- SPDX-License-Identifier: MIT -/
import UniformUnitBallResidual
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {a b p q : P→ℝ}

theorem shiftedUnitBoundaryFactor_continuousOn_param
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {L:ℝ} (hL:0≤L)
    (ha:ContinuousOn a S) (hp:ContinuousOn p S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) :
    ContinuousOn (fun x => shiftedUnitBoundaryFactor e (a x) (p x)) S := by
  have h := scaledShiftedDerivative_continuousOn_param e he hd (R:=1) (T:=1)
    zero_lt_one hL ha hp (continuousOn_const (c:=(1:ℝ))) hA hP (fun _ _ => by norm_num)
  simpa [shiftedUnitBoundaryFactor,powerDilationBallProb_one_eq_unit] using h

theorem mixedUnitBoundaryFactor_continuousOn_param
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {L:ℝ} (hL:0≤L)
    (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1) :
    ContinuousOn (fun x => mixedUnitBoundaryFactor e (a x) (b x) (p x) (q x)) S := by
  have h := scaledMixedDerivative_continuousOn_param e he hd (R:=1) (T:=1)
    zero_lt_one hL ha hb hp hq (continuousOn_const (c:=(1:ℝ))) hA hB hP hQ (fun _ _ => by norm_num)
  simpa [mixedUnitBoundaryFactor,powerDilationBallProb_one_eq_unit] using h

theorem uniformShiftedUnitBall_residual (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (hS:IsCompact S)
    (ha:ContinuousOn a S) (hp:ContinuousOn p S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hP:∀ x∈S, 1/2≤p x ∧ p x≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ x∈S, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β (shiftedBallObservable (a x) (p x))
        (shiftedUnitBoundaryFactor e (a x) (p x)) G|≤ε*G := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (shiftedUnitBoundaryFactor_continuousOn_param e he hd hL ha hp hA hP)
  have hC' : ∀ x∈S, |shiftedUnitBoundaryFactor e (a x) (p x)| ≤ max C 0 :=
    fun x hx => (by simpa only [Real.norm_eq_abs] using hC x hx : _≤C).trans (le_max_left _ _)
  have hTaylor (η:ℝ) (hη:0<η) := shiftedBall_uniform_boundary_taylor e he hd (R:=1) zero_lt_one
    hL hS ha hp hA hP 1 hη
  simp_rw [powerDilationBallProb_one_eq_unit] at hTaylor
  obtain ⟨δ,hδ,hSq⟩ := uniform_sqTaylor_of_linear
    (fun x => scaledShiftedBallPotential e 1 (a x) (p x))
    (fun x => shiftedUnitBoundaryFactor e (a x) (p x)) (le_max_right C 0) hC' hTaylor hε
  refine ⟨min (δ/2) (1/2),lt_min (by positivity) (by norm_num),?_⟩
  intro x hx K hK hv hIn hOut
  have hJ := shiftedBallObservable_continuous (a x) (show 0<p x by have := (hP x hx).1; linarith)
  have hProfile := shiftedSquaredProfile_continuous (a x) (p x) (show 0≤p x by have := (hP x hx).1; linarith)
  have hc : Continuous (scaledShiftedBallPotential e 1 (a x) (p x)) :=
    scaledSquaredBallPotential_continuous e he 1 _ hProfile
  have hRad (y:E) : (∫ z:E, shiftedBallObservable (a x) (p x) (dist y z) ∂(unitBallProb:Measure E)) =
      scaledShiftedBallPotential e 1 (a x) (p x) ‖y‖ := by
    have h := scaledSquaredBallPotential_actual e he 1 _ hProfile y
    rw [powerDilationBallProb_one_eq_unit] at h
    simpa only [dist_eq_norm,shiftedBallObservable,shiftedSquaredProfile,scaledShiftedBallPotential] using h
  exact actualUnitBallPotential_residual_of_sqTaylor _ _ _ hJ hc hRad hδ (hSq x hx) K hK hv hIn hOut

theorem uniformMixedUnitBall_residual (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (hS:IsCompact S)
    (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ x∈S, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β
        (fun r => shiftedBallObservable (a x) (p x) r*shiftedBallObservable (b x) (q x) r)
        (mixedUnitBoundaryFactor e (a x) (b x) (p x) (q x)) G|≤ε*G := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (mixedUnitBoundaryFactor_continuousOn_param e he hd hL ha hb hp hq hA hB hP hQ)
  have hC' : ∀ x∈S, |mixedUnitBoundaryFactor e (a x) (b x) (p x) (q x)| ≤ max C 0 :=
    fun x hx => (by simpa only [Real.norm_eq_abs] using hC x hx : _≤C).trans (le_max_left _ _)
  have hTaylor (η:ℝ) (hη:0<η) := mixedBall_uniform_boundary_taylor e he hd (R:=1) zero_lt_one
    hL hS ha hb hp hq hA hB hP hQ 1 hη
  simp_rw [powerDilationBallProb_one_eq_unit] at hTaylor
  obtain ⟨δ,hδ,hSq⟩ := uniform_sqTaylor_of_linear
    (fun x => scaledMixedBallPotential e 1 (a x) (b x) (p x) (q x))
    (fun x => mixedUnitBoundaryFactor e (a x) (b x) (p x) (q x)) (le_max_right C 0) hC' hTaylor hε
  refine ⟨min (δ/2) (1/2),lt_min (by positivity) (by norm_num),?_⟩
  intro x hx K hK hv hIn hOut
  have hJ := (shiftedBallObservable_continuous (a x) (show 0<p x by have := (hP x hx).1; linarith)).mul
    (shiftedBallObservable_continuous (b x) (show 0<q x by have := (hQ x hx).1; linarith))
  let J := fun z => shiftedSquaredProfile (a x) (p x) z*shiftedSquaredProfile (b x) (q x) z
  have hProfile : Continuous J :=
    (shiftedSquaredProfile_continuous _ _ (show 0≤p x by have := (hP x hx).1; linarith)).mul
    (shiftedSquaredProfile_continuous _ _ (show 0≤q x by have := (hQ x hx).1; linarith))
  have hc : Continuous (scaledMixedBallPotential e 1 (a x) (b x) (p x) (q x)) :=
    scaledSquaredBallPotential_continuous e he 1 J hProfile
  have hRad (y:E) : (∫ z:E, shiftedBallObservable (a x) (p x) (dist y z) *
      shiftedBallObservable (b x) (q x) (dist y z) ∂(unitBallProb:Measure E)) =
      scaledMixedBallPotential e 1 (a x) (b x) (p x) (q x) ‖y‖ := by
    have h := scaledSquaredBallPotential_actual e he 1 J hProfile y
    rw [powerDilationBallProb_one_eq_unit] at h
    simpa only [dist_eq_norm,shiftedBallObservable,shiftedSquaredProfile,J,scaledMixedBallPotential] using h
  exact actualUnitBallPotential_residual_of_sqTaylor _ _ _ hJ hc hRad hδ (hSq x hx) K hK hv hIn hOut

#print axioms shiftedUnitBoundaryFactor_continuousOn_param
#print axioms mixedUnitBoundaryFactor_continuousOn_param
#print axioms uniformShiftedUnitBall_residual
#print axioms uniformMixedUnitBall_residual
end
end PowerDistance
