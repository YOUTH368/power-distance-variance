/- SPDX-License-Identifier: MIT -/
import ActualAngularMarginal
import PairObservableMismatchEnergy
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact signed energy of a nonnegative bounded angular density against
the unit density. All pair integrals are actual and integrable, not a
formal signed-measure expansion. -/
theorem angularDensityEnergy_eq (hd:0<Module.finrank ℝ E)
    (g:E→ℝ) (hg:Measurable g) {C:ℝ} (hC:0≤C)
    (hg0:∀ x,0≤g x) (hg1:∀ x,g x≤C)
    (J:ℝ→ℝ) (hJ:Continuous J) :
    let σ : Measure E:=ballDirectionProb
    let τ := σ.withDensity (fun u=>ENNReal.ofReal (g u))
    pairObservableEnergy τ σ J =
      ∫ z:E×E, (g z.1-1)*(g z.2-1)*J (dist z.1 z.2) ∂(σ.prod σ) := by
  dsimp only
  let σ : Measure E:=ballDirectionProb
  let w := fun x:E=>ENNReal.ofReal (g x)
  let τ := σ.withDensity w
  have hw : Measurable w := hg.ennreal_ofReal
  have hwfin (x:E) : w x<⊤ := ENNReal.ofReal_lt_top
  have hwr (x:E) : (w x).toReal=g x := ENNReal.toReal_ofReal (hg0 x)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn hJ.continuousOn
  let K := fun z:E×E=>J (dist z.1 z.2)
  let A := fun z:E×E=>g z.1*g z.2*K z
  let B := fun z:E×E=>g z.1*K z
  let P := fun z:E×E=>g z.2*K z
  have hσ : ∀ᵐ x:E ∂σ, ‖x‖=1 := ballDirectionProb_norm_one hd
  have hKb : ∀ᵐ z:E×E ∂σ.prod σ, ‖K z‖≤D := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ] with z h1 h2
    apply hD _ ⟨dist_nonneg,?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [h1,h2]; norm_num)
  have hKm : Measurable K := hJ.measurable.comp measurable_dist
  have hKi : Integrable K (σ.prod σ) := Integrable.of_bound hKm.aestronglyMeasurable D hKb
  have hAi : Integrable A (σ.prod σ) := by
    apply Integrable.of_bound (((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul hKm).aestronglyMeasurable (C*C*D)
    filter_upwards [hKb] with z hz
    change ‖g z.1*g z.2*K z‖ ≤ _
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (hg0 _),Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul (mul_le_mul (hg1 _) (hg1 _) (hg0 _) hC) hz (norm_nonneg _) (mul_nonneg hC hC)
  have hBi : Integrable B (σ.prod σ) := by
    apply Integrable.of_bound ((hg.comp measurable_fst).mul hKm).aestronglyMeasurable (C*D)
    filter_upwards [hKb] with z hz
    change ‖g z.1*K z‖≤_
    rw [norm_mul,Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul (hg1 _) hz (norm_nonneg _) hC
  have hPi : Integrable P (σ.prod σ) := by
    apply Integrable.of_bound ((hg.comp measurable_snd).mul hKm).aestronglyMeasurable (C*D)
    filter_upwards [hKb] with z hz
    change ‖g z.2*K z‖≤_
    rw [norm_mul,Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul (hg1 _) hz (norm_nonneg _) hC
  have hAA : pairObservableMoment τ J=∫ z,A z ∂(σ.prod σ) := by
    unfold pairObservableMoment
    change (∫ z,K z ∂((σ.withDensity w).prod (σ.withDensity w)))=_
    rw [prod_withDensity hw hw]
    have hwm : Measurable (fun z:E×E=>w z.1*w z.2) := (hw.comp measurable_fst).mul (hw.comp measurable_snd)
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=σ.prod σ) hwm
      (Eventually.of_forall fun z=>ENNReal.mul_lt_top (hwfin z.1) (hwfin z.2)) K]
    simp_rw [ENNReal.toReal_mul,hwr,smul_eq_mul]
    rfl
  have hBB : pairObservableCross τ σ J=∫ z,B z ∂(σ.prod σ) := by
    unfold pairObservableCross
    change (∫ z,K z ∂((σ.withDensity w).prod σ))=_
    rw [prod_withDensity_left hw]
    have hwm : Measurable (fun z:E×E=>w z.1) := hw.comp measurable_fst
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=σ.prod σ) hwm (Eventually.of_forall fun z=>hwfin z.1) K]
    simp_rw [hwr,smul_eq_mul]
    rfl
  have hsym : (∫ z,P z ∂(σ.prod σ))=∫ z,B z ∂(σ.prod σ) := by
    have he := integral_prod_swap (μ:=σ) (ν:=σ) B
    simpa only [P,B,K,Prod.fst_swap,Prod.snd_swap,dist_comm] using he
  have hI : (∫ z:E×E,(g z.1-1)*(g z.2-1)*K z ∂(σ.prod σ)) =
      (∫ z,A z ∂(σ.prod σ))-(∫ z,B z ∂(σ.prod σ))-
        (∫ z,P z ∂(σ.prod σ))+(∫ z,K z ∂(σ.prod σ)) := by
    have hE : (fun z:E×E=>(g z.1-1)*(g z.2-1)*K z) = fun z=>A z-B z-P z+K z := by
      funext z; dsimp [A,B,P]; ring
    rw [hE]
    change (∫ z,(A-B-P+K) z ∂(σ.prod σ))=_
    calc
      _ = (∫ z,(A-B-P) z ∂(σ.prod σ))+(∫ z,K z ∂(σ.prod σ)) :=
        integral_add ((hAi.sub hBi).sub hPi) hKi
      _ = ((∫ z,(A-B) z ∂(σ.prod σ))-(∫ z,P z ∂(σ.prod σ)))+(∫ z,K z ∂(σ.prod σ)) := by
        congr 1
        exact integral_sub (hAi.sub hBi) hPi
      _ = _ := by
        have hAB : (∫ z,(A-B) z ∂(σ.prod σ)) = (∫ z,A z ∂(σ.prod σ))-(∫ z,B z ∂(σ.prod σ)) :=
          integral_sub hAi hBi
        rw [hAB]
  change pairObservableEnergy τ σ J = _
  rw [hI,hsym]
  unfold pairObservableEnergy observableEnergy
  rw [hAA,hBB]
  change (∫ z,A z ∂(σ.prod σ))+(∫ z,K z ∂(σ.prod σ))-2*(∫ z,B z ∂(σ.prod σ))=_
  ring

open ConvexDistancePolar in
/-- Actual angular signed-energy identity for a dilated star body with
canonical angular density. The density bound follows from the radial
length ≤1 in the given unit-contained predecessor. -/
theorem normalizedDilation_direction_energy_eq
    (K N:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 1)
    (hd:0<Module.finrank ℝ E) (hvol:(volume:Measure E) K≠0)
    (hN:MeasurableSet N) (r:ℝ) (hr:0<r)
    (hpre:K=(fun x:E=>r•x) ⁻¹' N)
    (J:ℝ→ℝ) (hJ:Continuous J) :
    let g := fun u:E=>(starRayLength K u)^Module.finrank ℝ E/(unitBallProb:Measure E).real K
    let σ:Measure E:=ballDirectionProb
    pairObservableEnergy ((normalizedVolume N).map rayDirection) σ J =
      ∫ z:E×E, (g z.1-1)*(g z.2-1)*J (dist z.1 z.2) ∂(σ.prod σ) := by
  dsimp only
  let μ : Measure E:=unitBallProb
  have hμK : μ K≠0 := (unitBallProb_restrict_normalize K hK.measurableSet hsub hvol).1
  have hmass : 0<μ.real K := ENNReal.toReal_pos hμK (measure_ne_top _ _)
  let g := fun u:E=>(starRayLength K u)^Module.finrank ℝ E/μ.real K
  have hg : Measurable g := ((measurable_starRayLength K hK h0 hstar).pow_const _).div_const _
  have hg0 (u:E) : 0≤g u := div_nonneg (pow_nonneg (starRayLength_mem K hK h0 u).1.1 _) hmass.le
  have hg1 (u:E) : g u≤1/μ.real K := div_le_div_of_nonneg_right
    (pow_le_one₀ (starRayLength_mem K hK h0 u).1.1 (starRayLength_mem K hK h0 u).1.2) hmass.le
  rw [normalizedDilation_direction_density K N hK h0 hstar hsub hd hvol hN r hr hpre]
  exact angularDensityEnergy_eq hd g hg (by positivity : 0≤1/μ.real K) hg0 hg1 J hJ

#print axioms angularDensityEnergy_eq
#print axioms normalizedDilation_direction_energy_eq
end
end PowerDistance
