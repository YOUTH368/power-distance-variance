/- SPDX-License-Identifier: MIT -/
import UniformIntegralLimit
import ActualMismatchEnergyExact
import AngularPairCancellation
import ActualBallScaleCovariance
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual radial projection moves a nonzero vector by the absolute
radial deficit. -/
theorem dist_rayDirection_eq (x:E) (hx:x≠0) :
    dist x (rayDirection x)=|‖x‖-1| := by
  have hn:0<‖x‖ := norm_pos_iff.mpr hx
  calc
    dist x (rayDirection x)=‖((1:ℝ)-‖x‖⁻¹)•x‖ := by rw [dist_eq_norm,rayDirection,sub_smul,one_smul]
    _ = |(1:ℝ)-‖x‖⁻¹| * ‖x‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ = |‖x‖-1| := by
      calc
        _ = |((1:ℝ)-‖x‖⁻¹) * ‖x‖| := by rw [abs_mul,abs_of_nonneg hn.le]
        _ = _ := by rw [sub_mul,one_mul,inv_mul_cancel₀ hn.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_rayDirection_le (x:E) : ‖rayDirection x‖≤1 := by
  by_cases hx:x=0
  · simp [hx,rayDirection]
  · have hn:0<‖x‖ := norm_pos_iff.mpr hx
    rw [rayDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

/-- Uniform perturbation of a continuous radial kernel when both probability
laws and their images have bounded support, and the map moves points by h. -/
theorem boundedPairProjection_cross_close
    (J:ℝ→ℝ) (hJ:Continuous J) {ε:ℝ} (hε:0<ε) :
    ∃ h>0,∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (T:E→E) (_hT:Measurable T)
      (_hμ:∀ᵐ x∂μ,‖x‖≤2 ∧ ‖T x‖≤2 ∧ dist x (T x)≤h)
      (_hν:∀ᵐ x∂ν,‖x‖≤2 ∧ ‖T x‖≤2 ∧ dist x (T x)≤h),
      |pairObservableCross μ ν J-pairObservableCross (μ.map T) (ν.map T) J|≤ε := by
  have hUC := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).uniformContinuousOn_of_continuous hJ.continuousOn
  obtain ⟨δ,hδ,hUC'⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let h:=δ/3
  refine ⟨h,by positivity,?_⟩
  intro μ ν _ _ T hT hμ hν
  let μ' := μ.map T
  let ν' := ν.map T
  let _ : IsProbabilityMeasure μ' := Measure.isProbabilityMeasure_map hT.aemeasurable
  let _ : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hμ' : ∀ᵐ x∂μ',‖x‖≤2 := by
    rw [ae_map_iff hT.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hμ.mono fun _ hx=>hx.2.1
  have hν' : ∀ᵐ x∂ν',‖x‖≤2 := by
    rw [ae_map_iff hT.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hν.mono fun _ hx=>hx.2.1
  have hI := boundedLaws_pairObservable_integrable μ ν (hμ.mono fun _ hx=>hx.1) (hν.mono fun _ hx=>hx.1) J hJ
  have hI' := boundedLaws_pairObservable_integrable μ' ν' hμ' hν' J hJ
  let F := fun z:E×E=>J (dist z.1 z.2)
  let H := fun z:E×E=>J (dist (T z.1) (T z.2))
  have hFm : Continuous F := hJ.comp continuous_dist
  have hmap : μ'.prod ν'=(μ.prod ν).map (Prod.map T T) :=
    Measure.map_prod_map μ ν hT hT
  rw [hmap] at hI'
  have hHI : Integrable H (μ.prod ν) := (integrable_map_measure hFm.aestronglyMeasurable
    (hT.prodMap hT).aemeasurable).mp hI'
  have hEq : pairObservableCross μ' ν' J=∫ z,H z ∂(μ.prod ν) := by
    unfold pairObservableCross
    rw [hmap,integral_map (hT.prodMap hT).aemeasurable hFm.aestronglyMeasurable]
    rfl
  have hClose : ∀ᵐ z:E×E ∂(μ.prod ν), |F z-H z|≤ε := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).tendsto_ae.eventually hμ,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).tendsto_ae.eventually hν] with z hx hy
    have hD (x y:E) (hx:‖x‖≤2) (hy:‖y‖≤2) : dist x y∈Icc (0:ℝ) 4 := by
      refine ⟨dist_nonneg,?_⟩
      rw [dist_eq_norm]
      linarith [norm_sub_le x y]
    have ht : dist (dist z.1 z.2) (dist (T z.1) (T z.2))<δ :=
      (dist_dist_dist_le _ _ _ _).trans_lt (by dsimp [h] at hx hy; linarith only [hx.2.2,hy.2.2,hδ])
    have he := hUC' (dist z.1 z.2) (hD _ _ hx.1 hy.1) (dist (T z.1) (T z.2)) (hD _ _ hx.2.1 hy.2.1) ht
    exact (by simpa only [Real.dist_eq] using he.le : |F z-H z|≤ε)
  rw [hEq]
  exact integral_abs_difference_le (μ.prod ν) F H hI hHI hε.le hClose

theorem boundedPairProjection_energy_close
    (J:ℝ→ℝ) (hJ:Continuous J) {ε:ℝ} (hε:0<ε) :
    ∃ h>0,∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (T:E→E) (_hT:Measurable T)
      (_hμ:∀ᵐ x∂μ,‖x‖≤2 ∧ ‖T x‖≤2 ∧ dist x (T x)≤h)
      (_hν:∀ᵐ x∂ν,‖x‖≤2 ∧ ‖T x‖≤2 ∧ dist x (T x)≤h),
      |pairObservableEnergy μ ν J-pairObservableEnergy (μ.map T) (ν.map T) J|≤ε := by
  obtain ⟨h,hh,hCross⟩ := boundedPairProjection_cross_close (E:=E) J hJ (show 0<ε/4 by positivity)
  refine ⟨h,hh,?_⟩
  intro μ ν _ _ T hT hμ hν
  have h1 := hCross μ μ T hT hμ hμ
  have h2 := hCross ν ν T hT hν hν
  have h3 := hCross μ ν T hT hμ hν
  unfold pairObservableEnergy observableEnergy pairObservableMoment pairObservableCross at *
  rw [abs_le] at *
  exact ⟨by linarith only [h1.1,h2.1,h3.2],by linarith only [h1.2,h2.2,h3.1]⟩

#print axioms dist_rayDirection_eq
#print axioms norm_rayDirection_le
#print axioms boundedPairProjection_cross_close
#print axioms boundedPairProjection_energy_close
end
end PowerDistance
