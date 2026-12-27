/- SPDX-License-Identifier: MIT -/
-- Exact adaptation of R79 mismatch decomposition to measurable projections.
import ActualMismatchEnergyExact
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {E:Type*} [MeasurableSpace E] [MetricSpace E]
theorem normalizedPairEnergy_map_mismatch_exact (μ : Measure E)
    (K B : Set E) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hv : μ K=μ B) (hfin : μ B≠⊤) (hpos : μ B≠0)
    (hmiss : μ (K\B)≠0)
    (T:E→E) (hT:Measurable T) (J : ℝ → ℝ)
    (hInt : Integrable (fun z : E×E => J (dist z.1 z.2))
      ((((μ B)⁻¹ • μ.restrict (K∪B)).map T).prod (((μ B)⁻¹ • μ.restrict (K∪B)).map T))) :
    pairObservableEnergy ((setProbability μ K).map T) ((setProbability μ B).map T) J =
      (μ.real (K\B)/μ.real B)^2 * pairObservableEnergy
      ((setProbability μ (K\B)).map T) ((setProbability μ (B\K)).map T) J := by
  let u := (μ B)⁻¹ • μ.restrict (K∩B)
  let a := (μ B)⁻¹ • μ.restrict (K\B)
  let b := (μ B)⁻¹ • μ.restrict (B\K)
  have hKfin : μ K≠⊤ := hv.trans_ne hfin
  have huFin : IsFiniteMeasure u := by
    refine ⟨?_⟩
    dsimp [u]
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos)
      (measure_ne_top_of_subset inter_subset_right hfin))
  have haFin : IsFiniteMeasure a := by
    refine ⟨?_⟩
    dsimp [a]
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos)
      (measure_ne_top_of_subset sdiff_subset hKfin))
  have hbFin : IsFiniteMeasure b := by
    refine ⟨?_⟩
    dsimp [b]
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos)
      (measure_ne_top_of_subset sdiff_subset hfin))
  let _ : IsFiniteMeasure u := huFin
  let _ : IsFiniteMeasure a := haFin
  let _ : IsFiniteMeasure b := hbFin
  have hsplitK : u+a=setProbability μ K := by
    dsimp [u,a,setProbability]; rw [hv,←smul_add,Measure.restrict_inter_add_sdiff _ hB]
  have hsplitB : u+b=setProbability μ B := by
    dsimp [u,b,setProbability]
    rw [←smul_add,inter_comm K B,Measure.restrict_inter_add_sdiff _ hK]
  have hU : u+a+b=(μ B)⁻¹ • μ.restrict (K∪B) := by
    rw [hsplitK]
    dsimp [setProbability,b]
    rw [hv,←smul_add,←Measure.restrict_union (by exact disjoint_sdiff_right) (hB.diff hK),
      union_sdiff_self]
  have hs : μ (K\B)=μ (B\K) := measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hv
    (measure_ne_top_of_subset inter_subset_right hfin)
  have hmissfin : μ (K\B)≠⊤ := measure_ne_top_of_subset sdiff_subset hKfin
  let d := (μ B)⁻¹ * μ (K\B)
  let A := setProbability μ (K\B)
  let N := setProbability μ (B\K)
  let _ : IsProbabilityMeasure A := setProbability_probability μ _ hmiss hmissfin
  let _ : IsProbabilityMeasure N := setProbability_probability μ _ (hs ▸ hmiss) (hs ▸ hmissfin)
  have hdfin : d≠⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos) hmissfin
  have ha : d • A = a := by
    dsimp [d,A,a,setProbability]
    rw [smul_smul,mul_assoc,ENNReal.mul_inv_cancel hmiss hmissfin,mul_one]
  have hb : d • N = b := by
    dsimp [d,N,b,setProbability]
    rw [←hs,smul_smul,mul_assoc,ENNReal.mul_inv_cancel hmiss hmissfin,mul_one]
  have hdreal : d.toReal = μ.real (K\B)/μ.real B := by
    unfold d Measure.real
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  let u' := u.map T
  let A' := A.map T
  let N' := N.map T
  let _ : IsFiniteMeasure u' := Measure.isFiniteMeasure_map u T
  let _ : IsProbabilityMeasure A' := Measure.isProbabilityMeasure_map hT.aemeasurable
  let _ : IsProbabilityMeasure N' := Measure.isProbabilityMeasure_map hT.aemeasurable
  have ha' : d•A' = a.map T := by
    dsimp only [A']
    rw [←Measure.map_smul,ha]
  have hb' : d•N' = b.map T := by
    dsimp only [N']
    rw [←Measure.map_smul,hb]
  have hK' : u'+d•A'=(setProbability μ K).map T := by
    dsimp only [u']
    rw [ha',←Measure.map_add _ _ hT,hsplitK]
  have hB' : u'+d•N'=(setProbability μ B).map T := by
    dsimp only [u']
    rw [hb',←Measure.map_add _ _ hT,hsplitB]
  have hU' : u'+d•A'+d•N'=((μ B)⁻¹ • μ.restrict (K∪B)).map T := by
    dsimp only [u']
    rw [ha',hb',←Measure.map_add _ _ hT,←Measure.map_add _ _ hT,hU]
  have hh := pairObservableEnergy_common_smul u' A' N' d hdfin J (by rw [hU'];exact hInt)
  rw [hK',hB',hdreal] at hh
  exact hh

#print axioms normalizedPairEnergy_map_mismatch_exact
end
end PowerDistance
