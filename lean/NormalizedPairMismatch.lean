/- SPDX-License-Identifier: MIT -/
import PairObservableMismatchEnergy
import LocalPairPotentialBridge
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

/-- The actual energy of two normalized equal-volume restrictions is
quadratic in their one-sided relative mismatch mass, when the radial
kernel is bounded and integrable on the product of the union. -/
theorem normalizedPairEnergy_mismatch_bound (μ : Measure E)
    (K B : Set E) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hv : μ K=μ B) (hfin : μ B≠⊤) (hpos : μ B≠0)
    (J : ℝ → ℝ) (C : ℝ)
    (hInt : Integrable (fun z : E×E => J (dist z.1 z.2))
      (((μ B)⁻¹ • μ.restrict (K∪B)).prod ((μ B)⁻¹ • μ.restrict (K∪B))))
    (hC : ∀ᵐ z : E×E ∂((μ B)⁻¹ • μ.restrict (K∪B)).prod ((μ B)⁻¹ • μ.restrict (K∪B)),
      |J (dist z.1 z.2)|≤C) :
    |pairObservableEnergy (setProbability μ K) (setProbability μ B) J| ≤
      4*C*(μ.real (K\B)/μ.real B)^2 := by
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
  have haMass : a.real univ=μ.real (K\B)/μ.real B := by
    unfold a Measure.real
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,div_eq_inv_mul]
  have hs : μ (K\B)=μ (B\K) := measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hv
    (measure_ne_top_of_subset inter_subset_right hfin)
  have hbMass : b.real univ=μ.real (K\B)/μ.real B := by
    unfold b Measure.real
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,←hs,ENNReal.toReal_mul,
      ENNReal.toReal_inv,div_eq_inv_mul]
  rw [←hsplitK,←hsplitB]
  apply pairObservableEnergy_mismatch_bound u a b J C _ haMass hbMass
  · rwa [hU]
  · rwa [hU]

#print axioms normalizedPairEnergy_mismatch_bound
end
end PowerDistance
