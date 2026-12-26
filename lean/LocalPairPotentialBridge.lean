/- SPDX-License-Identifier: MIT -/
import WeightedRadialPotentialResidual
import TransformedPairCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

def setProbability (μ : Measure E) (K : Set E) : Measure E :=
  (μ K)⁻¹ • μ.restrict K

omit [MetricSpace E] in
theorem setProbability_finite (μ : Measure E) (K : Set E)
    (hfin : μ K≠⊤) (hpos : μ K≠0) : IsFiniteMeasure (setProbability μ K) := by
  refine ⟨?_⟩
  unfold setProbability
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos) hfin)

/-- Fubini for the actual radial pair moment of a normalized restriction
against the reference law, with a specified radial potential. -/
theorem pairObservableCross_normalized_eq (μ ν : Measure E) [SFinite ν]
    (K : Set E) (J : ℝ → ℝ) (P : E → ℝ)
    (hfin : μ K≠⊤) (hpos : μ K≠0)
    (hInt : Integrable (fun z : E×E => J (dist z.1 z.2))
      ((setProbability μ K).prod ν))
    (hP : ∀ x, (∫ y, J (dist x y) ∂ν)=P x) :
    pairObservableCross (setProbability μ K) ν J =
      (∫ x in K, P x ∂μ)/μ.real K := by
  let _ : IsFiniteMeasure (setProbability μ K) := setProbability_finite μ K hfin hpos
  unfold pairObservableCross
  rw [integral_prod _ hInt]
  simp_rw [hP]
  rw [setProbability,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rfl

/-- Actual signed cross-moment local estimate with the equal-volume
weighted radial deficit, conditional on the reference law's radial
potential having an ordinary boundary derivative and on integrability.
The shell condition is only needed on the symmetric difference.
This is not an assertion of the derivative for specific shifted kernels. -/
theorem localPairPotentialResidual (μ : Measure E) (r : E → ℝ)
    (J P : ℝ → ℝ) (I : ℝ) (hP : HasDerivAt P I 1)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ {K B : Set E} (_hK : MeasurableSet K) (_hB : MeasurableSet B)
      (_hKfin : μ K≠⊤) (_hBfin : μ B≠⊤) (_hv : μ K=μ B)
      (_hvol : 0<μ.real B)
      (_hfK : IntegrableOn (fun x => P (r x)) K μ)
      (_hfB : IntegrableOn (fun x => P (r x)) B μ)
      (_hgK : IntegrableOn (fun x => (r x)^2-1) K μ)
      (_hgB : IntegrableOn (fun x => (r x)^2-1) B μ)
      (_hOut : ∀ x∈K\B, 1≤r x ∧ |r x-1|<δ)
      (_hIn : ∀ x∈B\K, 0≤r x ∧ r x≤1 ∧ |r x-1|<δ)
      (_hIntK : Integrable (fun z : E×E => J (dist z.1 z.2))
        ((setProbability μ K).prod (setProbability μ B)))
      (_hIntB : Integrable (fun z : E×E => J (dist z.1 z.2))
        ((setProbability μ B).prod (setProbability μ B)))
      (_hRadial : ∀ x, (∫ y, J (dist x y) ∂setProbability μ B)=P (r x)),
      let G := ((∫ x in K,(r x)^2-1 ∂μ)-(∫ x in B,(r x)^2-1 ∂μ))/μ.real B
      |2*(pairObservableCross (setProbability μ K) (setProbability μ B) J-
          pairObservableMoment (setProbability μ B) J)-I*G|≤ε*G := by
  obtain ⟨δ,hδ,h⟩ := weightedRadialPotentialResidual μ r P I hP hε
  refine ⟨δ,hδ,?_⟩
  intro K B hK hB hKfin hBfin hv hvol hfK hfB hgK hgB hOut hIn hIntK hIntB hRadial
  have hBpos : μ B≠0 := by
    intro he
    simp [Measure.real,he] at hvol
  have hKpos : μ K≠0 := hv.trans_ne hBpos
  let _ : IsFiniteMeasure (setProbability μ B) := setProbability_finite μ B hBfin hBpos
  have hKcross := pairObservableCross_normalized_eq μ (setProbability μ B) K J
    (fun x => P (r x)) hKfin hKpos hIntK hRadial
  have hBcross := pairObservableCross_normalized_eq μ (setProbability μ B) B J
    (fun x => P (r x)) hBfin hBpos hIntB hRadial
  have hm : pairObservableMoment (setProbability μ B) J =
    pairObservableCross (setProbability μ B) (setProbability μ B) J := rfl
  dsimp only
  rw [hm,hKcross,hBcross,show μ.real K=μ.real B from congrArg ENNReal.toReal hv]
  have hres := h hK hB hKfin hBfin hv hvol hfK hfB hgK hgB hOut hIn
  simpa only [mul_div_assoc,sub_div] using hres

#print axioms setProbability_finite
#print axioms pairObservableCross_normalized_eq
#print axioms localPairPotentialResidual
end
end PowerDistance
