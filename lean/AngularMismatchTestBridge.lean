/- SPDX-License-Identifier: MIT -/
import ActualRelativeVolumeAmplitude
import PairProjectionEnergy
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actualAngularMismatch_test_exact (K:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1)) (hd:0<Module.finrank ℝ E)
    (hpos:0<geometryMismatch K) (T:BoundedContinuousFunction E ℝ) :
    (∫ x,T (rayDirection x) ∂normalizedVolume (K\closedBall (0:E) 1)) -
      (∫ x,T (rayDirection x) ∂normalizedVolume (closedBall (0:E) 1\K)) =
       2*(∫ u,unitRadialSignedDefect K u*T u ∂(ballDirectionProb:Measure E)) := by
  let μ : Measure E := volume
  let B:=closedBall (0:E) 1
  let σ : Measure E := ballDirectionProb
  let F:=fun x:E=>T (rayDirection x)
  let g:=unitRadialProfile K
  have hB : MeasurableSet B := measurableSet_closedBall
  have hB0 : μ B≠0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠⊤ := hv.trans_ne hBfin
  have hmfin : μ (K\B)≠⊤ := measure_ne_top_of_subset sdiff_subset hKfin
  have hmp : 0<μ.real (K\B) := by
    change 0<μ.real (K\B)/μ.real B at hpos
    exact (div_pos_iff.mp hpos).resolve_right (fun h=>not_lt_of_ge ENNReal.toReal_nonneg h.2) |>.1
  have hs : μ (K\B)=μ (B\K) :=
    measure_sdiff_symm hK.measurableSet.nullMeasurableSet hB.nullMeasurableSet hv (measure_ne_top_of_subset inter_subset_right hBfin)
  have hInt (S:Set E) (hS:μ S≠⊤) : Integrable F (μ.restrict S) := by
    let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS
    exact Integrable.of_bound (T.continuous.measurable.comp measurable_rayDirection).aestronglyMeasurable ‖T‖
      (Eventually.of_forall fun x=>T.norm_coe_le_norm (rayDirection x))
  have hKI := hInt (K∩B) (measure_ne_top_of_subset inter_subset_right hBfin)
  have hAI := hInt (K\B) hmfin
  have hBI := hInt (B\K) (hs ▸ hmfin)
  have hKsplit : (∫ x,F x ∂μ.restrict K)=(∫ x,F x ∂μ.restrict (K∩B))+(∫ x,F x ∂μ.restrict (K\B)) := by
    rw [←integral_add_measure hKI hAI,Measure.restrict_inter_add_sdiff _ hB]
  have hBsplit : (∫ x,F x ∂μ.restrict B)=(∫ x,F x ∂μ.restrict (K∩B))+(∫ x,F x ∂μ.restrict (B\K)) := by
    rw [inter_comm K B,←integral_add_measure (by rwa [inter_comm B K]) hBI,Measure.restrict_inter_add_sdiff _ hK.measurableSet]
  have hδ : geometryMismatch K=μ.real (K\B)/μ.real B := rfl
  have hmapK := actual_unitRadialProfile_angular_law K hK h0 hstar hsub hv hd
  have hmapB : (normalizedVolume B).map rayDirection=σ := rfl
  have hdata := actual_unitRadialProfile_data K hK h0 hstar hsub hv hd
  have hgm : Measurable g := hdata.1
  have hg0 : ∀ u,0≤g u := hdata.2.1
  have hgI : Integrable g σ := hdata.2.2.1
  let _ : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  have hTI : Integrable (fun x=>T x) σ := T.integrable (μ:=σ)
  have hgTI : Integrable (fun x=>g x*T x) σ :=
    by simpa only [mul_comm] using hgI.bdd_mul T.continuous.aestronglyMeasurable (Eventually.of_forall fun x=>T.norm_coe_le_norm x)
  have hKmapInt : (∫ x,F x ∂normalizedVolume K)=∫ x,g x*T x ∂σ := by
    rw [←integral_map measurable_rayDirection.aemeasurable T.continuous.aestronglyMeasurable,hmapK]
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=σ) hgm.ennreal_ofReal
      (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top) (fun x=>T x)]
    simp_rw [ENNReal.toReal_ofReal (hg0 _),smul_eq_mul]
  have hBmapInt : (∫ x,F x ∂normalizedVolume B)=∫ x,T x ∂σ := by
    rw [←integral_map measurable_rayDirection.aemeasurable T.continuous.aestronglyMeasurable,hmapB]
  change (∫ x,F x ∂normalizedVolume (K\B))-(∫ x,F x ∂normalizedVolume (B\K))=_
  unfold normalizedVolume at *
  simp_rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at hKmapInt hBmapInt ⊢
  rw [←hs]
  change (μ.real (K\B))⁻¹*(∫ x,F x ∂μ.restrict (K\B))-(μ.real (K\B))⁻¹*(∫ x,F x ∂μ.restrict (B\K))=_
  rw [hv] at hKmapInt
  change (μ.real B)⁻¹*(∫ x,F x ∂μ.restrict K)=_ at hKmapInt
  change (μ.real B)⁻¹*(∫ x,F x ∂μ.restrict B)=_ at hBmapInt
  have hR : 2*(∫ u,unitRadialSignedDefect K u*T u ∂σ) =
      (geometryMismatch K)⁻¹*((∫ u,g u*T u ∂σ)-(∫ u,T u ∂σ)) := by
    simp only [unitRadialSignedDefect]
    have heq : (fun u=>(g u-1)/(2*geometryMismatch K)*T u) =
        fun u=>(2*geometryMismatch K)⁻¹*(g u*T u-T u) := by funext u; dsimp [g]; ring
    rw [heq,integral_const_mul,integral_sub hgTI hTI]
    field_simp [hpos.ne']
  rw [hR,hδ,←hKmapInt,←hBmapInt,hKsplit,hBsplit]
  have hb : 0<μ.real B := ENNReal.toReal_pos hB0 hBfin
  field_simp [hmp.ne',hb.ne']
  ring

#print axioms actualAngularMismatch_test_exact
end
end PowerDistance
