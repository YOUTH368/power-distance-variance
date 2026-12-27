/- SPDX-License-Identifier: MIT -/
import ActualConvexAngularSaturation
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem diracPairIntegral_polarize {L:ℝ} (f:ShiftParams L×ShiftParams L→ℝ) (u v:ShiftParams L) :
    (∫ z,f z ∂((Measure.dirac u+Measure.dirac v).prod (Measure.dirac u+Measure.dirac v))) -
    (∫ z,f z ∂((Measure.dirac u).prod (Measure.dirac u))) -
    (∫ z,f z ∂((Measure.dirac v).prod (Measure.dirac v))) = f (u,v)+f (v,u) := by
  let _ : MeasurableSingletonClass (ShiftParams L) := inferInstanceAs (MeasurableSingletonClass {t:ℝ×ℝ // 0≤t.1 ∧ t.1≤L ∧ 1≤t.2 ∧ t.2≤2})
  rw [Measure.add_prod,Measure.prod_add,Measure.prod_add]
  simp only [Measure.dirac_prod_dirac]
  have hi (w:ShiftParams L×ShiftParams L) : Integrable f (Measure.dirac w) := integrable_dirac (by simp)
  rw [integral_add_measure ((hi _).add_measure (hi _)) ((hi _).add_measure (hi _)),
    integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pairObservableCovariance_comm_real (μ:Measure E) (f g:ℝ→ℝ) :
    pairObservableCovariance μ f g=pairObservableCovariance μ g f := by
  unfold pairObservableCovariance
  congr 1
  funext z
  ring

theorem shiftedMixedLocalFactor_comm_real (e:E) (a b s t:ℝ) :
    shiftedMixedLocalFactor e a b s t=shiftedMixedLocalFactor e b a t s := by
  have h : mixedUnitBoundaryFactor e a b s t=mixedUnitBoundaryFactor e b a t s := by
    unfold mixedUnitBoundaryFactor
    congr 1
    funext y
    unfold mixedBoundaryDeriv
    ring
  unfold shiftedMixedLocalFactor covarianceLocalFactor
  rw [h]
  ring

/-- Polarization of the actual compact-mixture local coefficient with
Dirac measures at two parameter values. -/
theorem shiftedMixtureLocalFactor_dirac_polarize (e:E) {L:ℝ} (u v:ShiftParams L) :
    shiftedMixtureLocalFactor e (Measure.dirac u+Measure.dirac v)-
    shiftedMixtureLocalFactor e (Measure.dirac u)-shiftedMixtureLocalFactor e (Measure.dirac v)=
    2*shiftedMixedLocalFactor e u.val.1 v.val.1 (u.val.2/2) (v.val.2/2) := by
  unfold shiftedMixtureLocalFactor
  rw [diracPairIntegral_polarize]
  dsimp only
  rw [shiftedMixedLocalFactor_comm_real e v.val.1 u.val.1 (v.val.2/2) (u.val.2/2)]
  ring

/-- Polarization of actual mixture variances via the proved double
covariance identity, on bounded probability laws. -/
theorem shiftedMixtureCovariance_dirac_polarize (μ:Measure E) [IsProbabilityMeasure μ]
    {L R:ℝ} (hL:0≤L) (hR:0≤R) (hμ:∀ᵐ x∂μ,‖x‖≤R)
    (u v:ShiftParams L) :
    pairObservableCovariance μ (shiftMixture (Measure.dirac u+Measure.dirac v)) (shiftMixture (Measure.dirac u+Measure.dirac v))-
    pairObservableCovariance μ (shiftMixture (Measure.dirac u)) (shiftMixture (Measure.dirac u))-
    pairObservableCovariance μ (shiftMixture (Measure.dirac v)) (shiftMixture (Measure.dirac v))=
    2*pairObservableCovariance μ (shiftFamily u) (shiftFamily v) := by
  rw [shiftedMixture_variance_identity hL (by positivity : 0≤R+R) μ _ (bounded_pair_distance_ae μ hμ),
    shiftedMixture_variance_identity hL (by positivity : 0≤R+R) μ _ (bounded_pair_distance_ae μ hμ),
    shiftedMixture_variance_identity hL (by positivity : 0≤R+R) μ _ (bounded_pair_distance_ae μ hμ)]
  rw [diracPairIntegral_polarize]
  dsimp only
  rw [pairObservableCovariance_comm_real μ (shiftFamily v) (shiftFamily u)]
  ring

#print axioms shiftedMixtureCovariance_dirac_polarize

#print axioms diracPairIntegral_polarize
#print axioms pairObservableCovariance_comm_real
#print axioms shiftedMixedLocalFactor_comm_real
#print axioms shiftedMixtureLocalFactor_dirac_polarize
end
end PowerDistance
