import ActualAxisUniformUpgrade
import ActualMixtureAnnularRigidity
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace PowerDistance
open ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full actual locally uniform cone--paraboloid profile for any compact
positive parameter mixture and every sharp Hausdorff saturation family. -/
theorem actualShiftedMixtureHausdorff_uniform_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedMixtureHausdorffRatio (K i) lam) l
      (𝓝 (shiftedMixtureLocalFactor e₀ lam*outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) ∧
      ∀ R:ℝ, ∀ ε>0, ∀ᶠ i in l, ∀ x ∈ closedBall (0:(ℝ∙e i)ᗮ) R,
        |normalizedTopHeight (axisProductBody (K i) (e i) (he i)) (geometryHausdorffHeight (K i)) x-
          calibratedFullProfile (Module.finrank ℝ (ℝ∙e i)ᗮ)
          (calibratedRadius (Module.finrank ℝ E:ℝ)) x|<ε := by
  obtain ⟨e,he,hAp,hI,hA⟩ := actualShiftedMixtureHausdorff_annular_profile_rigidity
    e₀ he₀ hd hL lam hlam K hAdm hCenter hPos hH hD
  exact ⟨e,he,hAp,actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH e he hAp hI hA⟩

/-- Both antipodal actual profiles converge locally uniformly at the
doubled sharp Hausdorff coefficient in the centrally symmetric class. -/
theorem actualShiftedMixtureSymmetricHausdorff_uniform_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedMixtureHausdorffRatio (K i) lam) l
      (𝓝 (shiftedMixtureLocalFactor e₀ lam*(2*outwardSharpMomentCoefficient e₀)))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i ∧
        (1+geometryHausdorffHeight (K i))•(-e i)∈K i) ∧
      ∀ R:ℝ, ∀ ε>0, ∀ᶠ i in l,
        (∀ x ∈ closedBall (0:(ℝ∙e i)ᗮ) R,
          |normalizedTopHeight (axisProductBody (K i) (e i) (he i)) (geometryHausdorffHeight (K i)) x-
            calibratedFullProfile (Module.finrank ℝ (ℝ∙e i)ᗮ)
            (calibratedRadius (Module.finrank ℝ E:ℝ)) x|<ε) ∧
        (∀ x ∈ closedBall (0:(ℝ∙(-e i))ᗮ) R,
          |normalizedTopHeight (axisProductBody (K i) (-e i) (by simpa using he i))
            (geometryHausdorffHeight (K i)) x-
            calibratedFullProfile (Module.finrank ℝ (ℝ∙(-e i))ᗮ)
            (calibratedRadius (Module.finrank ℝ E:ℝ)) x|<ε) := by
  obtain ⟨e,he,hAp,hI,hIN,hA⟩ := actualShiftedMixtureSymmetricHausdorff_annular_profile_rigidity
    e₀ he₀ hd hL lam hlam K hAdm hSym hCenter hPos hH hD
  refine ⟨e,he,hAp,?_⟩
  intro R ε hε
  have hPlus := actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH e he
    (hAp.mono fun _ h=>h.1) hI (fun S hS=>(hA S hS).1) R ε hε
  have hNeg := actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH (fun i=>-e i)
    (fun i=>by simpa only [norm_neg] using he i) (hAp.mono fun _ h=>h.2) hIN
    (fun S hS=>(hA S hS).2) R ε hε
  exact hPlus.and hNeg

#print axioms actualShiftedMixtureHausdorff_uniform_profile_rigidity
#print axioms actualShiftedMixtureSymmetricHausdorff_uniform_profile_rigidity
end PowerDistance
