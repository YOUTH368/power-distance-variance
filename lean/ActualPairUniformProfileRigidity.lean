import ActualAxisUniformUpgrade
import ActualShiftedHausdorffRigidity
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace PowerDistance
open ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full actual locally uniform cone--paraboloid profile for any compact
fixed shifted pair and every sharp Hausdorff saturation family. -/
theorem actualShiftedHausdorff_uniform_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedPairCovarianceHausdorffRatio (K i) a b s t) l
      (𝓝 (shiftedMixedLocalFactor e₀ a b s t*outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) ∧
      ∀ R:ℝ, ∀ ε>0, ∀ᶠ i in l, ∀ x ∈ closedBall (0:(ℝ∙e i)ᗮ) R,
        |normalizedTopHeight (axisProductBody (K i) (e i) (he i)) (geometryHausdorffHeight (K i)) x-
          calibratedFullProfile (Module.finrank ℝ (ℝ∙e i)ᗮ)
          (calibratedRadius (Module.finrank ℝ E:ℝ)) x|<ε := by
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedPairCovarianceDeficit S a b s t)
    (actualShiftedBoundaryFactor_pos e₀ he₀ hd ha hb hs0 hs1 ht0 ht1)
    (actualOutwardCoefficient_pos e₀ hd).le hAdm hCenter hPos hH
    (fun ε hε=>geometryMomentRatio_eventual_lower e₀ he₀ hd K hAdm hPos hH hε)
    (fun ε hε=>shiftedPairGeometry_shell_lower e₀ he₀ hd ha hb hs0 hs1 ht0 ht1 hε) hD
  obtain ⟨e,he,hAp,hI⟩ := geometry_moment_optimal_profile_rigidity e₀ he₀ hd K hAdm hPos hH hRatio
  have hMode : ∀ᶠ i in l,(1:ℝ)=1 ∨ (1:ℝ)=2 ∧ originSymmetric (K i) :=
    Eventually.of_forall fun _=>Or.inl rfl
  have hA := fun R hR=>geometry_moment_optimal_annular_axis_L2 e₀ he₀ hd K hAdm zero_lt_one hMode hPos hH
    (by simpa only [one_mul] using hRatio) e he hAp (R:=R) hR
  exact ⟨e,he,hAp,actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH e he hAp hI hA⟩

/-- Both antipodal actual profiles converge locally uniformly at the
doubled sharp Hausdorff coefficient in the centrally symmetric class. -/
theorem actualShiftedSymmetricHausdorff_uniform_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedPairCovarianceHausdorffRatio (K i) a b s t) l
      (𝓝 (shiftedMixedLocalFactor e₀ a b s t*(2*outwardSharpMomentCoefficient e₀)))) :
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
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedPairCovarianceDeficit S a b s t)
    (actualShiftedBoundaryFactor_pos e₀ he₀ hd ha hb hs0 hs1 ht0 ht1)
    (mul_nonneg zero_le_two (actualOutwardCoefficient_pos e₀ hd).le) hAdm hCenter hPos hH
    (fun ε hε=>geometrySymmetricMomentRatio_eventual_lower e₀ he₀ hd K hAdm hSym hPos hH hε)
    (fun ε hε=>shiftedPairGeometry_shell_lower e₀ he₀ hd ha hb hs0 hs1 ht0 ht1 hε) hD
  obtain ⟨e,he,hAp,hI,hIN⟩ := geometry_symmetric_moment_optimal_antipodal_rigidity e₀ he₀ hd K hAdm hSym hPos hH hRatio
  have hMode : ∀ᶠ i in l,(2:ℝ)=1 ∨ (2:ℝ)=2 ∧ originSymmetric (K i) :=
    hSym.mono fun _ hs=>Or.inr ⟨rfl,hs⟩
  have hA := fun R hR=>geometry_moment_optimal_annular_axis_L2 e₀ he₀ hd K hAdm (by norm_num : (0:ℝ)<2) hMode hPos hH hRatio
    e he (hAp.mono fun _ h=>h.1) (R:=R) hR
  have hAN := fun R hR=>geometry_moment_optimal_annular_axis_L2 e₀ he₀ hd K hAdm (by norm_num : (0:ℝ)<2) hMode hPos hH hRatio
    (fun i=>-e i) (fun i=>by simpa only [norm_neg] using he i) (hAp.mono fun _ h=>h.2) (R:=R) hR
  refine ⟨e,he,hAp,?_⟩
  intro R ε hε
  have hPlus := actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH e he
    (hAp.mono fun _ h=>h.1) hI hA R ε hε
  have hNeg := actual_axis_profile_uniform_upgrade e₀ he₀ hd K hAdm hPos hH (fun i=>-e i)
    (fun i=>by simpa only [norm_neg] using he i) (hAp.mono fun _ h=>h.2) hIN
    hAN R ε hε
  exact hPlus.and hNeg

#print axioms actualShiftedHausdorff_uniform_profile_rigidity
#print axioms actualShiftedSymmetricHausdorff_uniform_profile_rigidity
end PowerDistance
