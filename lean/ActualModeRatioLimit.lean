/- SPDX-License-Identifier: MIT -/
import ActualSmoothMixtureVarianceLimit
import AngularModeDiagonalJoin
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For one actual smooth balanced even angular mode, the complete physical
relative-volume variance ratio converges to its explicit angular coefficient. -/
theorem actual_smoothMode_ratio_limit
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (hmean:(∫ u,f u∂(ballDirectionProb:Measure E))=0)
    (hAbsPos:0<∫ u,|f u|∂(ballDirectionProb:Measure E))
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    let σ:Measure E:=ballDirectionProb
    let k:=shiftedMixtureLocalFactor e lam
    let d:ℝ:=Module.finrank ℝ E
    let m₁:=∫ u,|f u|∂σ
    let m₂:=∫ u,(f u)^2∂σ
    let J:=shiftedMixtureEffectiveKernel (E:=E) lam
    let A:=∫ z:E×E,f z.1*f z.2*J (dist z.1 z.2) ∂(σ.prod σ)
    Tendsto (fun t:ℝ=>shiftedMixtureVarianceDeficit (smoothNormalizedBody f t) lam/
      (geometryMismatch (smoothNormalizedBody f t))^2) (𝓝[>] 0)
      (𝓝 ((k*d/4*m₂+d^2/4*A)/(d/4*m₁)^2)) := by
  dsimp only
  let σ:Measure E:=ballDirectionProb
  let d:ℝ:=Module.finrank ℝ E
  let k:=shiftedMixtureLocalFactor e lam
  let m₁:=∫ u,|f u|∂σ
  let m₂:=∫ u,(f u)^2∂σ
  let J:=shiftedMixtureEffectiveKernel (E:=E) lam
  let A:=∫ z:E×E,f z.1*f z.2*J (dist z.1 z.2) ∂(σ.prod σ)
  let F:=smoothNormalizedProfileLimit f
  let δ:=fun t:ℝ=>geometryMismatch (smoothNormalizedBody f t)
  let D:=fun t:ℝ=>shiftedMixtureVarianceDeficit (smoothNormalizedBody f t) lam
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hm₁ : 0 < m₁ := hAbsPos
  have hF (u:E) : F u=-(d/2)*f u := by
    dsimp [F,smoothNormalizedProfileLimit,d]
    rw [hmean,sub_zero]
  have hA₁ : (∫ u,|F u|∂σ)=(d/2)*m₁ := by
    simp_rw [hF,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤d/2)]
    rw [integral_const_mul]
  have hFpos : 0<∫ u,|F u|∂σ := by rw [hA₁]; positivity
  have hA₂ : (∫ u,(F u)^2∂σ)=(d/2)^2*m₂ := by
    simp_rw [hF,mul_pow,neg_sq]
    rw [integral_const_mul]
  have hA₃ : (∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))=d^2/4*A := by
    have hh (z:E×E) : F z.1*F z.2*J (dist z.1 z.2)=
        (d^2/4)*(f z.1*f z.2*J (dist z.1 z.2)) := by rw [hF,hF]; ring
    simp_rw [hh]
    rw [integral_const_mul]
  have hI := (actual_smoothNormalized_moment_mismatch_limit f hf heven (show 0<Module.finrank ℝ E by omega)).1
  change Tendsto (fun t=>δ t/t) (𝓝[>] 0) (𝓝 ((∫ u,|F u|∂σ)/2)) at hI
  rw [hA₁] at hI
  have hI' : Tendsto (fun t=>δ t/t) (𝓝[>] 0) (𝓝 (d/4*m₁)) := by
    rw [show d/2*m₁/2=d/4*m₁ by ring] at hI
    exact hI
  have hV := actual_smoothNormalized_mixture_variance_limit f hf heven e he hd hL lam hFpos
  change Tendsto (fun t=>D t/t^2) (𝓝[>] 0) (𝓝 (k*((∫ u,(F u)^2∂σ)/d)+
     ∫ z:E×E,F z.1*F z.2*J (dist z.1 z.2) ∂(σ.prod σ))) at hV
  rw [hA₂,hA₃] at hV
  have hV' : Tendsto (fun t=>D t/t^2) (𝓝[>] 0) (𝓝 (k*d/4*m₂+d^2/4*A)) := by
    convert hV using 1
    field_simp [hd0.ne']
    ring
  have hDen : 0<d/4*m₁ := by positivity
  have hP : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have hδpos : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<δ t := by
    filter_upwards [hP,hI'.eventually (Ioi_mem_nhds hDen)] with t hp hh
    exact ((div_pos_iff.mp hh).resolve_right (fun h=> (not_lt_of_ge hp.le) h.2)).1
  have hRatio := hV'.div (hI'.pow 2) (pow_ne_zero _ hDen.ne')
  apply hRatio.congr'
  filter_upwards [hP,hδpos] with t ht hdt
  change (D t/t^2)/(δ t/t)^2=D t/(δ t)^2
  field_simp [ht.ne',hdt.ne']

#print axioms actual_smoothMode_ratio_limit
end
end PowerDistance
