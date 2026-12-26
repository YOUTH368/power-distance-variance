/- SPDX-License-Identifier: MIT -/
import LayerCakeRadius
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory Real
open scoped InnerProductSpace ENNReal

namespace PowerDistance
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Unit ball in orthogonal product coordinates, using the squared
Hilbert norm rather than the product max norm. -/
def axialProductBall (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  {p | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.1^2+‖p.2‖^2  ≤  1}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem measurableSet_axialProductBall : MeasurableSet (axialProductBall F) := by
  unfold axialProductBall
  have hc : Continuous (fun p : ℝ×F => p.1^2+‖p.2‖^2) := by fun_prop
  exact (measurableSet_Icc.preimage continuous_fst.measurable).inter
    (isClosed_le hc continuous_const).measurableSet

/-- Exact marginal of actual product Haar ball for any continuous
scalar test, including the noninteger cross-sectional exponent. -/
theorem axialProductBall_projection (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ p : ℝ×F in axialProductBall F, g p.1
      ∂((volume:Measure ℝ).prod (volume:Measure F))) =
    (volume:Measure F).real (closedBall (0:F) 1) *
      (∫ s in Icc (-1:ℝ) 1, g s*(1-s^2)^((Module.finrank ℝ F:ℝ)/2)) := by
  let T := axialProductBall F
  let I := Icc (-1:ℝ) 1
  let μ := (volume:Measure ℝ).prod (volume:Measure F)
  let f : ℝ×F → ℝ := fun p => g p.1
  let V := (volume:Measure F).real (closedBall (0:F) 1)
  let k := (Module.finrank ℝ F:ℝ)/2
  have hT : MeasurableSet T := measurableSet_axialProductBall
  have hI : MeasurableSet I := measurableSet_Icc
  have hsub : T ⊆ I ×ˢ closedBall (0:F) 1 := by
    intro p hp
    change p.1∈I ∧ p.1^2+‖p.2‖^2  ≤  1 at hp
    refine ⟨hp.1,?_⟩
    rw [mem_closedBall,dist_zero_right]
    nlinarith [hp.2,sq_nonneg p.1,norm_nonneg p.2]
  have hfin : μ T ≠ ∞ := by
    apply measure_ne_top_of_subset hsub
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
  have hfint : IntegrableOn f T μ := by
    apply Integrable.of_bound (hg.comp continuous_fst).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hT] with p hp
    exact hC p.1 hp.1
  have hIndicator : Integrable (T.indicator f) μ := (integrable_indicator_iff hT).2 hfint
  have hslice (s : ℝ) :
      (∫ w : F, T.indicator f (s,w)) =
      I.indicator (fun s => V*(g s*(1-s^2)^k)) s := by
    by_cases hs : s∈I
    · rw [indicator_of_mem hs]
      have hsSq : s^2  ≤  1 := by
        nlinarith [mul_nonneg (show 0 ≤ s+1 by linarith [hs.1]) (show 0 ≤ 1-s by linarith [hs.2])]
      have hA : 0  ≤  1-s^2 := sub_nonneg.mpr hsSq
      let r := √(1-s^2)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hsec (w : F) : (s,w)∈T ↔ w∈closedBall 0 r := by
        change s∈I ∧ s^2+‖w‖^2  ≤  1 ↔ _
        rw [and_iff_right hs,mem_closedBall,dist_zero_right]
        have he : r^2=1-s^2 := Real.sq_sqrt hA
        constructor
        · intro h
          exact (sq_le_sq₀ (norm_nonneg w) hr).mp (by linarith)
        · intro h
          have hsq := (sq_le_sq₀ (norm_nonneg w) hr).mpr h
          linarith
      have hEq (w : F) : T.indicator f (s,w) =
          (closedBall (0:F) r).indicator (fun _ : F => g s) w := by
        by_cases hw : w∈closedBall (0:F) r
        · rw [indicator_of_mem ((hsec w).mpr hw),indicator_of_mem hw]
        · rw [indicator_of_notMem (fun h => hw ((hsec w).mp h)),indicator_of_notMem hw]
      simp_rw [hEq]
      rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
        Measure.addHaar_real_closedBall' (volume:Measure F) 0 hr]
      have hPow : r^Module.finrank ℝ F=(1-s^2)^k := by
        unfold r k
        rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hA]
        congr 1
        ring
      rw [hPow]
      unfold V
      ring
    · rw [indicator_of_notMem hs]
      have hEq (w : F) : T.indicator f (s,w)=0 :=
        indicator_of_notMem (fun hw => hs hw.1) _
      simp_rw [hEq]
      exact integral_zero F ℝ
  change (∫ p : ℝ×F in T, f p ∂μ) =
    V*(∫ s in I, g s*(1-s^2)^k)
  rw [←integral_indicator hT,integral_prod _ hIndicator]
  simp_rw [hslice]
  rw [integral_indicator hI,integral_const_mul]

section Ambient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact orthogonal Haar product coordinate construction, extracted
unchanged in substance from the earlier proven §28
InwardCapActualHaarMoment.exists_cap_coordinates. -/
theorem exists_axial_power_coordinates (e : E) (he : ‖e‖=1) :
    let L : Submodule ℝ E := ℝ ∙ e
    ∃ F : E → ℝ × Lᗮ,
      MeasurePreserving F (volume : Measure E)
        ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) ∧
      (∀ x, (F x).1 = ⟪e,x⟫_ℝ) ∧
      (∀ x, (F x).1^2+‖(F x).2‖^2 = ‖x‖^2) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  let J : E ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) := L.orthogonalDecomposition
  let G : E → L × Lᗮ := fun x => WithLp.ofLp (J x)
  have hG : MeasurePreserving G (volume : Measure E) (volume : Measure (L × Lᗮ)) :=
    (WithLp.volume_preserving_ofLp L Lᗮ).comp J.measurePreserving
  let A : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  let F : E → ℝ × Lᗮ := fun x => (A.symm (G x).1,(G x).2)
  have hG' : MeasurePreserving G (volume : Measure E)
      ((volume : Measure L).prod (volume : Measure Lᗮ)) := by
    rwa [←Measure.volume_eq_prod]
  have hP := A.symm.measurePreserving.prod (MeasurePreserving.id (volume : Measure Lᗮ))
  have hF : MeasurePreserving F (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) := hP.comp hG'
  have hdecomp (x:E) : ((G x).1:E)+((G x).2:E)=x := by
    exact J.symm_apply_apply x
  have hA (x:E) : ((F x).1 • e : E)=((G x).1:E) := by
    exact congrArg Subtype.val (A.apply_symm_apply (G x).1)
  have hdecomp' (x:E) : (F x).1 • e + ((F x).2:E) = x := by
    rw [hA]
    exact hdecomp x
  have horth (x:E) : ⟪e,((F x).2:E)⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (G x).2.property
  refine ⟨F,hF,?_,?_⟩
  · intro x
    conv_rhs => rw [←hdecomp' x]
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,horth]
    ring
  · intro x
    have ho : ⟪(F x).1 • e,((F x).2:E)⟫_ℝ = 0 := by rw [real_inner_smul_left,horth,mul_zero]
    have hN := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [hdecomp',norm_smul,Real.norm_eq_abs,he,mul_one] at hN
    simp only [←pow_two, sq_abs] at hN
    exact hN.symm

/-- Actual ambient-ball projection density for every unit direction
and continuous scalar test; no dimension-specific ball-volume
constant is needed. -/
theorem ambientBall_projection_density (e : E) (he : ‖e‖=1)
    (g : ℝ → ℝ) (hg : Continuous g) :
    let L : Submodule ℝ E := ℝ ∙ e
    (∫ x : E in closedBall (0:E) 1, g ⟪e,x⟫_ℝ) =
      (volume:Measure Lᗮ).real (closedBall (0:Lᗮ) 1) *
      (∫ s in Icc (-1:ℝ) 1, g s*(1-s^2)^(((Module.finrank ℝ E:ℝ)-1)/2)) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨F,hF,hax,hN⟩ := exists_axial_power_coordinates e he
  change MeasurePreserving F (volume : Measure E)
    ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) at hF
  let T := axialProductBall Lᗮ
  have hpre : F ⁻¹' T = closedBall (0:E) 1 := by
    ext x
    change ((F x).1 ∈ Icc (-1:ℝ) 1 ∧ (F x).1^2+‖(F x).2‖^2 ≤ 1) ↔
      x∈closedBall (0:E) 1
    rw [hN,hax,mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨ha,hb⟩
      nlinarith [norm_nonneg x]
    · intro hn
      have hAbs : |⟪e,x⟫_ℝ| ≤ 1 := by
        calc
          _  ≤  ‖e‖*‖x‖ := abs_real_inner_le_norm _ _
          _  ≤  1 := by simpa [he] using hn
      exact ⟨abs_le.mp hAbs,by nlinarith [norm_nonneg x]⟩
  let f : ℝ×Lᗮ → ℝ := fun p => g p.1
  have hf : AEStronglyMeasurable f ((volume : Measure E).map F) :=
    (hg.comp continuous_fst).aestronglyMeasurable
  have hmap := setIntegral_map (μ:=(volume : Measure E))
    (measurableSet_axialProductBall (F:=Lᗮ)) hf hF.measurable.aemeasurable
  rw [hF.map_eq,hpre] at hmap
  have hfun (x:E) : f (F x)=g ⟪e,x⟫_ℝ := congrArg g (hax x)
  simp_rw [hfun] at hmap
  rw [←hmap]
  have he0 : e ≠ 0 := by intro h;simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : Module.finrank ℝ Lᗮ + 1 = Module.finrank ℝ E := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have hcast : (Module.finrank ℝ Lᗮ:ℝ)+1=(Module.finrank ℝ E:ℝ) := by exact_mod_cast hperp
  have hexp : (Module.finrank ℝ Lᗮ:ℝ)/2 = ((Module.finrank ℝ E:ℝ)-1)/2 := by linarith
  change (∫ p : ℝ×Lᗮ in T, f p ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)))=_
  rw [axialProductBall_projection g hg,hexp]

/-- Actual projected-ball potential (unnormalized Haar volume), one
coordinate in a unit direction. -/
def ambientAxialPowerPotential (e : E) (q u : ℝ) : ℝ :=
  ∫ x : E in closedBall (0:E) 1, |√u-⟪e,x⟫_ℝ|^q

theorem ambientAxialPowerPotential_eq (e : E) (he : ‖e‖=1) (q u : ℝ) (hq : 0 ≤ q) :
    let L : Submodule ℝ E := ℝ ∙ e
    ambientAxialPowerPotential e q u =
      (volume:Measure Lᗮ).real (closedBall (0:Lᗮ) 1) *
      projectedPowerPotential (((Module.finrank ℝ E:ℝ)-1)/2) q u := by
  dsimp only
  unfold ambientAxialPowerPotential projectedPowerPotential
  have hc : Continuous (fun t : ℝ => |√u-t|^q) :=
    (Real.continuous_rpow_const hq).comp ((continuous_const.sub continuous_id).abs)
  exact ambientBall_projection_density e he _ hc

theorem ambientAxialPowerPotential_concave (e : E) (he : ‖e‖=1)
    (hd : 2  ≤  Module.finrank ℝ E) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (ambientAxialPowerPotential e q) := by
  let L : Submodule ℝ E := ℝ ∙ e
  let V := (volume:Measure Lᗮ).real (closedBall (0:Lᗮ) 1)
  let k := ((Module.finrank ℝ E:ℝ)-1)/2
  have hd' : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hk : 0<k := by dsimp [k];linarith
  have hfun : ambientAxialPowerPotential e q = fun u => V*projectedPowerPotential k q u :=
    funext (fun u => ambientAxialPowerPotential_eq e he q u (by linarith))
  rw [hfun]
  exact (projectedPowerPotential_concave hk hq1 hq2).smul (by unfold V;positivity)

theorem ambientAxialPowerPotential_convex (e : E) (he : ‖e‖=1)
    (hd : 2  ≤  Module.finrank ℝ E) {q : ℝ} (hq : 2 ≤ q) :
    ConvexOn ℝ (Ici 0) (ambientAxialPowerPotential e q) := by
  let L : Submodule ℝ E := ℝ ∙ e
  let V := (volume:Measure Lᗮ).real (closedBall (0:Lᗮ) 1)
  let k := ((Module.finrank ℝ E:ℝ)-1)/2
  have hd' : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hk : 0<k := by dsimp [k];linarith
  have hfun : ambientAxialPowerPotential e q = fun u => V*projectedPowerPotential k q u :=
    funext (fun u => ambientAxialPowerPotential_eq e he q u (by linarith))
  rw [hfun]
  exact (projectedPowerPotential_convex hk hq).smul (by unfold V;positivity)

end Ambient

#print axioms axialProductBall_projection
#print axioms exists_axial_power_coordinates
#print axioms ambientBall_projection_density
#print axioms ambientAxialPowerPotential_eq
#print axioms ambientAxialPowerPotential_concave
#print axioms ambientAxialPowerPotential_convex
end PowerDistance
