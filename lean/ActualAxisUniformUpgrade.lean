import ActualAxisProfileTransport
import AnnularMomentRigidity
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized upper graph converges locally uniformly in its
varying transverse spaces. A fixed reference space is used only inside
the proof; the conclusion quantifies over all points on each actual
transverse ball, so it is independent of the auxiliary isometries. -/
theorem actual_axis_profile_uniform_upgrade
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i)
    (hInner:Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0))
    (hAnn:∀ R:ℝ, calibratedRadius (Module.finrank ℝ E:ℝ)≤R →
      Tendsto (fun i=>axisAnnularResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i)) R) l (𝓝 0)) :
    ∀ R:ℝ, ∀ ε>0, ∀ᶠ i in l, ∀ x ∈ closedBall (0:(ℝ∙e i)ᗮ) R,
      |normalizedTopHeight (axisProductBody (K i) (e i) (he i)) (geometryHausdorffHeight (K i)) x-
        calibratedFullProfile (Module.finrank ℝ (ℝ∙e i)ᗮ)
          (calibratedRadius (Module.finrank ℝ E:ℝ)) x|<ε := by
  intro R ε hε
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let S := max R T + 1
  let U := S+1
  let P₀ := (ℝ∙e₀)ᗮ
  let H := fun i => geometryHausdorffHeight (K i)
  let J := fun i => transverseProfileIso e₀ (e i) he₀ (he i)
  let f : ι→P₀→ℝ := fun i x=>normalizedTopHeight (axisProductBody (K i) (e i) (he i)) (H i) (J i x)
  let g : P₀→ℝ := calibratedFullProfile (Module.finrank ℝ P₀) T
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  have hRS : R<S := by dsimp [S]; linarith [le_max_left R T]
  have hST : T≤S := by dsimp [S]; linarith [le_max_right R T]
  have hSU : S<U := by dsimp [U]; linarith
  obtain ⟨hT,hcal⟩ := transverse_calibration e₀ he₀ hd
  have hS0 : 0≤S := hT.le.trans hST
  have hU0 : 0≤U := hS0.trans hSU.le
  have hg : Continuous g := calibratedFullProfile_continuous _ hT hcal
  have hsmall := hH.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hUlim : Tendsto (fun i=>H i*U^2) l (𝓝 0) := by simpa using hH.mul_const (U^2)
  have hUs := hUlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have hData : ∀ᶠ i in l, geometryAdmissible (K i) ∧ 0<H i ∧ H i≤1/2 ∧
      H i*U^2<(1-H i)^2 ∧ closedBall (0:E) (1-H i)⊆K i ∧
      K i⊆closedBall (0:E) (1+H i) ∧ (1+H i)•e i∈K i := by
    filter_upwards [hAdm,hPos,hApex,hsmall,hUs] with i ha hp hap hs hu
    have hsafe : H i*U^2<(1-H i)^2 := by nlinarith only [hu,hs,sq_nonneg (H i-1/2)]
    obtain ⟨hi,ho,_⟩ := compact_convex_hausdorff_annulus_dichotomy
      (K i) ha.1 ha.2.1 ⟨_,hap⟩ hp
    exact ⟨ha,hp,hs.le,hsafe,hi,ho,hap⟩
  have hConcBound : ∀ᶠ i in l, ConcaveOn ℝ (ball (0:P₀) U) (f i) ∧
      ∀ x∈ball (0:P₀) U, |f i x|≤1+2*U^2 := by
    filter_upwards [hData] with i hi
    obtain ⟨ha,hp,hh1,hsafe,hinner,houter,hap⟩ := hi
    obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data (e i) (he i)
    obtain ⟨hcP,hcvP,hiP,hoP,_,_⟩ := ambient_apex_transport_of_coordinates (K i) ha.1 ha.2.1
      (e i) (canonicalAxisCoordinates (e i) (he i)) hF hFe hN hp hh1 hinner houter hap
    obtain ⟨hconc,hbound⟩ := normalizedTopHeight_concave_bounded
      (axisProductBody (K i) (e i) (he i)) hcP hcvP hp hh1 hU0 hsafe hiP hoP
    have hpre : (J i).toLinearMap ⁻¹' ball (0:(ℝ∙e i)ᗮ) U=ball (0:P₀) U := by
      ext x
      change dist (J i x) 0<U ↔ dist x 0<U
      simp only [dist_zero_right,(J i).norm_map]
    have hconc' := hconc.comp_linearMap (J i).toLinearMap
    rw [hpre] at hconc'
    refine ⟨hconc',?_⟩
    intro x hx
    apply hbound
    change x∈(J i).toLinearMap ⁻¹' ball (0:(ℝ∙e i)ᗮ) U
    rwa [hpre]
  have hClosed : ∀ᶠ i in l, IntegrableOn (fun x=> (f i x-g x)^2) (closedBall (0:P₀) S) volume ∧
      (∫ x:P₀ in closedBall 0 S,(f i x-g x)^2) =
      A*(axisTopResidual (K i) (e i) (he i) (H i)+axisAnnularResidual (K i) (e i) (he i) (H i) S) := by
    filter_upwards [hData] with i hi
    obtain ⟨ha,hp,hh1,hsafe,hinner,houter,hap⟩ := hi
    have hsafeS := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hSU.le 2) hp.le).trans_lt hsafe
    exact transported_full_profile_integral (K i) ha.1 ha.2.1 e₀ (e i) he₀ (he i) hd
      hp hh1 hST hsafeS hinner houter hap
  have hClosedLim : Tendsto (fun i=>∫ x:P₀ in closedBall 0 S,(f i x-g x)^2) l (𝓝 0) := by
    have hSum := (hInner.add (hAnn S hST)).const_mul A
    have hEq := hClosed.mono fun _ h=>h.2.symm
    exact (by simpa using hSum : Tendsto (fun i=>A*(axisTopResidual (K i) (e i) (he i) (H i)+
      axisAnnularResidual (K i) (e i) (he i) (H i) S)) l (𝓝 0)).congr' hEq
  have hOpenInt : ∀ᶠ i in l, IntegrableOn (fun x=> (f i x-g x)^2) (ball (0:P₀) S) volume :=
    hClosed.mono fun _ h => h.1.mono_set ball_subset_closedBall
  have hOpenLim : Tendsto (fun i=>∫ x:P₀ in ball 0 S,(f i x-g x)^2) l (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hClosedLim
    · exact Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
    · filter_upwards [hClosed] with i hi
      exact setIntegral_mono_set hi.1 (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall ball_subset_closedBall)
  have hUnif := boundedConcave_L2_haar_uniform volume f g hRS hSU
    (hConcBound.mono fun _ h=>h.1) (hConcBound.mono fun _ h=>h.2) hg.continuousOn hOpenInt hOpenLim ε hε
  filter_upwards [hUnif] with i hi
  intro x hx
  have hy : (J i).symm x∈closedBall (0:P₀) R := by
    rw [mem_closedBall,dist_zero_right,(J i).symm.norm_map]
    simpa [mem_closedBall,dist_zero_right] using hx
  have h := hi ((J i).symm x) hy
  have hm : Module.finrank ℝ P₀=Module.finrank ℝ (ℝ∙e i)ᗮ :=
    (transverse_finrank e₀ he₀).trans (transverse_finrank (e i) (he i)).symm
  unfold f g at h
  rw [(J i).apply_symm_apply] at h
  have hgEq : calibratedFullProfile (E:=P₀) (Module.finrank ℝ P₀) T ((J i).symm x)=
      calibratedFullProfile (Module.finrank ℝ (ℝ∙e i)ᗮ) T x := by
    unfold calibratedFullProfile calibratedTopProfile
    rw [(J i).symm.norm_map,hm]
  rwa [hgEq] at h

#print axioms actual_axis_profile_uniform_upgrade
end SharpMomentGeometry
