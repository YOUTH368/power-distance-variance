import OutwardAnnularAmbientResidual
import ActualTopProfileData
import IsometryTransportCore
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem transverse_finrank (e:E) (he:‖e‖=1) :
    Module.finrank ℝ (ℝ∙e)ᗮ=Module.finrank ℝ E-1 := by
  have he0 : e≠0 := by intro h; simp [h] at he
  have hs : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
  have h := (ℝ∙e).finrank_add_finrank_orthogonal
  omega

omit [MeasurableSpace E] [BorelSpace E] in
def transverseProfileIso (e₀ e:E) (he₀:‖e₀‖=1) (he:‖e‖=1) :
    (ℝ∙e₀)ᗮ ≃ₗᵢ[ℝ] (ℝ∙e)ᗮ :=
  modelIsometry ((transverse_finrank e₀ he₀).trans (transverse_finrank e he).symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem transverse_calibration (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    0<calibratedRadius (Module.finrank ℝ E:ℝ) ∧
    (calibratedRadius (Module.finrank ℝ E:ℝ))^2/2=
      ConeCalibration.b (Module.finrank ℝ (ℝ∙e)ᗮ:ℝ) := by
  let d : ℝ := Module.finrank ℝ E
  let m := Module.finrank ℝ (ℝ∙e)ᗮ
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hmd : m+1=Module.finrank ℝ E := by have h := transverse_finrank e he; dsimp [m]; omega
  have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hmd
  change 0<calibratedRadius d ∧ (calibratedRadius d)^2/2=ConeCalibration.b (m:ℝ)
  constructor
  · unfold calibratedRadius; positivity
  · unfold calibratedRadius
    rw [Real.sq_sqrt (by positivity : 0≤2*(d+2)/d)]
    unfold ConeCalibration.b
    have hm3 : (m:ℝ)+3=d+2 := by linarith
    rw [hmc,hm3]
    ring

/-- Fixed reference coordinates do not change the actual full profile
integral. The two pieces are exactly the already verified cone residual
and annular paraboloid residual, with ambient volume restored. -/
theorem transported_full_profile_integral (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e₀ e:E) (he₀:‖e₀‖=1) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {h R:ℝ} (hh:0<h) (hh1:h≤1/2)
    (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) (hsafe:h*R^2<(1-h)^2)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    let J := transverseProfileIso e₀ e he₀ he
    let P := axisProductBody K e he
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let f := fun x:(ℝ∙e₀)ᗮ => normalizedTopHeight P h (J x)
    let g := calibratedFullProfile (Module.finrank ℝ (ℝ∙e₀)ᗮ) T
    IntegrableOn (fun x => (f x-g x)^2) (closedBall (0:(ℝ∙e₀)ᗮ) R) volume ∧
    (∫ x:(ℝ∙e₀)ᗮ in closedBall 0 R,(f x-g x)^2) =
      (volume:Measure E).real (closedBall 0 1)*
        (axisTopResidual K e he h+axisAnnularResidual K e he h R) := by
  dsimp only
  let J := transverseProfileIso e₀ e he₀ he
  let P := axisProductBody K e he
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let m := Module.finrank ℝ (ℝ∙e)ᗮ
  let m₀ := Module.finrank ℝ (ℝ∙e₀)ᗮ
  let g : (ℝ∙e)ᗮ→ℝ := calibratedFullProfile m T
  let g₀ : (ℝ∙e₀)ᗮ→ℝ := calibratedFullProfile m₀ T
  let F : (ℝ∙e)ᗮ→ℝ := fun x=>(normalizedTopHeight P h x-g x)^2
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  have hm : m₀=m := (transverse_finrank e₀ he₀).trans (transverse_finrank e he).symm
  have hgEq (x:(ℝ∙e₀)ᗮ) : g (J x)=g₀ x := by
    unfold g g₀ calibratedFullProfile calibratedTopProfile
    rw [J.norm_map,hm]
  obtain ⟨hT,hcal⟩ := transverse_calibration e he hd
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,_⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hcont : ContinuousOn F (closedBall (0:(ℝ∙e)ᗮ) R) := by
    have htop := normalizedTopHeight_continuousOn P hcP hcvP hh hh1 hsafe hiP
    have hg := calibratedFullProfile_continuous (E:=(ℝ∙e)ᗮ) m hT hcal
    exact (htop.sub hg.continuousOn).pow 2
  have hInt : IntegrableOn F (closedBall (0:(ℝ∙e)ᗮ) R) volume := hcont.integrableOn_compact (isCompact_closedBall _ _)
  have hJclosed : J ⁻¹' closedBall (0:(ℝ∙e)ᗮ) R=closedBall (0:(ℝ∙e₀)ᗮ) R := by
    rw [isometry_preimage_closedBall,map_zero]
  have hMaps : MapsTo J (closedBall (0:(ℝ∙e₀)ᗮ) R) (closedBall (0:(ℝ∙e)ᗮ) R) :=
    fun x hx => by change x∈J ⁻¹' closedBall 0 R; rwa [hJclosed]
  have hCont₀ := hcont.comp J.continuous.continuousOn hMaps
  have hInt₀ : IntegrableOn (F ∘ J) (closedBall (0:(ℝ∙e₀)ᗮ) R) volume := hCont₀.integrableOn_compact (isCompact_closedBall _ _)
  have hEq : (∫ x:(ℝ∙e₀)ᗮ in closedBall 0 R,F (J x)) =
      ∫ x:(ℝ∙e)ᗮ in closedBall 0 R,F x := by
    have h := J.measurePreserving.setIntegral_preimage_emb
      J.toHomeomorph.measurableEmbedding F (closedBall (0:(ℝ∙e)ᗮ) R)
    rwa [hJclosed] at h
  have hSub : closedBall (0:(ℝ∙e)ᗮ) T⊆closedBall 0 R := closedBall_subset_closedBall hR
  have hDis : Disjoint (closedBall (0:(ℝ∙e)ᗮ) T) (closedBall 0 R\closedBall 0 T) :=
    disjoint_sdiff_right
  have hUnion : closedBall (0:(ℝ∙e)ᗮ) T ∪ (closedBall 0 R\closedBall 0 T)=closedBall 0 R :=
    Set.union_sdiff_cancel hSub
  have hSplit := setIntegral_union hDis (measurableSet_closedBall.diff measurableSet_closedBall)
    (hInt.mono_set hSub) (hInt.mono_set sdiff_subset)
  rw [hUnion] at hSplit
  have hFirst : (∫ x:(ℝ∙e)ᗮ in closedBall 0 T,F x)=
      ∫ x:(ℝ∙e)ᗮ in closedBall 0 T,normalizedTopResidual P h T x := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    have hnorm : ‖x‖≤T := by simpa [mem_closedBall,dist_zero_right] using hx
    unfold F g calibratedFullProfile normalizedTopResidual
    rw [if_pos hnorm]
  have hSecond : (∫ x:(ℝ∙e)ᗮ in closedBall 0 R\closedBall 0 T,F x)=
      ∫ x:(ℝ∙e)ᗮ in closedBall 0 R\closedBall 0 T,normalizedTopEnergy P h x := by
    apply setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
    intro x hx
    have hx' : ¬ ‖x‖≤T := by simpa [mem_closedBall,dist_zero_right] using hx.2
    unfold F g calibratedFullProfile normalizedTopEnergy normalizedTopHeight
    rw [if_neg hx']
    ring
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hPoint (x:(ℝ∙e₀)ᗮ) : F (J x)=(normalizedTopHeight P h (J x)-g₀ x)^2 := by
    unfold F; rw [hgEq]
  change IntegrableOn (fun x => (normalizedTopHeight P h (J x)-g₀ x)^2)
    (closedBall 0 R) volume ∧ _
  have hFun : (F ∘ J)=(fun x => (normalizedTopHeight P h (J x)-g₀ x)^2) := funext hPoint
  constructor
  · rw [←hFun]
    exact hInt₀
  · change (∫ x:(ℝ∙e₀)ᗮ in closedBall 0 R,(normalizedTopHeight P h (J x)-g₀ x)^2)=_
    simp_rw [←hPoint]
    rw [hEq,hSplit,hFirst,hSecond]
    change _ = A*((∫ x:(ℝ∙e)ᗮ in closedBall 0 T,normalizedTopResidual P h T x)/A+
      (∫ x:(ℝ∙e)ᗮ in closedBall 0 R\closedBall 0 T,normalizedTopEnergy P h x)/A)
    field_simp

#print axioms transverse_finrank
#print axioms transverse_calibration
#print axioms transported_full_profile_integral
end OutwardTopGraph
