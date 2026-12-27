/- SPDX-License-Identifier: MIT -/
import ActualModeRatioLimit
import ExplicitAngularAntiWitness
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual relative-volume coefficient is sharp, even for centrally
symmetric compact convex equal-volume bodies. All the angular modes,
smooth convex realizations, true Haar moment and signed kernel limits
are constructed in the preceding modules. Arbitrarily thin shells and
arbitrarily close-to-sharp positive mismatches are supplied. -/
theorem actualShiftedMixtureRelativeVolumeSharp_upper
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {Lmax:ℝ} (hL:0≤Lmax) (lam:Measure (ShiftParams Lmax)) [IsFiniteMeasure lam]
    {ε h:ℝ} (hε:0<ε) (hh:0<h) :
    ∃ K:Set E, IsCompact K ∧ Convex ℝ K ∧
      originSymmetric K ∧ (volume:Measure E) K=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume K)=0 ∧ closedBall (0:E) (1-h)⊆K ∧ K⊆closedBall (0:E) (1+h) ∧
      0<geometryMismatch K ∧
      shiftedMixtureVarianceDeficit K lam/(geometryMismatch K)^2 <
        4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)+ε := by
  let σ:Measure E:=ballDirectionProb
  let d:ℝ:=Module.finrank ℝ E
  let k:=shiftedMixtureLocalFactor e lam
  let J:=shiftedMixtureEffectiveKernel (E:=E) lam
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0 < Module.finrank ℝ E by omega)
  have hd1 : 0 < Module.finrank ℝ E := by omega
  obtain ⟨rot,f,hrot,hanti,hfs,hb,hfe,hmean,hAbs,_⟩ := exists_balancedAngular_antiWitness (E:=E) hd
  have hp : ∀ᶠ n:ℕ in atTop,0<∫ u,|f n u|∂σ := hAbs.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  let F := fun n=>f (n+N)
  let R := fun n=>rot (n+N)
  let m₁:=fun n=>∫ u,|F n u|∂σ
  let m₂:=fun n=>∫ u,(F n u)^2∂σ
  let A:=fun n=>∫ z:E×E,F n z.1*F n z.2*J (dist z.1 z.2)∂(σ.prod σ)
  have hm₁ : Tendsto m₁ atTop (𝓝 1) := hAbs.comp (tendsto_add_atTop_nat N)
  have hm₁pos (n:ℕ) : 0 < m₁ n := hN (n+N) (by omega)
  have hCont (n:ℕ) : ContDiff ℝ 2 (F n) := (hfs (n+N)).of_le le_top
  have hfI (n:ℕ) : Integrable (F n) σ := Integrable.of_bound (hCont n).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun u=>by rw [Real.norm_eq_abs];exact hb (n+N) u)
  have hfI2 (n:ℕ) : Integrable (fun u=>(F n u)^2) σ := by
    apply Integrable.of_bound ((hCont n).continuous.pow 2).aestronglyMeasurable 1
    filter_upwards [] with u
    change ‖(F n u)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (F n u)]
    exact pow_le_one₀ (abs_nonneg _) (hb (n+N) u)
  have hm₂upper (n:ℕ) : m₂ n ≤ 1 := by
    have h := integral_mono (hfI2 n) (integrable_const (1:ℝ)) (fun u=>by
      change (F n u)^2 ≤ 1
      rw [←sq_abs (F n u)]
      exact pow_le_one₀ (abs_nonneg _) (hb (n+N) u))
    simpa [m₂] using h
  have hm₂lower (n:ℕ) : (m₁ n)^2 ≤ m₂ n :=
    radial_abs_integral_sq_le σ (F n) (hfI n) (hfI2 n)
  have hm₂ : Tendsto m₂ atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun n=> (m₁ n)^2) (h:=fun _:ℕ=>(1:ℝ))
    · simpa only [one_pow] using hm₁.pow 2
    · exact tendsto_const_nhds
    · exact Eventually.of_forall hm₂lower
    · exact Eventually.of_forall hm₂upper
  have hJ : Continuous J := shiftedMixtureEffectiveKernel_continuous lam
  have hA : Tendsto A atTop (𝓝 0) := angular_near_identity_pair_cancellation hd1 R
    (fun x=>(hrot x).comp (tendsto_add_atTop_nat N)) F (fun n=>(hCont n).continuous.measurable)
    (fun n u=>hb (n+N) u) (fun n u=>hanti (n+N) u) J hJ
  let K:=fun n t=>smoothNormalizedBody (F n) t
  let T:=fun n t=>shiftedMixtureVarianceDeficit (K n t) lam/(geometryMismatch (K n t))^2
  let M:=fun n t=>geometryMismatch (K n t)
  let P:=fun n t r=>IsCompact (K n t) ∧ Convex ℝ (K n t) ∧
    originSymmetric (K n t) ∧ (volume:Measure E) (K n t)=volume (closedBall (0:E) 1) ∧
    (∫ x:E,x ∂normalizedVolume (K n t))=0 ∧ closedBall (0:E) (1-r)⊆K n t ∧ K n t⊆closedBall (0:E) (1+r)
  have hT (n:ℕ) : Tendsto (T n) (𝓝[>] 0) (𝓝 ((k*d/4*m₂ n+d^2/4*A n)/(d/4*m₁ n)^2)) :=
    actual_smoothMode_ratio_limit (F n) (hCont n) (hfe (n+N)) (hmean (n+N)) (hm₁pos n)
      e he hd hL lam
  have hP (n:ℕ) (r:ℝ) (hr:0 < r) : ∀ᶠ t:ℝ in 𝓝[>] 0,P n t r := by
    obtain ⟨η,hη,hData⟩ := actual_smoothNormalized_radialData (F n) (hCont n) (hfe (n+N)) hd1
    let h':=min r 1
    obtain ⟨η₀,hη₀,hShell⟩ := actual_smoothNormalized_shell_shrinking (F n) (hCont n) (hfe (n+N)) hd1
      (show 0<h' from lt_min hr zero_lt_one) (min_le_right _ _)
    have hpos : ∀ᶠ t:ℝ in 𝓝[>] 0,0 < t := self_mem_nhdsWithin
    filter_upwards [hpos,(eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hη₀).filter_mono nhdsWithin_le_nhds] with t ht hs hs₀
    obtain ⟨_,_,_,hc,hcv,hsy,hv,hcent,_,_,_,_,_,_,_,_⟩ := hData t ht.le hs.le
    obtain ⟨hin,hout⟩ := hShell t ht hs₀
    change IsCompact (K n t) at hc
    change Convex ℝ (K n t) at hcv
    change originSymmetric (K n t) at hsy
    change (volume:Measure E) (K n t)=volume (closedBall (0:E) 1) at hv
    change (∫ x:E,x ∂normalizedVolume (K n t))=0 at hcent
    change closedBall (0:E) (1-h')⊆K n t at hin
    change K n t⊆closedBall (0:E) (1+h') at hout
    have hle : h'≤r := min_le_left _ _
    exact ⟨hc,hcv,hsy,hv,hcent,(closedBall_subset_closedBall (by linarith)).trans hin,
      hout.trans (closedBall_subset_closedBall (by linarith))⟩
  have hM (n:ℕ) : ∀ᶠ t:ℝ in 𝓝[>] 0,0 < M n t := by
    have hδ := (actual_smoothNormalized_moment_mismatch_limit (F n) (hCont n) (hfe (n+N)) hd1).1
    have hF (u:E) : smoothNormalizedProfileLimit (F n) u=-(d/2)*F n u := by
      unfold smoothNormalizedProfileLimit
      rw [hmean (n+N),sub_zero]
    have hC : (∫ u,|smoothNormalizedProfileLimit (F n) u|∂σ)/2=d/4*m₁ n := by
      simp_rw [hF,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤d/2)]
      rw [integral_const_mul]
      dsimp [m₁];ring
    change Tendsto (fun t=>M n t/t) (𝓝[>] 0) (𝓝 ((∫ u,|smoothNormalizedProfileLimit (F n) u|∂σ)/2)) at hδ
    rw [hC] at hδ
    have hpos : ∀ᶠ t:ℝ in 𝓝[>] 0,0 < t := self_mem_nhdsWithin
    filter_upwards [hpos,hδ.eventually (Ioi_mem_nhds (mul_pos (by positivity : 0<d/4) (hm₁pos n)))] with t ht hq
    exact ((div_pos_iff.mp hq).resolve_right (fun h=> (not_lt_of_ge ht.le) h.2)).1
  obtain ⟨n,t,ht,hP',hM',hT'⟩ := angular_mode_diagonal_realization m₁ m₂ A hd0 hm₁ hm₂ hA hT hP hM hε hh
  exact ⟨K n t,hP'.1,hP'.2.1,hP'.2.2.1,hP'.2.2.2.1,hP'.2.2.2.2.1,hP'.2.2.2.2.2.1,hP'.2.2.2.2.2.2,hM',hT'⟩

#print axioms actualShiftedMixtureRelativeVolumeSharp_upper
end
end PowerDistance
