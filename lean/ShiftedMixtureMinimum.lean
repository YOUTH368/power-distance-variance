/- SPDX-License-Identifier: MIT -/
import ShiftedMixture
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem matchedRadius_unique (hd : 0<Module.finrank ℝ E) {r s : ℝ}
    (hr : 0<r) (hs : 0<s)
    (he : (volume : Measure E) (closedBall (0:E) r) = volume (closedBall (0:E) s)) : r=s := by
  have hv := congrArg ENNReal.toReal he
  change (volume : Measure E).real (closedBall (0:E) r) = volume.real (closedBall (0:E) s) at hv
  rw [Measure.addHaar_real_closedBall' volume _ hr.le, Measure.addHaar_real_closedBall' volume _ hs.le] at hv
  have hc : 0 < (volume : Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have he' := (mul_left_inj' hc.ne').mp hv
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ hlt hr.le (Nat.ne_of_gt hd))) he')
  · exact heq
  · exact False.elim ((ne_of_gt (pow_lt_pow_left₀ hgt hs.le (Nat.ne_of_gt hd))) he')

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded_pair_distance_ae (μ : Measure E) [IsProbabilityMeasure μ]
    {R : ℝ} (hb : ∀ᵐ x ∂μ, ‖x‖≤R) :
    ∀ᵐ z : E×E ∂(μ.prod μ), dist z.1 z.2 ≤ R+R := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually hb,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually hb] with z hz hz'
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add hz hz')

theorem bounded_closedStarBody_shifted_mixture_minimum_iff
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {L : ℝ} (hL : 0≤L) (lam : Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam : lam≠0) :
    ∃ r : ℝ, 0<r ∧ (volume : Measure E) (closedBall (0:E) r) = volume K ∧
      let B := closedBall (0:E) r
      pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) (shiftMixture lam) (shiftMixture lam) ≤
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) (shiftMixture lam) (shiftMixture lam) ∧
      (pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) (shiftMixture lam) (shiftMixture lam) =
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) (shiftMixture lam) (shiftMixture lam) ↔
        K =ᵐ[(volume : Measure E)] B) := by
  obtain ⟨r,hr,hv,_⟩ := bounded_closedStarBody_power_variance K hK h0 hstar hbounded hd hvol hcenter
    (show (1:ℝ)≤1 by norm_num) (show (1:ℝ)≤2 by norm_num)
  let B := closedBall (0:E) r
  let μ := ConvexDistancePolar.normalizedVolume K
  let ν := ConvexDistancePolar.normalizedVolume B
  let _ : IsProbabilityMeasure μ := ConvexDistancePolar.normalizedVolume_probability K hvol hbounded.measure_lt_top.ne
  let _ : IsProbabilityMeasure ν := ConvexDistancePolar.normalizedVolume_probability B (by rw [hv]; exact hvol)
    measure_closedBall_lt_top.ne
  obtain ⟨R,hR⟩ := hbounded.subset_closedBall (0:E)
  have hR0 : 0≤R := le_trans (norm_nonneg (0:E)) (by simpa only [mem_closedBall,dist_zero_right] using hR h0)
  have hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hR hx
  have hν : ∀ᵐ x ∂ν, ‖x‖ ≤ r := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem B isClosed_closedBall.measurableSet] with x hx
    simpa only [B,mem_closedBall,dist_zero_right] using hx
  let A := fun t : ShiftParams L × ShiftParams L => pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2)
  let C := fun t : ShiftParams L × ShiftParams L => pairObservableCovariance ν (shiftFamily t.1) (shiftFamily t.2)
  have hA : Integrable A (lam.prod lam) :=
    shiftedMixture_covariance_integrable hL (by positivity : 0≤R+R) μ lam (bounded_pair_distance_ae μ hμ)
  have hC : Integrable C (lam.prod lam) :=
    shiftedMixture_covariance_integrable hL (by positivity : 0≤r+r) ν lam (bounded_pair_distance_ae ν hν)
  have hAeq := shiftedMixture_variance_identity hL (by positivity : 0≤R+R) μ lam (bounded_pair_distance_ae μ hμ)
  have hCeq := shiftedMixture_variance_identity hL (by positivity : 0≤r+r) ν lam (bounded_pair_distance_ae ν hν)
  have hpair (t : ShiftParams L × ShiftParams L) : C t ≤ A t ∧ (A t=C t ↔ K =ᵐ[(volume:Measure E)] B) := by
    obtain ⟨s,hs,hsv,hle,heq⟩ := bounded_closedStarBody_shifted_covariance_minimum_iff K hK h0 hstar hbounded hd hvol hcenter
      t.1.property.1 t.2.property.1 t.1.property.2.2.1 t.1.property.2.2.2 t.2.property.2.2.1 t.2.property.2.2.2
    have hes := matchedRadius_unique (E:=E) (by omega) hs hr (hsv.trans hv.symm)
    subst s
    exact ⟨hle,heq⟩
  refine ⟨r,hr,hv,?_,?_⟩
  · change pairObservableCovariance ν (shiftMixture lam) (shiftMixture lam) ≤
      pairObservableCovariance μ (shiftMixture lam) (shiftMixture lam)
    rw [hAeq,hCeq]
    exact integral_mono hC hA (fun t => (hpair t).1)
  · change pairObservableCovariance μ (shiftMixture lam) (shiftMixture lam) =
      pairObservableCovariance ν (shiftMixture lam) (shiftMixture lam) ↔ K =ᵐ[(volume:Measure E)] B
    constructor
    · intro he
      rw [hAeq,hCeq] at he
      by_contra hn
      have hpos (t) : 0 < A t-C t := sub_pos.mpr (lt_of_le_of_ne (hpair t).1 (fun h => hn ((hpair t).2.mp h.symm)))
      have hsup : Function.support (fun t => A t-C t) = Set.univ := by
        ext t
        simp [Function.mem_support,(hpos t).ne']
      have hnonzero : (lam.prod lam) Set.univ ≠ 0 := by
        rw [←Set.univ_prod_univ, Measure.prod_prod]
        exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr hlam) (Measure.measure_univ_ne_zero.mpr hlam)
      have hp : 0 < ∫ t, A t-C t ∂(lam.prod lam) := by
        rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) (hA.sub hC),hsup]
        exact bot_lt_iff_ne_bot.mpr hnonzero
      rw [integral_sub hA hC] at hp
      exact (not_lt_of_ge (sub_nonpos.mpr he.le)) hp
    · intro h
      rw [hAeq,hCeq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hpair t).2.mpr h)

theorem bounded_closedConvex_shifted_mixture_minimum_iff
    (K : Set E) (hK : IsClosed K) (hconv : Convex ℝ K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {L : ℝ} (hL : 0≤L) (lam : Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam : lam≠0) :
    ∃ r : ℝ, 0<r ∧ (volume : Measure E) (closedBall (0:E) r) = volume K ∧
      let B := closedBall (0:E) r
      pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) (shiftMixture lam) (shiftMixture lam) ≤
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) (shiftMixture lam) (shiftMixture lam) ∧
      (pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) (shiftMixture lam) (shiftMixture lam) =
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) (shiftMixture lam) (shiftMixture lam) ↔ K=B) := by
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume K) :=
    ConvexDistancePolar.normalizedVolume_probability K hvol hbounded.measure_lt_top.ne
  have hmem : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K) ∈ K :=
    hconv.integral_mem hK (ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet)
      (ConvexDistancePolar.normalizedVolume_integrable_id K hK.measurableSet hbounded)
  rw [hcenter] at hmem
  obtain ⟨r,hr,hv,hle,hiff⟩ := bounded_closedStarBody_shifted_mixture_minimum_iff K hK hmem
    (hconv.starConvex hmem) hbounded hd hvol hcenter hL lam hlam
  refine ⟨r,hr,hv,hle,?_⟩
  constructor
  · intro h
    exact closedConvex_eq_ball_of_ae K hK hconv hr (hiff.mp h)
  · intro h
    exact congrArg (fun S : Set E => pairObservableCovariance (ConvexDistancePolar.normalizedVolume S)
      (shiftMixture lam) (shiftMixture lam)) h

#print axioms matchedRadius_unique
#print axioms bounded_pair_distance_ae
#print axioms bounded_closedStarBody_shifted_mixture_minimum_iff
#print axioms bounded_closedConvex_shifted_mixture_minimum_iff
end
end PowerDistance
