/- SPDX-License-Identifier: MIT -/
import ActualUnitBallPotentialResidual
import NormalizedPairMismatch
import ConvexVarianceStability
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

/-- Uniform actual mismatch-energy bound for a continuous distance kernel
on any equal-volume set contained in the ball of radius 2. -/
theorem actualUnitBallEnergy_uniform_bound (J:ℝ→ℝ) (hJ:Continuous J) :
    ∃ C≥0, ∀ (K:Set E) (_hK:MeasurableSet K)
      (_hsub:K⊆closedBall (0:E) 2)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1)),
      let B:=closedBall (0:E) 1
      let δ:=(volume:Measure E).real (K\B)/(volume:Measure E).real B
      |pairObservableEnergy (normalizedVolume K) (unitBallProb:Measure E) J|≤4*C*δ^2 := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_bound_of_continuousOn hJ.continuousOn
  let C:=max D 0
  refine ⟨C,le_max_right _ _,?_⟩
  intro K hK hsub hv
  dsimp only
  let B:=closedBall (0:E) 1
  let U := ((volume:Measure E) B)⁻¹ • (volume:Measure E).restrict (K∪B)
  let μ := (volume:Measure E)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hBpos : μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hUsub : K∪B⊆closedBall (0:E) 2 :=
    union_subset hsub (closedBall_subset_closedBall (by norm_num))
  have hUfin : μ (K∪B)≠⊤ := measure_ne_top_of_subset hUsub measure_closedBall_lt_top.ne
  have hUf : IsFiniteMeasure U := by
    refine ⟨?_⟩
    dsimp only [U]
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hBpos).lt_top hUfin.lt_top
  let _ : IsFiniteMeasure U := hUf
  have hu : ∀ᵐ x:E ∂U, ‖x‖≤2 := by
    dsimp only [U]
    rw [←Measure.restrict_smul]
    filter_upwards [ae_restrict_mem (μ:=(μ B)⁻¹ • μ) (hK.union hB)] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hUsub hx
  have hUbound : ∀ᵐ z:E×E ∂U.prod U, |J (dist z.1 z.2)|≤C := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=U)).tendsto_ae.eventually hu,
      (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=U)).tendsto_ae.eventually hu] with z hz hz'
    have hd : dist z.1 z.2≤4 := by rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2]
    have hh := hD _ (show dist z.1 z.2∈Icc (0:ℝ) 4 from ⟨dist_nonneg,hd⟩)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_left _ _)
  have hI : Integrable (fun z:E×E=>J (dist z.1 z.2)) (U.prod U) := by
    apply Integrable.of_bound (hJ.comp continuous_dist).aestronglyMeasurable C
    change ∀ᵐ z:E×E ∂U.prod U, ‖J (dist z.1 z.2)‖≤C
    simpa only [Real.norm_eq_abs] using hUbound
  exact normalizedPairEnergy_mismatch_bound μ K B hK hB hv hBfin hBpos J C hI hUbound

/-- Actual equal-volume radial moment gap is nonnegative and controls the
quadratic normalized volume mismatch with the known two-shell constant. -/
theorem actualUnitBallMoment_gap_quadratic (K:Set E) (hK:MeasurableSet K)
    (hb:Bornology.IsBounded K) (hd:2≤Module.finrank ℝ E)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1)) :
    let B:=closedBall (0:E) 1
    let δ:=(volume:Measure E).real (K\B)/(volume:Measure E).real B
    let G:=(∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))
    0≤G ∧ δ^2≤(Module.finrank ℝ E:ℝ)/2*G := by
  dsimp only
  let B:=closedBall (0:E) 1
  let μ:Measure E:=volume
  let δ:=μ.real (K\B)/μ.real B
  let G:=(∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hswap : μ (B\K)=μ (K\B) := measure_sdiff_symm measurableSet_closedBall.nullMeasurableSet
    hK.nullMeasurableSet hv.symm (measure_ne_top_of_subset inter_subset_left hBfin)
  have hh := haarUniform_dist_secondMoment_deficit_ge_twoShell_quadratic K hK hb (0:E) 1 zero_lt_one hd hv.symm
  have hswap' : (volume:Measure E) (closedBall (0:E) 1\K)=volume (K\closedBall (0:E) 1) := hswap
  simp only [Measure.real,hswap'] at hh
  have hnorm : (2/(Module.finrank ℝ E:ℝ))*δ^2≤G := by
    simpa only [δ,G,B,μ,dist_zero_right,haarUniform,normalizedVolume,unitBallProb,one_pow,one_mul,
      Measure.real] using hh
  have hdpos : 0<(Module.finrank ℝ E:ℝ) := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hcoef : 0<(2/(Module.finrank ℝ E:ℝ)) := by positivity
  have hG : 0≤G := (mul_nonneg hcoef.le (sq_nonneg δ)).trans hnorm
  have hδ := mul_le_mul_of_nonneg_left hnorm (show 0≤(Module.finrank ℝ E:ℝ)/2 by positivity)
  have he : ((Module.finrank ℝ E:ℝ)/2)*(2/(Module.finrank ℝ E:ℝ))*δ^2=δ^2 := by field_simp [hdpos.ne']
  rw [←mul_assoc,he] at hδ
  exact ⟨hG,hδ⟩

/-- Equal-volume moment gap tends uniformly to zero under concentric
small-shell proximity; here the explicit bound is 6h. -/
theorem actualUnitBallMoment_gap_small (K:Set E) (hK:IsClosed K)
    {h:ℝ} (hh:0≤h) (hh1:h≤1)
    (hIn:closedBall (0:E) (1-h)⊆K) (hOut:K⊆closedBall (0:E) (1+h))
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1)) :
    (∫ x:E,‖x‖^2 ∂normalizedVolume K) -
      (∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))≤6*h := by
  let B:=closedBall (0:E) 1
  let μ:Measure E:=volume
  have hB:MeasurableSet B := measurableSet_closedBall
  have hBfin:μ B≠⊤ := measure_closedBall_lt_top.ne
  have hBpos:μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hVpos:0<μ.real B := ENNReal.toReal_pos hBpos hBfin
  have hKbound:Bornology.IsBounded K := isBounded_closedBall.subset hOut
  have hKc:IsCompact K := isCompact_of_isClosed_isBounded hK hKbound
  have hBc:IsCompact B := isCompact_closedBall _ _
  have hcont:Continuous (fun x:E=>‖x‖^2-1) := (continuous_norm.pow 2).sub continuous_const
  have hfK := hcont.continuousOn.integrableOn_compact (μ:=μ) hKc
  have hfB := hcont.continuousOn.integrableOn_compact (μ:=μ) hBc
  have hsplit := setIntegral_diff_cancel μ hK.measurableSet hB (fun x:E=>‖x‖^2-1) hfK hfB
  have hO : (∫ x in K\B, ‖x‖^2-1 ∂μ)≤3*h*μ.real B := by
    have hi : IntegrableOn (fun x:E=>‖x‖^2-1) (K\B) μ := hfK.mono_set sdiff_subset
    have hc : IntegrableOn (fun _ : E=>3*h) (K\B) μ :=
      integrableOn_const (measure_ne_top_of_subset sdiff_subset (hv.trans_ne hBfin))
    have hle := integral_mono_ae hi hc (by
      filter_upwards [ae_restrict_mem (hK.measurableSet.diff hB)] with x hx
      have hn : ‖x‖≤1+h := by simpa only [mem_closedBall,dist_zero_right] using hOut hx.1
      have hnn := norm_nonneg x
      change ‖x‖^2-1≤3*h
      nlinarith [sq_nonneg (‖x‖-(1+h)),mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤‖x‖+(1+h)),
        mul_nonneg hh (sub_nonneg.mpr hh1)])
    rw [setIntegral_const,smul_eq_mul] at hle
    have hmass : μ.real (K\B)≤μ.real K := measureReal_mono sdiff_subset (hv.trans_ne hBfin)
    have hmass' : μ.real (K\B)≤μ.real B := hmass.trans_eq (congrArg ENNReal.toReal hv)
    exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmass' (by positivity))
  have hI : -(3*h*μ.real B)≤(∫ x in B\K, ‖x‖^2-1 ∂μ) := by
    have hi : IntegrableOn (fun x:E=>‖x‖^2-1) (B\K) μ := hfB.mono_set sdiff_subset
    have hc : IntegrableOn (fun _ : E=>-(3*h)) (B\K) μ :=
      integrableOn_const (measure_ne_top_of_subset sdiff_subset hBfin)
    have hle := integral_mono_ae hc hi (by
      filter_upwards [ae_restrict_mem (hB.diff hK.measurableSet)] with x hx
      have hn : 1-h<‖x‖ := lt_of_not_ge fun ht=>hx.2 (hIn (by simpa [mem_closedBall,dist_zero_right] using ht))
      have hnn := norm_nonneg x
      change -(3*h)≤‖x‖^2-1
      nlinarith [sq_nonneg (‖x‖-(1-h)),mul_nonneg (sub_nonneg.mpr hn.le) (by linarith : 0≤‖x‖+(1-h))])
    rw [setIntegral_const,smul_eq_mul] at hle
    have hmass : μ.real (B\K)≤μ.real B := measureReal_mono sdiff_subset hBfin
    have hm := mul_le_mul_of_nonneg_left hmass (show 0≤3*h by positivity)
    linarith only [hle,hm]
  have hG := normalizedVolume_second_difference K B hK.measurableSet hB hKbound isBounded_closedBall hv hBpos
  change _≤6*h
  rw [show (unitBallProb:Measure E)=normalizedVolume B from rfl,hG,hsplit]
  exact (div_le_iff₀ hVpos).2 (by linarith only [hO,hI])

#print axioms actualUnitBallEnergy_uniform_bound
#print axioms actualUnitBallMoment_gap_quadratic
#print axioms actualUnitBallMoment_gap_small
end
end PowerDistance
