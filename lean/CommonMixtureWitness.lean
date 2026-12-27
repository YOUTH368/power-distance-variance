/- SPDX-License-Identifier: MIT -/
import ActualConvexAngularSaturation
import ActualMixtureRelativeVolumeSharp
import ActualShiftedMixtureLowerLaws
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- From any shrinking-shell sequence the actual excess-volume mismatch
vanishes. Uses the continuous volume of concentric balls. -/
theorem actualShellMismatch_tendsto_zero {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h)) :
    Tendsto (fun i=>geometryMismatch (K i)) l (𝓝 0) := by
  let μ : Measure E:=volume
  let B:=closedBall (0:E) 1
  let d:=Module.finrank ℝ E
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hBpos:0<μ.real B := ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' hBfin
  have hc : Continuous (fun h:ℝ=>(1+h)^d-1) := by fun_prop
  have hlim : Tendsto (fun h:ℝ=>(1+h)^d-1) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero,one_pow,sub_self] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev := (hlim.eventually (Iio_mem_nhds hε)).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))
  obtain ⟨h,hlt,hh⟩ := hev.exists
  change 0<h at hh
  filter_upwards [hShell h hh] with i hi
  rw [Real.dist_eq,sub_zero,geometryMismatch,abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
  have hle : μ.real (K i\B) ≤ μ.real (closedBall (0:E) (1+h)\B) :=
    measureReal_mono (sdiff_subset_sdiff_left hi.2) (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)
  change μ.real (K i\B)/μ.real B<ε
  apply (div_le_div_of_nonneg_right hle hBpos.le).trans_lt
  rw [measureReal_sdiff (μ:=μ) (closedBall_subset_closedBall (by linarith : (1:ℝ)≤1+h))
      measurableSet_closedBall measure_closedBall_lt_top.ne, Measure.addHaar_real_closedBall' volume 0 (by positivity : 0≤1+h)]
  change ((1+h)^d*μ.real B-μ.real B)/μ.real B<ε
  calc
    _ = (1+h)^d-1 := by field_simp [hBpos.ne']
    _ < ε := hlt

/-- A single sequence of symmetric compact convex equal-volume bodies
attains the sharp relative-volume coefficient of every finite nonzero
positive compact shifted-power mixture. -/
theorem exists_commonMixtureRelativeVolumeWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    ∃ K:ℕ→Set E,
      (∀ n,IsCompact (K n) ∧ Convex ℝ (K n) ∧ originSymmetric (K n) ∧
        (volume:Measure E) (K n)=volume (closedBall (0:E) 1) ∧
        (∫ x:E,x ∂normalizedVolume (K n))=0 ∧ 0<geometryMismatch (K n)) ∧
      Tendsto (fun n=>geometryMismatch (K n)) atTop (𝓝 0) ∧
      (∀ (L:ℝ) (_hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam],lam≠0 →
        Tendsto (fun n=>shiftedMixtureVarianceDeficit (K n) lam/(geometryMismatch (K n))^2) atTop
          (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)))) := by
  let t:ShiftParams 0:=⟨(0,1),by norm_num⟩
  let lam : Measure (ShiftParams 0):=Measure.dirac t
  let _ : IsFiniteMeasure lam := by dsimp [lam]; infer_instance
  have hlam:lam≠0 := by
    intro hz
    have H:=congrArg (fun m:Measure (ShiftParams 0)=>m univ) hz
    simp [lam] at H
  have hactive:0<lam {s:ShiftParams 0 | s.val.2<2} := by
    have hm : MeasurableSet {s:ShiftParams 0 | s.val.2<2} := measurableSet_lt (measurable_snd.comp measurable_subtype_coe) measurable_const
    rw [Measure.dirac_apply' _ hm]
    rw [Set.indicator_of_mem (show t∈{s:ShiftParams 0 | s.val.2<2} by change (1:ℝ)<2; norm_num), Pi.one_apply]; norm_num
  let r:=fun n:ℕ=>(1:ℝ)/(n+1)
  have hr : ∀ n,0<r n := fun n=>by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K hK using fun n=>actualShiftedMixtureRelativeVolumeSharp_upper e he hd (by norm_num:0≤(0:ℝ)) lam (hr n) (hr n)
  have hAdm : ∀ n,IsCompact (K n) ∧ Convex ℝ (K n) ∧ originSymmetric (K n) ∧
        (volume:Measure E) (K n)=volume (closedBall (0:E) 1) ∧
        (∫ x:E,x ∂normalizedVolume (K n))=0 ∧ 0<geometryMismatch (K n) := by
    intro n
    obtain ⟨hc,hcv,hsy,hv,hcent,_,_,hp,_⟩:=hK n
    exact ⟨hc,hcv,hsy,hv,hcent,hp⟩
  have hShell : ∀ h>0,∀ᶠ n in atTop,closedBall (0:E) (1-h)⊆K n ∧ K n⊆closedBall (0:E) (1+h) := by
    intro h hh
    filter_upwards [hr0.eventually (Iio_mem_nhds hh)] with n hn
    obtain ⟨_,_,_,_,_,hin,hout,_,_⟩:=hK n
    exact ⟨(closedBall_subset_closedBall (by linarith)).trans hin,hout.trans (closedBall_subset_closedBall (by linarith))⟩
  have hδ:=actualShellMismatch_tendsto_zero K hShell
  have hPos : ∀ᶠ n in atTop,0<geometryMismatch (K n) := Eventually.of_forall fun n=>(hAdm n).2.2.2.2.2
  have hAd : ∀ᶠ n in atTop,IsClosed (K n) ∧ Convex ℝ (K n) ∧
      (volume:Measure E) (K n)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K n))=0 := Eventually.of_forall fun n=>
    ⟨(hAdm n).1.isClosed,(hAdm n).2.1,(hAdm n).2.2.2.1,(hAdm n).2.2.2.2.1⟩
  let c:=4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)
  let D:=fun n=>shiftedMixtureVarianceDeficit (K n) lam/(geometryMismatch (K n))^2
  have hSat : Tendsto D atTop (𝓝 c) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      have hε:0<(c-a)/2 := by linarith
      obtain ⟨h,hh,hLow⟩ := actualShiftedMixtureRelativeVolumeLower e he hd (by norm_num:0≤(0:ℝ)) lam hlam hε
      let s:=min h (1/2)
      have hs:0<s := lt_min hh (by norm_num)
      have hsh:s≤h := min_le_left _ _
      have hs1:s≤1/2 := min_le_right _ _
      filter_upwards [hAd,hPos,hShell s hs] with n hn hp hb
      have h0:0∈K n := hb.1 (mem_closedBall_self (by linarith))
      have hlow:=hLow (K n) hn.1 h0 (hn.2.1.starConvex h0) hn.2.2.1
        ((closedBall_subset_closedBall (by linarith : 1-h≤1-s)).trans hb.1)
        (hb.2.trans (closedBall_subset_closedBall (by linarith : 1+s≤1+h))) hn.2.2.2
      have hbound : c-(c-a)/2≤D n := (le_div_iff₀ (sq_pos_of_pos hp)).2 hlow
      linarith
    · intro a ha
      filter_upwards [hr0.eventually (Iio_mem_nhds (show 0<a-c by linarith))] with n hn
      have hu: D n<c+r n := (hK n).2.2.2.2.2.2.2.2
      linarith
  have hs := ((actualMixtureConvexAngularSaturation_iff e he hd (by norm_num:0≤(0:ℝ)) lam hlam K hAd hδ hPos).1 hactive).1 hSat
  refine ⟨K,hAdm,hδ,?_⟩
  intro L hL eta _ heta
  have h := actualMixtureConvexAngularSaturation_iff e he hd hL eta heta K hAd hδ hPos
  rcases shiftParams_active_or_pure eta with ha | hp
  · exact (h.1 ha).2 hs
  · apply (h.2 hp).2
    refine ⟨hs.1,?_⟩
    intro v
    have hv := hs.2 ((clippedProjection v 2 (by norm_num))^2)
    apply hv.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [ballDirectionProb_norm_one (E:=E) (show 0<Module.finrank ℝ E by omega)] with u hu
    change unitRadialSignedDefect (K n) u*(clippedProjection v 2 (by norm_num) u)^2=_
    rw [clippedProjection_square_eq_of_norm_le v u (by norm_num) (by rw [hu]; norm_num)]

#print axioms actualShellMismatch_tendsto_zero
#print axioms exists_commonMixtureRelativeVolumeWitness
end
end PowerDistance
