/- SPDX-License-Identifier: MIT -/
import UniformShiftedMixtureEnergyBound
set_option warningAsError true
set_option maxHeartbeats 600000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance (L : ℝ) : MetricSpace (ShiftParams L) :=
  inferInstanceAs (MetricSpace {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})
local instance (L : ℝ) : SecondCountableTopology (ShiftParams L) :=
  inferInstanceAs (SecondCountableTopology {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})

def shiftedBallFamilyMean {L:ℝ} (t:ShiftParams L) : ℝ :=
  pairObservableMoment (unitBallProb : Measure E) (shiftFamily t)

def shiftedEffectivePairKernel {L:ℝ} (t:ShiftParams L × ShiftParams L) (r:ℝ) : ℝ :=
  shiftFamily t.1 r*shiftFamily t.2 r -
    shiftedBallFamilyMean (E:=E) t.2*shiftFamily t.1 r -
    shiftedBallFamilyMean (E:=E) t.1*shiftFamily t.2 r

def shiftedMixtureEffectiveKernel {L:ℝ} (lam:Measure (ShiftParams L)) (r:ℝ) : ℝ :=
  ∫ t, shiftedEffectivePairKernel (E:=E) t (min (max r 0) 4) ∂(lam.prod lam)

theorem shiftedBallFamilyMean_continuous {L:ℝ} :
    Continuous (shiftedBallFamilyMean (E:=E) (L:=L)) := by
  let A := fun t : ShiftParams L => t.val.1
  let P := fun t : ShiftParams L => t.val.2/2
  have ha : Continuous A := continuous_fst.comp continuous_subtype_val
  have hp : Continuous P := (continuous_snd.comp continuous_subtype_val).div_const _
  let β : Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ y:E ∂β, ‖y‖≤2 :=
    (normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl).mono
      (fun _ hy => hy.trans (by norm_num))
  have hD := bounded_cross_distance_ae_four β β hβ hβ
  have h := shiftedPairCross_continuousOn_param (S:=(univ : Set (ShiftParams L))) β β hD ha.continuousOn hp.continuousOn
    (fun t _ => ⟨t.property.1,t.property.2.1⟩)
    (fun t _ => ⟨by change 1/2≤t.val.2/2; have := t.property.2.2.1; linarith,
      by change t.val.2/2≤1; have := t.property.2.2.2; linarith⟩)
  exact continuousOn_univ.mp h

theorem shiftedEffectivePairKernel_joint_continuous {L:ℝ} :
    Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) =>
      shiftedEffectivePairKernel (E:=E) v.2 v.1) := by
  have hval₁ : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hval₂ : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have ha : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.1.val.1) :=
    continuous_fst.comp hval₁
  have hb : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.2.val.1) :=
    continuous_fst.comp hval₂
  have hp : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.1.val.2/2) :=
    (continuous_snd.comp hval₁).div_const _
  have hq : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.2.2.val.2/2) :=
    (continuous_snd.comp hval₂).div_const _
  have hd : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => v.1^2) := continuous_fst.pow 2
  have hp0 (v : ℝ × (ShiftParams L × ShiftParams L)) : 0 < v.2.1.val.2/2 := by
    have := v.2.1.property.2.2.1; linarith
  have hq0 (v : ℝ × (ShiftParams L × ShiftParams L)) : 0 < v.2.2.val.2/2 := by
    have := v.2.2.property.2.2.1; linarith
  have hf : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => shiftFamily v.2.1 v.1) :=
    (((ha.add hd).rpow hp (fun v => .inr (hp0 v))).sub (ha.rpow hp (fun v => .inr (hp0 v))))
  have hg : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => shiftFamily v.2.2 v.1) :=
    (((hb.add hd).rpow hq (fun v => .inr (hq0 v))).sub (hb.rpow hq (fun v => .inr (hq0 v))))
  have hm : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => shiftedBallFamilyMean (E:=E) v.2.1) :=
    shiftedBallFamilyMean_continuous.comp (continuous_fst.comp continuous_snd)
  have hn : Continuous (fun v : ℝ × (ShiftParams L × ShiftParams L) => shiftedBallFamilyMean (E:=E) v.2.2) :=
    shiftedBallFamilyMean_continuous.comp (continuous_snd.comp continuous_snd)
  exact ((hf.mul hg).sub (hn.mul hf)).sub (hm.mul hg)

theorem shiftedBallFamilyMean_bound {L:ℝ} (t:ShiftParams L) :
    ‖shiftedBallFamilyMean (E:=E) t‖ ≤ 2*(1+L+16) := by
  have hF : ∀ r ∈ Icc (0:ℝ) 4, |shiftFamily t r|≤2*(1+L+16) :=
    fun r hr => shiftedBallObservable_uniform_bound t.property.1 t.property.2.1
      (by have := t.property.2.2.1; linarith) (by have := t.property.2.2.2; linarith) hr
  have hFc : Continuous (shiftFamily t) := shiftedBallObservable_continuous _ (by have := t.property.2.2.1; linarith)
  have hF0 (r:ℝ) (_:0≤r) : 0 ≤ shiftFamily t r := by
    unfold shiftFamily shiftedBallObservable
    exact sub_nonneg.mpr (Real.rpow_le_rpow t.property.1 (by linarith [sq_nonneg r])
      (by have := t.property.2.2.1; linarith))
  have hM0 := pairObservableMoment_nonneg (unitBallProb:Measure E) (shiftFamily t) hF0
  unfold shiftedBallFamilyMean
  rw [Real.norm_eq_abs,abs_of_nonneg hM0]
  exact unitBallPairMoment_le_kernel (shiftFamily t) hFc _ hF

theorem shiftedEffectivePairKernel_bound {L r:ℝ} (t:ShiftParams L × ShiftParams L)
    (hr:r ∈ Icc (0:ℝ) 4) :
    ‖shiftedEffectivePairKernel (E:=E) t r‖ ≤ 3*(2*(1+L+16))^2 := by
  let D := 2*(1+L+16)
  have hD : 0≤D := by dsimp [D]; linarith [t.1.property.1,t.1.property.2.1]
  have hF : ‖shiftFamily t.1 r‖≤D := by
    rw [Real.norm_eq_abs]
    exact shiftedBallObservable_uniform_bound t.1.property.1 t.1.property.2.1
      (by have := t.1.property.2.2.1; linarith) (by have := t.1.property.2.2.2; linarith) hr
  have hH : ‖shiftFamily t.2 r‖≤D := by
    rw [Real.norm_eq_abs]
    exact shiftedBallObservable_uniform_bound t.2.property.1 t.2.property.2.1
      (by have := t.2.property.2.2.1; linarith) (by have := t.2.property.2.2.2; linarith) hr
  have hM := shiftedBallFamilyMean_bound (E:=E) t.1
  have hN := shiftedBallFamilyMean_bound (E:=E) t.2
  unfold shiftedEffectivePairKernel
  calc
    _ ≤ ‖shiftFamily t.1 r*shiftFamily t.2 r-shiftedBallFamilyMean (E:=E) t.2*shiftFamily t.1 r‖+
        ‖shiftedBallFamilyMean (E:=E) t.1*shiftFamily t.2 r‖ := norm_sub_le _ _
    _ ≤ ‖shiftFamily t.1 r*shiftFamily t.2 r‖+
        ‖shiftedBallFamilyMean (E:=E) t.2*shiftFamily t.1 r‖+
        ‖shiftedBallFamilyMean (E:=E) t.1*shiftFamily t.2 r‖ := add_le_add_left (norm_sub_le _ _) _
    _ = _ := by rw [norm_mul,norm_mul,norm_mul]
    _ ≤ D*D+D*D+D*D := by
      exact add_le_add (add_le_add (mul_le_mul hF hH (norm_nonneg _) hD)
        (mul_le_mul hN hF (norm_nonneg _) hD)) (mul_le_mul hM hH (norm_nonneg _) hD)
    _ = _ := by dsimp [D]; ring

theorem shiftedMixtureEffectiveKernel_continuous {L:ℝ}
    (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    Continuous (shiftedMixtureEffectiveKernel (E:=E) lam) := by
  have hclip : Continuous (fun r : ℝ => min (max r 0) 4) :=
    (continuous_id.max continuous_const).min continuous_const
  have hc : ∀ r:ℝ, min (max r 0) 4 ∈ Icc (0:ℝ) 4 :=
    fun r => ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
  unfold shiftedMixtureEffectiveKernel
  apply continuousOn_univ.mp
  apply continuousOn_of_dominated (bound:=fun _ : ShiftParams L × ShiftParams L => 3*(2*(1+L+16))^2)
  · intro r _
    exact (shiftedEffectivePairKernel_joint_continuous.comp
      (continuous_const.prodMk continuous_id : Continuous
        (fun t : ShiftParams L × ShiftParams L => (min (max r 0) 4,t)))).aestronglyMeasurable
  · intro r _
    exact ae_of_all _ (fun t => shiftedEffectivePairKernel_bound t (hc r))
  · exact integrable_const _
  · exact ae_of_all _ (fun t => (shiftedEffectivePairKernel_joint_continuous.comp
      (hclip.prodMk continuous_const : Continuous (fun r : ℝ => (min (max r 0) 4,t)))).continuousOn)

#print axioms shiftedBallFamilyMean_continuous
#print axioms shiftedEffectivePairKernel_joint_continuous
#print axioms shiftedBallFamilyMean_bound
#print axioms shiftedEffectivePairKernel_bound
#print axioms shiftedMixtureEffectiveKernel_continuous
end
end PowerDistance
