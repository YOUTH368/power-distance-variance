/- SPDX-License-Identifier: MIT -/
import ObservableMixture
import ShiftedCovarianceStarMinimum
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real
noncomputable section

def ShiftParams (L : ℝ) := {t : ℝ×ℝ // 0≤t.1 ∧ t.1≤L ∧ 1≤t.2 ∧ t.2≤2}
instance (L : ℝ) : MeasurableSpace (ShiftParams L) := inferInstanceAs (MeasurableSpace {t : ℝ×ℝ // 0≤t.1 ∧ t.1≤L ∧ 1≤t.2 ∧ t.2≤2})
instance (L : ℝ) : TopologicalSpace (ShiftParams L) := inferInstanceAs (TopologicalSpace {t : ℝ×ℝ // 0≤t.1 ∧ t.1≤L ∧ 1≤t.2 ∧ t.2≤2})
instance (L : ℝ) : BorelSpace (ShiftParams L) := inferInstanceAs (BorelSpace {t : ℝ×ℝ // 0≤t.1 ∧ t.1≤L ∧ 1≤t.2 ∧ t.2≤2})
def shiftFamily {L : ℝ} (t : ShiftParams L) (d : ℝ) : ℝ :=
  shiftedBallObservable t.val.1 (t.val.2/2) d
def shiftMixture {L : ℝ} (lam : Measure (ShiftParams L)) (d : ℝ) : ℝ :=
  ∫ t, shiftFamily t d ∂lam

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
def clippedFamily {L : ℝ} (R : ℝ) (z : E×E) (t : ShiftParams L) : ℝ :=
  shiftFamily t (min (dist z.1 z.2) R)

theorem clippedFamily_measurable {L : ℝ} (R : ℝ) :
    Measurable (fun z : (E×E)×ShiftParams L => clippedFamily R z.1 z.2) := by
  have hval : Continuous (fun z : (E×E)×ShiftParams L => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun z : (E×E)×ShiftParams L => z.2.val.1) := continuous_fst.comp hval
  have hp : Continuous (fun z : (E×E)×ShiftParams L => z.2.val.2/2) :=
    (continuous_snd.comp hval).div_const _
  have hd : Continuous (fun z : (E×E)×ShiftParams L => min (dist z.1.1 z.1.2) R) :=
    ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).min continuous_const
  have hp0 (z : (E×E)×ShiftParams L) : 0 < z.2.val.2/2 := by
    have := z.2.property.2.2.1
    linarith
  unfold clippedFamily shiftFamily shiftedBallObservable
  exact (((ha.add (hd.pow 2)).rpow hp (fun z => Or.inr (hp0 z))).sub
    (ha.rpow hp (fun z => Or.inr (hp0 z)))).measurable

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem clippedFamily_bound {L R : ℝ} (hL : 0≤L) (hR : 0≤R)
    (z : E×E) (t : ShiftParams L) :
    ‖clippedFamily R z t‖ ≤ 1+L+R^2 := by
  rcases t.property with ⟨ha,haL,hp,hp2⟩
  let d := min (dist z.1 z.2) R
  have hd : 0≤d := le_min dist_nonneg hR
  have hdR : d≤R := min_le_right _ _
  have hp0 : 0≤t.val.2/2 := by linarith
  have hp1 : t.val.2/2≤1 := by linarith
  have hbase : t.val.1+d^2 ≤ 1+L+R^2 := by
    linarith [pow_le_pow_left₀ hd hdR 2]
  have hbase0 : 0≤t.val.1+d^2 := by positivity
  have hone : 1≤1+L+R^2 := by linarith [sq_nonneg R]
  change ‖(t.val.1+d^2)^(t.val.2/2)-t.val.1^(t.val.2/2)‖ ≤ _
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith [sq_nonneg d]) hp0))]
  calc
    _ ≤ (t.val.1+d^2)^(t.val.2/2) := sub_le_self _ (Real.rpow_nonneg ha _)
    _ ≤ (1+L+R^2)^(t.val.2/2) := Real.rpow_le_rpow hbase0 hbase hp0
    _ ≤ (1+L+R^2)^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hone hp1
    _ = _ := Real.rpow_one _

theorem shiftedMixture_variance_identity {L R : ℝ} (hL : 0≤L) (hR : 0≤R)
    (μ : Measure E) [IsProbabilityMeasure μ] (lam : Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hD : ∀ᵐ z : E×E ∂(μ.prod μ), dist z.1 z.2 ≤ R) :
    pairObservableCovariance μ (shiftMixture lam) (shiftMixture lam) =
    ∫ t, pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2) ∂(lam.prod lam) := by
  let F := clippedFamily (E:=E) (L:=L) R
  have hF : ∀ᵐ z : E×E ∂(μ.prod μ), ∀ t : ShiftParams L, F z t = shiftFamily t (dist z.1 z.2) := by
    filter_upwards [hD] with z hz t
    simp [F,clippedFamily,min_eq_left hz]
  have hm : ∀ᵐ z : E×E ∂(μ.prod μ), obsMix lam F z = shiftMixture lam (dist z.1 z.2) := by
    filter_upwards [hF] with z hz
    exact integral_congr_ae (Filter.Eventually.of_forall hz)
  have hmean : ∫ z, obsMix lam F z ∂(μ.prod μ) = pairObservableMoment μ (shiftMixture lam) :=
    integral_congr_ae hm
  have hmean' (t : ShiftParams L) : ∫ z, F z t ∂(μ.prod μ) = pairObservableMoment μ (shiftFamily t) :=
    integral_congr_ae (hF.mono fun z hz => hz t)
  have hleft : pairObservableCovariance μ (shiftMixture lam) (shiftMixture lam) =
      ∫ z, (obsMix lam F z-(∫ y, obsMix lam F y ∂(μ.prod μ)))^2 ∂(μ.prod μ) := by
    unfold pairObservableCovariance
    apply integral_congr_ae
    filter_upwards [hm] with z hz
    rw [hz,hmean,pow_two]
  have hright (t : ShiftParams L × ShiftParams L) : obsCov (μ.prod μ) F t.1 t.2 =
      pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2) := by
    unfold obsCov centeredObs pairObservableCovariance
    rw [hmean',hmean']
    exact integral_congr_ae (hF.mono fun z hz => by dsimp only; rw [hz t.1,hz t.2])
  rw [hleft,obsMix_variance (μ.prod μ) lam F (clippedFamily_measurable R)
    (by positivity : 0≤1+L+R^2) (clippedFamily_bound hL hR)]
  exact integral_congr_ae (Filter.Eventually.of_forall hright)

theorem shiftedMixture_covariance_integrable {L R : ℝ} (hL : 0≤L) (hR : 0≤R)
    (μ : Measure E) [IsProbabilityMeasure μ] (lam : Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hD : ∀ᵐ z : E×E ∂(μ.prod μ), dist z.1 z.2 ≤ R) :
    Integrable (fun t : ShiftParams L × ShiftParams L =>
      pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2)) (lam.prod lam) := by
  let F := clippedFamily (E:=E) (L:=L) R
  let C : ℝ := 1+L+R^2
  have hm : Measurable (fun z : (E×E)×ShiftParams L => F z.1 z.2) := clippedFamily_measurable (E:=E) (L:=L) R
  have hb (z : E×E) (t : ShiftParams L) : ‖F z t‖ ≤ C := clippedFamily_bound hL hR z t
  have hF : ∀ᵐ z : E×E ∂(μ.prod μ), ∀ t : ShiftParams L, F z t = shiftFamily t (dist z.1 z.2) := by
    filter_upwards [hD] with z hz t
    simp [F,clippedFamily,min_eq_left hz]
  have hmean' (t : ShiftParams L) : ∫ z, F z t ∂(μ.prod μ) = pairObservableMoment μ (shiftFamily t) :=
    integral_congr_ae (hF.mono fun z hz => hz t)
  have hright (t : ShiftParams L × ShiftParams L) : obsCov (μ.prod μ) F t.1 t.2 =
      pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2) := by
    unfold obsCov centeredObs pairObservableCovariance
    rw [hmean',hmean']
    exact integral_congr_ae (hF.mono fun z hz => by dsimp only; rw [hz t.1,hz t.2])
  have hi : Integrable (fun p : ShiftParams L × ShiftParams L => obsCov (μ.prod μ) F p.1 p.2)
      (lam.prod lam) := obsCov_integrable (μ.prod μ) lam F hm (by dsimp [C]; positivity) hb
  exact hi.congr (Filter.Eventually.of_forall hright)

#print axioms clippedFamily_measurable
#print axioms clippedFamily_bound
#print axioms shiftedMixture_variance_identity
#print axioms shiftedMixture_covariance_integrable
end
end PowerDistance
