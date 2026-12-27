import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform interior Lipschitz bound from the same concavity and absolute
bound on an outer ball. This is a direct radius reparametrization of the
Mathlib concave-function estimate. -/
theorem concave_uniform_inner_lipschitz {ι : Type*}
    (f : ι → E → ℝ) (R S M : ℝ) (hRS : R < S)
    (hconc : ∀ i, ConcaveOn ℝ (ball (0:E) S) (f i))
    (hbound : ∀ i x, x ∈ ball (0:E) S → |f i x| ≤ M) :
    ∀ i, LipschitzOnWith (2*M/(S-R)).toNNReal (f i) (ball (0:E) R) := by
  intro i
  have h := (hconc i).lipschitzOnWith_of_abs_le (sub_pos.mpr hRS)
    (fun a ha => hbound i a ha)
  rwa [sub_sub_cancel] at h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed positive-radius ball around any bad point has the same Haar
mass. A Lipschitz bound and L² convergence therefore upgrade to uniform
convergence on each smaller closed ball, not merely pointwise convergence. -/
theorem uniformlyLipschitz_L2_haar_uniform {ι : Type*} {l : Filter ι}
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : ι → E → ℝ) (g : E → ℝ) {R S : ℝ} (hRS : R < S)
    (K L : ℝ≥0)
    (hf : ∀ᶠ i in l, LipschitzOnWith K (f i) (ball (0:E) S))
    (hg : LipschitzOnWith L g (ball (0:E) S))
    (hint : ∀ᶠ i in l, IntegrableOn (fun x => (f i x-g x)^2) (ball (0:E) S) μ)
    (hlim : Tendsto (fun i => ∫ x in ball (0:E) S, (f i x-g x)^2 ∂μ) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ closedBall (0:E) R, |f i x-g x| < ε := by
  intro ε hε
  let D : ℝ := (K:ℝ)+(L:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let r : ℝ := min ((S-R)/2) (ε/(2*(D+1)))
  have hr : 0 < r := lt_min (by linarith) (div_pos hε (by positivity))
  have hr₁ : r ≤ (S-R)/2 := min_le_left _ _
  have hr₂ : r ≤ ε/(2*(D+1)) := min_le_right _ _
  have hrD : D*r ≤ ε/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(D+1) by positivity)).mp hr₂
    nlinarith
  let c : ℝ := μ.real (ball (0:E) r) * (ε/2)^2
  have hc : 0 < c := mul_pos (ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 hr))
    (ne_of_lt measure_ball_lt_top)) (sq_pos_of_pos (by linarith))
  have hsmall : ∀ᶠ i in l, (∫ x in ball (0:E) S, (f i x-g x)^2 ∂μ) < c :=
    (Metric.tendsto_nhds.mp hlim c hc).mono fun i hi => by
      rw [Real.dist_eq, sub_zero] at hi
      exact lt_of_le_of_lt (le_abs_self _) hi
  filter_upwards [hf, hint, hsmall] with i hfi hii hsi
  intro x hx
  by_contra! hbad
  have hxS : x ∈ ball (0:E) S := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hRS)
  have hsub : ball x r ⊆ ball (0:E) S := by
    intro y hy
    apply mem_ball.mpr
    have htri := dist_triangle y x (0:E)
    have hxy := mem_ball.mp hy
    have hxR := mem_closedBall.mp hx
    linarith
  have hpoint : ∀ y ∈ ball x r, (ε/2)^2 ≤ (f i y-g y)^2 := by
    intro y hy
    have hyS := hsub hy
    have hF := hfi.dist_le_mul x hxS y hyS
    have hG := hg.dist_le_mul x hxS y hyS
    rw [Real.dist_eq] at hF hG
    have hdiff : |(f i x-g x)-(f i y-g y)| ≤ D*dist x y := by
      calc
        _ = |(f i x-f i y)+(g y-g x)| := by ring_nf
        _ ≤ |f i x-f i y|+|g y-g x| := abs_add_le .. 
        _ ≤ D*dist x y := by rw [abs_sub_comm (g y)]; dsimp [D]; nlinarith
    have htri : |f i x-g x| ≤ |(f i x-g x)-(f i y-g y)| + |f i y-g y| := by
      simpa only [sub_add_cancel] using (abs_add_le ((f i x-g x)-(f i y-g y)) (f i y-g y))
    have hdist : dist x y ≤ r := by rw [dist_comm]; exact (mem_ball.mp hy).le
    have hDdist := (mul_le_mul_of_nonneg_left hdist hD).trans hrD
    have hlower : ε/2 ≤ |f i y-g y| := by linarith
    rw [← sq_abs (f i y-g y)]
    exact (sq_le_sq₀ (by linarith) (abs_nonneg _)).2 hlower
  have hconst : IntegrableOn (fun _ : E => (ε/2)^2) (ball x r) μ :=
    integrableOn_const (ne_of_lt measure_ball_lt_top)
  have hmono := setIntegral_mono_on hconst (hii.mono_set hsub) measurableSet_ball hpoint
  rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_ball_center μ x] at hmono
  have hmono₂ := setIntegral_mono_set hii
    (Filter.Eventually.of_forall (fun y => sq_nonneg (f i y-g y)))
    (Filter.Eventually.of_forall hsub)
  exact (not_lt_of_ge (hmono.trans hmono₂)) hsi

#print axioms concave_uniform_inner_lipschitz
#print axioms uniformlyLipschitz_L2_haar_uniform
end SharpMomentGeometry
