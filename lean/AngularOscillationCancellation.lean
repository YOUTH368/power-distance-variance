/- SPDX-License-Identifier: MIT -/
import AngularInvariantNull
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every integrable angular mode that is reversed by an isometry has mean
zero under the actual unit-ball direction probability. -/
theorem angular_odd_under_isometry_mean_zero (L : E ≃ₗᵢ[ℝ] E)
    (f : E→ℝ) (hf : Integrable f (ballDirectionProb : Measure E))
    (hanti : ∀ᵐ x ∂(ballDirectionProb : Measure E), f (L x) = -f x) :
    (∫ x, f x ∂(ballDirectionProb : Measure E))=0 := by
  let σ := (ballDirectionProb : Measure E)
  have hmap : σ.map L=σ := ballDirectionProb_map_isometry L
  have he : (∫ x, f (L x) ∂σ) = ∫ x,f x ∂σ := by
    rw [←integral_map L.continuous.measurable.aemeasurable (by rw [hmap]; exact hf.aestronglyMeasurable),hmap]
  have hneg : (∫ x,f (L x) ∂σ) = -(∫ x,f x ∂σ) := by
    rw [←integral_neg]
    exact integral_congr_ae hanti
  change (∫ x,f x ∂σ)=0
  linarith

/-- Actual weak cancellation of bounded angular modes under isometries
approaching identity. Sign reversal may hold almost everywhere; all
integrability and dominated-convergence steps are supplied. -/
theorem angular_near_identity_weak_cancellation
    (hd : 0<Module.finrank ℝ E)
    (L : ℕ→E ≃ₗᵢ[ℝ] E)
    (hL : ∀ x:E, Tendsto (fun n=>L n x) atTop (𝓝 x))
    (f : ℕ→E→ℝ) (hf : ∀ n, Measurable (f n))
    (hb : ∀ n, ∀ᵐ x ∂(ballDirectionProb : Measure E), |f n x|≤1)
    (hanti : ∀ n, ∀ᵐ x ∂(ballDirectionProb : Measure E), f n (L n x) = -f n x)
    (g : E→ℝ) (hg : Continuous g) :
    Tendsto (fun n=>∫ x,f n x*g x ∂(ballDirectionProb : Measure E)) atTop (𝓝 0) := by
  let σ := (ballDirectionProb : Measure E)
  have hσ : ∀ᵐ x:E ∂σ, ‖x‖=1 := ballDirectionProb_norm_one hd
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hg.continuousOn
  have hCb (x:E) (hx:‖x‖=1) : ‖g x‖≤C := hC x (by simp [mem_closedBall,dist_zero_right,hx])
  have hgb (n:ℕ) (x:E) (hx:‖x‖=1) : ‖g (L n x)‖≤C := hCb _ (by rw [(L n).norm_map,hx])
  have hi (n:ℕ) : Integrable (fun x=>f n x*g x) σ := by
    apply Integrable.of_bound ((hf n).mul hg.measurable).aestronglyMeasurable C
    filter_upwards [hb n,hσ] with x hx hx'
    change ‖f n x*g x‖ ≤ C
    rw [norm_mul,Real.norm_eq_abs (f n x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hCb x hx')
  have hij (n:ℕ) : Integrable (fun x=>f n x*g (L n x)) σ := by
    apply Integrable.of_bound ((hf n).mul (hg.measurable.comp (L n).continuous.measurable)).aestronglyMeasurable C
    filter_upwards [hb n,hσ] with x hx hx'
    change ‖f n x*g (L n x)‖ ≤ C
    rw [norm_mul,Real.norm_eq_abs (f n x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hgb n x hx')
  let H := fun n x => f n x*g x-f n x*g (L n x)
  have hEq (n:ℕ) : (∫ x,H n x ∂σ)=2*(∫ x,f n x*g x ∂σ) := by
    have hmap : σ.map (L n)=σ := ballDirectionProb_map_isometry (L n)
    have hm : (∫ x, f n (L n x)*g (L n x) ∂σ)=∫ x,f n x*g x ∂σ := by
      have ha : AEStronglyMeasurable (fun y=>f n y*g y) (σ.map (L n)) := by
        rw [hmap]
        exact (hi n).aestronglyMeasurable
      calc
        _ = ∫ x,f n x*g x ∂(σ.map (L n)) := (integral_map (L n).continuous.measurable.aemeasurable ha).symm
        _ = _ := by rw [hmap]
    have hneg : (∫ x, f n (L n x)*g (L n x) ∂σ)=-(∫ x, f n x*g (L n x) ∂σ) := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [hanti n] with x hx
      rw [hx,neg_mul]
    unfold H
    rw [integral_sub (hi n) (hij n)]
    linarith
  have hlim : Tendsto (fun n=>∫ x,H n x ∂σ) atTop (𝓝 (∫ _x:E,(0:ℝ) ∂σ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : E=>2*C)
    · exact Eventually.of_forall (fun n => ((hi n).sub (hij n)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [hσ,hb n] with x hx hx'
      unfold H
      calc
        _ ≤ ‖f n x*g x‖+‖f n x*g (L n x)‖ := norm_sub_le _ _
        _ ≤ C+C := by
          rw [norm_mul,norm_mul,Real.norm_eq_abs (f n x)]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx').trans (hCb _ hx))
            ((mul_le_of_le_one_left (norm_nonneg _) hx').trans (hgb n _ hx))
        _ = _ := by ring
    · exact integrable_const _
    · have hb' : ∀ᵐ x ∂σ, ∀ n:ℕ, |f n x|≤1 := ae_all_iff.mpr hb
      filter_upwards [hb'] with x hx
      have hdiff : Tendsto (fun n=>g x-g (L n x)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ=>g x) atTop (𝓝 (g x)) := tendsto_const_nhds
        simpa only [sub_self,Function.comp_apply] using hconst.sub (hg.continuousAt.tendsto.comp (hL x))
      have hnorm : Tendsto (fun n=>|g x-g (L n x)|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hdiff.abs
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _=>abs_nonneg _) (fun n=>?_) hnorm
      change |f n x*g x-f n x*g (L n x)| ≤ |g x-g (L n x)|
      rw [←mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hx n)
  simp_rw [integral_zero,hEq] at hlim
  have hres := tendsto_const_nhds.mul hlim (a:=(1/2:ℝ))
  convert hres using 1
  · ext n
    ring
  · norm_num

#print axioms angular_odd_under_isometry_mean_zero
#print axioms angular_near_identity_weak_cancellation
end
end PowerDistance
