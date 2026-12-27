/- SPDX-License-Identifier: MIT -/
import SmoothAngularSign
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual angular diagonal construction turns smooth sign-changing
even modes into balanced smooth functions asymptotically taking values
±1, with genuine weak signed cancellation. The sole inputs are the
specified smooth modes and their nearby anti-symmetry isometries. -/
theorem balancedAngularMode_transfer
    (hd:0<Module.finrank ℝ E)
    (L:ℕ→E ≃ₗᵢ[ℝ] E)
    (hL:∀ x:E, Tendsto (fun n=>L n x) atTop (𝓝 x))
    (g:ℕ→E→ℝ) (hg:∀ n, ContDiff ℝ (⊤:WithTop ℕ∞) (g n))
    (hn:∀ n, ∀ᵐ x ∂(ballDirectionProb:Measure E), g n x≠0)
    (ha:∀ n x, g n (L n x)=-g n x)
    (he:∀ n x, g n (-x)=g n x) :
    ∃ f:ℕ→E→ℝ,
      (∀ n, ContDiff ℝ (⊤:WithTop ℕ∞) (f n)) ∧
      (∀ n x, |f n x|≤1) ∧ (∀ n x, f n (-x)=f n x) ∧
      (∀ n, ∫ x, f n x ∂(ballDirectionProb:Measure E)=0) ∧
      Tendsto (fun n=>∫ x, |f n x| ∂(ballDirectionProb:Measure E)) atTop (𝓝 1) ∧
      ∀ h:E→ℝ, Continuous h →
      Tendsto (fun n=>∫ x,f n x*h x ∂(ballDirectionProb:Measure E)) atTop (𝓝 0) := by
  have hex (n:ℕ) := exists_smoothAngularSign_approx (g n) (hg n) (hn n) (L n) (ha n) (he n)
    (show 0 < 1/((n:ℝ)+1) by positivity)
  choose f hfs hb hanti hfe happrox using hex
  let σ := (ballDirectionProb:Measure E)
  have hi (n:ℕ) : Integrable (f n) σ :=
    Integrable.of_bound (hfs n).continuous.aestronglyMeasurable 1
      (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs]; exact hb n x))
  have hupper (n:ℕ) : ∫ x, |f n x| ∂σ ≤ 1 := by
    calc
      _ ≤ ∫ _x:E,(1:ℝ) ∂σ := integral_mono (hi n).abs (integrable_const _) (hb n)
      _ = 1 := by simp [σ]
  have hη : Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim : Tendsto (fun n=>∫ x, |f n x| ∂σ) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun n:ℕ=>1-1/((n:ℝ)+1)) (h:=fun _:ℕ=>(1:ℝ))
    · simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hη
    · exact tendsto_const_nhds
    · exact Eventually.of_forall (fun n=>(happrox n).le)
    · exact Eventually.of_forall hupper
  refine ⟨f,hfs,hb,hfe,?_,hlim,?_⟩
  · intro n
    exact angular_odd_under_isometry_mean_zero (L n) (f n) (hi n) (Eventually.of_forall (hanti n))
  · intro h hh
    exact angular_near_identity_weak_cancellation hd L hL f (fun n=>(hfs n).continuous.measurable)
      (fun n=>Eventually.of_forall (hb n)) (fun n=>Eventually.of_forall (hanti n)) h hh

#print axioms balancedAngularMode_transfer
end
end PowerDistance
