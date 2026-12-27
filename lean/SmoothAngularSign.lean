/- SPDX-License-Identifier: MIT -/
import AngularOscillationCancellation
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A smooth regularization of the sign function. -/
def angularSmoothSign (ε x:ℝ) : ℝ := x / √(x^2+ε)

theorem angularSmoothSign_odd (ε x:ℝ) :
    angularSmoothSign ε (-x)=-angularSmoothSign ε x := by
  simp [angularSmoothSign,neg_div]

theorem angularSmoothSign_abs_le_one {ε:ℝ} (hε:0<ε) (x:ℝ) :
    |angularSmoothSign ε x|≤1 := by
  unfold angularSmoothSign
  have hp : 0<√(x^2+ε) := sqrt_pos.mpr (by positivity)
  rw [abs_div,abs_of_pos hp]
  apply (div_le_one hp).2
  have h := Real.sqrt_le_sqrt (show x^2≤x^2+ε by linarith)
  rwa [Real.sqrt_sq_eq_abs] at h

theorem angularSmoothSign_contDiff {ε:ℝ} (hε:0<ε) :
    ContDiff ℝ (⊤: WithTop ℕ∞) (angularSmoothSign ε) := by
  unfold angularSmoothSign
  have hq : ContDiff ℝ (⊤: WithTop ℕ∞) (fun x:ℝ=>x^2+ε) :=
    (contDiff_id.pow 2).add contDiff_const
  have hden := hq.sqrt (fun x=>by positivity : ∀ x:ℝ, x^2+ε≠0)
  exact contDiff_id.div hden (fun x=> (sqrt_pos.mpr (by positivity)).ne')

/-- For a fixed angular mode with null zero set, smooth regularizations
are uniformly bounded by one and their absolute-value integrals tend to one. -/
theorem angularSmoothSign_integral_abs_tendsto (g:E→ℝ) (hg:Continuous g)
    (hn : ∀ᵐ x ∂(ballDirectionProb:Measure E), g x≠0) :
    Tendsto (fun n:ℕ=>∫ x, |angularSmoothSign (1/((n:ℝ)+1)) (g x)|
      ∂(ballDirectionProb:Measure E)) atTop (𝓝 1) := by
  let σ := (ballDirectionProb:Measure E)
  let F := fun n:ℕ => fun x:E => |angularSmoothSign (1/((n:ℝ)+1)) (g x)|
  have hε (n:ℕ) : 0<1/((n:ℝ)+1) := by positivity
  have hlim : Tendsto (fun n:ℕ=> 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hI : Tendsto (fun n=>∫ x,F n x ∂σ) atTop (𝓝 (∫ _x:E,(1:ℝ) ∂σ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : E => (1:ℝ))
    · exact Eventually.of_forall (fun n=>((angularSmoothSign_contDiff (hε n)).continuous.comp hg).abs.aestronglyMeasurable)
    · exact Eventually.of_forall (fun n=>Eventually.of_forall (fun x=>by
        change ‖|angularSmoothSign (1/((n:ℝ)+1)) (g x)|‖≤1
        rw [Real.norm_eq_abs,abs_abs]
        exact angularSmoothSign_abs_le_one (hε n) _))
    · exact integrable_const _
    · filter_upwards [hn] with x hx
      have hadd : Tendsto (fun n:ℕ=>(g x)^2+1/((n:ℝ)+1)) atTop (𝓝 ((g x)^2)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x:=(g x)^2)).add hlim
      have hsqrt : Tendsto (fun n:ℕ=>√((g x)^2+1/((n:ℝ)+1))) atTop (𝓝 |g x|) := by
        simpa only [Real.sqrt_sq_eq_abs,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hadd
      have hdiv := (tendsto_const_nhds (x:=g x)).div hsqrt (abs_ne_zero.mpr hx)
      have habs := hdiv.abs
      change Tendsto (fun n:ℕ=>|g x/√((g x)^2+1/((n:ℝ)+1))|) atTop (𝓝 1)
      convert habs using 1
      · ext n; rfl
      · rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hx)]
  simpa [F,σ] using hI

/-- Given any target accuracy, one smooth mode suffices. Its evenness and
isometry anti-symmetry are inherited from the original angular mode. -/
theorem exists_smoothAngularSign_approx (g:E→ℝ) (hg:ContDiff ℝ (⊤:WithTop ℕ∞) g)
    (hn : ∀ᵐ x ∂(ballDirectionProb:Measure E), g x≠0)
    (L:E ≃ₗᵢ[ℝ] E) (hanti:∀ x, g (L x)=-g x) (heven:∀ x, g (-x)=g x)
    {η:ℝ} (hη:0<η) :
    ∃ f:E→ℝ, ContDiff ℝ (⊤:WithTop ℕ∞) f ∧
      (∀ x, |f x|≤1) ∧ (∀ x, f (L x)=-f x) ∧ (∀ x, f (-x)=f x) ∧
      1-η < ∫ x, |f x| ∂(ballDirectionProb:Measure E) := by
  have hlim := angularSmoothSign_integral_abs_tendsto g hg.continuous hn
  have h : ∀ᶠ n : ℕ in atTop, 1-η < ∫ x, |angularSmoothSign (1/((n:ℝ)+1)) (g x)|
      ∂(ballDirectionProb:Measure E) := hlim.eventually (lt_mem_nhds (show 1-η<1 by linarith))
  obtain ⟨n,hn'⟩ := h.exists
  have hε : 0<1/((n:ℝ)+1) := by positivity
  let f := fun x:E=>angularSmoothSign (1/((n:ℝ)+1)) (g x)
  refine ⟨f,(angularSmoothSign_contDiff hε).comp hg,fun x=>angularSmoothSign_abs_le_one hε _,?_,?_,hn'⟩
  · intro x; dsimp [f]; rw [hanti,angularSmoothSign_odd]
  · intro x; dsimp [f]; rw [heven]

#print axioms angularSmoothSign_odd
#print axioms angularSmoothSign_abs_le_one
#print axioms angularSmoothSign_contDiff
#print axioms angularSmoothSign_integral_abs_tendsto
#print axioms exists_smoothAngularSign_approx
end
end PowerDistance
