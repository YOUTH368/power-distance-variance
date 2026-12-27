/- SPDX-License-Identifier: MIT -/
import ExplicitBalancedAngularModes
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual unconditional smooth angular oscillations, retaining their
anti-symmetry isometries so joint angular kernel cancellation can be taken
directly on the product probability space. -/
theorem exists_balancedAngular_antiWitness (hd:2≤Module.finrank ℝ E) :
    ∃ (L:ℕ→E ≃ₗᵢ[ℝ] E) (f:ℕ→E→ℝ),
      (∀ x:E, Tendsto (fun n=>L n x) atTop (𝓝 x)) ∧
      (∀ n x, f n (L n x)=-f n x) ∧
      (∀ n, ContDiff ℝ (⊤:WithTop ℕ∞) (f n)) ∧
      (∀ n x, |f n x|≤1) ∧ (∀ n x, f n (-x)=f n x) ∧
      (∀ n, ∫ x, f n x ∂(ballDirectionProb:Measure E)=0) ∧
      Tendsto (fun n=>∫ x, |f n x| ∂(ballDirectionProb:Measure E)) atTop (𝓝 1) ∧
      ∀ h:E→ℝ, Continuous h →
      Tendsto (fun n=>∫ x,f n x*h x ∂(ballDirectionProb:Measure E)) atTop (𝓝 0) := by
  obtain ⟨e,w,he,hw,hew⟩ := exists_orthogonal_unit_pair (E:=E) hd
  let L := fun n=>angularPlaneRotationIso e w he hw hew (angularModeAngle n)
  have hL (x:E) : Tendsto (fun n=>L n x) atTop (𝓝 x) :=
    angularPlaneRotationIso_tendsto e w x he hw hew angularModeAngle_tendsto
  let g := angularModeProduct e w
  have hg := angularModeProduct_smooth e w
  have hn := angularModeProduct_null e w he hw hew
  have ha (n:ℕ) (x:E) : g n (L n x)=-g n x := angularModeProduct_rotate e w x he hw hew n
  have heven := angularModeProduct_even e w
  have hex (n:ℕ) := exists_smoothAngularSign_approx (g n) (hg n) (hn n) (L n) (ha n) (heven n)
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
  refine ⟨L,f,hL,hanti,hfs,hb,hfe,?_,hlim,?_⟩
  · intro n
    exact angular_odd_under_isometry_mean_zero (L n) (f n) (hi n) (Eventually.of_forall (hanti n))
  · intro h hh
    exact angular_near_identity_weak_cancellation (by omega) L hL f (fun n=>(hfs n).continuous.measurable)
      (fun n=>Eventually.of_forall (hb n)) (fun n=>Eventually.of_forall (hanti n)) h hh

#print axioms exists_balancedAngular_antiWitness
end
end PowerDistance
