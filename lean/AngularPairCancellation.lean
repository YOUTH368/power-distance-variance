/- SPDX-License-Identifier: MIT -/
import AngularOscillationCancellation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Angular signed quadratic energy of bounded anti-symmetric modes vanishes
for every continuous distance kernel when the reversing isometries approach
the identity. This is direct dominated convergence on the actual angular
product law, without assuming a compactness or weak subsequence theorem. -/
theorem angular_near_identity_pair_cancellation
    (hd:0<Module.finrank ℝ E)
    (L:ℕ→E ≃ₗᵢ[ℝ] E) (hL:∀ x:E,Tendsto (fun n=>L n x) atTop (𝓝 x))
    (f:ℕ→E→ℝ) (hf:∀ n,Measurable (f n)) (hb:∀ n x,|f n x|≤1)
    (hanti:∀ n x,f n (L n x) = -f n x)
    (J:ℝ→ℝ) (hJ:Continuous J) :
    Tendsto (fun n=>∫ z:E×E,f n z.1*f n z.2*J (dist z.1 z.2)
      ∂((ballDirectionProb:Measure E).prod (ballDirectionProb:Measure E))) atTop (𝓝 0) := by
  let σ:Measure E:=ballDirectionProb
  let ν:=σ.prod σ
  have hσ : ∀ᵐ x:E ∂σ,‖x‖=1 := ballDirectionProb_norm_one hd
  have hBoth : ∀ᵐ z:E×E ∂ν,‖z.1‖=1 ∧ ‖z.2‖=1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ,
      (Measure.quasiMeasurePreserving_snd (μ:=σ) (ν:=σ)).tendsto_ae.eventually hσ] with z h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn hJ.continuousOn
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0 (by norm_num))
  have hJb (x y:E) (hx:‖x‖=1) (hy:‖y‖=1) : ‖J (dist x y)‖≤C := by
    apply hC
    refine ⟨dist_nonneg,?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [hx,hy]; norm_num)
  let K := fun n (z:E×E)=>f n z.1*f n z.2*J (dist z.1 z.2)
  let V := fun n (z:E×E)=>f n z.1*f n z.2*J (dist (L n z.1) z.2)
  have hF (n:ℕ) (z:E×E) : |f n z.1*f n z.2|≤1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hb n z.1) (abs_nonneg _) (hb n z.2)
  have hKmeas (n:ℕ) : Measurable (K n) := by
    dsimp only [K]
    exact (((hf n).comp measurable_fst).mul ((hf n).comp measurable_snd)).mul (hJ.measurable.comp continuous_dist.measurable)
  have hVmeas (n:ℕ) : Measurable (V n) := by
    dsimp only [V]
    have hD : Measurable (fun z:E×E=>dist (L n z.1) z.2) := by fun_prop
    exact (((hf n).comp measurable_fst).mul ((hf n).comp measurable_snd)).mul (hJ.measurable.comp hD)
  have hKb (n:ℕ) : ∀ᵐ z:E×E ∂ν,‖K n z‖≤C := by
    filter_upwards [hBoth] with z hz
    dsimp only [K]
    rw [norm_mul,Real.norm_eq_abs (f n z.1*f n z.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF n z)).trans (hJb _ _ hz.1 hz.2)
  have hVb (n:ℕ) : ∀ᵐ z:E×E ∂ν,‖V n z‖≤C := by
    filter_upwards [hBoth] with z hz
    dsimp only [V]
    rw [norm_mul,Real.norm_eq_abs (f n z.1*f n z.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF n z)).trans
      (hJb _ _ (by rw [(L n).norm_map,hz.1]) hz.2)
  have hKI (n:ℕ) : Integrable (K n) ν := Integrable.of_bound (hKmeas n).aestronglyMeasurable C (hKb n)
  have hVI (n:ℕ) : Integrable (V n) ν := Integrable.of_bound (hVmeas n).aestronglyMeasurable C (hVb n)
  have hEq (n:ℕ) : (∫ z,K n z - V n z ∂ν)=2*(∫ z,K n z ∂ν) := by
    let T : E×E→E×E := Prod.map (L n) id
    have hT : Measurable T := (L n).continuous.measurable.prodMap measurable_id
    have hMap : ν.map T=ν := by
      have h := Measure.map_prod_map σ σ (L n).continuous.measurable measurable_id
      rw [ballDirectionProb_map_isometry (L n),Measure.map_id] at h
      exact h.symm
    have hEq' : (∫ z,K n (T z) ∂ν)=∫ z,K n z ∂ν := by
      rw [←integral_map hT.aemeasurable (by rw [hMap];exact (hKI n).aestronglyMeasurable),hMap]
    have hNeg : (∫ z,K n (T z) ∂ν)=-(∫ z,V n z ∂ν) := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [K,V,T,Prod.map]
      rw [hanti,neg_mul,neg_mul]
    rw [integral_sub (hKI n) (hVI n)]
    linarith only [hEq',hNeg]
  have hLim : Tendsto (fun n=>∫ z,K n z-V n z ∂ν) atTop (𝓝 (∫ _z:E×E,(0:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : E×E=>2*C)
    · exact Eventually.of_forall (fun n=>((hKI n).sub (hVI n)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [hKb n,hVb n] with z hk hv
      exact (norm_sub_le _ _).trans (by linarith)
    · exact integrable_const _
    · filter_upwards [] with z
      have hdif : Tendsto (fun n=>J (dist z.1 z.2)-J (dist (L n z.1) z.2)) atTop (𝓝 0) := by
        have hdist : Tendsto (fun n=>dist (L n z.1) z.2) atTop (𝓝 (dist z.1 z.2)) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp (hL z.1)
        simpa only [sub_self,Function.comp_apply] using ((tendsto_const_nhds (x:=J (dist z.1 z.2))).sub
          (hJ.continuousAt.tendsto.comp hdist))
      have habs : Tendsto (fun n=>|J (dist z.1 z.2)-J (dist (L n z.1) z.2)|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hdif.abs
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _=>abs_nonneg _) (fun n=>?_) habs
      change |f n z.1*f n z.2*J (dist z.1 z.2)-f n z.1*f n z.2*J (dist (L n z.1) z.2)|≤_
      rw [←mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF n z)
  simp_rw [integral_zero,hEq] at hLim
  have hres := tendsto_const_nhds.mul hLim (a:=(1/2:ℝ))
  convert hres using 1
  · ext n; ring
  · norm_num
#print axioms angular_near_identity_pair_cancellation
end
end PowerDistance
