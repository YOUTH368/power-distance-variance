/- SPDX-License-Identifier: MIT -/
import SmoothPerturbationRadial
import RadialMomentTaylor
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace PowerDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Uniform first-order expansion of the actual radial volume power.
The estimate follows from the true squared radial boundary and a uniform
real-power Taylor bound near one. -/
theorem smoothPerturbationRadialPower_uniform_first_order
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    (n:ℕ) {η:ℝ} (hη:0<η) : ∃ δ>0, ∀ t:ℝ, 0<t → t<δ → ∀ u:E, ‖u‖=1 →
      |((smoothPerturbationRadius f t u)^n-1)/t+((n:ℝ)/2)*f u|<η := by
  let q := (n:ℝ)/2
  have hq : 0≤q := by unfold q; positivity
  let e := min 1 (η/(2*(q+1)))
  have he : 0<e := lt_min zero_lt_one (by positivity)
  have he1 : e≤1 := min_le_left _ _
  have heη : q*e≤η/2 := by
    have h := (le_div_iff₀ (show 0<2*(q+1) by positivity)).1 (min_le_right 1 (η/(2*(q+1))))
    change e*(2*(q+1))≤η at h
    nlinarith only [h,he.le]
  obtain ⟨δ1,hδ1,hraw⟩ := smoothPerturbationRadius_uniform_first_order f hf heven he
  obtain ⟨δ3,hδ3,M3,hM3,hbody⟩ := smoothPerturbationBody_actual f hf heven
  obtain ⟨δ2,hδ2,hTaylor⟩ := radial_rpow_taylor_two q (by norm_num : (0:ℝ)<1)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M := max D 0+1
  have hM : 0<M := by unfold M; positivity
  let H := |q*(q-1)/2|+1
  have hH : 0<H := by unfold H; positivity
  let δ := min δ3 (min δ1 (min (δ2/M) (η/(2*H*M^2))))
  have hδ : 0<δ := lt_min hδ3 (lt_min hδ1 (lt_min (by positivity) (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro t ht htd u hu
  let r := smoothPerturbationRadius f t u
  let x := r^2
  obtain ⟨_,_,_,hPos,hIn,hOut⟩ := hbody t ht.le (htd.le.trans (min_le_left _ _))
  have hr0 : 0≤r := (smoothPerturbationRadius_actual f hf.continuous ht.le hM3 hPos hIn hOut u hu).1.le
  have herr : |(x-1)/t+f u|<e := hraw t ht (htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))) u hu
  have huB : u∈closedBall (0:E) 1 := by simp [dist_zero_right,hu]
  have hfM : |f u|≤max D 0 := by simpa only [Real.norm_eq_abs] using (hD u huB).trans (le_max_left _ _)
  have hB : |(x-1)/t|≤M := by
    have h := abs_sub ((x-1)/t+f u) (f u)
    rw [add_sub_cancel_right] at h
    unfold M
    linarith
  have hx : |x-1|≤t*M := by
    rw [abs_div,abs_of_pos ht] at hB
    exact (div_le_iff₀ ht).1 hB |>.trans_eq (mul_comm _ _)
  have hxt : |x-1|<δ2 := by
    have hsmall := htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul := (lt_div_iff₀ hM).1 hsmall
    exact hx.trans_lt hmul
  have hT := hTaylor x hxt
  have hRem : |x^q-1-q*(x-1)|≤H*(x-1)^2 := by
    have h := abs_add_le (x^q-1-q*(x-1)-(q*(q-1)/2)*(x-1)^2) ((q*(q-1)/2)*(x-1)^2)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (sq_nonneg (x-1))] at h
    unfold H
    nlinarith only [h,hT]
  have hsq : (x-1)^2≤(t*M)^2 := by
    rw [←sq_abs (x-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hbound : |(x^q-1-q*(x-1))/t|≤H*t*M^2 := by
    rw [abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).2
    calc
      _ ≤ H*(x-1)^2 := hRem
      _ ≤ H*(t*M)^2 := mul_le_mul_of_nonneg_left hsq hH.le
      _ = _ := by ring
  have hsmall := htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htη : H*t*M^2<η/2 := by
    have h := (lt_div_iff₀ (show 0<2*H*M^2 by positivity)).1 hsmall
    nlinarith only [h]
  have htotal : |(x^q-1)/t+q*f u|<η := by
    rw [show (x^q-1)/t+q*f u=(x^q-1-q*(x-1))/t+q*((x-1)/t+f u) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_of_nonneg hq]
    have hh := mul_le_mul_of_nonneg_left herr.le hq
    linarith only [hbound,htη,heη,hh]
  have hpow : x^q=r^n := by
    unfold x q
    rw [←Real.rpow_natCast_mul hr0]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*((n:ℝ)/2)=(n:ℝ) by ring,Real.rpow_natCast]
  rwa [hpow] at htotal

#print axioms smoothPerturbationRadialPower_uniform_first_order
end PowerDistance
