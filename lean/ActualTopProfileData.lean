import OutwardAngularResidual
import TipContinuousTarget
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized top profile is uniformly bounded and concave on any
fixed transverse disk eventually contained in the inner-ball projection. -/
theorem normalizedTopHeight_concave_bounded (K : Set (ℝ × E))
    (hc : IsCompact K) (hcv : Convex ℝ K) {h R:ℝ}
    (hh:0<h) (hh1:h≤1/2) (_hR:0≤R) (hsafe:h*R^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h)) :
    ConcaveOn ℝ (ball (0:E) R) (normalizedTopHeight K h) ∧
      ∀ x ∈ ball (0:E) R, |normalizedTopHeight K h x|≤1+2*R^2 := by
  let S := closedBall (0:E) (1-h)
  let Y : E → E := fun x => Real.sqrt h • x
  have hr : 0<1-h := by linarith
  have htop : ConcaveOn ℝ S (top K) :=
    top_concaveOn K hc hcv S (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have hY (x:E) (hx:x∈ball (0:E) R) : Y x ∈ S := by
    apply ball_subset_closedBall
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    have hx' : ‖x‖≤R := (mem_ball_iff_norm.mp hx |> fun q=> by simpa using q.le)
    dsimp [Y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hh.le).trans_lt hsafe
  refine ⟨⟨convex_ball _ _,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    have hm := htop.2 (hY x hx) (hY y hy) ha hb hab
    simp only [smul_eq_mul] at hm
    have hlin : a • Y x + b • Y y = Y (a • x+b • y) := by
      dsimp [Y]
      rw [smul_add,smul_comm a (Real.sqrt h),smul_comm b (Real.sqrt h)]
    rw [hlin] at hm
    change a*((top K (Y x)-1)/h)+b*((top K (Y y)-1)/h) ≤
      (top K (Y (a•x+b•y))-1)/h
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply (div_le_div_iff_of_pos_right hh).2
    nlinarith only [hm,hab]
  · intro x hx
    have hxR : ‖x‖≤R := by simpa [mem_ball,dist_zero_right] using (mem_ball.mp hx).le
    obtain ⟨hlo,hhi⟩ := top_sphere_sandwich K hc hinner houter (hY x hx)
    have hnorm : ‖Y x‖^2=h*‖x‖^2 := by
      dsimp [Y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
    rw [hnorm] at hlo hhi
    have hts' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxR 2) hh.le
    have hsA : 0≤(1-h)^2-h*‖x‖^2 := by linarith
    let s := Real.sqrt ((1-h)^2-h*‖x‖^2)
    have hs0 : 0≤s := Real.sqrt_nonneg _
    have hs2 : s^2=(1-h)^2-h*‖x‖^2 := Real.sq_sqrt hsA
    have hsle : s≤1-h := by
      apply (sq_le_sq₀ hs0 hr.le).mp
      rw [hs2]
      nlinarith
    have hprod : (1-h-s)*(1-h+s)=h*‖x‖^2 := by nlinarith only [hs2]
    have hden : 1/2≤1-h+s := by linarith
    have hbound := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hsle)
    have hlow : 1-h-2*h*‖x‖^2≤s := by nlinarith only [hprod,hbound]
    have hupper : Real.sqrt ((1+h)^2-h*‖x‖^2)≤1+h := by
      have hhA : 0≤(1+h)^2-h*‖x‖^2 := by nlinarith only [hsA,hh]
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
      rw [Real.sq_sqrt hhA]
      nlinarith
    rw [abs_le]
    change -(1+2*R^2) ≤ (top K (Y x)-1)/h ∧ (top K (Y x)-1)/h≤1+2*R^2
    constructor
    · apply (le_div_iff₀ hh).2
      nlinarith only [hlow,hlo,hts']
    · apply (div_le_iff₀ hh).2
      nlinarith only [hhi,hupper,mul_nonneg hh.le (sq_nonneg R)]

/-- The full calibrated profile agrees continuously at its joining radius. -/
def calibratedFullProfile (m:ℕ) (T:ℝ) (x:E) : ℝ :=
  if ‖x‖≤T then calibratedTopProfile m T x else -‖x‖^2/2

omit [InnerProductSpace ℝ E] in
theorem calibratedFullProfile_continuous (m:ℕ) {T:ℝ} (hT:0<T)
    (hcal:T^2/2=ConeCalibration.b (m:ℝ)) :
    Continuous (calibratedFullProfile (E:=E) m T) := by
  unfold calibratedFullProfile
  apply Continuous.if_le (f := fun x:E => ‖x‖) (g := fun _ : E => T)
  · unfold calibratedTopProfile
    fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro x hx
    unfold calibratedTopProfile
    rw [hx]
    rw [div_self hT.ne',mul_one,←hcal]
    ring

#print axioms normalizedTopHeight_concave_bounded
#print axioms calibratedFullProfile_continuous
end OutwardTopGraph
