/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace PowerDistance
noncomputable section

/-- Radial derivative multiplier per unit exponent for ball distance
moments. This is scalar algebra; identification with actual ball moments
is a separate geometric assertion. -/
def A (d q : ℝ) : ℝ := (d+q)*(2*d+q)/(4*d*(d+q-1))

/-- Full derivative multiplier: I_q = derivativeFactor d q * D_q
when the radial ball-potential derivative identity has been established. -/
def derivativeFactor (d q : ℝ) : ℝ := q * A d q

theorem A_eq (d q : ℝ) (hd : d ≠ 0) (hq : d+q-1 ≠ 0) :
    A d q = ((d+q-1)+(d+2)+(d+1)/(d+q-1))/(4*d) := by
  unfold A
  field_simp
  ring

theorem A_pos {d q : ℝ} (hd : 2 ≤ d) (hq : 1 ≤ q) : 0 < A d q := by
  unfold A
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

theorem derivativeFactor_pos {d q : ℝ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    0 < derivativeFactor d q := by
  exact mul_pos (by linarith) (A_pos hd hq)

/-- Exact secant identity, making monotonicity on d≥2,q≥1 elementary. -/
theorem A_sub_eq {d x y : ℝ} (hd : d ≠ 0)
    (hx : d+x-1 ≠ 0) (hy : d+y-1 ≠ 0) :
    A d y - A d x = (y-x)/(4*d)*(1-(d+1)/((d+x-1)*(d+y-1))) := by
  unfold A
  field_simp
  ring

theorem A_gap_factor_pos {d x y : ℝ} (hd : 2 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 < 1-(d+1)/((d+x-1)*(d+y-1)) := by
  have h1 : 0 < d+x-1 := by linarith
  have h2 : 0 < d+y-1 := by linarith
  have hp : d*d ≤ (d+x-1)*(d+y-1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hsq : d+1 < d*d := by nlinarith [sq_nonneg (d-2)]
  have hlt : (d+1)/((d+x-1)*(d+y-1)) < 1 :=
    (div_lt_one (mul_pos h1 h2)).mpr (hsq.trans_le hp)
  linarith

theorem A_strictMonoOn {d : ℝ} (hd : 2 ≤ d) :
    StrictMonoOn (A d) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx' : 1 ≤ x := hx
  have hy' : 1 ≤ y := hy
  have h := A_sub_eq (d:=d) (x:=x) (y:=y) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < (y-x)/(4*d)*(1-(d+1)/((d+x-1)*(d+y-1))) :=
    mul_pos (div_pos (sub_pos.mpr hxy) (by positivity)) (A_gap_factor_pos hd hx' hy')
  linarith

theorem derivativeFactor_double_gt {d p : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ p) :
    2*derivativeFactor d p < derivativeFactor d (2*p) := by
  have hm := A_strictMonoOn hd (show p ∈ Set.Ici 1 from hp)
    (show 2*p ∈ Set.Ici 1 from by change 1 ≤ 2*p; linarith) (show p < 2*p by linarith)
  unfold derivativeFactor
  have ht := mul_lt_mul_of_pos_left hm (show 0 < 2*p by linarith)
  nlinarith only [ht]

/-- The exact derivative of the normalized radial factor on the range
where its denominator is nonzero. -/
theorem A_hasDerivAt {d q : ℝ} (hd : d ≠ 0) (hq : d+q-1 ≠ 0) :
    HasDerivAt (A d) ((1-(d+1)/(d+q-1)^2)/(4*d)) q := by
  have hf : HasDerivAt (fun x : ℝ => d+x-1) 1 q := by
    simpa [id] using (((hasDerivAt_const q d).add (hasDerivAt_id q)).sub_const 1)
  have hg : HasDerivAt (fun x : ℝ => (d+1)/(d+x-1)) (-(d+1)/(d+q-1)^2) q := by
    have h := (hasDerivAt_const q (d+1)).div hf hq
    change HasDerivAt (fun x : ℝ => (d+1)/(d+x-1))
      ((0*(d+q-1)-(d+1)*1)/(d+q-1)^2) q at h
    simpa using h
  have hh : HasDerivAt (fun x : ℝ => (d+x-1)+(d+2)+(d+1)/(d+x-1))
      (1-(d+1)/(d+q-1)^2) q := by
    have h := (hf.add_const (d+2)).add hg
    change HasDerivAt (fun x : ℝ => (d+x-1)+(d+2)+(d+1)/(d+x-1))
      (1+ (-(d+1)/(d+q-1)^2)) q at h
    have he : 1+ (-(d+1)/(d+q-1)^2)=1-(d+1)/(d+q-1)^2 := by ring
    rw [he] at h
    exact h
  have ht := hh.div_const (4*d)
  apply ht.congr_of_eventuallyEq
  filter_upwards [(continuous_const.add continuous_id |>.sub continuous_const).continuousAt.eventually_ne hq] with x hx
  exact A_eq d x hd hx

/-- Exact full multiplier derivative. -/
theorem derivativeFactor_hasDerivAt {d q : ℝ} (hd : d ≠ 0) (hq : d+q-1 ≠ 0) :
    HasDerivAt (derivativeFactor d)
      (A d q + q*((1-(d+1)/(d+q-1)^2)/(4*d))) q := by
  unfold derivativeFactor
  have h := (hasDerivAt_id q).mul (A_hasDerivAt hd hq)
  change HasDerivAt (fun x => x*A d x)
    (1*A d q+q*((1-(d+1)/(d+q-1)^2)/(4*d))) q at h
  simpa only [one_mul] using h

/-- Scalar coefficient of the sharp moment comparison, conditional only on
strict positivity of the ball power-distance variance. -/
def kCoeff (d p Dp D2p : ℝ) :=
  derivativeFactor d (2*p)*D2p - 2*derivativeFactor d p*Dp^2

theorem kCoeff_pos {d p Dp D2p : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hv : Dp^2 < D2p) : 0 < kCoeff d p Dp D2p := by
  have hA := derivativeFactor_double_gt hd hp
  have hpos := derivativeFactor_pos hd (show 1 ≤ 2*p by linarith)
  have h1 := mul_pos hpos (sub_pos.mpr hv)
  have h2 := mul_nonneg (sub_nonneg.mpr hA.le) (sq_nonneg Dp)
  unfold kCoeff
  nlinarith only [h1,h2]

/-- A stronger algebraic lower bound: the local multiplier is at least
the positive variance of the ball times the full 2p derivative factor. -/
theorem kCoeff_ge_variance {d p Dp D2p : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ p) :
    derivativeFactor d (2*p)*(D2p-Dp^2) ≤ kCoeff d p Dp D2p := by
  have hA := derivativeFactor_double_gt hd hp
  have h2 := mul_nonneg (sub_nonneg.mpr hA.le) (sq_nonneg Dp)
  unfold kCoeff
  nlinarith only [h2]

#print axioms A_eq
#print axioms A_pos
#print axioms derivativeFactor_pos
#print axioms A_sub_eq
#print axioms A_gap_factor_pos
#print axioms A_strictMonoOn
#print axioms derivativeFactor_double_gt
#print axioms A_hasDerivAt
#print axioms derivativeFactor_hasDerivAt
#print axioms kCoeff_pos
#print axioms kCoeff_ge_variance
end
end PowerDistance
