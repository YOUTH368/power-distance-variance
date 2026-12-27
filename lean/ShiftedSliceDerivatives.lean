/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
set_option warningAsError true
namespace PowerDistance
noncomputable section

def sliceQuad (b x : ℝ) : ℝ := b+x^2
def shiftedSlice (a b p x : ℝ) : ℝ := sliceQuad b x ^ p-a^p

def shiftedD1 (b p x : ℝ) : ℝ := 2*p*x * sliceQuad b x ^ (p-1)
def shiftedD2 (b p x : ℝ) : ℝ :=
  2*p*sliceQuad b x ^ (p-1)+4*p*(p-1)*x^2*sliceQuad b x ^ (p-2)
def shiftedD3 (b p x : ℝ) : ℝ :=
  12*p*(p-1)*x*sliceQuad b x ^ (p-2)+
  8*p*(p-1)*(p-2)*x^3*sliceQuad b x ^ (p-3)

theorem sliceQuad_pos {b : ℝ} (hb : 0<b) (x : ℝ) : 0 < sliceQuad b x := by
  unfold sliceQuad
  positivity

theorem sliceQuad_hasDerivAt (b x : ℝ) : HasDerivAt (sliceQuad b) (2*x) x := by
  unfold sliceQuad
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_add] using
    (hasDerivAt_const x b).fun_add (hasDerivAt_pow 2 x)

theorem sliceQuad_rpow_hasDerivAt {b : ℝ} (hb : 0<b) (p x : ℝ) :
    HasDerivAt (fun y => sliceQuad b y ^ p) (2*x*p*sliceQuad b x ^ (p-1)) x := by
  exact (sliceQuad_hasDerivAt b x).rpow_const (Or.inl (ne_of_gt (sliceQuad_pos hb x)))

theorem shiftedSlice_hasDerivAt {b : ℝ} (hb : 0<b) (a p x : ℝ) :
    HasDerivAt (shiftedSlice a b p) (shiftedD1 b p x) x := by
  have h := (sliceQuad_rpow_hasDerivAt hb p x).sub_const (a^p)
  have he : shiftedD1 b p x = 2*x*p*sliceQuad b x^(p-1) := by
    unfold shiftedD1
    ring
  rw [he]
  exact h

theorem shiftedD1_hasDerivAt {b : ℝ} (hb : 0<b) (p x : ℝ) :
    HasDerivAt (shiftedD1 b p) (shiftedD2 b p x) x := by
  have h1 := (hasDerivAt_id x).const_mul (2*p)
  have h2 := sliceQuad_rpow_hasDerivAt hb (p-1) x
  have h := h1.fun_mul h2
  change HasDerivAt (fun y : ℝ => 2*p*y*sliceQuad b y^(p-1))
    (2*p*1*sliceQuad b x^(p-1)+2*p*x*(2*x*(p-1)*sliceQuad b x^((p-1)-1))) x at h
  unfold shiftedD1 shiftedD2
  rw [show p-2=(p-1)-1 by ring]
  have he : 2*p*sliceQuad b x^(p-1)+4*p*(p-1)*x^2*sliceQuad b x^((p-1)-1)=
      2*p*1*sliceQuad b x^(p-1)+2*p*x*(2*x*(p-1)*sliceQuad b x^((p-1)-1)) := by ring
  rw [he]
  exact h

theorem shiftedD2_hasDerivAt {b : ℝ} (hb : 0<b) (p x : ℝ) :
    HasDerivAt (shiftedD2 b p) (shiftedD3 b p x) x := by
  have h1 := (sliceQuad_rpow_hasDerivAt hb (p-1) x).const_mul (2*p)
  have h2 := (hasDerivAt_pow 2 x).const_mul (4*p*(p-1))
  have h3 := sliceQuad_rpow_hasDerivAt hb (p-2) x
  have h := h1.fun_add (h2.fun_mul h3)
  change HasDerivAt (fun y : ℝ => 2*p*sliceQuad b y^(p-1)+4*p*(p-1)*y^2*sliceQuad b y^(p-2))
    (2*p*(2*x*(p-1)*sliceQuad b x^((p-1)-1))+
      ((4*p*(p-1)*((2:ℝ)*x^((2:ℕ)-1)))*sliceQuad b x^(p-2)+
      (4*p*(p-1)*x^2)*(2*x*(p-2)*sliceQuad b x^((p-2)-1)))) x at h
  rw [show (p-1)-1=p-2 by ring,show (p-2)-1=p-3 by ring] at h
  unfold shiftedD2 shiftedD3
  have he : 12*p*(p-1)*x*sliceQuad b x^(p-2)+8*p*(p-1)*(p-2)*x^3*sliceQuad b x^(p-3) =
      2*p*(2*x*(p-1)*sliceQuad b x^(p-2))+
      ((4*p*(p-1)*((2:ℝ)*x^((2:ℕ)-1)))*sliceQuad b x^(p-2)+
      (4*p*(p-1)*x^2)*(2*x*(p-2)*sliceQuad b x^(p-3))) := by norm_num; ring
  rw [he]
  exact h

theorem shiftedSlice_iteratedDeriv_three {b : ℝ} (hb : 0<b) (a p : ℝ) :
    iteratedDeriv 3 (shiftedSlice a b p)=shiftedD3 b p := by
  have h1 : deriv (shiftedSlice a b p)=shiftedD1 b p :=
    funext fun x => (shiftedSlice_hasDerivAt hb a p x).deriv
  have h2 : deriv (shiftedD1 b p)=shiftedD2 b p :=
    funext fun x => (shiftedD1_hasDerivAt hb p x).deriv
  have h3 : deriv (shiftedD2 b p)=shiftedD3 b p :=
    funext fun x => (shiftedD2_hasDerivAt hb p x).deriv
  rw [show (3:ℕ)=2+1 by rfl,iteratedDeriv_succ,show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,
    iteratedDeriv_one,h1,h2,h3]

theorem shiftedD2_factored {b : ℝ} (hb : 0<b) (p x : ℝ) :
    shiftedD2 b p x=2*p*sliceQuad b x^(p-2)*(b+(2*p-1)*x^2) := by
  have h := Real.rpow_add (sliceQuad_pos hb x) (p-2) 1
  rw [show p-2+1=p-1 by ring,Real.rpow_one] at h
  unfold shiftedD2
  rw [h]
  unfold sliceQuad
  ring

theorem shiftedD3_factored {b : ℝ} (hb : 0<b) (p x : ℝ) :
    shiftedD3 b p x=4*p*(p-1)*x*sliceQuad b x^(p-3)*(3*b+(2*p-1)*x^2) := by
  have h := Real.rpow_add (sliceQuad_pos hb x) (p-3) 1
  rw [show p-3+1=p-2 by ring,Real.rpow_one] at h
  unfold shiftedD3
  rw [h]
  unfold sliceQuad
  ring

theorem shiftedSlice_third_nonpos {b p x : ℝ} (hb : 0<b) (hp : 0≤2*p-1)
    (hp' : p≤1) (hx : 0≤x) (a : ℝ) :
    iteratedDeriv 3 (shiftedSlice a b p) x≤0 := by
  rw [shiftedSlice_iteratedDeriv_three hb,shiftedD3_factored hb]
  have hp0 : 0≤p := by linarith
  have h1 : 4*p*(p-1)≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hx)
      (Real.rpow_nonneg (sliceQuad_pos hb x).le _))
    (by positivity)

#print axioms shiftedSlice_hasDerivAt
#print axioms shiftedD1_hasDerivAt
#print axioms shiftedD2_hasDerivAt
#print axioms shiftedSlice_iteratedDeriv_three
#print axioms shiftedD2_factored
#print axioms shiftedD3_factored
#print axioms shiftedSlice_third_nonpos
end
end PowerDistance
