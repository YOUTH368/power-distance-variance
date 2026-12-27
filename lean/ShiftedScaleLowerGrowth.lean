/- SPDX-License-Identifier: MIT -/
import ScaleCovarianceDifference
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open Real Set MeasureTheory
noncomputable section

/-- Concave-power increments decrease with additive shift. -/
theorem shifted_increment_antitone {s x y : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hx : 0≤x) (hxy : x≤y) :
    AntitoneOn (fun a:ℝ => (a+y)^s-(a+x)^s) (Ici 0) := by
  have hD (a z:ℝ) (ha : 0<a) (hz : 0≤z) :
      HasDerivAt (fun t:ℝ => (t+z)^s) (s*(a+z)^(s-1)) a := by
    simpa only [mul_one,Function.comp_def,id_eq] using (Real.hasDerivAt_rpow_const (p:=s)
      (Or.inl (add_pos_of_pos_of_nonneg ha hz).ne')).comp a ((hasDerivAt_id a).add_const z)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (((continuous_id.add continuous_const).rpow_const (fun _ => Or.inr hs.le)).sub
      ((continuous_id.add continuous_const).rpow_const (fun _ => Or.inr hs.le))).continuousOn
  · intro a ha
    rw [interior_Ici] at ha
    exact ((hD a y ha (hx.trans hxy)).sub (hD a x ha hx)).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have ha0 : 0<a := ha
    change deriv ((fun t:ℝ => (t+y)^s)-(fun t:ℝ => (t+x)^s)) a ≤ 0
    rw [((hD a y ha0 (hx.trans hxy)).sub (hD a x ha0 hx)).deriv]
    have hh : (a+y)^(s-1) ≤ (a+x)^(s-1) :=
      Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg ha0 hx)
        (add_le_add_right hxy a) (by linarith)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hh hs.le)

/-- Homogeneity gives a lower growth of each shifted increment. -/
theorem shifted_increment_scale_lower {a s m n x y : ℝ}
    (ha : 0≤a) (hs : 0<s) (hs1 : s≤1) (hm : 0<m) (hmn : m≤n)
    (hx : 0≤x) (hxy : x≤y) :
    (n/m)^s * ((a+m*y)^s-(a+m*x)^s) ≤ (a+n*y)^s-(a+n*x)^s := by
  have hn : 0<n := hm.trans_le hmn
  have hscale (k z : ℝ) (hk : 0<k) (hz : 0≤z) : (a+k*z)^s = k^s*(a/k+z)^s := by
    have he : a+k*z = k*(a/k+z) := by field_simp [hk.ne']
    rw [he,Real.mul_rpow hk.le (add_nonneg (div_nonneg ha hk.le) hz)]
  have hshift : a/n≤a/m := div_le_div_of_nonneg_left ha hm hmn
  have hi := shifted_increment_antitone hs hs1 hx hxy
    (show a/n∈Ici 0 from div_nonneg ha hn.le) (show a/m∈Ici 0 from div_nonneg ha hm.le) hshift
  rw [hscale m y hm (hx.trans hxy),hscale m x hm hx,hscale n y hn (hx.trans hxy),hscale n x hn hx,
    ←mul_sub,←mul_sub,←mul_assoc,←Real.mul_rpow (div_nonneg hn.le hm.le) hm.le,
    div_mul_cancel₀ n hm.ne']
  exact mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hn.le _)

theorem shifted_product_scale_lower {a b s t m n x y : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1)
    (hST : 1≤s+t) (hm : 0<m) (hmn : m≤n) (hx : 0≤x) (hxy : x≤y) :
    (n/m)*(((a+m*y)^s-(a+m*x)^s)*((b+m*y)^t-(b+m*x)^t)) ≤
      ((a+n*y)^s-(a+n*x)^s)*((b+n*y)^t-(b+n*x)^t) := by
  have hn : 0<n := hm.trans_le hmn
  have hnM : 1≤n/m := (le_div_iff₀ hm).mpr (by simpa)
  have hpos (A k u : ℝ) (hA : 0≤A) (hk : 0≤k) (hu : 0≤u) :
      0≤(A+k*y)^u-(A+k*x)^u :=
    sub_nonneg.mpr (Real.rpow_le_rpow (add_nonneg hA (mul_nonneg hk hx))
      (add_le_add_right (mul_le_mul_of_nonneg_left hxy hk) A) hu)
  have h1 := shifted_increment_scale_lower ha hs hs1 hm hmn hx hxy
  have h2 := shifted_increment_scale_lower hb ht ht1 hm hmn hx hxy
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hn.le hm.le) _) (hpos b m t hb hm.le ht.le))
    (hpos a n s ha hn.le hs.le)
  have he : ((n/m)^s*((a+m*y)^s-(a+m*x)^s))*((n/m)^t*((b+m*y)^t-(b+m*x)^t)) =
    (n/m)^(s+t)*(((a+m*y)^s-(a+m*x)^s)*((b+m*y)^t-(b+m*x)^t)) := by
    rw [Real.rpow_add (div_pos hn hm)]
    ring
  rw [he] at hmul
  have hp : n/m ≤ (n/m)^(s+t) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnM hST
  exact (mul_le_mul_of_nonneg_right hp (mul_nonneg (hpos a m s ha hm.le hs.le)
    (hpos b m t hb hm.le ht.le))).trans hmul

#print axioms shifted_increment_antitone
#print axioms shifted_increment_scale_lower
#print axioms shifted_product_scale_lower
end
end PowerDistance
