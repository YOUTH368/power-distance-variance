/- SPDX-License-Identifier: MIT -/
import ActualShiftedSharpLowerLaws
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Filter Set
open scoped Topology

/-- Equality in the asymptotic lower coefficient forces equality in the
moment lower coefficient; the positivity of k is used quantitatively. -/
theorem sharpSaturation_moment_limit {ι : Type*} {l : Filter ι}
    {A D : ι→ℝ} {k c : ℝ} (hk : 0<k) (hc : 0≤c)
    (hMin : ∀ ε>0, ∀ᶠ i in l, c-ε≤A i)
    (hLower : ∀ ε>0, ∀ᶠ i in l, (k-ε)*A i≤D i)
    (hD : Tendsto D l (𝓝 (k*c))) :
    Tendsto A l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min (k/2) (k*ε/(4*(1+c+ε)))
  have hden : 0<4*(1+c+ε) := by positivity
  have hη : 0<η := lt_min (by positivity) (div_pos (mul_pos hk hε) hden)
  have hηk : η≤k/2 := min_le_left _ _
  have hηe : η*(4*(1+c+ε))≤k*ε := (le_div_iff₀ hden).1 (min_le_right _ _)
  have hgap : k*c+k*ε/2 < (k-η)*(c+ε) := by
    have hηprod : η*(c+ε)≤k*ε/4 := by nlinarith only [hηe,hη]
    nlinarith only [hηprod,mul_pos hk hε]
  have hDclose : ∀ᶠ i in l,D i < k*c+k*ε/2 :=
    hD.eventually (Iio_mem_nhds (by linarith [mul_pos hk hε]))
  filter_upwards [hMin (ε/2) (by positivity),hLower η hη,hDclose] with i hA hL hDc
  have hUpper : A i < c+ε := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left h (show 0≤k-η by linarith only [hk,hηk])
    linarith only [h',hgap,hL,hDc]
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hε,hA],by linarith only [hUpper]⟩
#print axioms sharpSaturation_moment_limit
end
end PowerDistance
