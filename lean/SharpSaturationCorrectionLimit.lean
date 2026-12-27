/- SPDX-License-Identifier: MIT -/
import SharpSaturationLimit
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Filter Set
open scoped Topology

/-- Near-saturation of the exact local expansion identifies both the
underlying geometric moment quotient and its nonnegative correction. -/
theorem sharpSaturation_correction_limit {ι:Type*} {l:Filter ι}
    {A D E' : ι→ℝ} {k c:ℝ} (hk:0<k) (hc:0≤c)
    (hMin:∀ ε>0,∀ᶠ i in l,c-ε≤A i)
    (hE:∀ᶠ i in l,0≤E' i)
    (hR:∀ ε>0,∀ᶠ i in l,|D i-(k*A i+E' i)|≤ε*A i)
    (hD:Tendsto D l (𝓝 (k*c))) :
    Tendsto A l (𝓝 c) ∧ Tendsto E' l (𝓝 0) := by
  have hA := sharpSaturation_moment_limit hk hc hMin (by
    intro ε hε
    filter_upwards [hE,hR ε hε] with i he hr
    have hlow := (abs_le.mp hr).1
    linarith only [hlow,he]) hD
  have hUp : ∀ᶠ i in l,A i<c+1 := hA.eventually (Iio_mem_nhds (by linarith))
  have hRJ : Tendsto (fun i=>D i-(k*A i+E' i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let τ:=ε/(2*(c+1))
    have hden : 0<2*(c+1) := by linarith
    have hτ : 0<τ := div_pos hε hden
    have hτe : τ*(c+1)=ε/2 := by dsimp [τ]; field_simp
    filter_upwards [hUp,hR τ hτ] with i hi hr
    rw [Real.dist_eq,sub_zero]
    exact hr.trans_lt ((mul_lt_mul_of_pos_left hi hτ).trans_le (by linarith only [hτe,hε]))
  have h := (hD.sub ((tendsto_const_nhds (x:=k)).mul hA)).sub hRJ
  simp only [sub_self] at h
  refine ⟨hA,?_⟩
  apply h.congr'
  filter_upwards [] with i
  ring

#print axioms sharpSaturation_correction_limit
end
end PowerDistance
