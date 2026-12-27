/- SPDX-License-Identifier: MIT -/
import ExplicitPlaneRotation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open Real Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def angularModeSize (n:ℕ) : ℕ := 2*(n+1)
def angularModeAngle (n:ℕ) : ℝ := Real.pi/(angularModeSize n:ℝ)
def angularModeFactor (e f:E) (θ:ℝ) (j:ℕ) (x:E) : ℝ :=
  Real.cos (j*θ)*⟪e,x⟫_ℝ-Real.sin (j*θ)*⟪f,x⟫_ℝ
def angularModeProduct (e f:E) (n:ℕ) (x:E) : ℝ :=
  ∏ j ∈ Finset.range (angularModeSize n), angularModeFactor e f (angularModeAngle n) j x

theorem angularModeAngle_tendsto : Tendsto angularModeAngle atTop (𝓝 0) := by
  have h : Tendsto (fun n:ℕ=>(angularModeSize n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n:ℕ=>show (n:ℝ) ≤ (angularModeSize n:ℝ) from by dsimp [angularModeSize]; push_cast; linarith)
    exact tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp h
  unfold angularModeAngle
  simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
    (tendsto_const_nhds (x:=Real.pi)).mul hi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angularModeFactor_smooth (e f:E) (θ:ℝ) (j:ℕ) :
    ContDiff ℝ (⊤:WithTop ℕ∞) (angularModeFactor e f θ j) := by
  unfold angularModeFactor
  have he : ContDiff ℝ (⊤:WithTop ℕ∞) (fun x:E=>⟪e,x⟫_ℝ) := (innerSL ℝ e).contDiff
  have hf : ContDiff ℝ (⊤:WithTop ℕ∞) (fun x:E=>⟪f,x⟫_ℝ) := (innerSL ℝ f).contDiff
  exact (contDiff_const.mul he).sub (contDiff_const.mul hf)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angularModeProduct_smooth (e f:E) (n:ℕ) :
    ContDiff ℝ (⊤:WithTop ℕ∞) (angularModeProduct e f n) := by
  have h (θ:ℝ) (m:ℕ) : ContDiff ℝ (⊤:WithTop ℕ∞)
      (fun x:E => ∏ j ∈ Finset.range m, angularModeFactor e f θ j x) := by
    induction m with
    | zero => simpa only [Finset.range_zero,Finset.prod_empty] using (contDiff_const (c:=(1:ℝ)))
    | succ m hm =>
      simp only [Finset.prod_range_succ]
      exact hm.mul (angularModeFactor_smooth e f θ m)
  exact h (angularModeAngle n) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angularModeProduct_even (e f:E) (n:ℕ) (x:E) :
    angularModeProduct e f n (-x)=angularModeProduct e f n x := by
  unfold angularModeProduct
  have hn (j:ℕ) : angularModeFactor e f (angularModeAngle n) j (-x) =
      (-1)*angularModeFactor e f (angularModeAngle n) j x := by
    simp only [angularModeFactor,inner_neg_right]
    ring
  simp_rw [hn,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  simp [angularModeSize,pow_mul]

theorem angularModeFactor_null (e f:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (θ:ℝ) (j:ℕ) :
    ∀ᵐ x ∂(ballDirectionProb:Measure E), angularModeFactor e f θ j x ≠ 0 := by
  let v := Real.cos (j*θ)•e-Real.sin (j*θ)•f
  have hfe : ⟪f,e⟫_ℝ=0 := by rw [real_inner_comm,hef]
  have hv : v≠0 := by
    intro hz
    have h1 := congrArg (fun y:E=>⟪e,y⟫_ℝ) hz
    have h2 := congrArg (fun y:E=>⟪f,y⟫_ℝ) hz
    change ⟪e,Real.cos (j*θ)•e-Real.sin (j*θ)•f⟫_ℝ=⟪e,(0:E)⟫_ℝ at h1
    change ⟪f,Real.cos (j*θ)•e-Real.sin (j*θ)•f⟫_ℝ=⟪f,(0:E)⟫_ℝ at h2
    simp only [inner_sub_right,real_inner_smul_right,hef,hfe,he,hf,inner_zero_right,mul_one,mul_zero,sub_zero,zero_sub] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq (j*θ)]
  have hnull := ballDirectionProb_hyperplane_null v hv
  have hgood : ∀ᵐ x ∂(ballDirectionProb:Measure E), ⟪x,v⟫_ℝ≠0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hgood] with x hx
  have heq : angularModeFactor e f θ j x = ⟪x,v⟫_ℝ := by
    rw [real_inner_comm]
    simp [v,angularModeFactor,inner_sub_left,real_inner_smul_left]
  rw [heq]
  exact hx

theorem angularModeProduct_null (e f:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0) (n:ℕ) :
    ∀ᵐ x ∂(ballDirectionProb:Measure E), angularModeProduct e f n x≠0 := by
  have hh : ∀ᵐ x ∂(ballDirectionProb:Measure E), ∀ j:ℕ,
      angularModeFactor e f (angularModeAngle n) j x≠0 :=
    ae_all_iff.mpr (fun j=>angularModeFactor_null e f he hf hef _ j)
  filter_upwards [hh] with x hx
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>hx j)

omit [MeasurableSpace E] [BorelSpace E] in
theorem angularModeFactor_rotate (e f x:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (θ:ℝ) (j:ℕ) :
    angularModeFactor e f θ j (angularPlaneRotationIso e f he hf hef θ x) =
      angularModeFactor e f θ (j+1) x := by
  have hfe : ⟪f,e⟫_ℝ=0 := by rw [real_inner_comm,hef]
  rw [angularPlaneRotationIso_apply]
  unfold angularModeFactor
  push_cast
  rw [add_mul,one_mul,Real.cos_add,Real.sin_add]
  simp only [inner_add_right,real_inner_smul_right,he,hf,hef,hfe,mul_one,mul_zero,add_zero]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem angularModeProduct_rotate (e f x:E)
    (he:⟪e,e⟫_ℝ=1) (hf:⟪f,f⟫_ℝ=1) (hef:⟪e,f⟫_ℝ=0)
    (n:ℕ) :
    angularModeProduct e f n (angularPlaneRotationIso e f he hf hef (angularModeAngle n) x) =
      -angularModeProduct e f n x := by
  unfold angularModeProduct
  simp_rw [angularModeFactor_rotate e f x he hf hef]
  let m := angularModeSize n
  let F := fun j:ℕ => angularModeFactor e f (angularModeAngle n) j x
  have hm : 0<m := by dsimp [m,angularModeSize]; omega
  have hπ : (m:ℝ)*angularModeAngle n=Real.pi := by
    dsimp [angularModeAngle,m]
    field_simp [show (angularModeSize n:ℝ)≠0 by exact_mod_cast hm.ne']
  have hend : F m = -F 0 := by
    dsimp [F,angularModeFactor]
    rw [hπ,Real.cos_pi,Real.sin_pi]
    simp
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change (∏ j ∈ Finset.range m,F (j+1)) = -(∏ j ∈ Finset.range m,F j)
  rw [hk] at hend ⊢
  rw [Finset.prod_range_succ,Finset.prod_range_succ']
  rw [hend]
  ring

/-- Actual unconditional smooth, even, balanced angular oscillations in
all dimensions at least two, weakly convergent to zero and asymptotically
taking values of modulus one. -/
theorem exists_balancedAngular_oscillations (hd:2≤Module.finrank ℝ E) :
    ∃ f:ℕ→E→ℝ,
      (∀ n, ContDiff ℝ (⊤:WithTop ℕ∞) (f n)) ∧
      (∀ n x, |f n x|≤1) ∧ (∀ n x, f n (-x)=f n x) ∧
      (∀ n, ∫ x, f n x ∂(ballDirectionProb:Measure E)=0) ∧
      Tendsto (fun n=>∫ x, |f n x| ∂(ballDirectionProb:Measure E)) atTop (𝓝 1) ∧
      ∀ h:E→ℝ, Continuous h →
      Tendsto (fun n=>∫ x,f n x*h x ∂(ballDirectionProb:Measure E)) atTop (𝓝 0) := by
  obtain ⟨e,f,he,hf,hef⟩ := exists_orthogonal_unit_pair (E:=E) hd
  exact balancedAngularMode_transfer (by omega)
    (fun n=>angularPlaneRotationIso e f he hf hef (angularModeAngle n))
    (fun x=>angularPlaneRotationIso_tendsto e f x he hf hef angularModeAngle_tendsto)
    (angularModeProduct e f) (angularModeProduct_smooth e f)
    (angularModeProduct_null e f he hf hef)
    (fun n x=>angularModeProduct_rotate e f x he hf hef n) (angularModeProduct_even e f)

#print axioms angularModeAngle_tendsto
#print axioms angularModeFactor_smooth
#print axioms angularModeProduct_smooth
#print axioms angularModeProduct_even
#print axioms angularModeFactor_null
#print axioms angularModeProduct_null
#print axioms angularModeFactor_rotate
#print axioms angularModeProduct_rotate
#print axioms exists_balancedAngular_oscillations
end
end PowerDistance
