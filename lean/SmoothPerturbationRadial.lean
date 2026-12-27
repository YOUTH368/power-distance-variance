/- SPDX-License-Identifier: MIT -/
import SmoothPerturbationBody
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace PowerDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- True maximal radial coordinate of the perturbation inside its radius-two cutoff. -/
def smoothPerturbationRadius (f:E→ℝ) (t:ℝ) (u:E) : ℝ :=
  sSup (Icc (0:ℝ) 2 ∩ {s:ℝ | s•u∈smoothPerturbationBody f t})

omit [FiniteDimensional ℝ E] in
/-- The actual radial coordinate is attained, satisfies the exact sublevel
boundary equation, and lies at distance at most tM from the unit radius. -/
theorem smoothPerturbationRadius_actual
    (f:E→ℝ) (hf:Continuous f) {t M:ℝ} (ht:0≤t) (hM:0≤M) (hPos:0<1-t*M)
    (hIn:closedBall (0:E) (√(1-t*M))⊆smoothPerturbationBody f t)
    (hOut:smoothPerturbationBody f t⊆closedBall (0:E) (√(1+t*M)))
    (u:E) (hu:‖u‖=1) :
    let r := smoothPerturbationRadius f t u
    0<r ∧ r<2 ∧ r•u∈smoothPerturbationBody f t ∧
      r^2+t*f (r•u)=1 ∧ |r-1|≤t*M := by
  dsimp only
  let K := smoothPerturbationBody f t
  let S := Icc (0:ℝ) 2 ∩ {s:ℝ | s•u∈K}
  let r := smoothPerturbationRadius f t u
  have hKclosed : IsClosed K := by
    unfold K smoothPerturbationBody
    exact isClosed_closedBall.inter (isClosed_le (continuous_norm.pow 2 |>.add (continuous_const.mul hf)) continuous_const)
  have hSc : IsCompact S := isCompact_Icc.inter_right (hKclosed.preimage (continuous_id.smul continuous_const))
  have h0 : (0:E)∈K := hIn (mem_closedBall_self (Real.sqrt_nonneg _))
  have hrS : r∈S := hSc.sSup_mem ⟨0,⟨⟨le_rfl,by norm_num⟩,by simpa using h0⟩⟩
  have hru : r•u∈K := hrS.2
  have hr0 : 0≤r := hrS.1.1
  have hR : r≤√(1+t*M) := by
    have h := hOut hru
    simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0,hu,mul_one] using h
  have hrL : √(1-t*M)≤r := by
    have hs : √(1-t*M)≤2 := by
      have hsq := Real.sq_sqrt hPos.le
      nlinarith [Real.sqrt_nonneg (1-t*M),mul_nonneg ht hM]
    have hmem : √(1-t*M)•u∈K := by
      apply hIn
      simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hu,mul_one,le_refl]
    apply le_csSup ⟨2,fun s hs=>hs.1.2⟩
    exact ⟨⟨Real.sqrt_nonneg _,hs⟩,hmem⟩
  have hrp : 0<r := (Real.sqrt_pos.2 hPos).trans_le hrL
  have hr2 : r<2 := by
    have hs := Real.sq_sqrt (show 0≤1+t*M by positivity)
    nlinarith [Real.sqrt_nonneg (1+t*M)]
  have hb : r^2+t*f (r•u)≤1 := by
    have h := hru.2
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0,hu,mul_one] using h
  have hbEq : r^2+t*f (r•u)=1 := by
    by_contra hn
    have hlt : r^2+t*f (r•u)<1 := lt_of_le_of_ne hb hn
    let F : ℝ→ℝ := fun s=>s^2+t*f (s•u)
    have hF : Continuous F := (continuous_id.pow 2).add (continuous_const.mul (hf.comp (continuous_id.smul continuous_const)))
    have hopen : IsOpen {s:ℝ | F s<1} := isOpen_lt hF continuous_const
    have hmem : r∈{s:ℝ | F s<1} := hlt
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hmem)
    let s := r+min (δ/2) ((2-r)/2)
    have hstep : 0<min (δ/2) ((2-r)/2) := lt_min (by positivity) (by linarith)
    have hrs : r<s := by unfold s; linarith
    have hs2 : s≤2 := by
      have h := min_le_right (δ/2) ((2-r)/2)
      unfold s
      linarith
    have hsball : s∈ball r δ := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hrs)]
      have h := min_le_left (δ/2) ((2-r)/2)
      unfold s
      linarith
    have hsF : F s<1 := hsub hsball
    have hs0 : 0≤s := hr0.trans hrs.le
    have hsK : s•u∈K := by
      change (s•u∈closedBall (0:E) 2) ∧ ‖s•u‖^2+t*f (s•u)≤1
      simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,hu,mul_one]
      exact ⟨hs2,hsF.le⟩
    have hle : s≤r := le_csSup ⟨2,fun s hs=>hs.1.2⟩ ⟨⟨hs0,hs2⟩,hsK⟩
    exact (not_le_of_gt hrs) hle
  have hrSqL : 1-t*M≤r^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrL 2
    rwa [Real.sq_sqrt hPos.le] at h
  have hrSqR : r^2≤1+t*M := by
    have h := pow_le_pow_left₀ hr0 hR 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hdist : |r-1|≤t*M := by
    have hAbs : |r^2-1|≤t*M := abs_le.2 ⟨by linarith,by linarith⟩
    have hEq : |r^2-1|=|r-1| *(r+1) := by
      rw [show r^2-1=(r-1)*(r+1) by ring,abs_mul,abs_of_nonneg (show 0≤r+1 by linarith)]
    rw [hEq] at hAbs
    nlinarith [abs_nonneg (r-1),mul_nonneg (abs_nonneg (r-1)) hr0]
  exact ⟨hrp,hr2,hru,hbEq,hdist⟩

/-- Uniform first-order radial expansion in actual squared radius.
The perturbation is evaluated on the true boundary, and compact uniform
continuity removes that evaluation error simultaneously in all unit directions. -/
theorem smoothPerturbationRadius_uniform_first_order
    (f:E→ℝ) (hf:ContDiff ℝ 2 f) (heven:∀ x:E,f (-x)=f x)
    {η:ℝ} (hη:0<η) : ∃ δ>0, ∀ t:ℝ, 0<t → t<δ → ∀ u:E, ‖u‖=1 →
      |(smoothPerturbationRadius f t u^2-1)/t+f u|<η := by
  obtain ⟨ε,hε,M,hM,hK⟩ := smoothPerturbationBody_actual f hf heven
  have huc := (isCompact_closedBall (0:E) 2).uniformContinuousOn_of_continuous hf.continuous.continuousOn
  obtain ⟨δ₀,hδ₀,hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  let δ := min ε (δ₀/(M+1))
  have hδp : 0<δ := lt_min hε (by positivity)
  refine ⟨δ,hδp,?_⟩
  intro t ht htd u hu
  obtain ⟨_,_,_,hPos,hIn,hOut⟩ := hK t ht.le (htd.le.trans (min_le_left _ _))
  obtain ⟨hr,hr2,hrmem,hEq,hDist⟩ := smoothPerturbationRadius_actual f hf.continuous ht.le hM hPos hIn hOut u hu
  let r := smoothPerturbationRadius f t u
  have hsmall : t*M<δ₀ := by
    have h := (lt_div_iff₀ (show 0<M+1 by linarith)).1 (htd.trans_le (min_le_right _ _))
    nlinarith only [h,ht]
  have hnorm : dist (r•u) u=|r-1| := by
    rw [dist_eq_norm,show r•u-u=(r-1)•u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,hu,mul_one]
  have hdu : dist (r•u) u<δ₀ := by rw [hnorm]; exact hDist.trans_lt hsmall
  have hru : r•u∈closedBall (0:E) 2 := hrmem.1
  have hu' : u∈closedBall (0:E) 2 := by simp [mem_closedBall,dist_zero_right,hu]
  have hfSmall := hδ (r•u) hru u hu' hdu
  have hratio : (r^2-1)/t= -f (r•u) := by
    apply (div_eq_iff ht.ne').2
    linarith only [hEq]
  change |(r^2-1)/t+f u|<η
  rw [hratio,show -f (r•u)+f u= -(f (r•u)-f u) by ring,abs_neg]
  simpa only [Real.dist_eq] using hfSmall

#print axioms smoothPerturbationRadius_actual
#print axioms smoothPerturbationRadius_uniform_first_order
end PowerDistance
