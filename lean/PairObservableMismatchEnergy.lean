/- SPDX-License-Identifier: MIT -/
import ActualLocalCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

theorem pairObservableCross_symm (a b : Measure E) [SFinite a] [SFinite b]
    (J : ℝ → ℝ) : pairObservableCross a b J=pairObservableCross b a J := by
  unfold pairObservableCross
  have h := integral_prod_swap (μ:=a) (ν:=b) (fun p : E×E => J (dist p.1 p.2))
  simpa only [Prod.fst_swap,Prod.snd_swap,dist_comm] using h.symm

theorem pairObservableCross_add_left (a b c : Measure E)
    [SFinite a] [SFinite b] [SFinite c] (J : ℝ → ℝ)
    (ha : Integrable (fun z : E×E => J (dist z.1 z.2)) (a.prod c))
    (hb : Integrable (fun z : E×E => J (dist z.1 z.2)) (b.prod c)) :
    pairObservableCross (a+b) c J=pairObservableCross a c J+pairObservableCross b c J := by
  unfold pairObservableCross
  rw [Measure.add_prod,integral_add_measure ha hb]

theorem pairObservableCross_add_right (a b c : Measure E)
    [SFinite a] [SFinite b] [SFinite c] (J : ℝ → ℝ)
    (ha : Integrable (fun z : E×E => J (dist z.1 z.2)) (a.prod b))
    (hb : Integrable (fun z : E×E => J (dist z.1 z.2)) (a.prod c)) :
    pairObservableCross a (b+c) J=pairObservableCross a b J+pairObservableCross a c J := by
  unfold pairObservableCross
  rw [Measure.prod_add,integral_add_measure ha hb]

/-- A shared common measure u cancels exactly out of the signed energy,
leaving only integrals over the excess a and missing b laws. -/
theorem pairObservableEnergy_cancel_common (u a b : Measure E)
    [IsFiniteMeasure u] [IsFiniteMeasure a] [IsFiniteMeasure b] (J : ℝ → ℝ)
    (hInt : Integrable (fun z : E×E => J (dist z.1 z.2))
      ((u+a+b).prod (u+a+b))) :
    pairObservableEnergy (u+a) (u+b) J =
      pairObservableCross a a J+pairObservableCross b b J-2*pairObservableCross a b J := by
  let T := u+a+b
  have hu : u≤T := (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have ha : a≤T := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hb : b≤T := Measure.le_add_left le_rfl
  have hua : u+a≤T := Measure.le_add_right le_rfl
  have hub : u+b≤T := by rw [show T=u+b+a by dsimp [T]; ac_rfl]; exact Measure.le_add_right le_rfl
  have hi : ∀ s t : Measure E, s≤T → t≤T →
      Integrable (fun z : E×E => J (dist z.1 z.2)) (s.prod t) :=
    fun s t hs ht => hInt.mono_measure (Measure.prod_mono hs ht)
  have hAA := pairObservableCross_add_left u a (u+a) J (hi _ _ hu hua) (hi _ _ ha hua)
  have hBB := pairObservableCross_add_left u b (u+b) J (hi _ _ hu hub) (hi _ _ hb hub)
  have hAB := pairObservableCross_add_left u a (u+b) J (hi _ _ hu hub) (hi _ _ ha hub)
  have h1 := pairObservableCross_add_right u u a J (hi _ _ hu hu) (hi _ _ hu ha)
  have h2 := pairObservableCross_add_right a u a J (hi _ _ ha hu) (hi _ _ ha ha)
  have h3 := pairObservableCross_add_right u u b J (hi _ _ hu hu) (hi _ _ hu hb)
  have h4 := pairObservableCross_add_right b u b J (hi _ _ hb hu) (hi _ _ hb hb)
  have h5 := pairObservableCross_add_right a u b J (hi _ _ ha hu) (hi _ _ ha hb)
  unfold pairObservableEnergy observableEnergy pairObservableMoment
  change pairObservableCross (u+a) (u+a) J+pairObservableCross (u+b) (u+b) J-
    2*pairObservableCross (u+a) (u+b) J=_
  rw [hAA,hBB,hAB,h1,h2,h3,h4,h5,
    pairObservableCross_symm a u J,pairObservableCross_symm b u J]
  ring

/-- Actual absolute pair-integral bound by product of total masses. -/
theorem pairObservableCross_abs_le (a b : Measure E)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (J : ℝ → ℝ) (C : ℝ)
    (h : ∀ᵐ z : E×E ∂a.prod b, |J (dist z.1 z.2)|≤C) :
    |pairObservableCross a b J|≤C*(a.real univ)*(b.real univ) := by
  unfold pairObservableCross
  have hn := norm_integral_le_of_norm_le_const (μ:=a.prod b)
    (f:=fun z : E×E => J (dist z.1 z.2)) (by simpa only [Real.norm_eq_abs] using h)
  rw [Real.norm_eq_abs,←univ_prod_univ,measureReal_prod_prod] at hn
  convert hn using 1; ring

/-- If the excess and missing measures have common mass δ, the signed
energy is bounded in magnitude by 4 C δ² for a kernel bounded by C
on the actual common dominating product measure. -/
theorem pairObservableEnergy_mismatch_bound (u a b : Measure E)
    [IsFiniteMeasure u] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (J : ℝ → ℝ) (C δ : ℝ)
    (ha : a.real univ=δ) (hb : b.real univ=δ)
    (hInt : Integrable (fun z : E×E => J (dist z.1 z.2)) ((u+a+b).prod (u+a+b)))
    (hC : ∀ᵐ z : E×E ∂(u+a+b).prod (u+a+b), |J (dist z.1 z.2)|≤C) :
    |pairObservableEnergy (u+a) (u+b) J|≤4*C*δ^2 := by
  have haT : a≤u+a+b := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hbT : b≤u+a+b := Measure.le_add_left le_rfl
  have hAA := pairObservableCross_abs_le a a J C (ae_mono (Measure.prod_mono haT haT) hC)
  have hBB := pairObservableCross_abs_le b b J C (ae_mono (Measure.prod_mono hbT hbT) hC)
  have hAB := pairObservableCross_abs_le a b J C (ae_mono (Measure.prod_mono haT hbT) hC)
  rw [ha] at hAA
  rw [hb] at hBB
  rw [ha,hb] at hAB
  rw [pairObservableEnergy_cancel_common u a b J hInt]
  calc
    _ ≤ |pairObservableCross a a J+pairObservableCross b b J|+|2*pairObservableCross a b J| := abs_sub _ _
    _ ≤ |pairObservableCross a a J|+|pairObservableCross b b J|+2*|pairObservableCross a b J| := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith only [abs_add_le (pairObservableCross a a J) (pairObservableCross b b J)]
    _ ≤ _ := by nlinarith only [hAA,hBB,hAB]

#print axioms pairObservableCross_symm
#print axioms pairObservableCross_add_left
#print axioms pairObservableCross_add_right
#print axioms pairObservableEnergy_cancel_common
#print axioms pairObservableCross_abs_le
#print axioms pairObservableEnergy_mismatch_bound
end
end PowerDistance
