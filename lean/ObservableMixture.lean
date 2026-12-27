/- SPDX-License-Identifier: MIT -/
import TransformedPairCovariance
import Mathlib.MeasureTheory.Integral.Prod
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {X P : Type*} [MeasurableSpace X] [MeasurableSpace P]

def centeredObs (ρ : Measure X) (F : X → P → ℝ) (x : X) (p : P) :=
  F x p - ∫ y, F y p ∂ρ
def obsCov (ρ : Measure X) (F : X → P → ℝ) (p q : P) :=
  ∫ x, centeredObs ρ F x p * centeredObs ρ F x q ∂ρ
def obsMix (lam : Measure P) (F : X → P → ℝ) (x : X) := ∫ p, F x p ∂lam

theorem bounded_measurable_integrable {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : Y → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem obsMix_variance (ρ : Measure X) [IsProbabilityMeasure ρ]
    (lam : Measure P) [IsFiniteMeasure lam] (F : X → P → ℝ)
    (hm : Measurable (fun z : X×P => F z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x p, ‖F x p‖ ≤ C) :
    (∫ x, (obsMix lam F x-(∫ y, obsMix lam F y ∂ρ))^2 ∂ρ) =
    ∫ p, obsCov ρ F p.1 p.2 ∂(lam.prod lam) := by
  have hF : Integrable (fun z : X×P => F z.1 z.2) (ρ.prod lam) :=
    bounded_measurable_integrable _ _ hm C fun z => hb z.1 z.2
  have hmP : ∀ x, Measurable (F x) := fun x => hm.comp (measurable_const.prodMk measurable_id)
  have hmX : ∀ p, Measurable (fun x => F x p) := fun p => hm.comp (measurable_id.prodMk measurable_const)
  have hFP : ∀ x, Integrable (F x) lam := fun x =>
    bounded_measurable_integrable _ _ (hmP x) C (hb x)
  have hmeanM : Measurable (fun p => ∫ x, F x p ∂ρ) :=
    (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hmeanB (p : P) : ‖∫ x, F x p ∂ρ‖ ≤ C := by
    calc
      ‖∫ x, F x p ∂ρ‖ ≤ ∫ x, ‖F x p‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : X, C ∂ρ := integral_mono (bounded_measurable_integrable _ _ (hmX p) C (fun x => hb x p)).norm (integrable_const C) fun x => hb x p
      _ = C := by simp
  have hiMean : Integrable (fun p => ∫ x, F x p ∂ρ) lam :=
    bounded_measurable_integrable _ _ hmeanM C hmeanB
  have hu : Measurable (fun z : X×P => centeredObs ρ F z.1 z.2) :=
    hm.sub (hmeanM.comp measurable_snd)
  have hub (x : X) (p : P) : ‖centeredObs ρ F x p‖ ≤ 2*C := by
    unfold centeredObs
    exact (norm_sub_le _ _).trans (by linarith [hb x p,hmeanB p])
  have huP (x : X) : Integrable (centeredObs ρ F x) lam :=
    bounded_measurable_integrable _ _ (hu.comp (measurable_const.prodMk measurable_id)) _ (hub x)
  have hswap := integral_integral_swap hF
  have hcenter (x : X) : obsMix lam F x-(∫ y, obsMix lam F y ∂ρ) =
      ∫ p, centeredObs ρ F x p ∂lam := by
    unfold obsMix centeredObs
    rw [integral_sub (hFP x) hiMean, hswap]
  let H := fun z : X×(P×P) =>
    centeredObs ρ F z.1 z.2.1 * centeredObs ρ F z.1 z.2.2
  have hHm : Measurable H :=
    (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hHB (z : X×(P×P)) : ‖H z‖ ≤ (2*C)*(2*C) := by
    unfold H
    rw [norm_mul]
    exact mul_le_mul (hub _ _) (hub _ _) (norm_nonneg _) (by positivity)
  have hHI : Integrable H (ρ.prod (lam.prod lam)) :=
    bounded_measurable_integrable _ _ hHm _ hHB
  have hsquare (x : X) : (obsMix lam F x-(∫ y, obsMix lam F y ∂ρ))^2 =
      ∫ p, H (x,p) ∂(lam.prod lam) := by
    rw [hcenter,pow_two]
    exact (integral_prod_mul (μ:=lam) (ν:=lam) (centeredObs ρ F x) (centeredObs ρ F x)).symm
  simp only [hsquare]
  exact integral_integral_swap hHI

theorem obsCov_integrable (ρ : Measure X) [IsProbabilityMeasure ρ]
    (lam : Measure P) [IsFiniteMeasure lam] (F : X → P → ℝ)
    (hm : Measurable (fun z : X×P => F z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x p, ‖F x p‖ ≤ C) :
    Integrable (fun p : P×P => obsCov ρ F p.1 p.2) (lam.prod lam) := by
  have hmeanM : Measurable (fun t => ∫ z, F z t ∂ρ) :=
    (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hmeanB (t : P) : ‖∫ z, F z t ∂ρ‖ ≤ C := by
    calc
      ‖∫ z, F z t ∂ρ‖ ≤ ∫ z, ‖F z t‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : X, C ∂ρ := integral_mono
        (bounded_measurable_integrable _ _ (hm.comp (measurable_id.prodMk measurable_const)) C (fun z => hb z t)).norm
        (integrable_const C) fun z => hb z t
      _ = C := by simp
  have hu : Measurable (fun z : X×P => centeredObs ρ F z.1 z.2) :=
    hm.sub (hmeanM.comp measurable_snd)
  have hub (z : X) (t : P) : ‖centeredObs ρ F z t‖ ≤ 2*C := by
    unfold centeredObs
    exact (norm_sub_le _ _).trans (by linarith [hb z t,hmeanB t])
  let H := fun z : X×(P×P) =>
    centeredObs ρ F z.1 z.2.1 * centeredObs ρ F z.1 z.2.2
  have hHm : Measurable H :=
    (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hHB (z : X×(P×P)) : ‖H z‖ ≤ (2*C)*(2*C) := by
    unfold H
    rw [norm_mul]
    exact mul_le_mul (hub _ _) (hub _ _) (norm_nonneg _) (by positivity)
  have hHI : Integrable H (ρ.prod (lam.prod lam)) :=
    bounded_measurable_integrable _ _ hHm _ hHB
  exact hHI.integral_prod_right

#print axioms obsMix_variance
#print axioms obsCov_integrable
end
end PowerDistance
