/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
set_option warningAsError true
namespace PowerDistance

/-- Change of a covariance when the two first moments change by A,B
and the product moment changes by C. -/
def covarianceIncrement (M N A B C : ℝ) : ℝ := C-N*A-M*B-A*B

theorem covarianceIncrement_eq (M N P A B C : ℝ) :
    (P+C-(M+A)*(N+B))-(P-M*N)=covarianceIncrement M N A B C := by
  unfold covarianceIncrement
  ring

def covarianceLocalFactor (M N iF iG iH : ℝ) : ℝ := iH-N*iF-M*iG

def covarianceEnergyCorrection (M N eF eG eH : ℝ) : ℝ := eH-N*eF-M*eG

theorem covarianceEnergyCorrection_nonneg {M N eF eG eH : ℝ}
    (hM : 0≤M) (hN : 0≤N) (hF : eF≤0) (hG : eG≤0) (hH : 0≤eH) :
    0≤covarianceEnergyCorrection M N eF eG eH := by
  unfold covarianceEnergyCorrection
  linarith only [hH,mul_nonpos_of_nonneg_of_nonpos hN hF,
    mul_nonpos_of_nonneg_of_nonpos hM hG]

/-- The cross-covariance expansion has exactly the expected analytic
coefficient and signed-energy terms; no discarded product remainder. -/
theorem covarianceIncrement_expansion (M N iF iG iH eF eG eH rF rG rH G : ℝ) :
    let A := iF*G+eF+rF
    let B := iG*G+eG+rG
    let C := iH*G+eH+rH
    covarianceIncrement M N A B C =
      covarianceLocalFactor M N iF iG iH * G+
      covarianceEnergyCorrection M N eF eG eH+
      (rH-N*rF-M*rG-A*B) := by
  dsimp [covarianceIncrement,covarianceLocalFactor,covarianceEnergyCorrection]
  ring

/-- Quantitative remainder estimate: if all three Taylor residuals are
at most εG and both low-moment changes are at most CG in magnitude, then
the full covariance remainder is at most [ε(1+M+N)+C²G]G. -/
theorem covarianceLocal_error_bound {M N rF rG rH dF dG G C ε : ℝ}
    (hM : 0≤M) (hN : 0≤N) (hG : 0≤G) (hC : 0≤C)
    (hrF : |rF|≤ε*G) (hrG : |rG|≤ε*G) (hrH : |rH|≤ε*G)
    (hdF : |dF|≤C*G) (hdG : |dG|≤C*G) :
    |rH-N*rF-M*rG-dF*dG| ≤ (ε*(1+M+N)+C^2*G)*G := by
  have h1 : |rH-N*rF| ≤ ε*G+N*(ε*G) := by
    calc
      |rH-N*rF| ≤ |rH|+|N*rF| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hN]; gcongr
  have h2 : |rH-N*rF-M*rG| ≤ ε*G+N*(ε*G)+M*(ε*G) := by
    calc
      _ ≤ |rH-N*rF|+|M*rG| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hM]; gcongr
  have h3 : |dF*dG|≤(C*G)*(C*G) := by
    rw [abs_mul]
    exact mul_le_mul hdF hdG (abs_nonneg _) (mul_nonneg hC hG)
  calc
    _ ≤ |rH-N*rF-M*rG|+|dF*dG| := abs_sub _ _
    _ ≤ ε*G+N*(ε*G)+M*(ε*G)+(C*G)*(C*G) := add_le_add h2 h3
    _ = _ := by ring

/-- Normalized error control yields a direct lower bound for the
covariance/stability quotient in terms of its moment quotient. -/
theorem sharpTransfer_lower {D A E k η : ℝ}
    (hE : 0≤E) (h : |D-(k*A+E)|≤η*A) :
    (k-η)*A ≤ D := by
  have hl := (abs_le.mp h).1
  linarith

/-- Near-saturation of a positive coefficient forces near-saturation of
the geometric moment ratio. This is valid for either metric when A is
the corresponding normalized moment deficit. -/
theorem sharpTransfer_moment_upper {D A E k η c ε : ℝ}
    (hk : 0<k-η) (hE : 0≤E) (hD : D≤k*c+ε)
    (h : |D-(k*A+E)|≤η*A) :
    A ≤ c+(ε+η*c)/(k-η) := by
  have hh := sharpTransfer_lower hE h
  have hA : A ≤ (k*c+ε)/(k-η) := (le_div_iff₀ hk).2 (by linarith)
  have heq : (k*c+ε)/(k-η) = c+(ε+η*c)/(k-η) := by
    field_simp [ne_of_gt hk]
    ring
  rw [←heq]
  exact hA

/-- If the moment quotient is bounded below by c−ε, an almost sharp
covariance quotient also forces the combined nonnegative normalized energy
correction to be small. -/
theorem sharpTransfer_energy_upper {D A E k η c ε : ℝ}
    (hk : 0≤k) (hη : 0≤η) (hden : 0<k-η) (hE : 0≤E)
    (hA : c-ε≤A) (hD : D≤k*c+ε)
    (h : |D-(k*A+E)|≤η*A) :
    E ≤ (1+k)*ε+η*(c+(ε+η*c)/(k-η)) := by
  have hu := sharpTransfer_moment_upper hden hE hD h
  have hkl := mul_le_mul_of_nonneg_left hA hk
  have hηu := mul_le_mul_of_nonneg_left hu hη
  have hl := (abs_le.mp h).1
  linarith only [hkl,hηu,hl,hD]

#print axioms covarianceIncrement_eq
#print axioms covarianceEnergyCorrection_nonneg
#print axioms covarianceIncrement_expansion
#print axioms covarianceLocal_error_bound
#print axioms sharpTransfer_lower
#print axioms sharpTransfer_moment_upper
#print axioms sharpTransfer_energy_upper
end PowerDistance
