/- SPDX-License-Identifier: MIT -/
import PowerDistanceScalar
set_option warningAsError true
namespace PowerDistance
noncomputable section

/-- The two radial ball-potential identities imply the full multiplier
without any residual normalization assumptions. The identities themselves
are geometric hypotheses, not asserted as purely scalar results. -/
theorem derivativeFactor_of_radial_identities {d q D P I : ℝ}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hP : (2*d)*P=(2*d+q)*D)
    (hI : 2*(d+q-1)*I=q*(d+q)*P) :
    I=derivativeFactor d q*D := by
  have hD : 0 < 4*d*(d+q-1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have he : I=(q*(d+q)*(2*d+q)*D)/(4*d*(d+q-1)) := by
    apply (eq_div_iff (ne_of_gt hD)).2
    calc
      I*(4*d*(d+q-1)) = (2*d)*(2*(d+q-1)*I) := by ring
      _ = (2*d)*(q*(d+q)*P) := by rw [hI]
      _ = q*(d+q)*((2*d)*P) := by ring
      _ = q*(d+q)*((2*d+q)*D) := by rw [hP]
      _ = q*(d+q)*(2*d+q)*D := by ring
  rw [he,derivativeFactor,A]
  ring

/-- Sharp leading variance prefactor positivity from the actual derivative
identities, conditional on the two radial moment relations. -/
theorem radial_prefactor_pos {d p Dp D2p Pp P2p Ip I2p : ℝ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hv : Dp^2 < D2p)
    (hPp : (2*d)*Pp=(2*d+p)*Dp)
    (hIp : 2*(d+p-1)*Ip=p*(d+p)*Pp)
    (hP2p : (2*d)*P2p=(2*d+2*p)*D2p)
    (hI2p : 2*(d+2*p-1)*I2p=(2*p)*(d+2*p)*P2p) :
    0 < I2p-2*Dp*Ip := by
  have h1 := derivativeFactor_of_radial_identities hd hp hPp hIp
  have h2 := derivativeFactor_of_radial_identities hd (show 1 ≤ 2*p by linarith) hP2p hI2p
  rw [h1,h2]
  have hk := kCoeff_pos hd hp hv
  unfold kCoeff at hk
  nlinarith only [hk]

#print axioms derivativeFactor_of_radial_identities
#print axioms radial_prefactor_pos
end
end PowerDistance
