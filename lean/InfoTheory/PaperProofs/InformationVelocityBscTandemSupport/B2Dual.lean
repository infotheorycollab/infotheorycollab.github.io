import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Word2
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B2Core

/-!
# Theorem 2, Steps 5–6: inequality (dual-op) for `B = 2`

`dualOp_two`: for every `p ∈ (0, 1/2)` and `η = (1 - 2p)^2`, the weights
`(β_1, β_2) = (R_ub(η) η / (1 + (R_ub(η) - 1) η), η)` satisfy (dual-op).

The proof writes `g` in the Fourier–Walsh basis (`fc0, fc1, fc2, fc12`), evaluates both sides of
(dual-op) in the coordinates `p_+ = P(z_1 = +1)`, `a = E[z_2 | z_1 = +1]`, `b = E[z_2 | z_1 = -1]`
(`b2_alg`), and reduces to `core_ineq`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- `z = (-1)^b`. -/
def zsign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem zsign_false : zsign false = 1 := rfl
@[simp] theorem zsign_true : zsign true = -1 := rfl

/-- The first weight `β_1 = R_ub(η) η / (1 + (R_ub(η) - 1) η)` of eq. (beta1-from-R). -/
noncomputable def beta1 (η : ℝ) : ℝ := Rub η * η / (1 + (Rub η - 1) * η)

/-! ### Explicit forms -/

/-- `E_P[(E[h | z_1] - E[h])^2]` in the coordinates of Step 5. -/
def M0f (a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb : ℝ) : ℝ :=
  a00 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * aa) - (a00 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) + a01 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) + a10 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) + a11 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)))) ^ 2 + a01 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * aa) - (a00 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) + a01 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) + a10 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) + a11 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)))) ^ 2 + a10 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * bb) - (a00 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) + a01 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) + a10 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) + a11 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)))) ^ 2 + a11 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * bb) - (a00 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) + a01 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) + a10 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) + a11 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)))) ^ 2

/-- `E_P[(h - E[h | z_1])^2]`. -/
def M1f (a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb : ℝ) : ℝ :=
  a00 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) - (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * aa)) ^ 2 + a01 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) - (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * aa)) ^ 2 + a10 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) - (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * bb)) ^ 2 + a11 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)) - (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * bb)) ^ 2

/-- `Var_{P W^{⊗2}}(g)`. -/
def Vf (a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb : ℝ) : ℝ :=
  (a00 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) ^ 2 + (1 - δ ^ 2) * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * 1) ^ 2 + (1 - δ ^ 2) * c12 ^ 2)) + a01 * ((c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) ^ 2 + (1 - δ ^ 2) * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * 1) ^ 2 + (1 - δ ^ 2) * c12 ^ 2)) + a10 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) ^ 2 + (1 - δ ^ 2) * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2 + (1 - δ ^ 2) * c12 ^ 2)) + a11 * ((c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1)) ^ 2 + (1 - δ ^ 2) * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2 + (1 - δ ^ 2) * c12 ^ 2))) - (a00 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * 1) + a01 * (c0 + δ * c1 * 1 + (δ * c2 + δ ^ 2 * c12 * 1) * (-1)) + a10 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * 1) + a11 * (c0 + δ * c1 * (-1) + (δ * c2 + δ ^ 2 * c12 * (-1)) * (-1))) ^ 2

/-- The assembly step: from the identities of Step 5 and inequality (b2-quad). -/
theorem assemble (η κ M0 M1 V X L T ES C : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (h0 : M0 = η * X * L ^ 2) (h1 : M1 = η * T)
    (hV : V = η * X * L ^ 2 + η * T + (1 - η) * ES) (hC : C = ES - T)
    (hcore : κ * η * X * L ^ 2 ≤ C) :
    (1 + κ * (1 - η)) * M0 + 1 / η * M1 ≤ V := by
  subst h0 h1 hV
  rw [hC] at hcore
  have e : 1 / η * (η * T) = T := by rw [one_div, inv_mul_cancel_left₀ hη.ne']
  rw [e]
  have key : (η * X * L ^ 2 + η * T + (1 - η) * ES) - ((1 + κ * (1 - η)) * (η * X * L ^ 2) + T)
      = (1 - η) * (ES - T - κ * η * X * L ^ 2) := by ring
  have : 0 ≤ (1 - η) * (ES - T - κ * η * X * L ^ 2) := mul_nonneg (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
/-- Steps 5–6 in coordinates. -/
theorem b2_alg (a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb κ : ℝ) (h00 : 0 ≤ a00) (h01 : 0 ≤ a01) (h10 : 0 ≤ a10)
    (h11 : 0 ≤ a11) (hsum : a00 + a01 + a10 + a11 = 1) (r0 : (a00 + a01) * aa = a00 - a01)
    (r1 : (a10 + a11) * bb = a10 - a11) (haa0 : -1 ≤ aa) (haa1 : aa ≤ 1) (hbb0 : -1 ≤ bb)
    (hbb1 : bb ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ : κ * δ ^ 2 * Rub (δ ^ 2) ≤ 1) :
    (1 + κ * (1 - δ ^ 2)) * M0f a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb + 1 / δ ^ 2 * M1f a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb
      ≤ Vf a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb := by
  have core := core_ineq (a00 + a01) aa bb δ c1 c2 c12 κ (by linarith) (by linarith)
    haa0 haa1 hbb0 hbb1 hδ0 hδ1 hκ0 hκ
  have hI0 : M0f a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb = δ ^ 2 * ((a00 + a01) * (1 - (a00 + a01))) * (2 * c1 + (aa - bb) * c2 + δ * (aa + bb) * c12) ^ 2 := by
    unfold M0f
    linear_combination (-a00^2*aa*c12^2*δ^4 - 2*a00^2*aa*c12*c2*δ^3 - a00^2*aa*c2^2*δ^2 - 2*a00^2*c0*c12*δ^2 - 2*a00^2*c0*c2*δ - 2*a00^2*c1*c12*δ^3 - 2*a00^2*c1*c2*δ^2 - a00^2*c12^2*δ^4 - 2*a00^2*c12*c2*δ^3 - a00^2*c2^2*δ^2 - 2*a00*a01*aa*c12^2*δ^4 - 4*a00*a01*aa*c12*c2*δ^3 - 2*a00*a01*aa*c2^2*δ^2 - 4*a00*a01*c0*c12*δ^2 - 4*a00*a01*c0*c2*δ - 4*a00*a01*c1*c12*δ^3 - 4*a00*a01*c1*c2*δ^2 - a00*a10*aa*c12^2*δ^4 - 2*a00*a10*aa*c12*c2*δ^3 - a00*a10*aa*c2^2*δ^2 - 4*a00*a10*c0*c12*δ^2 - 4*a00*a10*c0*c2*δ + a00*a10*c12^2*δ^4 - 2*a00*a10*c12*c2*δ^3 - 3*a00*a10*c2^2*δ^2 - a00*a11*aa*c12^2*δ^4 - 2*a00*a11*aa*c12*c2*δ^3 - a00*a11*aa*c2^2*δ^2 - 4*a00*a11*c0*c12*δ^2 - 4*a00*a11*c0*c2*δ - 3*a00*a11*c12^2*δ^4 - 2*a00*a11*c12*c2*δ^3 + a00*a11*c2^2*δ^2 + 2*a00*aa*c12^2*δ^4 + 4*a00*aa*c12*c2*δ^3 + 2*a00*aa*c2^2*δ^2 + 2*a00*c0*c12*δ^2 + 2*a00*c0*c2*δ + 2*a00*c1*c12*δ^3 + 2*a00*c1*c2*δ^2 - a01^2*aa*c12^2*δ^4 - 2*a01^2*aa*c12*c2*δ^3 - a01^2*aa*c2^2*δ^2 - 2*a01^2*c0*c12*δ^2 - 2*a01^2*c0*c2*δ - 2*a01^2*c1*c12*δ^3 - 2*a01^2*c1*c2*δ^2 + a01^2*c12^2*δ^4 + 2*a01^2*c12*c2*δ^3 + a01^2*c2^2*δ^2 - a01*a10*aa*c12^2*δ^4 - 2*a01*a10*aa*c12*c2*δ^3 - a01*a10*aa*c2^2*δ^2 - 4*a01*a10*c0*c12*δ^2 - 4*a01*a10*c0*c2*δ + 3*a01*a10*c12^2*δ^4 + 2*a01*a10*c12*c2*δ^3 - a01*a10*c2^2*δ^2 - a01*a11*aa*c12^2*δ^4 - 2*a01*a11*aa*c12*c2*δ^3 - a01*a11*aa*c2^2*δ^2 - 4*a01*a11*c0*c12*δ^2 - 4*a01*a11*c0*c2*δ - a01*a11*c12^2*δ^4 + 2*a01*a11*c12*c2*δ^3 + 3*a01*a11*c2^2*δ^2 + 2*a01*aa*c12^2*δ^4 + 4*a01*aa*c12*c2*δ^3 + 2*a01*aa*c2^2*δ^2 + 2*a01*c0*c12*δ^2 + 2*a01*c0*c2*δ + 2*a01*c1*c12*δ^3 + 2*a01*c1*c2*δ^2 - 2*a10^2*c0*c12*δ^2 - 2*a10^2*c0*c2*δ + 2*a10^2*c1*c12*δ^3 + 2*a10^2*c1*c2*δ^2 + 2*a10^2*c12^2*δ^4 - 2*a10^2*c2^2*δ^2 - 4*a10*a11*c0*c12*δ^2 - 4*a10*a11*c0*c2*δ + 4*a10*a11*c1*c12*δ^3 + 4*a10*a11*c1*c2*δ^2 - 2*a10*bb*c12^2*δ^4 + 2*a10*bb*c2^2*δ^2 + 2*a10*c0*c12*δ^2 + 2*a10*c0*c2*δ - 2*a10*c1*c12*δ^3 - 2*a10*c1*c2*δ^2 - 2*a11^2*c0*c12*δ^2 - 2*a11^2*c0*c2*δ + 2*a11^2*c1*c12*δ^3 + 2*a11^2*c1*c2*δ^2 - 2*a11^2*c12^2*δ^4 + 2*a11^2*c2^2*δ^2 - 2*a11*bb*c12^2*δ^4 + 2*a11*bb*c2^2*δ^2 + 2*a11*c0*c12*δ^2 + 2*a11*c0*c2*δ - 2*a11*c1*c12*δ^3 - 2*a11*c1*c2*δ^2) * r0 + (2*a00^2*aa*c12^2*δ^4 - 2*a00^2*aa*c2^2*δ^2 + 2*a00^2*c0*c12*δ^2 - 2*a00^2*c0*c2*δ + 2*a00^2*c1*c12*δ^3 - 2*a00^2*c1*c2*δ^2 + 4*a00*a01*aa*c12^2*δ^4 - 4*a00*a01*aa*c2^2*δ^2 + 4*a00*a01*c0*c12*δ^2 - 4*a00*a01*c0*c2*δ + 4*a00*a01*c1*c12*δ^3 - 4*a00*a01*c1*c2*δ^2 + 2*a00*a10*aa*c12^2*δ^4 - 2*a00*a10*aa*c2^2*δ^2 - a00*a10*bb*c12^2*δ^4 + 2*a00*a10*bb*c12*c2*δ^3 - a00*a10*bb*c2^2*δ^2 + 4*a00*a10*c0*c12*δ^2 - 4*a00*a10*c0*c2*δ - a00*a10*c12^2*δ^4 + 2*a00*a10*c12*c2*δ^3 - a00*a10*c2^2*δ^2 + 2*a00*a11*aa*c12^2*δ^4 - 2*a00*a11*aa*c2^2*δ^2 - a00*a11*bb*c12^2*δ^4 + 2*a00*a11*bb*c12*c2*δ^3 - a00*a11*bb*c2^2*δ^2 + 4*a00*a11*c0*c12*δ^2 - 4*a00*a11*c0*c2*δ + a00*a11*c12^2*δ^4 - 2*a00*a11*c12*c2*δ^3 + a00*a11*c2^2*δ^2 - 2*a00*aa*c12^2*δ^4 + 2*a00*aa*c2^2*δ^2 - 2*a00*c0*c12*δ^2 + 2*a00*c0*c2*δ - 2*a00*c1*c12*δ^3 + 2*a00*c1*c2*δ^2 + 2*a01^2*aa*c12^2*δ^4 - 2*a01^2*aa*c2^2*δ^2 + 2*a01^2*c0*c12*δ^2 - 2*a01^2*c0*c2*δ + 2*a01^2*c1*c12*δ^3 - 2*a01^2*c1*c2*δ^2 + 2*a01*a10*aa*c12^2*δ^4 - 2*a01*a10*aa*c2^2*δ^2 - a01*a10*bb*c12^2*δ^4 + 2*a01*a10*bb*c12*c2*δ^3 - a01*a10*bb*c2^2*δ^2 + 4*a01*a10*c0*c12*δ^2 - 4*a01*a10*c0*c2*δ - a01*a10*c12^2*δ^4 + 2*a01*a10*c12*c2*δ^3 - a01*a10*c2^2*δ^2 + 2*a01*a11*aa*c12^2*δ^4 - 2*a01*a11*aa*c2^2*δ^2 - a01*a11*bb*c12^2*δ^4 + 2*a01*a11*bb*c12*c2*δ^3 - a01*a11*bb*c2^2*δ^2 + 4*a01*a11*c0*c12*δ^2 - 4*a01*a11*c0*c2*δ + a01*a11*c12^2*δ^4 - 2*a01*a11*c12*c2*δ^3 + a01*a11*c2^2*δ^2 - 2*a01*aa*c12^2*δ^4 + 2*a01*aa*c2^2*δ^2 - 2*a01*c0*c12*δ^2 + 2*a01*c0*c2*δ - 2*a01*c1*c12*δ^3 + 2*a01*c1*c2*δ^2 - a10^2*bb*c12^2*δ^4 + 2*a10^2*bb*c12*c2*δ^3 - a10^2*bb*c2^2*δ^2 + 2*a10^2*c0*c12*δ^2 - 2*a10^2*c0*c2*δ - 2*a10^2*c1*c12*δ^3 + 2*a10^2*c1*c2*δ^2 - a10^2*c12^2*δ^4 + 2*a10^2*c12*c2*δ^3 - a10^2*c2^2*δ^2 - 2*a10*a11*bb*c12^2*δ^4 + 4*a10*a11*bb*c12*c2*δ^3 - 2*a10*a11*bb*c2^2*δ^2 + 4*a10*a11*c0*c12*δ^2 - 4*a10*a11*c0*c2*δ - 4*a10*a11*c1*c12*δ^3 + 4*a10*a11*c1*c2*δ^2 + 2*a10*bb*c12^2*δ^4 - 4*a10*bb*c12*c2*δ^3 + 2*a10*bb*c2^2*δ^2 - 2*a10*c0*c12*δ^2 + 2*a10*c0*c2*δ + 2*a10*c1*c12*δ^3 - 2*a10*c1*c2*δ^2 - a11^2*bb*c12^2*δ^4 + 2*a11^2*bb*c12*c2*δ^3 - a11^2*bb*c2^2*δ^2 + 2*a11^2*c0*c12*δ^2 - 2*a11^2*c0*c2*δ - 2*a11^2*c1*c12*δ^3 + 2*a11^2*c1*c2*δ^2 + a11^2*c12^2*δ^4 - 2*a11^2*c12*c2*δ^3 + a11^2*c2^2*δ^2 + 2*a11*bb*c12^2*δ^4 - 4*a11*bb*c12*c2*δ^3 + 2*a11*bb*c2^2*δ^2 - 2*a11*c0*c12*δ^2 + 2*a11*c0*c2*δ + 2*a11*c1*c12*δ^3 - 2*a11*c1*c2*δ^2) * r1 + (a00^2*aa^2*c12^2*δ^4 + 2*a00^2*aa^2*c12*c2*δ^3 + a00^2*aa^2*c2^2*δ^2 + 2*a00^2*aa*c0*c12*δ^2 + 2*a00^2*aa*c0*c2*δ + 2*a00^2*aa*c1*c12*δ^3 + 2*a00^2*aa*c1*c2*δ^2 + a00^2*c0^2 + 2*a00^2*c0*c1*δ + a00^2*c1^2*δ^2 + 2*a00*a01*aa^2*c12^2*δ^4 + 4*a00*a01*aa^2*c12*c2*δ^3 + 2*a00*a01*aa^2*c2^2*δ^2 + 4*a00*a01*aa*c0*c12*δ^2 + 4*a00*a01*aa*c0*c2*δ + 4*a00*a01*aa*c1*c12*δ^3 + 4*a00*a01*aa*c1*c2*δ^2 + 2*a00*a01*c0^2 + 4*a00*a01*c0*c1*δ + 2*a00*a01*c1^2*δ^2 - 2*a00*a10*aa*bb*c12^2*δ^4 + 2*a00*a10*aa*bb*c2^2*δ^2 + 2*a00*a10*aa*c0*c12*δ^2 + 2*a00*a10*aa*c0*c2*δ - 2*a00*a10*aa*c1*c12*δ^3 - 2*a00*a10*aa*c1*c2*δ^2 - 2*a00*a10*bb*c0*c12*δ^2 + 2*a00*a10*bb*c0*c2*δ - 2*a00*a10*bb*c1*c12*δ^3 + 2*a00*a10*bb*c1*c2*δ^2 + 2*a00*a10*c0^2 - 2*a00*a10*c1^2*δ^2 - 2*a00*a11*aa*bb*c12^2*δ^4 + 2*a00*a11*aa*bb*c2^2*δ^2 + 2*a00*a11*aa*c0*c12*δ^2 + 2*a00*a11*aa*c0*c2*δ - 2*a00*a11*aa*c1*c12*δ^3 - 2*a00*a11*aa*c1*c2*δ^2 - 2*a00*a11*bb*c0*c12*δ^2 + 2*a00*a11*bb*c0*c2*δ - 2*a00*a11*bb*c1*c12*δ^3 + 2*a00*a11*bb*c1*c2*δ^2 + 2*a00*a11*c0^2 - 2*a00*a11*c1^2*δ^2 + 2*a00*aa*bb*c12^2*δ^4 - 2*a00*aa*bb*c2^2*δ^2 - 2*a00*aa*c0*c12*δ^2 - 2*a00*aa*c0*c2*δ + 2*a00*aa*c1*c12*δ^3 + 2*a00*aa*c1*c2*δ^2 + a00*bb^2*c12^2*δ^4 - 2*a00*bb^2*c12*c2*δ^3 + a00*bb^2*c2^2*δ^2 + 4*a00*bb*c1*c12*δ^3 - 4*a00*bb*c1*c2*δ^2 - a00*c0^2 - 2*a00*c0*c1*δ + 3*a00*c1^2*δ^2 + a01^2*aa^2*c12^2*δ^4 + 2*a01^2*aa^2*c12*c2*δ^3 + a01^2*aa^2*c2^2*δ^2 + 2*a01^2*aa*c0*c12*δ^2 + 2*a01^2*aa*c0*c2*δ + 2*a01^2*aa*c1*c12*δ^3 + 2*a01^2*aa*c1*c2*δ^2 + a01^2*c0^2 + 2*a01^2*c0*c1*δ + a01^2*c1^2*δ^2 - 2*a01*a10*aa*bb*c12^2*δ^4 + 2*a01*a10*aa*bb*c2^2*δ^2 + 2*a01*a10*aa*c0*c12*δ^2 + 2*a01*a10*aa*c0*c2*δ - 2*a01*a10*aa*c1*c12*δ^3 - 2*a01*a10*aa*c1*c2*δ^2 - 2*a01*a10*bb*c0*c12*δ^2 + 2*a01*a10*bb*c0*c2*δ - 2*a01*a10*bb*c1*c12*δ^3 + 2*a01*a10*bb*c1*c2*δ^2 + 2*a01*a10*c0^2 - 2*a01*a10*c1^2*δ^2 - 2*a01*a11*aa*bb*c12^2*δ^4 + 2*a01*a11*aa*bb*c2^2*δ^2 + 2*a01*a11*aa*c0*c12*δ^2 + 2*a01*a11*aa*c0*c2*δ - 2*a01*a11*aa*c1*c12*δ^3 - 2*a01*a11*aa*c1*c2*δ^2 - 2*a01*a11*bb*c0*c12*δ^2 + 2*a01*a11*bb*c0*c2*δ - 2*a01*a11*bb*c1*c12*δ^3 + 2*a01*a11*bb*c1*c2*δ^2 + 2*a01*a11*c0^2 - 2*a01*a11*c1^2*δ^2 + 2*a01*aa*bb*c12^2*δ^4 - 2*a01*aa*bb*c2^2*δ^2 - 2*a01*aa*c0*c12*δ^2 - 2*a01*aa*c0*c2*δ + 2*a01*aa*c1*c12*δ^3 + 2*a01*aa*c1*c2*δ^2 + a01*bb^2*c12^2*δ^4 - 2*a01*bb^2*c12*c2*δ^3 + a01*bb^2*c2^2*δ^2 + 4*a01*bb*c1*c12*δ^3 - 4*a01*bb*c1*c2*δ^2 - a01*c0^2 - 2*a01*c0*c1*δ + 3*a01*c1^2*δ^2 + a10^2*bb^2*c12^2*δ^4 - 2*a10^2*bb^2*c12*c2*δ^3 + a10^2*bb^2*c2^2*δ^2 - 2*a10^2*bb*c0*c12*δ^2 + 2*a10^2*bb*c0*c2*δ + 2*a10^2*bb*c1*c12*δ^3 - 2*a10^2*bb*c1*c2*δ^2 + a10^2*c0^2 - 2*a10^2*c0*c1*δ + a10^2*c1^2*δ^2 + 2*a10*a11*bb^2*c12^2*δ^4 - 4*a10*a11*bb^2*c12*c2*δ^3 + 2*a10*a11*bb^2*c2^2*δ^2 - 4*a10*a11*bb*c0*c12*δ^2 + 4*a10*a11*bb*c0*c2*δ + 4*a10*a11*bb*c1*c12*δ^3 - 4*a10*a11*bb*c1*c2*δ^2 + 2*a10*a11*c0^2 - 4*a10*a11*c0*c1*δ + 2*a10*a11*c1^2*δ^2 - a10*bb^2*c12^2*δ^4 + 2*a10*bb^2*c12*c2*δ^3 - a10*bb^2*c2^2*δ^2 + 2*a10*bb*c0*c12*δ^2 - 2*a10*bb*c0*c2*δ - 2*a10*bb*c1*c12*δ^3 + 2*a10*bb*c1*c2*δ^2 - a10*c0^2 + 2*a10*c0*c1*δ - a10*c1^2*δ^2 + a11^2*bb^2*c12^2*δ^4 - 2*a11^2*bb^2*c12*c2*δ^3 + a11^2*bb^2*c2^2*δ^2 - 2*a11^2*bb*c0*c12*δ^2 + 2*a11^2*bb*c0*c2*δ + 2*a11^2*bb*c1*c12*δ^3 - 2*a11^2*bb*c1*c2*δ^2 + a11^2*c0^2 - 2*a11^2*c0*c1*δ + a11^2*c1^2*δ^2 - a11*bb^2*c12^2*δ^4 + 2*a11*bb^2*c12*c2*δ^3 - a11*bb^2*c2^2*δ^2 + 2*a11*bb*c0*c12*δ^2 - 2*a11*bb*c0*c2*δ - 2*a11*bb*c1*c12*δ^3 + 2*a11*bb*c1*c2*δ^2 - a11*c0^2 + 2*a11*c0*c1*δ - a11*c1^2*δ^2) * hsum
  have hI1 : M1f a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb = δ ^ 2 * ((a00 + a01) * (c2 + δ * c12) ^ 2 * (1 - aa ^ 2) + (1 - (a00 + a01)) * (c2 - δ * c12) ^ 2 * (1 - bb ^ 2)) := by
    unfold M1f
    linear_combination (2*aa*c12^2*δ^4 + 4*aa*c12*c2*δ^3 + 2*aa*c2^2*δ^2) * r0 + (2*bb*c12^2*δ^4 - 4*bb*c12*c2*δ^3 + 2*bb*c2^2*δ^2) * r1 + (-bb^2*c12^2*δ^4 + 2*bb^2*c12*c2*δ^3 - bb^2*c2^2*δ^2 + c12^2*δ^4 - 2*c12*c2*δ^3 + c2^2*δ^2) * hsum
  have hIV : Vf a00 a01 a10 a11 c0 c1 c2 c12 δ aa bb = δ ^ 2 * ((a00 + a01) * (1 - (a00 + a01))) * (2 * c1 + (aa - bb) * c2 + δ * (aa + bb) * c12) ^ 2 + δ ^ 2 * ((a00 + a01) * (c2 + δ * c12) ^ 2 * (1 - aa ^ 2) + (1 - (a00 + a01)) * (c2 - δ * c12) ^ 2 * (1 - bb ^ 2))
      + (1 - δ ^ 2) * (a00 * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * 1) ^ 2) + a01 * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * 1) ^ 2) + a10 * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2) + a11 * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2) + (1 - δ ^ 2) * c12 ^ 2) := by
    unfold Vf
    linear_combination (a00*aa*c12^2*δ^4 + 2*a00*aa*c12*c2*δ^3 + a00*aa*c2^2*δ^2 + 2*a00*c0*c12*δ^2 + 2*a00*c0*c2*δ + 2*a00*c1*c12*δ^3 + 2*a00*c1*c2*δ^2 + a00*c12^2*δ^4 + 2*a00*c12*c2*δ^3 + a00*c2^2*δ^2 + a01*aa*c12^2*δ^4 + 2*a01*aa*c12*c2*δ^3 + a01*aa*c2^2*δ^2 + 2*a01*c0*c12*δ^2 + 2*a01*c0*c2*δ + 2*a01*c1*c12*δ^3 + 2*a01*c1*c2*δ^2 - a01*c12^2*δ^4 - 2*a01*c12*c2*δ^3 - a01*c2^2*δ^2 + 2*a10*c0*c12*δ^2 + 2*a10*c0*c2*δ - 2*a10*c1*c12*δ^3 - 2*a10*c1*c2*δ^2 - 2*a10*c12^2*δ^4 + 2*a10*c2^2*δ^2 + 2*a11*c0*c12*δ^2 + 2*a11*c0*c2*δ - 2*a11*c1*c12*δ^3 - 2*a11*c1*c2*δ^2 + 2*a11*c12^2*δ^4 - 2*a11*c2^2*δ^2 - 2*c0*c12*δ^2 - 2*c0*c2*δ - 2*c1*c12*δ^3 - 2*c1*c2*δ^2) * r0 + (-2*a00*aa*c12^2*δ^4 + 2*a00*aa*c2^2*δ^2 - 2*a00*c0*c12*δ^2 + 2*a00*c0*c2*δ - 2*a00*c1*c12*δ^3 + 2*a00*c1*c2*δ^2 - 2*a01*aa*c12^2*δ^4 + 2*a01*aa*c2^2*δ^2 - 2*a01*c0*c12*δ^2 + 2*a01*c0*c2*δ - 2*a01*c1*c12*δ^3 + 2*a01*c1*c2*δ^2 + a10*bb*c12^2*δ^4 - 2*a10*bb*c12*c2*δ^3 + a10*bb*c2^2*δ^2 - 2*a10*c0*c12*δ^2 + 2*a10*c0*c2*δ + 2*a10*c1*c12*δ^3 - 2*a10*c1*c2*δ^2 + a10*c12^2*δ^4 - 2*a10*c12*c2*δ^3 + a10*c2^2*δ^2 + a11*bb*c12^2*δ^4 - 2*a11*bb*c12*c2*δ^3 + a11*bb*c2^2*δ^2 - 2*a11*c0*c12*δ^2 + 2*a11*c0*c2*δ + 2*a11*c1*c12*δ^3 - 2*a11*c1*c2*δ^2 - a11*c12^2*δ^4 + 2*a11*c12*c2*δ^3 - a11*c2^2*δ^2 + 2*c0*c12*δ^2 - 2*c0*c2*δ - 2*c1*c12*δ^3 + 2*c1*c2*δ^2) * r1 + (2*a00*aa*bb*c12^2*δ^4 - 2*a00*aa*bb*c2^2*δ^2 - 2*a00*aa*c0*c12*δ^2 - 2*a00*aa*c0*c2*δ + 2*a00*aa*c1*c12*δ^3 + 2*a00*aa*c1*c2*δ^2 + a00*bb^2*c12^2*δ^4 - 2*a00*bb^2*c12*c2*δ^3 + a00*bb^2*c2^2*δ^2 + 4*a00*bb*c1*c12*δ^3 - 4*a00*bb*c1*c2*δ^2 - a00*c0^2 - 2*a00*c0*c1*δ + 3*a00*c1^2*δ^2 + 2*a01*aa*bb*c12^2*δ^4 - 2*a01*aa*bb*c2^2*δ^2 - 2*a01*aa*c0*c12*δ^2 - 2*a01*aa*c0*c2*δ + 2*a01*aa*c1*c12*δ^3 + 2*a01*aa*c1*c2*δ^2 + a01*bb^2*c12^2*δ^4 - 2*a01*bb^2*c12*c2*δ^3 + a01*bb^2*c2^2*δ^2 + 4*a01*bb*c1*c12*δ^3 - 4*a01*bb*c1*c2*δ^2 - a01*c0^2 - 2*a01*c0*c1*δ + 3*a01*c1^2*δ^2 - a10*bb^2*c12^2*δ^4 + 2*a10*bb^2*c12*c2*δ^3 - a10*bb^2*c2^2*δ^2 + 2*a10*bb*c0*c12*δ^2 - 2*a10*bb*c0*c2*δ - 2*a10*bb*c1*c12*δ^3 + 2*a10*bb*c1*c2*δ^2 - a10*c0^2 + 2*a10*c0*c1*δ - a10*c1^2*δ^2 - a11*bb^2*c12^2*δ^4 + 2*a11*bb^2*c12*c2*δ^3 - a11*bb^2*c2^2*δ^2 + 2*a11*bb*c0*c12*δ^2 - 2*a11*bb*c0*c2*δ - 2*a11*bb*c1*c12*δ^3 + 2*a11*bb*c1*c2*δ^2 - a11*c0^2 + 2*a11*c0*c1*δ - a11*c1^2*δ^2 - bb^2*c12^2*δ^4 + 2*bb^2*c12*c2*δ^3 - bb^2*c2^2*δ^2 + 2*c12^2*δ^4 - 2*c12^2*δ^2 + c12^2 - 2*c12*c2*δ^3 + c2^2*δ^2) * hsum
  have hIC : ((a00 + a01) * ((c1 + δ * c12 * aa) ^ 2 + (c2 + δ * c12) ^ 2 * aa ^ 2 + (1 - δ ^ 2 * aa ^ 2) * c12 ^ 2) + (1 - (a00 + a01)) * ((c1 + δ * c12 * bb) ^ 2 + (c2 - δ * c12) ^ 2 * bb ^ 2 + (1 - δ ^ 2 * bb ^ 2) * c12 ^ 2)) = (a00 * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * 1) ^ 2) + a01 * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * 1) ^ 2) + a10 * ((c1 + δ * c12 * 1) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2) + a11 * ((c1 + δ * c12 * (-1)) ^ 2 + (c2 + δ * c12 * (-1)) ^ 2) + (1 - δ ^ 2) * c12 ^ 2) - ((a00 + a01) * (c2 + δ * c12) ^ 2 * (1 - aa ^ 2) + (1 - (a00 + a01)) * (c2 - δ * c12) ^ 2 * (1 - bb ^ 2)) := by
    linear_combination (2*c1*c12*δ) * r0 + (2*c1*c12*δ) * r1 + (-2*bb*c1*c12*δ - c1^2 - 2*c12^2*δ^2 + 2*c12*c2*δ - c2^2) * hsum
  exact assemble (δ ^ 2) κ _ _ _ _ _ _ _ _ (pow_pos hδ0 2) (by nlinarith) hI0 hI1 hIV hIC core

/-! ### Fourier–Walsh evaluation for `B = 2` -/

section eval

variable (p : ℝ) (g : Word 2 → ℝ)

/-- Fourier–Walsh coefficients of `g`. -/
noncomputable def fc0 : ℝ :=
  (g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true]) / 4
noncomputable def fc1 : ℝ :=
  (g ![false, false] + g ![false, true] - g ![true, false] - g ![true, true]) / 4
noncomputable def fc2 : ℝ :=
  (g ![false, false] - g ![false, true] + g ![true, false] - g ![true, true]) / 4
noncomputable def fc12 : ℝ :=
  (g ![false, false] - g ![false, true] - g ![true, false] + g ![true, true]) / 4

theorem chan_word2 (s t : Bool) :
    chan p g ![s, t] = fc0 g + (1 - 2 * p) * fc1 g * zsign s + (1 - 2 * p) * fc2 g * zsign t
      + (1 - 2 * p) ^ 2 * fc12 g * zsign s * zsign t := by
  cases s <;> cases t <;> simp [chan, sum_word2, bscProd_word2, zsign, fc0, fc1, fc2, fc12] <;> ring

theorem sqchan_word2 (s t : Bool) :
    ∑ y, bscProd p ![s, t] y * g y ^ 2 = chan p g ![s, t] ^ 2 + (1 - (1 - 2 * p) ^ 2) *
      ((fc1 g + (1 - 2 * p) * fc12 g * zsign t) ^ 2 + (fc2 g + (1 - 2 * p) * fc12 g * zsign s) ^ 2
        + (1 - (1 - 2 * p) ^ 2) * fc12 g ^ 2) := by
  rw [chan_word2]
  cases s <;> cases t <;> simp [sum_word2, bscProd_word2, zsign, fc0, fc1, fc2, fc12] <;> ring

theorem word2_eta (x : Word 2) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

theorem sqchan_gen (x : Word 2) :
    ∑ y, bscProd p x y * g y ^ 2 = chan p g x ^ 2 + (1 - (1 - 2 * p) ^ 2) *
      ((fc1 g + (1 - 2 * p) * fc12 g * zsign (x 1)) ^ 2
        + (fc2 g + (1 - 2 * p) * fc12 g * zsign (x 0)) ^ 2
        + (1 - (1 - 2 * p) ^ 2) * fc12 g ^ 2) := by
  have h := sqchan_word2 p g (x 0) (x 1)
  rw [← word2_eta x] at h
  exact h

end eval

theorem variance_outDist {B : ℕ} (p : ℝ) (P g : Word B → ℝ) :
    variance (outDist p P) g =
      (∑ x, P x * ∑ y, bscProd p x y * g y ^ 2) - (∑ x, P x * chan p g x) ^ 2 := by
  unfold variance expect outDist chan
  congr 1
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem condPrefix_zero {B : ℕ} (P h : Word B → ℝ) (hP : ∑ x, P x = 1) (x : Word B) :
    condPrefix P h 0 x = ∑ x, P x * h x := by
  simp [condPrefix, prefixEq_zero, hP]

theorem condPrefix_one_word2 (P h : Word 2 → ℝ) (s t : Bool) :
    condPrefix P h 1 ![s, t] = (P ![s, false] * h ![s, false] + P ![s, true] * h ![s, true]) /
      (P ![s, false] + P ![s, true]) := by
  unfold condPrefix
  rw [sum_word2, sum_word2]
  cases s <;> simp [prefixEq_one_word2]

theorem condPrefix_two_eq (P h : Word 2 → ℝ) (x : Word 2) :
    condPrefix P h 2 x = P x * h x / P x := by
  have key : ∀ f : Word 2 → ℝ, (∑ x', if PrefixEq 2 x x' then f x' else 0) = f x := by
    intro f
    rw [Finset.sum_eq_single x (fun b _ hb => if_neg fun h =>
      hb ((prefixEq_two_word2 x b).mp h).symm) (by simp)]
    exact if_pos ((prefixEq_two_word2 x x).mpr rfl)
  unfold condPrefix
  rw [key, key]

theorem mdNormSq_one_word2 (P h : Word 2 → ℝ) :
    mdNormSq P h 1 = expect P (fun x => (h x - condPrefix P h 1 x) ^ 2) := by
  unfold mdNormSq expect
  refine Finset.sum_congr rfl fun x _ => ?_
  show P x * (condPrefix P h 2 x - condPrefix P h 1 x) ^ 2 = P x * (h x - condPrefix P h 1 x) ^ 2
  rw [condPrefix_two_eq]
  by_cases hx : P x = 0
  · simp [hx]
  · rw [mul_div_cancel_left₀ _ hx]

section bridge

variable (p : ℝ) (g : Word 2 → ℝ) (P : Word 2 → ℝ)

/-- `E[h | z_1]` in the coordinates `a`, `b` (when `P(z_1) > 0`). -/
theorem cp1_val (s t : Bool) (hm : P ![s, false] + P ![s, true] ≠ 0) :
    condPrefix P (chan p g) 1 ![s, t] = fc0 g + (1 - 2 * p) * fc1 g * zsign s
      + ((1 - 2 * p) * fc2 g + (1 - 2 * p) ^ 2 * fc12 g * zsign s)
        * ((P ![s, false] - P ![s, true]) / (P ![s, false] + P ![s, true])) := by
  rw [condPrefix_one_word2, chan_word2, chan_word2]
  simp only [zsign_false, zsign_true]
  have hw := mul_inv_cancel₀ hm
  linear_combination (fc0 g + (1 - 2 * p) * fc1 g * zsign s) * hw

theorem zero_of_fiber (hP0 : ∀ x, 0 ≤ P x) (s t : Bool) (hm : P ![s, false] + P ![s, true] = 0) :
    P ![s, t] = 0 := by
  have h0 : P ![s, false] = 0 := le_antisymm (by linarith [hP0 ![s, true]]) (hP0 _)
  have h1 : P ![s, true] = 0 := le_antisymm (by linarith [hP0 ![s, false]]) (hP0 _)
  cases t
  · exact h0
  · exact h1

theorem cp1_sq (hP0 : ∀ x, 0 ≤ P x) (s t : Bool) (c : ℝ) :
    P ![s, t] * (condPrefix P (chan p g) 1 ![s, t] - c) ^ 2 =
      P ![s, t] * (fc0 g + (1 - 2 * p) * fc1 g * zsign s
      + ((1 - 2 * p) * fc2 g + (1 - 2 * p) ^ 2 * fc12 g * zsign s)
        * ((P ![s, false] - P ![s, true]) / (P ![s, false] + P ![s, true])) - c) ^ 2 := by
  by_cases hm : P ![s, false] + P ![s, true] = 0
  · rw [zero_of_fiber P hP0 s t hm]; simp
  · rw [cp1_val p g P s t hm]

theorem cp1_sq' (hP0 : ∀ x, 0 ≤ P x) (s t : Bool) (c : ℝ) :
    P ![s, t] * (c - condPrefix P (chan p g) 1 ![s, t]) ^ 2 =
      P ![s, t] * (c - (fc0 g + (1 - 2 * p) * fc1 g * zsign s
      + ((1 - 2 * p) * fc2 g + (1 - 2 * p) ^ 2 * fc12 g * zsign s)
        * ((P ![s, false] - P ![s, true]) / (P ![s, false] + P ![s, true])))) ^ 2 := by
  by_cases hm : P ![s, false] + P ![s, true] = 0
  · rw [zero_of_fiber P hP0 s t hm]; simp
  · rw [cp1_val p g P s t hm]

set_option maxHeartbeats 2000000 in
theorem md0_bridge (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) :
    mdNormSq P (chan p g) 0 = M0f (P ![false, false]) (P ![false, true]) (P ![true, false])
      (P ![true, true]) (fc0 g) (fc1 g) (fc2 g) (fc12 g) (1 - 2 * p)
      ((P ![false, false] - P ![false, true]) / (P ![false, false] + P ![false, true]))
      ((P ![true, false] - P ![true, true]) / (P ![true, false] + P ![true, true])) := by
  unfold mdNormSq expect
  simp only [zero_add, condPrefix_zero P (chan p g) hP1]
  simp only [sum_word2, cp1_sq p g P hP0, chan_word2, zsign_false, zsign_true]
  unfold M0f
  ring

set_option maxHeartbeats 2000000 in
theorem md1_bridge (hP0 : ∀ x, 0 ≤ P x) :
    mdNormSq P (chan p g) 1 = M1f (P ![false, false]) (P ![false, true]) (P ![true, false])
      (P ![true, true]) (fc0 g) (fc1 g) (fc2 g) (fc12 g) (1 - 2 * p)
      ((P ![false, false] - P ![false, true]) / (P ![false, false] + P ![false, true]))
      ((P ![true, false] - P ![true, true]) / (P ![true, false] + P ![true, true])) := by
  rw [mdNormSq_one_word2]
  unfold expect
  simp only [sum_word2, cp1_sq' p g P hP0]
  simp only [chan_word2, zsign_false, zsign_true]
  unfold M1f
  ring

set_option maxHeartbeats 2000000 in
theorem var_bridge (aa bb : ℝ) :
    variance (outDist p P) g = Vf (P ![false, false]) (P ![false, true]) (P ![true, false])
      (P ![true, true]) (fc0 g) (fc1 g) (fc2 g) (fc12 g) (1 - 2 * p) aa bb := by
  rw [variance_outDist]
  simp only [sqchan_gen]
  simp only [sum_word2, chan_word2, zsign_false, zsign_true, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  unfold Vf
  ring

end bridge

theorem ratio_facts {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) * ((u - v) / (u + v)) = u - v ∧ -1 ≤ (u - v) / (u + v) ∧ (u - v) / (u + v) ≤ 1 := by
  by_cases h : u + v = 0
  · have hu0 : u = 0 := le_antisymm (by linarith) hu
    have hv0 : v = 0 := le_antisymm (by linarith) hv
    subst hu0 hv0; norm_num
  · have hpos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
    refine ⟨mul_div_cancel₀ _ h, ?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

/-- Inequality (dual-op) holds for `B = 2` with `β = (β_1(η), η)`, `η = (1 - 2p)^2`
(Theorem 2(1), first part). -/
theorem dualOp_two (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    DualOp p ![beta1 ((1 - 2 * p) ^ 2), (1 - 2 * p) ^ 2] := by
  intro P hP g
  obtain ⟨hP0, hP1⟩ := hP
  have hδ0 : 0 < 1 - 2 * p := by linarith
  have hδ1 : 1 - 2 * p < 1 := by linarith
  have hη0 : 0 < (1 - 2 * p) ^ 2 := by positivity
  have hR2 := two_le_Rub ((1 - 2 * p) ^ 2)
  have hRη : 0 < Rub ((1 - 2 * p) ^ 2) * (1 - 2 * p) ^ 2 := mul_pos (by linarith) hη0
  have hRinv := mul_inv_cancel₀ hRη.ne'
  have hβ1 : 1 / beta1 ((1 - 2 * p) ^ 2) = 1 + (Rub ((1 - 2 * p) ^ 2) * (1 - 2 * p) ^ 2)⁻¹
      * (1 - (1 - 2 * p) ^ 2) := by
    unfold beta1
    rw [one_div, inv_div, div_eq_mul_inv]
    linear_combination hRinv
  have hκ : (Rub ((1 - 2 * p) ^ 2) * (1 - 2 * p) ^ 2)⁻¹ * (1 - 2 * p) ^ 2
      * Rub ((1 - 2 * p) ^ 2) ≤ 1 := by
    have e : (Rub ((1 - 2 * p) ^ 2) * (1 - 2 * p) ^ 2)⁻¹ * (1 - 2 * p) ^ 2
        * Rub ((1 - 2 * p) ^ 2) = 1 := by linear_combination hRinv
    rw [e]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one]
  rw [hβ1, md0_bridge p g P hP0 hP1, md1_bridge p g P hP0,
    var_bridge p g P ((P ![false, false] - P ![false, true]) / (P ![false, false] + P ![false, true]))
      ((P ![true, false] - P ![true, true]) / (P ![true, false] + P ![true, true]))]
  obtain ⟨r0, ha0, ha1⟩ := ratio_facts (hP0 ![false, false]) (hP0 ![false, true])
  obtain ⟨r1, hb0, hb1⟩ := ratio_facts (hP0 ![true, false]) (hP0 ![true, true])
  have hsum : P ![false, false] + P ![false, true] + P ![true, false] + P ![true, true] = 1 := by
    rw [← hP1, sum_word2]
  exact b2_alg _ _ _ _ _ _ _ _ _ _ _ _ (hP0 _) (hP0 _) (hP0 _) (hP0 _) hsum r0 r1 ha0 ha1 hb0 hb1
    hδ0 hδ1 (inv_nonneg.mpr hRη.le) hκ

end InfoTheory.PaperProofs.InformationVelocityBscTandem
