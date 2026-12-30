import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Operational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter
namespace Operational

theorem cap_pack {n k r : ℕ} (hn : 0 < n) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    cap k (R+a/2) ≤ cap (k*n+r) (R/n+a) := by
  apply max_le_max le_rfl
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < n := by linarith
  have hm : (n:ℝ)*(R/n+a) = R+n*a := by rw [mul_add,mul_div_cancel₀ _ h₂.ne']
  rw [add_mul,mul_assoc,hm]
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg k))
    (le_add_of_nonneg_right (by positivity))

theorem residue {k n r : ℕ} (hn : 0 < n) (hr : r < n) {C D a : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ha : 0 < a) (hk : (n:ℝ)*C/(a/2) ≤ k) :
    k*(n*D+a/2)+r*C ≤ ((k*n+r:ℕ):ℝ)*(D+a) := by
  have hb := (div_le_iff₀ (half_pos ha)).mp hk
  have hu : (r:ℝ)*C ≤ (n:ℝ)*C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hc
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ k*a by positivity)
  push_cast
  linarith only [hb,hu,hs,mul_nonneg (Nat.cast_nonneg r) (add_nonneg hd ha.le)]

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.cap_pack, ``Operational.residue] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
