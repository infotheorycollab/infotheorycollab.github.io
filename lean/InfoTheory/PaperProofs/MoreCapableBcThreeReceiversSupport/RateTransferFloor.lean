import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPermute
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]


def size (n : ℕ) (r : ℝ) := Nat.max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*r)))

lemma size_pos (n : ℕ) (r : ℝ) : 0 < size n r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

lemma log_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

lemma log_exp (x : ℝ) : log2 ((2:ℝ)^x) = x := by
  rw [log2,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'

lemma size_bounds (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (n:ℝ)*r-1 ≤ log2 (size n r) ∧ log2 (size n r) ≤ (n:ℝ)*r := by
  let z := (2:ℝ)^((n:ℝ)*r)
  have h1 : (1:ℝ) ≤ size n r := by exact_mod_cast (show 1 ≤ size n r from size_pos n r)
  have hp : (0:ℝ) < size n r := by linarith
  have hm : (Nat.floor z : ℝ) ≤ size n r := by exact_mod_cast le_max_right 1 (Nat.floor z)
  have hlo : z ≤ 2 * (size n r : ℝ) := by linarith [Nat.sub_one_lt_floor z]
  have hz : 1 ≤ z := Real.one_le_rpow one_le_two (by positivity)
  have hhi : (size n r : ℝ) ≤ z := by
    change (↑(max 1 (Nat.floor z)) : ℝ) ≤ z
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le hz (Nat.floor_le (by linarith))
  have h := log_mono (by linarith : 0 < z) hlo
  have h' := log_mono hp hhi
  have he : log2 z = (n:ℝ)*r := log_exp _
  have ht : log2 2 = 1 := by simpa using log_exp 1
  rw [he,Bridge.log2_mul_pos (by norm_num) hp,ht] at h
  rw [he] at h'
  exact ⟨by linarith,h'⟩

lemma safe_size {n : ℕ} {r s ε e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hsmall : e*r ≤ ε/4) (hn : 8 ≤ (n:ℝ)*ε) (hs : s-r ≤ ε/2) :
    n*(s-ε) ≤ safe (Fin (size n r)) e := by
  rw [safe,Fintype.card_fin]
  obtain ⟨hl,hu⟩ := size_bounds n hr
  have hp : (0:ℝ) ≤ n := by positivity
  linarith only [hl,hn,mul_le_mul_of_nonneg_left hu he,
    mul_le_mul_of_nonneg_left hsmall hp,mul_le_mul_of_nonneg_left hs hp]

open Lean in
run_cmd do
  for n in #[``size, ``size_pos, ``log_mono, ``log_exp, ``size_bounds, ``safe_size] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
