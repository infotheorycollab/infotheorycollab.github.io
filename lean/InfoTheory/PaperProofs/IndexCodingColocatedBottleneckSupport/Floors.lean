import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}


def msgCount (t : ℕ) (R : ℝ) := Nat.max 1 ⌊(2:ℝ)^((t:ℝ)*R)⌋₊

theorem msg_pos (t : ℕ) (R : ℝ) : 0 < msgCount t R := by
  show 1 ≤ msgCount t R
  exact le_max_left _ _

theorem bits_exp (x : ℝ) : log2 ((2:ℝ)^x) = x := by
  rw [log2,Real.log_rpow (by norm_num : (0:ℝ)<2),mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem bits_power (M k : ℕ) : log2 ((M:ℝ)^k) = k*log2 M := by
  unfold log2
  rw [Real.log_pow,mul_div_assoc]

theorem bits_strict {x y : ℝ} (hx : 0 < x) (h : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx h) (Real.log_pos (by norm_num))

theorem msg_lower (t : ℕ) (R : ℝ) : t*R < 1 + log2 (msgCount t R) := by
  have hm : (1:ℝ) ≤ msgCount t R := by exact_mod_cast (show 1 ≤ _ from msg_pos t R)
  have hf : (⌊(2:ℝ)^((t:ℝ)*R)⌋₊:ℝ) ≤ msgCount t R :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hx := Nat.lt_floor_add_one ((2:ℝ)^((t:ℝ)*R))
  have h := bits_strict (by positivity : (0:ℝ) < 2^((t:ℝ)*R))
    (show (2:ℝ)^((t:ℝ)*R) < 2 * msgCount t R by linarith)
  rw [bits_exp,log2,Real.log_mul (by norm_num) (by linarith),add_div,
    div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at h
  exact h

theorem msg_fit {M b : ℕ} {R : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hr : R < log2 M / b) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, L ≤ t → msgCount t R ≤ M^(t/b) := by
  let r := log2 M / b
  obtain ⟨l,hl⟩ := exists_nat_gt (log2 M / (r-R))
  refine ⟨l+1,by omega,fun t ht => ?_⟩
  have hlt : (l:ℝ) < t := by exact_mod_cast ht
  have hgap := (div_lt_iff₀ (sub_pos.mpr (show R < r from hr))).mp (hl.trans hlt)
  have hrem : (t:ℝ) ≤ ((t/b:ℕ):ℝ)*b + b := by
    exact_mod_cast (show t ≤ t/b*b+b by
      have h := Nat.div_add_mod t b
      rw [mul_comm] at h
      have := Nat.mod_lt t hb
      omega)
  have hn : 0 ≤ r := div_nonneg (log2_nonneg_of_one_le
    (Nat.one_le_cast.mpr hM)) (by positivity)
  have he : b*r = log2 M := mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)
  have hh := mul_le_mul_of_nonneg_right hrem hn
  rw [add_mul,mul_assoc,he] at hh
  have hh' : t*R ≤ ((t/b:ℕ):ℝ)*log2 M := by linarith
  have hc : (2:ℝ)^((t:ℝ)*R) ≤ (M:ℝ)^(t/b) := by
    by_contra! h
    have w := bits_strict (by positivity) h
    rw [bits_power,bits_exp] at w
    exact (not_lt.mpr hh') w
  apply max_le (Nat.one_le_pow _ _ hM)
  exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity)).trans
    (by simpa using hc))

open Lean in
run_cmd do
  for n in #[``msgCount, ``msg_pos, ``bits_exp, ``bits_power, ``bits_strict, ``msg_lower, ``msg_fit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
