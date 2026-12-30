import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}


theorem independence_bits (G : IndexCodingInstance n) (t : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    log2 (independence G (Fin (msgCount t R))) ≤
      ((n:ℝ) - indexCodingBroadcastRate G)*(t*R+1) := by
  let b := ⌊t*R⌋₊ + 1
  have hb : 0 < b := Nat.succ_pos _
  have he : t*R < (b:ℝ) := by
    unfold b
    push_cast
    exact Nat.lt_floor_add_one _
  have hu : (b:ℝ) ≤ t*R+1 := by
    unfold b
    push_cast
    gcongr; exact Nat.floor_le (by positivity)
  have hm : msgCount t R ≤ 2^b := by
    apply max_le (Nat.one_le_pow _ _ (by decide))
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he.le
    rw [Real.rpow_natCast] at h
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (by positivity)).trans (by simpa using h)
  letI : NeZero (msgCount t R) := ⟨(msg_pos t R).ne'⟩
  have hx : independence G (Fin (msgCount t R)) ≤ alpha G b :=
    alphabet_mono G (by simpa [Word] using hm)
  have hf := finite_upper G hb
  rw [savings] at hf
  have hs := (div_le_iff₀ (by positivity : (0:ℝ)<b)).mp (le_sub_comm.mp hf)
  exact (log2_le_log2 (Nat.cast_pos.mpr (independence_pos G _))
    (Nat.cast_le.mpr hx)).trans (hs.trans
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (beta_le_n G))))

theorem real_bits_pow (x : ℝ) (k : ℕ) : log2 (x^k) = k*log2 x := by
  unfold log2
  rw [Real.log_pow,mul_div_assoc]

open Lean in
run_cmd do
  for n in #[``independence_bits, ``real_bits_pow] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
