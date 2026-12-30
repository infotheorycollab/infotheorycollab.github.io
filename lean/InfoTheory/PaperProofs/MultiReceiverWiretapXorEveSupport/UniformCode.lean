import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Allocation
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Known.Entropy

/-! Uniform Eve output approximation implies the normalized information
bounds, independently of the size of Eve's alphabet. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
open Finset InfoTheory.Bridge Continuity Filter

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k : ℕ}

def independent (k : ℕ) (Q : ProbDist Z) : DMC (Bits k) Z :=
  ⟨fun _ => Q.pmf,fun _ => Q.nonneg,fun _ => Q.sum_one⟩

theorem bits_log (k : ℕ) : log2 (Fintype.card (Bits k)) = k := by
  simp [Bits,log2,Real.log_pow,Real.log_pos (show (1:ℝ)<2 by norm_num) |>.ne']

theorem independent_info (k : ℕ) (Q : ProbDist Z) :
    mutualInfo ((independent k Q).joint (message k)) = 0 := by
  have e : ((independent k Q).joint (message k)).snd = Q := by
    apply law_ext
    intro z
    simp [ProbDist.snd,DMC.joint,independent,← sum_mul,(message k).sum_one]
  rw [mutualInfo,dmc_joint_fst,e]
  change _ + _ - shannonEntropy ((message k).prod Q) = _
  rw [shannonEntropy_prod,sub_self]

theorem uniform_leak (W : DMC (Bits k) Z) (Q : ProbDist Z) {δ : ℝ}
    (hu : δ ≤ 1) (h : Close W (independent k Q) δ) :
    mutualInfo (W.joint (message k)) ≤ 2*δ*k+4 := by
  have g := joint_close h (message k)
  have hmi := mutualInfo_continuity (W.joint (message k)) ((independent k Q).joint (message k))
  rw [independent_info,sub_zero,← log2_eq_logb,bits_log] at hmi
  have ht := tvDistance_nonneg (W.joint (message k)) ((independent k Q).joint (message k))
  generalize tvDistance (W.joint (message k)) ((independent k Q).joint (message k)) = t at *
  have hb := Known.binaryEntropy_le_one (div_nonneg ht (by linarith : 0 ≤ 1 + t))
    ((div_le_one (by linarith : 0 < 1+t)).mpr (by linarith))
  exact (le_abs_self _).trans (hmi.trans (by nlinarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))

theorem decode_info (W : DMC (Bits k) Y) (d : Y → Bits k) {δ : ℝ}
    (h : estErrorProb (W.joint (message k)) d ≤ δ) :
    k - (1+δ*k) ≤ mutualInfo (W.joint (message k)) := by
  let P := W.joint (message k)
  have f := fano_inequality_card P d
  have b := Known.binaryEntropy_le_one (estErrorProb_nonneg P d) (estErrorProb_le_one P d)
  have e : shannonEntropy P.fst = k := by
    rw [show P.fst = message k from dmc_joint_fst _ _,
      (shannonEntropy_eq_log2_card_iff (message k)).mpr rfl,bits_log]
  rw [bits_log] at f
  change _ ≤ mutualInfo P
  unfold condEntropy at f
  unfold mutualInfo
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Cited single-user code input in maximum-error form after restricting
to the first 2^k messages. Only the resulting average error is needed. -/
def UniformCode (W : DMC X Y) (E : DMC X Z) (c : ℝ) :=
  ∀ r : ℝ, 0 < r → r < c → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, (k:ℝ) ≤ n*r → ∃ (enc : DMC (Bits k) (Fin n → X))
      (d : (Fin n → Y) → Bits k) (Q : ProbDist (Fin n → Z)),
      estErrorProb ((cascade enc (W.power n)).joint (message k)) d ≤ δ ∧
      Close (cascade enc (E.power n)) (independent k Q) δ

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
