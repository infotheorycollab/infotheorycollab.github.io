import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassOuter
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassSchedule

/-! Passing from worst-case hard list budgets and from the RS dimension
to score-test thresholds. Natural logarithms are converted to bits. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

variable {I A C : Type} [Fintype A] [Fintype C] [Fintype I] [Nonempty A] [Nonempty C]
    {m N L : ℕ} {R : ℝ}

def bits (m q : ℕ) : ℝ := log q/(m*log 2)

lemma bits_le (hm : 0 < m) (q : ℕ) (hq : 0 < q) (ha : q ≤ 2^m) :
    bits m q ≤ 1 := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  have hi := log_le_log h (show (q:ℝ) ≤ 2^m by exact_mod_cast ha)
  rw [log_pow] at hi
  exact (div_le_one (mul_pos (Nat.cast_pos.mpr hm) ln2)).mpr hi

lemma eligible_of_product (Z : Rule (Fin N) A (Bits m)) (hR : 0 < R) (hn : 0 < N)
    (hs : 0 < Z.size) (hc : 0 ≤ Z.cut) (he : effective m Z ≤ 1)
    (hp : R*N ≤ effective m Z*Z.cut) : Eligible R Z := by
  have hx := (mul_pos hR (Nat.cast_pos.mpr hn)).trans_le hp
  exact ⟨hs,⟨pos_of_mul_pos_left hx hc,he⟩,hp⟩

lemma Hard.eligible (H : Hard (Fin N) A (Bits m)) (hR : 0 < R) (hn : 0 < N) (hm : 0 < m)
    {X : C → Fin N → A} (ha : Fintype.card A ≤ 2^m)
    (hl : H.ℓ ≤ Fintype.card A) (hg : H.g ≤ N)
    (ho : admissible X H.ℓ H.g L) (hL : 0 < L)
    (hc : R*N*(m*log 2) ≤ log (Fintype.card C)-log L) :
    Eligible R H.rule := by
  have hd := mul_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) ln2
  have hq : (0:ℝ) < Fintype.card A := by positivity
  have hx : (0:ℝ) < H.ℓ := Nat.cast_pos.mpr H.pos
  have hs := outer_bound ho hl (by simpa using hg)
  have ht := log_le_log (by positivity) hs
  rw [log_mul (by positivity) (by positivity),log_pow,log_div hx.ne' hq.ne'] at ht
  apply eligible_of_product H.rule hR hn hx (Nat.cast_nonneg _)
  · refine le_trans ?_ (bits_le hm _ Fintype.card_pos ha)
    exact div_le_div_of_nonneg_right (sub_le_self _
      (log_nonneg (show (1:ℝ) ≤ H.ℓ by exact_mod_cast H.pos))) hd.le
  · change R*N ≤ (log (Fintype.card A)-log H.ℓ)/(m*log 2)*H.g
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [ht,hc]

lemma Soft.eligible (M : Soft (Fin N) A (Bits m)) (hR : 0 < R) (hn : 0 < N)
    (hm : 0 < m) (ha : Fintype.card A ≤ 2^m) (D : ℕ)
    (hc : R*N ≤ bits m (Fintype.card A)*D) :
    Eligible R (M.rule D) := by
  have he : effective m (M.rule D) = bits m (Fintype.card A) := by
    simp [effective,Soft.rule,bits]
  exact eligible_of_product _ hR hn one_pos (Nat.cast_nonneg D)
    (he.le.trans (bits_le hm _ Fintype.card_pos ha)) (by rw [he];exact hc)

open Lean in
run_cmd do
  for n in #[``bits, ``bits_le, ``eligible_of_product, ``Hard.eligible, ``Soft.eligible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
