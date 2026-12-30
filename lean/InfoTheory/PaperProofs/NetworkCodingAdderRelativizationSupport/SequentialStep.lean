import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Budget
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.PrefixRows
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

def HasSequence (G : Finset (Msg K M)) (n : ℕ) :=
  ∃ w : Msg K n → Msg K M, Sequential w ∧ ∀ x, w x ∈ G

theorem first_sequence {G : Finset (Msg 1 M)} (h : n ≤ G.card) : HasSequence G n := by
  obtain ⟨a,ha⟩ := choose_rows G (Fin n) (by simpa using h)
  refine ⟨fun x => a (x 0),⟨?_,?_⟩,fun _ => ha _⟩
  · intro x y i he
    exact congrArg (fun z => a z i) (he 0 (Fin.zero_le _))
  intro x y i he
  have e : a (x 0) = a (y 0) := by
    funext j
    rw [Subsingleton.elim j i]
    exact he
  rw [Subsingleton.elim i 0]
  exact a.injective e

theorem hit_row {α β : Type} [Fintype α] (S : Finset (β × α)) (y : β) (z : α)
    (h : z ∉ badRow S y) : (y,z) ∈ S := by
  by_contra he
  exact h (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem next_sequence {G : Finset (Msg (K+1) M)} (hq : 0 < q) (h₁ : q ≤ 1)
    (hc : n*L ≤ M) (hu : (n:ℝ)^(K+1)*q^L < 1)
    (h : HasSequence (denseRows (rowsOf G) q) n) : HasSequence G n := by
  obtain ⟨w,hw,hg⟩ := h
  obtain ⟨a,j,hj⟩ := disjoint_bins (fun x => badRow (rowsOf G) (w x)) (Fin n)
    (L := L) (by simpa using hc) hq.le h₁ (fun x => (mem_filter.mp (hg x)).2)
    (by simpa [Msg,Fintype.card_fun,pow_succ,mul_comm] using hu)
  refine ⟨_,hw.extend a j,fun x => rowsOf_mem ?_⟩
  exact hit_row _ _ _ (hj (x (Fin.last K)) (startWord x))

theorem sequential_induction [NeZero M] [NeZero n] (hq : 0 < q) (h₁ : q ≤ 1)
    (hc : n*L ≤ M) (hb : n ≤ ⌈(1-q)*(M:ℝ)⌉₊) (hK : 1 ≤ K)
    (hu : (n:ℝ)^K*q^L < 1) (G : Finset (Msg K M))
    (he : (1-q^K)*(M:ℝ)^K ≤ (G.card : ℝ)) : HasSequence G n := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [pow_one] at he
    exact first_sequence (hb.trans (Nat.ceil_le.mpr he))
  | succ k hk ih =>
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    apply next_sequence hq h₁ hc hu
    exact ih (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (Nat.le_succ k)) (by positivity)) hu) _ (dense_prefix G hq he)

open Lean in
run_cmd do
  for n in #[``HasSequence, ``first_sequence, ``hit_row, ``next_sequence, ``sequential_induction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
