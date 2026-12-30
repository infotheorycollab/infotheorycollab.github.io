import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshArea
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassRules

/-! A deterministic counting proof of the tail-area criterion for recovery
by a finite family of list passes. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Finset
open scoped Classical

variable {w p : ℝ} {n m N : ℕ}

lemma layers (hw : 0 ≤ w) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ range n, if node w i < x then w else 0) ≤ x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : node w n < x
    · rw [if_pos h]
      have he := sum_le_sum (s:=range n)
        (f:=fun i => if node w i < x then w else 0) (g:=fun _ => w)
        (fun i _ => by split <;> first | exact hw | exact le_rfl)
      rw [sum_const,nsmul_eq_mul,card_range] at he
      unfold node at h
      push_cast at h
      linarith
    · rwa [if_neg h,add_zero]

lemma cover {A : Type} (X : Fin N → A) (d : Fin N → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hN : 0 < N) (hw : 0 < w)
    (S : Fin n → Fin N → Finset A) (a : Fin n → ℝ)
    (hs : ∀ j i, d i ≤ node w j.val → X i ∈ S j i)
    (hp : p < ∑ j : Fin n, w*(1-a j)) (hr : ∑ i, d i ≤ p*N) :
    ∃ j, ⌈a j*N⌉₊ ≤ Pass.agree X (S j) := by
  by_contra! hh
  let B (j : Fin n) (i : Fin N) := if node w j.val < d i then w else 0
  have hu (i : Fin N) : ∑ j, B j i ≤ d i := by
    have h := layers hw.le n (d i) (hd i)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h
  have hl (j : Fin n) : w*(1-a j)*N ≤ ∑ i, B j i := by
    have h := Nat.lt_ceil.mp (hh j)
    let T := univ.filter (fun i => X i ∈ S j i)
    have hT : (T.card:ℝ) < a j*N := h
    have hb (i : Fin N) : w ≤ B j i + if X i ∈ S j i then w else 0 := by
      unfold B
      by_cases hi : node w j.val < d i
      · rw [if_pos hi]
        split <;> linarith
      · rw [if_neg hi, if_pos (hs j i (le_of_not_gt hi)),zero_add]
    have he := sum_le_sum (s:=univ) fun i _ => hb i
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
      ← sum_filter (p:=fun i => X i ∈ S j i),sum_const,nsmul_eq_mul] at he
    unfold T at hT
    linarith [mul_lt_mul_of_pos_right hT hw]
  have ht := sum_le_sum (s:=univ) fun j _ => hl j
  rw [← sum_mul,sum_comm] at ht
  exact (mul_lt_mul_of_pos_right hp (Nat.cast_pos.mpr hN)).not_ge
    ((ht.trans (sum_le_sum fun i _ => hu i)).trans hr)

open Lean in
run_cmd do
  for n in #[``layers, ``cover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
