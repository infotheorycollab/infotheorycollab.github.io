import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeRow

/-! Markov's inequality as a finite, integer list-agreement test. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode Finset
open scoped Classical

variable {p t r : ℝ} {a b w m L N H : ℕ} {A C U : Type}

lemma markov (d : Fin N → ℝ) (X : Fin N → A) (S : Fin N → Finset A)
    (ht : 0 < t) (hr : p ≤ (1-r)*t) (hd : ∀ i, 0 ≤ d i) (hp : ∑ i, d i ≤ p*N)
    (hh : ∀ i, d i ≤ t → X i ∈ S i) : ⌈r*N⌉₊ ≤ Pass.agree X S := by
  have h (i : Fin N) : t ≤ d i + if X i ∈ S i then t else 0 := by
    by_cases hi : X i ∈ S i
    · rw [if_pos hi];linarith [hd i]
    · rw [if_neg hi,add_zero];exact (lt_of_not_ge (mt (hh i) hi)).le
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    ← sum_filter (p:=fun i => X i ∈ S i),sum_const,nsmul_eq_mul] at hs
  apply Nat.ceil_le.mpr
  unfold Pass.agree
  apply le_of_mul_le_mul_right _ ht
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)]

variable [DecidableEq A] {G : Inner a m}
    (T : Tree G p b N L U) (E : A ≃ InfoTheory.PaperProofs.CssStabilizerGvBarriers.BitVector w)
    (X : C → Fin N → A)

def stage (ha : b+w ≤ a) (hm : 0 < m) (ht : 0 < t) (hr : p ≤ (1-r)*t)
    (hX : Function.Injective X) (ℓ : ℕ)
    (R : Recovery X (fun _ : Unit => ℓ) (fun _ => ⌈r*N⌉₊) H)
    (hl : ∀ (y : Received m N) i, (lists G b E t y i).card ≤ ℓ) :
    Tree G p (b+w) N (H*L) (C × U) := by
  apply Decode.join T E X ha hX (fun y => R.run () (lists G b E t y))
    (fun y => R.bound _ _ (hl y))
  intro z y hy
  exact R.complete _ _ (hl y) _ (markov _ _ _ ht hr
    (fun i => by unfold Decode.dist;positivity) (sum_dist hm hy) (fun i h => lists_mem T E X ha hm z y i h))

open Lean in
run_cmd do
  for n in #[``markov, ``stage] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
