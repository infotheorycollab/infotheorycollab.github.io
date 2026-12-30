import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedExponent
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedThinning

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F : Type} [Field F] [Fintype F] {m N : ℕ}
    (A : BitSubspace m) (e : F ≃ A)

def words (B : Submodule F (Fin N → F)) := (B : Set (Fin N → F)).toFinset

lemma words_card (B : Submodule F (Fin N → F)) :
    (words B).card = (Fintype.card F)^Module.finrank F B := by
  rw [words,Set.toFinset_card]
  change Fintype.card B = _
  rw [← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card]

lemma finite_achieve (hm : 0 < m) {K d : ℕ} {p R θ : ℝ} (ht : 0 ≤ θ)
    (hk : K ≤ N) (hr : K*log (Fintype.card F) ≤ N*(m*log 2)*R)
    (hd : 1 < d*(objective A p θ-R)) :
    ∃ B : Submodule F (Fin N → F), Module.finrank F B = K ∧
      listBound (words B) (encode A e) p (Fintype.card F ^ (d-1)) := by
  by_cases hn : N = 0
  · subst N
    refine ⟨⊥,by simp [show K = 0 by omega], fun y => ?_⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [words_card]
    simp only [finrank_bot,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hh := exponent_lt hm (Nat.pos_of_ne_zero hn) Fintype.card_pos hk hr hd
  have hvol (y : Fin N → BitVector m) := markov_bound A e hm ht p y
  simp only [← Fintype.card_congr e] at hvol
  obtain ⟨B,hB,hL⟩ := thin_subspace hk (near A e p) hvol hh
  refine ⟨B,hB,fun y => ?_⟩
  apply le_trans (Finset.card_le_card ?_) (hL y)
  intro x hx
  simpa [words,near,and_comm] using hx

theorem fixed_achieve (hm : 0 < m) {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R)
    (hr : R < capacity A p) :
    ∃ L : ℕ, 0 < L ∧ ∃ B : (N : ℕ) → Submodule F (Fin N → F),
      (∀ N, listBound (words (B N)) (encode A e) p L) ∧
      Tendsto (fun N => rate m N (words (B N)).card) atTop (𝓝 R) := by
  have he : ∃ θ, 0 ≤ θ ∧ R < objective A p θ := by
    by_contra! hh
    exact hr.not_ge (cap_le hh)
  obtain ⟨θ,ht,hu⟩ := he
  have hq : 0 < log (Fintype.card F) := log_pos (by exact_mod_cast Fintype.one_lt_card)
  have := ln2
  let a := R * (m*log 2) / log (Fintype.card F)
  have ha : 0 < a := by unfold a; positivity
  have h1 : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ hq,one_mul,Fintype.card_congr e,card_space,log_pow]
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < m)).mp
      (hu.trans_le (obj_le_rank A hp ht))
    linarith [mul_lt_mul_of_pos_right h ln2]
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(objective A p θ-R))
  have hh := (div_lt_iff₀ (sub_pos.mpr hu)).mp hd
  have hK (N : ℕ) : (⌊a*(N:ℝ)⌋₊:ℝ)*log (Fintype.card F) ≤ N*(m*log 2)*R := by
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hq.le)
    apply le_of_eq
    unfold a
    field_simp
  choose B hB hb using fun N => finite_achieve A e hm ht (floor_bound ha.le h1 N) (hK N) hh
  refine ⟨Fintype.card F ^ (d-1),by positivity,B,hb,?_⟩
  have hrate := floor_rate (q:=Fintype.card F) (m:=m) ha.le
  rw [show a * log (Fintype.card F) / (m*log 2) = R by unfold a; field_simp] at hrate
  simpa [words_card,hB] using hrate


open Lean in
run_cmd do
  for n in #[``words_card, ``finite_achieve, ``fixed_achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
