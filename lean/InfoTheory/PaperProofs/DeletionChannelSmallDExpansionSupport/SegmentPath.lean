import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Segments

/-! The individual block traces determine an actual alignment and rank
counts, even if there are several ways to realize each block trace. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def ranks (y : Blocks) (a i : ℕ) := (segment y a i).length

theorem ranks_succ (y : Blocks) (a i : ℕ) :
    ranks y a (i+1) = ranks y a i + (y (a+i)).length := by
  simp [ranks,segment]

theorem ranks_mono (y : Blocks) (a : ℕ) : Monotone (ranks y a) :=
  monotone_nat_of_le_succ (fun i => by rw [ranks_succ]; omega)

variable {x y : Blocks} {L a q : ℕ}

theorem span (x y : List Bool) (b : Path) (hb : Embeds x y b) (i : ℕ) (hi : i < y.length) :
    i ≤ b i ∧ b i + y.length ≤ x.length + i := by
  unfold Embeds at hb
  have := hb.step 0 i (by omega) hi
  have := hb.step i (y.length-1) (by omega) (by omega)
  have := hb.bound (y.length-1) (by omega)
  omega

theorem Valid.path (h : Valid x y L a q) :
    ∃ b, Embeds (segment x a q) (segment y a q) b ∧
      ∀ r < q, ∀ i, ranks y a r ≤ i → i < ranks y a (r+1) →
        r*L + i ≤ b i + ranks y a r ∧ b i + ranks y a (r+1) ≤ (r+1)*L + i := by
  induction q with
  | zero =>
    obtain ⟨b,hb⟩ := count_path h.count
    exact ⟨b,hb,by simp⟩
  | succ q ih =>
    have hp := h.prefix (by omega : q ≤ q+1)
    obtain ⟨b,hb,hi⟩ := ih hp
    obtain ⟨c,hc⟩ := count_path (h.pos q (by omega))
    refine ⟨_,splice_embeds hb hc,?_⟩
    intro r hr i hl hu
    change r*L+i ≤ splice _ (ranks y a q) b c i + _ ∧
      splice _ (ranks y a q) b c i + _ ≤ _
    by_cases ht : r < q
    · have hlt := hu.trans_le (ranks_mono y a ht)
      simp only [splice,ite_eq_left hlt]
      exact hi r ht i hl hu
    have he : r = q := by omega
    subst r
    rw [ranks_succ] at hu ⊢
    simp only [splice,ite_eq_right (not_lt.mpr hl),hp.length]
    have hg := span _ _ _ hc (i-ranks y a q) (by omega)
    rw [h.len q (by omega)] at hg
    rw [Nat.add_mul,one_mul]
    omega

open Lean in
run_cmd do
  for nm in #[``ranks_succ,``ranks_mono,``span,``Valid.path] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
