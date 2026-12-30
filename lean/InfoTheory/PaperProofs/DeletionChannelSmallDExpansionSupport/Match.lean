import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Envelope

/-! A good block forces a coincidence whenever two alignments spend at
least L-5k consecutive ranks in that block. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {L : ℕ}

/-- A pair of increasing, disjoint-at-equal-rank embeddings of the same trace. -/
def IsBad (x : Word L) : Prop :=
  ∃ m : ℕ, L - 5 * (L / 1000) ≤ m ∧ ∃ i j : Fin m ↪o Fin L,
    (∀ r, i r ≠ j r) ∧ ∀ r, x (i r) = x (j r)

namespace Align

def block (x : Stream) (L r : ℕ) : Word L := fun i => x (r*L+i.val)

variable {n M r t h : ℕ} {x y : Stream} {a b : Path}

def Inside (L r : ℕ) (a : Path) (i : ℕ) : Prop := r*L ≤ a i ∧ a i < (r+1)*L

theorem embed_segment (ha : Fits x y n M a) (hm : t+h ≤ M)
    (hi : ∀ j < h, Inside L r a (t+j)) :
    ∃ e : Fin h ↪o Fin L, ∀ j, r*L + (e j).val = a (t+j.val) := by
  let f (j : Fin h) : Fin L := ⟨a (t+j.val) - r*L,by
    have hh := hi j.val j.isLt
    unfold Inside at hh
    rw [Nat.add_mul,one_mul] at hh
    omega⟩
  have hs : StrictMono f := by
    intro i j hij
    have h₁ := (hi i.val i.isLt).1
    have h₂ := ha.step (t+i.val) (t+j.val) (by omega) (by omega)
    change (f i).val < (f j).val
    unfold f
    dsimp
    omega
  refine ⟨OrderEmbedding.ofStrictMono f hs,fun j => ?_⟩
  exact Nat.add_sub_of_le (hi j.val j.isLt).1

theorem coincidence (ha : Fits x y n M a) (hb : Fits x y n M b)
    (hg : ¬ IsBad (block x L r)) (hm : t+h ≤ M) (hh : L-5*(L/1000) ≤ h)
    (hi : ∀ j < h, Inside L r a (t+j) ∧ Inside L r b (t+j)) :
    ∃ i, t ≤ i ∧ i < t+h ∧ a i = b i := by
  by_contra! hn
  obtain ⟨f,hf⟩ := embed_segment ha hm (fun j hj => (hi j hj).1)
  obtain ⟨g,hg'⟩ := embed_segment hb hm (fun j hj => (hi j hj).2)
  refine hg ⟨h,hh,f,g,?_,?_⟩
  · intro j he
    apply hn (t+j.val) (by omega) (by omega)
    rw [← hf j,← hg' j,he]
  · intro j
    rw [block,block,hf,hg',ha.same _ (by omega),hb.same _ (by omega)]

end Align

open Lean in
run_cmd do
  for nm in #[``Align.embed_segment,``Align.coincidence] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
