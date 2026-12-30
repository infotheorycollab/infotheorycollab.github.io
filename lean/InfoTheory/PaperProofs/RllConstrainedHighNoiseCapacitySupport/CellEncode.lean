import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellResidue

/-! Short encodings of nonspread and single-residue sets. Readout at
an invalid offset is arbitrary since the constructed codes always fit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section
variable {T L : ℕ} {s : Finset (Fin T)}

def jump (i : Fin T) (a : ℕ) : Fin T :=
  if h : i.val + a < T then ⟨i.val+a,h⟩ else i

lemma jump_eq {i j : Fin T} {a : ℕ} (h : i.val + a = j.val) :
    jump i a = j := by
  have ht : i.val+a < T := by omega
  unfold jump
  rw [dite_eq_left ht]
  exact Fin.ext h

def closeRead (z : (Fin T × Fin L) × Finset (Fin T)) :=
  insert z.1.1 (insert (jump z.1.1 (z.1.2.val+1)) z.2)

lemma close_code (hs : 3 ≤ s.card) (hp : ¬ Spread L s) :
    ∃ z : (Fin T × Fin L) × Finset (Fin T),
      z.2 ≠ ∅ ∧ closeRead z = s ∧ s.card = 2+z.2.card := by
  unfold Spread at hp
  push Not at hp
  obtain ⟨i,hi,j,hj,hij,hg⟩ := hp
  have hle : i.val < j.val := hij
  let o : Fin L := ⟨j.val-i.val-1,by omega⟩
  have he : jump i (o.val+1) = j := jump_eq (by simp only [o]; omega)
  have hji := mem_erase.mpr ⟨hij.ne',hj⟩
  have hc : ((s.erase i).erase j).card = s.card-2 := by
    rw [card_erase_of_mem hji,card_erase_of_mem hi]
    omega
  refine ⟨((i,o),(s.erase i).erase j),?_,?_,?_⟩
  · exact nonempty_iff_ne_empty.mp (card_pos.mp (by dsimp; omega))
  · simp only [closeRead,he,insert_erase hji,insert_erase hi]
  · dsimp
    omega

def residueRead (L : ℕ) (z : (Fin T × Fin (T/L) × Fin (T/L)) × Finset (Fin T)) :=
  insert z.1.1 (insert (jump z.1.1 (L*(z.1.2.1.val+1)))
    (insert (jump z.1.1 (L*(z.1.2.2.val+1))) z.2))

lemma residue_jump (hL : 0 < L) {i j : Fin T} (hij : i < j)
    (h : i.val ≡ j.val [MOD L]) :
    ∃ a : Fin (T/L), jump i (L*(a.val+1)) = j := by
  obtain ⟨a,ha⟩ := h.dvd'
  have hi : i.val < j.val := hij
  have ha' : 0 < a := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at ha
    omega
  have ht : a ≤ T/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm,← ha]; omega)
  refine ⟨⟨a-1,by omega⟩,jump_eq ?_⟩
  change i.val+L*(a-1+1) = j.val
  rw [Nat.sub_add_cancel ha',← ha]
  omega

lemma residue_code (hL : 0 < L) (hs : 3 ≤ s.card) (hp : SameResidue L s) :
    ∃ z : (Fin T × Fin (T/L) × Fin (T/L)) × Finset (Fin T),
      residueRead L z = s ∧ s.card = 3+z.2.card := by
  let i := s.min' (card_pos.mp (by omega))
  have hi : i ∈ s := min'_mem _ _
  have h1 := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
  have h2 := card_erase_of_mem hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((s.erase i).erase j).card by omega)
  have h3 := card_erase_of_mem hk
  have hj' := (mem_erase.mp hj).2
  have hk' := (mem_erase.mp hk).2
  have hk'' := (mem_erase.mp hk').2
  have hij : i < j := lt_of_le_of_ne (min'_le s j hj') (mem_erase.mp hj).1.symm
  have hik : i < k := lt_of_le_of_ne (min'_le s k hk'') (mem_erase.mp hk').1.symm
  obtain ⟨a,ha⟩ := residue_jump hL hij (hp i hi j hj')
  obtain ⟨b,hb⟩ := residue_jump hL hik (hp i hi k hk'')
  refine ⟨((i,a,b),((s.erase i).erase j).erase k),?_,?_⟩
  · simp only [residueRead,ha,hb,insert_erase hk,insert_erase hj,insert_erase hi]
  · dsimp
    omega

end
run_cmd do
  for result in #[``jump_eq, ``close_code, ``residue_jump, ``residue_code] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
