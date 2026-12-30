import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead

/-! The alternating data are legal and have no zero triples.
The marker is handled separately from the data. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

variable {n L : ℕ}

lemma data_position (n i : ℕ) (hL : 0 < L) :
    ∃ j : Fin (n+1), ∃ o : ℕ, i = j.val * L + o ∧ (o < L ∨ j.val = n) := by
  by_cases h : i/L < n
  · refine ⟨⟨i/L,by omega⟩,i%L,?_,.inl (Nat.mod_lt i hL)⟩
    exact (Nat.div_add_mod' i L).symm
  refine ⟨Fin.last n,i-n*L,?_,.inr rfl⟩
  rw [Fin.val_last,Nat.add_sub_of_le ((Nat.le_div_iff_mul_le hL).mp (by omega))]

lemma blockCell_alt (x : Words (n+1)) (j : Fin (n+1)) (L o : ℕ) (ho : o ≠ 0) :
    blockCell L x j o = alternateBit (x j) o := by
  simp [blockCell,cellBit,ho]

lemma data_join (x : Words (n+1)) (hL : 3 ≤ L) (j : Fin (n+1)) (hj : j.val < n) :
    ∃ a b : Bool,
      dataBit L x (j.val*L+(L-1)) = a ∧
      dataBit L x (j.val*L+(L-1)+1) = repairBit a b ∧
      dataBit L x (j.val*L+(L-1)+2) = !b := by
  let k : Fin (n+1) := ⟨j.val+1,by omega⟩
  have hk : k.val*L = j.val*L + L := Nat.succ_mul _ _
  have hp : (⟨k.val-1,by omega⟩ : Fin (n+1)) = j := by ext; simp [k]
  have hn : k.val ≠ 0 := Nat.succ_ne_zero _
  have hl : 0 < L := by omega
  refine ⟨alternateBit (x j) (L-1),x k,?_,?_,?_⟩
  · rw [data_local hl x j (.inl (by omega)),blockCell_alt _ _ _ _ (by omega)]
  · rw [show j.val*L+(L-1)+1 = k.val*L+0 by omega,data_local hl x k (.inl hl)]
    simp only [blockCell,hn,↓reduceIte,hp,cellBit]
  rw [show j.val*L+(L-1)+2 = k.val*L+1 by omega,data_local hl x k (.inl (by omega)),
    blockCell_alt _ _ _ _ (by decide),alternateBit,alternateBit]

theorem data_structure (x : Words (n+1)) (hL : 3 ≤ L) (i : ℕ) :
    (dataBit L x i = true → dataBit L x (i+1) = false) ∧
    (dataBit L x i = false → dataBit L x (i+1) = false → dataBit L x (i+2) = true) := by
  have hl : 0 < L := by omega
  obtain ⟨j,o,rfl,ho⟩ := data_position n i hl
  by_cases hs : o+1 < L ∨ j.val = n
  · rw [Nat.add_assoc _ o 1,data_local hl x j ho,data_local hl x j hs]
    constructor
    · unfold blockCell
      split
      · simp [alternateBit]
      exact cell_inside_step _ _ _ _
    by_cases hu : o+2 < L ∨ j.val = n
    · rw [Nat.add_assoc _ o 2,data_local hl x j hu,blockCell_alt _ _ _ (o+1) (by omega),
        blockCell_alt _ _ _ (o+2) (by omega),show alternateBit (x j) (o+2) = !(alternateBit (x j) (o+1)) from rfl]
      simp
    rw [blockCell_alt _ _ _ o (by omega),blockCell_alt _ _ _ (o+1) (by omega),
      alternateBit]
    cases alternateBit (x j) o <;> simp
  have he : o = L-1 := by omega
  subst o
  obtain ⟨a,b,ha,hb,hc⟩ := data_join x hL j (by omega)
  rw [ha,hb,hc]
  cases a <;> cases b <;> simp [repairBit]

end
run_cmd do
  for result in #[``data_position, ``blockCell_alt, ``data_join, ``data_structure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
