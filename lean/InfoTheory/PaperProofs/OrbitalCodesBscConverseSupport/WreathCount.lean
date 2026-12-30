import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Wreath

/-! Counting bounds for wreath orbit codes (used in Theorem 5).

* `card_orb_wreath_le`: `|w (N ≀ S_m)| ≤ m! ∏_i |w_i N|` (Regime 3).
* `card_orb_wreath_le_mask`: if every block orbit `w_j N` with `j ∉ X` lies in a code `D`,
  then `|w (N ≀ S_m)| ≤ C(m, |X|) · 2^{B|X|} · |D|^{m-|X|}` (Regime 1; this replaces the
  entropy-subadditivity step of the paper by a direct count). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open scoped BigOperators

variable {m B : ℕ}

/-- Every codeword of the wreath orbit code carries, in block `i`, a word of the block
orbit code of the block `π i` of the seed, for one permutation `π` of the blocks. -/
theorem exists_perm_of_mem_orb_wreath {N : Subgroup (Equiv.Perm (Fin B))}
    {w x : Fin m × Fin B → Bool} (hx : x ∈ orb w (wreath N)) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, blockWord x i ∈ orb (blockWord w (π i)) N := by
  obtain ⟨g, hg, rfl⟩ := mem_orb.mp hx
  obtain ⟨π, h, hN, rfl⟩ := mem_wreath.mp hg
  exact ⟨π, fun i => mem_orb.mpr ⟨h i, hN i, rfl⟩⟩

/-- Words whose block `i` lies in `F i` for every `i`. -/
def blockFill (F : Fin m → Finset (Fin B → Bool)) : Finset (Fin m × Fin B → Bool) :=
  (Fintype.piFinset F).map (Equiv.curry (Fin m) (Fin B) Bool).symm.toEmbedding

theorem mem_blockFill {F : Fin m → Finset (Fin B → Bool)} {x : Fin m × Fin B → Bool} :
    x ∈ blockFill F ↔ ∀ i, blockWord x i ∈ F i := by
  unfold blockFill
  rw [Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
  rfl

theorem card_blockFill (F : Fin m → Finset (Fin B → Bool)) :
    (blockFill F).card = ∏ i, (F i).card := by
  unfold blockFill
  rw [Finset.card_map, Fintype.card_piFinset]

/-- **Regime 3 count.** `|w (N ≀ S_m)| ≤ m! ∏_i |w_i N|`. -/
theorem card_orb_wreath_le (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool) :
    (orb w (wreath N)).card ≤ m.factorial * ∏ i, (orb (blockWord w i) N).card := by
  classical
  have hsub : orb w (wreath N) ⊆ (Finset.univ : Finset (Equiv.Perm (Fin m))).biUnion
      (fun π => blockFill (fun i => orb (blockWord w (π i)) N)) := by
    intro x hx
    obtain ⟨π, hπ⟩ := exists_perm_of_mem_orb_wreath hx
    exact Finset.mem_biUnion.mpr ⟨π, Finset.mem_univ _, mem_blockFill.mpr hπ⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm (π : Equiv.Perm (Fin m)) :
      (blockFill (fun i => orb (blockWord w (π i)) N)).card =
        ∏ i, (orb (blockWord w i) N).card := by
    rw [card_blockFill]
    exact Equiv.prod_comp π (fun i => (orb (blockWord w i) N).card)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

private theorem prod_ite_mem_card (E : Finset (Fin m)) (a b : ℕ) :
    ∏ i, (if i ∈ E then a else b) = a ^ E.card * b ^ (m - E.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · simp
  · have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i ∈ E)
    have h1 : (Finset.univ.filter fun i => i ∈ E).card = E.card := by simp
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega

/-- **Regime 1 count.** If the block orbit codes outside the index set `X` all lie in
the code `D`, then `|w (N ≀ S_m)| ≤ C(m, |X|) 2^{B|X|} |D|^{m-|X|}`. -/
theorem card_orb_wreath_le_mask (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (X : Finset (Fin m)) (D : Finset (Fin B → Bool))
    (hD : ∀ j ∉ X, orb (blockWord w j) N ⊆ D) :
    (orb w (wreath N)).card ≤ m.choose X.card * ((2 ^ B) ^ X.card * D.card ^ (m - X.card)) := by
  classical
  let fill : Finset (Fin m) → Finset (Fin m × Fin B → Bool) :=
    fun E => blockFill (fun i => if i ∈ E then Finset.univ else D)
  have hsub : orb w (wreath N) ⊆
      (Finset.univ.powersetCard X.card).biUnion fill := by
    intro x hx
    obtain ⟨π, hπ⟩ := exists_perm_of_mem_orb_wreath hx
    refine Finset.mem_biUnion.mpr ⟨X.map π.symm.toEmbedding, ?_, mem_blockFill.mpr fun i => ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_map _⟩
    · by_cases hi : i ∈ X.map π.symm.toEmbedding
      · simp only [hi, if_true]; exact Finset.mem_univ _
      · simp only [hi, if_false]
        have hπi : π i ∉ X := by
          intro h
          apply hi
          exact Finset.mem_map.mpr ⟨π i, h, by simp⟩
        exact hD (π i) hπi (hπ i)
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∀ E ∈ Finset.univ.powersetCard X.card, (fill E).card =
      (2 ^ B) ^ X.card * D.card ^ (m - X.card) := by
    intro E hE
    rw [Finset.mem_powersetCard] at hE
    simp only [fill]
    rw [card_blockFill]
    have : ∀ i, (if i ∈ E then (Finset.univ : Finset (Fin B → Bool)) else D).card =
        if i ∈ E then 2 ^ B else D.card := by
      intro i
      split_ifs
      · simp
      · rfl
    simp_rw [this]
    rw [prod_ite_mem_card, hE.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
