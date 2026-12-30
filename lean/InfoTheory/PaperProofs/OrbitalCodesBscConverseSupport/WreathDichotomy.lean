import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathMoves

/-! The matching dichotomy of Theorem 5, Regime 1.

Fix a distance cap `D`. Call block `i` *bad* if some `h ∈ N` moves `w_i` by a distance in
`[1, D]`, and call blocks `i ≠ j` *close* if their block orbits are different but contain
words at distance at most `D`. A maximal matching of close pairs among the good blocks gives
disjointly supported moves of `N ≀ S_m` of displacement at most `2D`. Hence (`dichotomy`):

* either `P_c(w (N ≀ S_m)) ≤ (1 - p^{2D})^t`,
* or fewer than `2t` blocks are exceptional, and the block orbits of all other blocks lie in
  one code whose distinct words are at distance more than `D`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open scoped BigOperators

variable {m B : ℕ}

/-- Vertices covered by a set of pairs. -/
def verts (M : Finset (Fin m × Fin m)) : Finset (Fin m) := M.biUnion fun q => {q.1, q.2}

theorem card_verts_le (M : Finset (Fin m × Fin m)) : (verts M).card ≤ 2 * M.card := by
  unfold verts
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ q ∈ M, ({q.1, q.2} : Finset (Fin m)).card ≤ ∑ _q ∈ M, 2 :=
        Finset.sum_le_sum fun q _ => Finset.card_le_two
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Greedy matching: inside any vertex set, a vertex-disjoint family of related pairs after
which no two unmatched vertices are related. -/
theorem exists_matching (R : Fin m → Fin m → Prop) [DecidableRel R] (V : Finset (Fin m)) :
    ∃ M : Finset (Fin m × Fin m),
      (∀ q ∈ M, q.1 ∈ V ∧ q.2 ∈ V ∧ q.1 ≠ q.2 ∧ R q.1 q.2) ∧
      (∀ q ∈ M, ∀ q' ∈ M, q ≠ q' →
        Disjoint ({q.1, q.2} : Finset (Fin m)) {q'.1, q'.2}) ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → R i j → i ∈ verts M ∨ j ∈ verts M) := by
  induction V using Finset.strongInduction with
  | H V ih =>
    by_cases hex : ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ R i j
    · obtain ⟨i, hi, j, hj, hij, hR⟩ := hex
      set V' := (V.erase i).erase j
      have hV' : V' ⊂ V := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.erase_subset _ _).trans
          (Finset.erase_subset _ _), fun h => ?_⟩
        have : i ∈ V' := h ▸ hi
        simp [V'] at this
      obtain ⟨M, hM1, hM2, hM3⟩ := ih V' hV'
      have hMV : ∀ q ∈ M, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2 ≠ i ∧ q.2 ≠ j := by
        intro q hq
        obtain ⟨h1, h2, -, -⟩ := hM1 q hq
        simp only [V', Finset.mem_erase] at h1 h2
        exact ⟨h1.2.1, h1.1, h2.2.1, h2.1⟩
      have hnot : (i, j) ∉ M := fun h => (hMV _ h).1 rfl
      refine ⟨insert (i, j) M, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hi, hj, hij, hR⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hM1 q hq
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2), h3, h4⟩
      · intro q hq q' hq' hne
        have key : ∀ r ∈ M, Disjoint ({i, j} : Finset (Fin m)) {r.1, r.2} := by
          intro r hr
          obtain ⟨a, b, c, d⟩ := hMV r hr
          rw [Finset.disjoint_left]
          intro x hx hx'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
          rcases hx with rfl | rfl <;> rcases hx' with h | h
          · exact a h.symm
          · exact c h.symm
          · exact b h.symm
          · exact d h.symm
        rcases Finset.mem_insert.mp hq with rfl | hq <;>
          rcases Finset.mem_insert.mp hq' with rfl | hq'
        · exact absurd rfl hne
        · exact key q' hq'
        · exact (key q hq).symm
        · exact hM2 q hq q' hq' hne
      · intro a ha b hb hab hRab
        unfold verts
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        by_cases hai : a = i ∨ a = j
        · exact Or.inl ⟨(i, j), Or.inl rfl, hai⟩
        by_cases hbi : b = i ∨ b = j
        · exact Or.inr ⟨(i, j), Or.inl rfl, hbi⟩
        push_neg at hai hbi
        have ha' : a ∈ V' := by simp [V', ha, hai.1, hai.2]
        have hb' : b ∈ V' := by simp [V', hb, hbi.1, hbi.2]
        rcases hM3 a ha' b hb' hab hRab with h | h
        · unfold verts at h
          obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp h
          exact Or.inl ⟨q, Or.inr hq, by simpa using hq'⟩
        · unfold verts at h
          obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp h
          exact Or.inr ⟨q, Or.inr hq, by simpa using hq'⟩
    · refine ⟨∅, by simp, by simp, fun i hi j hj hij hR => ?_⟩
      exact absurd ⟨i, hi, j, hj, hij, hR⟩ hex

theorem blocks_disjoint {s s' : Finset (Fin m)} (h : Disjoint s s') :
    Disjoint (blocks (B := B) s) (blocks s') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_blocks] at hx hx'
  exact Finset.disjoint_left.mp h hx hx'

private theorem dist_comp_comp {n : Type*} [Fintype n] (x y : n → Bool) (a b : Equiv.Perm n) :
    hammingDist (x ∘ a) (y ∘ b) = hammingDist x (y ∘ ⇑(b * a⁻¹)) := by
  rw [← hammingDist_comp_perm_right (x ∘ a) (y ∘ b) a⁻¹]
  congr 1 <;> (funext i; simp)

section Dichotomy

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

open Classical in
/-- **Regime 1 dichotomy.** Either `t` disjoint moves of displacement at most `2D` exist and
`P_c(w (N ≀ S_m)) ≤ (1 - p^{2D})^t`, or all block orbits outside fewer than `2t` blocks lie in
one code with distinct words at distance more than `D`. -/
theorem dichotomy (hp : p ≤ 1 / 2) (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool) (D t : ℕ) :
    succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)) ≤ (1 - p ^ (2 * D)) ^ t ∨
    ∃ X : Finset (Fin m), X.card < 2 * t ∧ ∃ Dc : Finset (Fin B → Bool),
      (∀ j ∉ X, orb (blockWord w j) N ⊆ Dc) ∧
      (∀ u ∈ Dc, ∀ u' ∈ Dc, u ≠ u' → D < hammingDist u u') := by
  let bad : Fin m → Prop := fun i => ∃ h ∈ N, blockWord w i ∘ h ≠ blockWord w i ∧
    hammingDist (blockWord w i) (blockWord w i ∘ h) ≤ D
  let near : Fin m → Fin m → Prop := fun i j =>
    ∃ h ∈ N, hammingDist (blockWord w i) (blockWord w j ∘ h) ≤ D
  let close : Fin m → Fin m → Prop := fun i j =>
    (∀ h ∈ N, blockWord w i ≠ blockWord w j ∘ h) ∧ near i j
  let Bad := Finset.univ.filter bad
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_matching close (Finset.univ \ Bad)
  by_cases hcase : t ≤ Bad.card + M.card
  · left
    let s : Finset (Fin m ⊕ (Fin m × Fin m)) := Bad.disjSum M
    have hs : t ≤ s.card := by rw [Finset.card_disjSum]; exact hcase
    obtain ⟨s', hs's, hs'⟩ := Finset.exists_subset_card_eq hs
    let g : Fin m ⊕ (Fin m × Fin m) → Equiv.Perm (Fin m × Fin B) := fun τ =>
      match τ with
      | .inl i => if hb : bad i then eMove i hb.choose else 1
      | .inr q => if hc : near q.1 q.2 then swapMove q.1 q.2 hc.choose else 1
    let A : Fin m ⊕ (Fin m × Fin m) → Finset (Fin m × Fin B) := fun τ =>
      match τ with
      | .inl i => blocks {i}
      | .inr q => blocks {q.1, q.2}
    have hmemBad : ∀ i, Sum.inl i ∈ s → bad i := by
      intro i hi
      simpa [s, Bad] using hi
    have hmemM : ∀ q, Sum.inr q ∈ s → q ∈ M := by
      intro q hq
      simpa [s] using hq
    -- displacement bounds and membership for every chosen move
    have hmove : ∀ τ ∈ s, g τ ∈ wreath N ∧ g τ ∈ outsideFix (A τ) ∧
        1 ≤ hammingDist w (w ∘ g τ) ∧ hammingDist w (w ∘ g τ) ≤ 2 * D := by
      intro τ hτ
      cases τ with
      | inl i =>
        have hb := hmemBad i hτ
        simp only [g, A, dif_pos hb]
        obtain ⟨hN, hne, hD⟩ := hb.choose_spec
        refine ⟨eMove_mem_wreath i hN, eMove_mem_outsideFix i _, ?_, ?_⟩
        · rw [hammingDist_eMove]
          exact Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hne.symm)
        · rw [hammingDist_eMove]; omega
      | inr q =>
        have hq := hmemM q hτ
        obtain ⟨-, -, hne, hcl, hnear⟩ := hM1 q hq
        simp only [g, A, dif_pos hnear]
        obtain ⟨hN, hD⟩ := hnear.choose_spec
        refine ⟨swapMove_mem_wreath _ _ hN, swapMove_mem_outsideFix _ _ _, ?_, ?_⟩
        · rw [hammingDist_swapMove w hne]
          have : hammingDist (blockWord w q.1) (blockWord w q.2 ∘ hnear.choose) ≠ 0 :=
            hammingDist_ne_zero.mpr (hcl _ hN)
          omega
        · rw [hammingDist_swapMove w hne]; omega
    have hdisj : (s' : Set (Fin m ⊕ (Fin m × Fin m))).PairwiseDisjoint A := by
      intro τ hτ τ' hτ' hne
      have hτs := hs's hτ
      have hτ's := hs's hτ'
      cases τ with
      | inl i =>
        cases τ' with
        | inl i' =>
          refine blocks_disjoint (Finset.disjoint_singleton.mpr fun h => hne (by rw [h]))
        | inr q' =>
          obtain ⟨h1, h2, -, -⟩ := hM1 q' (hmemM q' hτ's)
          have hib := hmemBad i hτs
          refine blocks_disjoint ?_
          rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · rw [← h] at h1; simp [Bad, hib] at h1
          · rw [← h] at h2; simp [Bad, hib] at h2
      | inr q =>
        cases τ' with
        | inl i' =>
          obtain ⟨h1, h2, -, -⟩ := hM1 q (hmemM q hτs)
          have hib := hmemBad i' hτ's
          refine blocks_disjoint ?_
          rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · rw [← h] at h1; simp [Bad, hib] at h1
          · rw [← h] at h2; simp [Bad, hib] at h2
        | inr q' =>
          exact blocks_disjoint (hM2 q (hmemM q hτs) q' (hmemM q' hτ's)
            (fun h => hne (by rw [h])))
    have hprod := succ_orb_le_prod w p hp0 hp1 hp s' g A hdisj
      (fun τ hτ => (hmove τ (hs's hτ)).2.1) (fun τ hτ => (hmove τ (hs's hτ)).1)
      (fun τ hτ h => by
        have := (hmove τ (hs's hτ)).2.2.1
        rw [h, hammingDist_self] at this
        omega)
    refine hprod.trans ?_
    rw [← hs', ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun τ hτ => ?_) (fun τ hτ => ?_)
    · have := pow_le_one₀ hp0 hp1 (n := hammingDist w (w ∘ g τ))
      linarith
    · have := pow_le_pow_of_le_one hp0 hp1 (hmove τ (hs's hτ)).2.2.2
      linarith
  · right
    push_neg at hcase
    refine ⟨Bad ∪ verts M, ?_, (Finset.univ \ (Bad ∪ verts M)).biUnion
      (fun j => orb (blockWord w j) N), ?_, ?_⟩
    · calc (Bad ∪ verts M).card ≤ Bad.card + (verts M).card := Finset.card_union_le _ _
        _ ≤ Bad.card + 2 * M.card := by have := card_verts_le M; omega
        _ < 2 * t := by omega
    · intro j hj u hu
      exact Finset.mem_biUnion.mpr ⟨j, by simp [hj], hu⟩
    · intro u hu u' hu' hne
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨k, hk, hu'⟩ := Finset.mem_biUnion.mp hu'
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hj hk
      obtain ⟨a, ha, rfl⟩ := mem_orb.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_orb.mp hu'
      by_contra hle
      push_neg at hle
      rw [dist_comp_comp] at hle
      by_cases hsame : ∃ h ∈ N, blockWord w j = blockWord w k ∘ h
      · obtain ⟨h, hh, hjk⟩ := hsame
        apply hj.1
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
        have key : blockWord w k ∘ ⇑(b * a⁻¹) = blockWord w j ∘ ⇑(h⁻¹ * b * a⁻¹) := by
          rw [hjk]
          funext x
          simp
        refine ⟨h⁻¹ * b * a⁻¹, N.mul_mem (N.mul_mem (N.inv_mem hh) hb) (N.inv_mem ha), ?_, ?_⟩
        · intro heq
          apply hne
          have h2 : blockWord w k ∘ ⇑(b * a⁻¹) = blockWord w j := key.trans heq
          funext x
          have := congrFun h2 (a x)
          simp at this
          simpa using this.symm
        · rw [← key]
          exact hle
      · push_neg at hsame
        have hjk : j ≠ k := by
          rintro rfl
          exact hsame 1 N.one_mem rfl
        have hcl : close j k := ⟨hsame, b * a⁻¹, N.mul_mem hb (N.inv_mem ha), hle⟩
        rcases hM3 j (by simp [Bad, hj.1]) k (by simp [Bad, hk.1]) hjk hcl with h | h
        · exact hj.2 h
        · exact hk.2 h

end Dichotomy

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
