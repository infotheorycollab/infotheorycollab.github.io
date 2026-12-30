import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Defs

/-!
# The averaging step of Lemma 1

If every way of covering a `w`-set `A` by `m` of its `k`-subsets uses at least one "good"
`k`-subset, then at least a `1/m` fraction of the `k`-subsets of `A` is good.  The proof averages
over all `w!` relabellings of `A` (permutations act transitively on `k`-subsets), exactly as in
the proof of Lemma 1.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Finset Equiv
open scoped Pointwise

section counting

variable {w k : ℕ}

/-- For a fixed `k`-subset `I` of `Fin w` and any predicate `Q`,
`#{σ : Q(σ • I)} · C(w,k) = w! · #{J : |J| = k, Q J}`. -/
lemma card_perm_filter_mul (I : Finset (Fin w)) (hI : I.card = k)
    (Q : Finset (Fin w) → Prop) [DecidablePred Q] :
    #(univ.filter (fun σ : Perm (Fin w) => Q (σ • I))) * w.choose k =
      w.factorial * #((powersetCard k (univ : Finset (Fin w))).filter Q) := by
  classical
  set PC := powersetCard k (univ : Finset (Fin w)) with hPC
  let fib : Finset (Fin w) → Finset (Perm (Fin w)) := fun J => univ.filter (fun σ => σ • I = J)
  have hmaps : ∀ σ : Perm (Fin w), σ • I ∈ PC := by
    intro σ; rw [hPC, mem_powersetCard]; exact ⟨subset_univ _, by rw [card_smul_finset, hI]⟩
  -- all fibres over `PC` have the same size
  have hfib_le : ∀ J ∈ PC, ∀ J' ∈ PC, #(fib J) ≤ #(fib J') := by
    intro J hJ J' hJ'
    haveI := Set.powersetCard.isPretransitive (α := Fin w) (n := k)
    have hJc : J.card = k := (mem_powersetCard.mp hJ).2
    have hJ'c : J'.card = k := (mem_powersetCard.mp hJ').2
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (Perm (Fin w))
      (⟨J, by simpa [Set.powersetCard] using hJc⟩ : Set.powersetCard (Fin w) k)
      (⟨J', by simpa [Set.powersetCard] using hJ'c⟩ : Set.powersetCard (Fin w) k)
    have hτ' : τ • J = J' := by
      have := congrArg Subtype.val hτ
      simpa [Set.powersetCard.coe_smul] using this
    refine card_le_card_of_injOn (fun σ => τ * σ) ?_ ?_
    · intro σ hσ
      simp only [fib, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_coe] at hσ ⊢
      rw [mul_smul, hσ, hτ']
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
  have hfib_eq : ∀ J ∈ PC, #(fib J) = #(fib I) := by
    have hIPC : I ∈ PC := by rw [hPC, mem_powersetCard]; exact ⟨subset_univ _, hI⟩
    intro J hJ
    exact le_antisymm (hfib_le J hJ I hIPC) (hfib_le I hIPC J hJ)
  -- total count
  have htot : (Fintype.card (Perm (Fin w))) = ∑ J ∈ PC, #(fib J) := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun σ => σ • I) (fun σ _ => hmaps σ)
  have hcardPC : #PC = w.choose k := by rw [hPC, card_powersetCard, card_univ, Fintype.card_fin]
  have hfact : #(fib I) * w.choose k = w.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin] at htot
    rw [htot, sum_congr rfl hfib_eq, sum_const, smul_eq_mul, hcardPC, mul_comm]
  have hQ : #(univ.filter (fun σ : Perm (Fin w) => Q (σ • I))) =
      ∑ J ∈ PC.filter Q, #(fib J) := by
    rw [card_eq_sum_card_fiberwise (f := fun σ => σ • I) (t := PC.filter Q)]
    · apply sum_congr rfl
      intro J hJ
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and, fib]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨by rw [h]; exact (mem_filter.mp hJ).2, h⟩
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hmaps σ, hσ⟩
  rw [hQ, sum_congr rfl (fun J hJ => hfib_eq J (mem_filter.mp hJ).1), sum_const, smul_eq_mul,
    mul_assoc, hfact, mul_comm]

end counting

section blocks

/-- Start of the `r`-th block of length `k` in `Fin w`, clipped so the block fits. -/
def blockStart (w k r : ℕ) : ℕ := min (r * k) (w - k)

/-- The `r`-th block of `k` consecutive elements of `Fin w`. -/
def block (w k r : ℕ) : Finset (Fin w) :=
  univ.filter (fun i : Fin w => blockStart w k r ≤ i.val ∧ i.val < blockStart w k r + k)

lemma card_block {w k : ℕ} (hk : k ≤ w) (r : ℕ) : (block w k r).card = k := by
  have hs : blockStart w k r + k ≤ w := by unfold blockStart; omega
  have : (block w k r).map Fin.valEmbedding = Finset.Ico (blockStart w k r) (blockStart w k r + k) := by
    ext x
    simp only [block, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · rintro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, this, Nat.card_Ico]; omega

lemma mem_block_exists {w k m : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ w) (hmk : w ≤ m * k) (i : Fin w) :
    ∃ r ∈ range m, i ∈ block w k r := by
  refine ⟨i.val / k, ?_, ?_⟩
  · rw [mem_range, Nat.div_lt_iff_lt_mul (by omega)]
    have := i.isLt; nlinarith
  · unfold block
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold blockStart
    have h1 : i.val / k * k ≤ i.val := Nat.div_mul_le_self _ _
    have h2 : i.val < i.val / k * k + k := by
      have := Nat.lt_div_mul_add (a := i.val) (b := k) (by omega)
      linarith
    have := i.isLt
    omega

end blocks

/-- **Averaging lemma.** Let `A` be a `w`-set, `1 ≤ k ≤ w ≤ m k`. If every family of `m`
`k`-subsets of `A` whose union contains `A` has a good member, then
`C(w,k) ≤ m · #{good k-subsets of A}`. -/
lemma choose_le_mul_card_good {α : Type*} [DecidableEq α] (A : Finset α) {k m : ℕ}
    (hk0 : 1 ≤ k) (hk : k ≤ A.card) (hmk : A.card ≤ m * k)
    (Good : Finset α → Prop) [DecidablePred Good]
    (hgood : ∀ S : ℕ → Finset α, (∀ r ∈ range m, S r ⊆ A ∧ (S r).card = k) →
      A ⊆ (range m).biUnion S → ∃ r ∈ range m, Good (S r)) :
    A.card.choose k ≤ m * #((A.powersetCard k).filter Good) := by
  classical
  set w := A.card with hw
  let e : Fin w ≃ A := A.equivFin.symm
  let f : Fin w ↪ α := ⟨fun i => (e i : α), fun i j h => e.injective (Subtype.ext h)⟩
  have hmapuniv : (univ : Finset (Fin w)).map f = A := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      show ((e (e.symm ⟨x, hx⟩)) : α) = x
      rw [Equiv.apply_symm_apply]
  let Q : Finset (Fin w) → Prop := fun J => Good (J.map f)
  -- transport the good k-subsets
  have hPQ : #((powersetCard k (univ : Finset (Fin w))).filter Q) =
      #((A.powersetCard k).filter Good) := by
    rw [← hmapuniv, powersetCard_map, filter_map, card_map]
    congr 1
  -- each permutation yields a good block
  have hcount : ∀ σ : Perm (Fin w), ∃ r ∈ range m, Q (σ • block w k r) := by
    intro σ
    have h := hgood (fun r => (σ • block w k r).map f) ?_ ?_
    · exact h
    · intro r _
      refine ⟨?_, ?_⟩
      · rw [← hmapuniv]; exact map_subset_map.mpr (subset_univ _)
      · rw [card_map, card_smul_finset, card_block hk]
    · intro x hx
      rw [← hmapuniv] at hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      obtain ⟨r, hr, hir⟩ := mem_block_exists hk0 hk hmk (σ⁻¹ i)
      rw [mem_biUnion]
      refine ⟨r, hr, mem_map.mpr ⟨i, ?_, rfl⟩⟩
      rw [Finset.mem_smul_finset]
      exact ⟨σ⁻¹ i, hir, by simp⟩
  -- double counting over (σ, r)
  have hsum : (Fintype.card (Perm (Fin w))) ≤
      ∑ r ∈ range m, #(univ.filter (fun σ : Perm (Fin w) => Q (σ • block w k r))) := by
    rw [← card_univ]
    have : ∀ σ ∈ (univ : Finset (Perm (Fin w))),
        1 ≤ ∑ r ∈ range m, (if Q (σ • block w k r) then 1 else 0) := by
      intro σ _
      obtain ⟨r, hr, hq⟩ := hcount σ
      calc 1 = (if Q (σ • block w k r) then 1 else 0) := by simp [hq]
        _ ≤ _ := single_le_sum (f := fun r => if Q (σ • block w k r) then 1 else 0)
              (fun _ _ => Nat.zero_le _) hr
    calc #(univ : Finset (Perm (Fin w))) = ∑ σ ∈ (univ : Finset (Perm (Fin w))), 1 := by simp
      _ ≤ ∑ σ ∈ (univ : Finset (Perm (Fin w))), ∑ r ∈ range m,
            (if Q (σ • block w k r) then 1 else 0) := sum_le_sum this
      _ = ∑ r ∈ range m, ∑ σ ∈ (univ : Finset (Perm (Fin w))),
            (if Q (σ • block w k r) then 1 else 0) := sum_comm
      _ = _ := by
          apply sum_congr rfl; intro r _
          rw [card_filter]
  have hmul := Nat.mul_le_mul_right (w.choose k) hsum
  rw [sum_mul, sum_congr rfl (fun r _ => card_perm_filter_mul (block w k r) (card_block hk r) Q),
    sum_const, card_range, smul_eq_mul, Fintype.card_perm, Fintype.card_fin, hPQ] at hmul
  have hpos : 0 < w.factorial := Nat.factorial_pos w
  have : w.factorial * w.choose k ≤ w.factorial * (m * #((A.powersetCard k).filter Good)) := by
    calc w.factorial * w.choose k ≤ m * (w.factorial * #((A.powersetCard k).filter Good)) := hmul
      _ = w.factorial * (m * #((A.powersetCard k).filter Good)) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
