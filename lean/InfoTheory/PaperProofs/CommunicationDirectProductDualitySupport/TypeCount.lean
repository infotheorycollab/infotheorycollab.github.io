import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Mixture

/-! Type counts for the achievability half of Theorem 1: the count `N(a | z)` of a sequence, its
behaviour under maps, the empirical law `unif.map z`, sequences with prescribed counts, and the
cell-wise rounding of a probability vector to integer counts (Appendix A). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-- The count `N(a | z) = |{i : z_i = a}|`. -/
def cnt {k : ℕ} {γ : Type} (z : Fin k → γ) (a : γ) : ℕ := by
  classical exact (Finset.univ.filter fun i => z i = a).card

lemma cnt_eq {k : ℕ} {γ : Type} [DecidableEq γ] (z : Fin k → γ) (a : γ) :
    cnt z a = (Finset.univ.filter fun i => z i = a).card := by
  unfold cnt; congr

open Classical in
/-- Counts of a mapped sequence. -/
lemma cnt_comp {k : ℕ} {γ δ : Type} [Fintype γ] (z : Fin k → γ) (g : γ → δ) (b : δ) :
    cnt (fun i => g (z i)) b = ∑ a, if g a = b then cnt z a else 0 := by
  classical
  rw [cnt_eq, Finset.card_eq_sum_card_fiberwise (f := z) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cnt_eq]
  split_ifs with h
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨by rw [h', h], h'⟩
  · rw [Finset.card_eq_zero]; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro h1 h2; exact h (h2 ▸ h1)

/-- Equal counts are preserved by maps. -/
lemma cnt_map_eq {k : ℕ} {γ δ : Type} [Fintype γ] {z z' : Fin k → γ} (h : cnt z = cnt z')
    (g : γ → δ) : cnt (fun i => g (z i)) = cnt (fun i => g (z' i)) := by
  funext b; rw [cnt_comp, cnt_comp, h]

lemma sum_cnt {k : ℕ} {γ : Type} [Fintype γ] (z : Fin k → γ) : ∑ a, cnt z a = k := by
  classical
  simp_rw [cnt_eq]
  rw [← Finset.card_eq_sum_card_fiberwise (f := z) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp

/-- The uniform law on `Fin k` (`k ≥ 1`). -/
def unif (k : ℕ) [NeZero k] : ProbDist (Fin k) :=
  @ProbDist.uniform _ _ ⟨⟨0, NeZero.pos k⟩⟩

lemma unif_map_pmf {k : ℕ} [NeZero k] {γ : Type} [Fintype γ] (z : Fin k → γ) (a : γ) :
    ((unif k).map z).pmf a = (cnt z a : ℝ) / k := by
  classical
  unfold ProbDist.map unif ProbDist.uniform
  simp only [Fintype.card_fin]
  rw [cnt_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.filter_congr_decidable]
  ring

/-- The empirical law depends only on the counts. -/
lemma unif_map_eq {k : ℕ} [NeZero k] {γ : Type} [Fintype γ] {z z' : Fin k → γ}
    (h : cnt z = cnt z') : (unif k).map z = (unif k).map z' := by
  apply probDist_ext_cdpd; intro a; rw [unif_map_pmf, unif_map_pmf, h]

/-- Entropies of maps of a sequence depend only on its counts. -/
lemma ent_unif_eq {k : ℕ} [NeZero k] {γ δ : Type} [Fintype γ] [Fintype δ] {z z' : Fin k → γ}
    (h : cnt z = cnt z') (g : γ → δ) :
    ent (unif k) (fun i => g (z i)) = ent (unif k) (fun i => g (z' i)) := by
  unfold ent; rw [unif_map_eq (cnt_map_eq h g)]

/-- A sequence with prescribed counts. -/
lemma exists_seq_of_cnt {k : ℕ} {γ : Type} [Fintype γ] (c : γ → ℕ) (hc : ∑ a, c a = k) :
    ∃ z : Fin k → γ, cnt z = c := by
  classical
  have hcard : Fintype.card (Σ a, Fin (c a)) = k := by simp [hc]
  let e : Fin k ≃ Σ a, Fin (c a) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, funext fun a => ?_⟩
  rw [cnt_eq]
  have : (Finset.univ.filter fun i : Fin k => (e i).1 = a) =
      (Finset.univ.filter fun s : Σ a, Fin (c a) => s.1 = a).map e.symm.toEmbedding := by
    ext i; simp
  rw [this, Finset.card_map]
  have h2 : (Finset.univ.filter fun s : Σ a, Fin (c a) => s.1 = a) =
      (Finset.univ : Finset (Fin (c a))).map ⟨fun j => ⟨a, j⟩, fun j j' h => by simpa using h⟩ := by
    ext ⟨b, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl; exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩; exact (congrArg Sigma.fst h).symm
  rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Rounding a probability vector to integer counts of total `N` with error at most `1` in each
cell (Appendix A). -/
lemma exists_round {γ : Type} [Fintype γ] (q : γ → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1)
    (N : ℕ) : ∃ c : γ → ℕ, ∑ a, c a = N ∧ ∀ a, |(c a : ℝ) - N * q a| ≤ 1 := by
  classical
  set fl : γ → ℕ := fun a => ⌊(N : ℝ) * q a⌋₊ with hfl
  have hfl_le : ∀ a, (fl a : ℝ) ≤ N * q a := fun a =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hq a))
  have hfl_gt : ∀ a, (N : ℝ) * q a < fl a + 1 := fun a => Nat.lt_floor_add_one _
  have hsumR : (∑ a, (fl a : ℝ)) ≤ N := by
    calc (∑ a, (fl a : ℝ)) ≤ ∑ a, (N : ℝ) * q a := Finset.sum_le_sum fun a _ => hfl_le a
      _ = N := by rw [← Finset.mul_sum, hs, mul_one]
  have hsum : ∑ a, fl a ≤ N := by exact_mod_cast hsumR
  set D := N - ∑ a, fl a with hD
  have hDle : D ≤ Fintype.card γ := by
    have h1 : (N : ℝ) < ∑ a, ((fl a : ℝ) + 1) := by
      rcases (Finset.univ : Finset γ).eq_empty_or_nonempty with he | hne
      · exfalso
        have : ∑ a, q a = 0 := by rw [he, Finset.sum_empty]
        linarith
      · calc (N : ℝ) = ∑ a, (N : ℝ) * q a := by rw [← Finset.mul_sum, hs, mul_one]
          _ < ∑ a, ((fl a : ℝ) + 1) := Finset.sum_lt_sum_of_nonempty hne fun a _ => hfl_gt a
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have h2 : N < ∑ a, fl a + Fintype.card γ := by exact_mod_cast h1
    omega
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset γ)) (n := D)
    (by rw [Finset.card_univ]; exact hDle)
  refine ⟨fun a => fl a + if a ∈ T then 1 else 0, ?_, fun a => ?_⟩
  · have hc : (∑ a, if a ∈ T then 1 else 0) = T.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_eq_sum_ones]
    rw [Finset.sum_add_distrib, hc, hT, hD]
    omega
  · have h1 := hfl_le a
    have h2 := hfl_gt a
    rw [abs_le]
    by_cases ha : a ∈ T
    · simp only [ha, if_true]; push_cast; constructor <;> linarith
    · simp only [ha, if_false]; push_cast; constructor <;> linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
