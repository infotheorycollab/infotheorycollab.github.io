import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Lifts
import Mathlib.Data.Finset.Powerset

/-! Counting chief factors through their marked sets (Theorem 3, Step 3).

Each index `j ∈ J` carries a nonempty set `Ω j` of marked coordinates. If every coordinate lies
in at most `μ` of these sets and every pairwise disjoint family of sets of size at most `D` has
at most `K₀` members, then `D |J| ≤ μ n + D μ D K₀`: the sets larger than `D` are counted by
their total size, and the small ones all meet the union of a maximal disjoint small family. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open scoped BigOperators

theorem sum_card_eq_sum_filter {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (J : Finset ι) (Ω : ι → Finset α) :
    ∑ j ∈ J, (Ω j).card = ∑ i : α, (J.filter (fun j => i ∈ Ω j)).card := by
  have h1 : ∀ j, (Ω j).card = ∑ i : α, if i ∈ Ω j then 1 else 0 := by
    intro j
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  simp_rw [h1, Finset.card_filter]
  exact Finset.sum_comm

/-- **Counting marked chief factors.** -/
theorem card_le_of_marks {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (J : Finset ι) (Ω : ι → Finset α) (μ D K₀ : ℕ) (hne : ∀ j ∈ J, (Ω j).Nonempty)
    (hμ : ∀ i : α, (J.filter (fun j => i ∈ Ω j)).card ≤ μ)
    (hK : ∀ T ⊆ J, (T : Set ι).PairwiseDisjoint Ω → (∀ t ∈ T, (Ω t).card ≤ D) → T.card ≤ K₀) :
    D * J.card ≤ μ * Fintype.card α + D * (μ * (D * K₀)) := by
  classical
  set big := J.filter (fun j => D < (Ω j).card)
  set small := J.filter (fun j => ¬ D < (Ω j).card)
  have hsplit : big.card + small.card = J.card := Finset.card_filter_add_card_filter_not _
  -- large sets
  have hbig : D * big.card ≤ μ * Fintype.card α := by
    calc D * big.card = ∑ _j ∈ big, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ big, (Ω j).card :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
      _ ≤ ∑ j ∈ J, (Ω j).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i : α, (J.filter (fun j => i ∈ Ω j)).card := sum_card_eq_sum_filter J Ω
      _ ≤ ∑ _i : α, μ := Finset.sum_le_sum fun i _ => hμ i
      _ = μ * Fintype.card α := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- small sets: a maximal disjoint family
  let 𝒯 : Finset (Finset ι) := small.powerset.filter (fun T : Finset ι => (↑T : Set ι).PairwiseDisjoint Ω)
  have h𝒯 : 𝒯.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image 𝒯 Finset.card h𝒯
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hTJ : T ⊆ J := hT.1.trans (Finset.filter_subset _ _)
  have hTsmall : ∀ t ∈ T, (Ω t).card ≤ D :=
    fun t ht => not_lt.mp (Finset.mem_filter.mp (hT.1 ht)).2
  have hTK : T.card ≤ K₀ := hK T hTJ hT.2 hTsmall
  set U := T.biUnion Ω
  have hU : U.card ≤ D * K₀ := by
    calc U.card ≤ ∑ t ∈ T, (Ω t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, D := Finset.sum_le_sum hTsmall
      _ = T.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D * K₀ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hTK
  have hmeet : ∀ j ∈ small, ∃ i ∈ U, i ∈ Ω j := by
    intro j hj
    by_cases hjT : j ∈ T
    · obtain ⟨i, hi⟩ := hne j (Finset.mem_filter.mp hj).1
      exact ⟨i, Finset.mem_biUnion.mpr ⟨j, hjT, hi⟩, hi⟩
    · by_contra hc
      push_neg at hc
      have hd : ∀ t ∈ T, Disjoint (Ω j) (Ω t) := by
        intro t ht
        rw [Finset.disjoint_left]
        intro i hij hit
        exact hc i (Finset.mem_biUnion.mpr ⟨t, ht, hit⟩) hij
      have hins : insert j T ∈ 𝒯 := by
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.coe_insert]
        refine ⟨Finset.insert_subset hj hT.1, hT.2.insert fun t ht _ => hd t ht⟩
      have := hTmax _ hins
      rw [Finset.card_insert_of_notMem hjT] at this
      omega
  have hsmall : small.card ≤ μ * (D * K₀) := by
    have hsub : small ⊆ U.biUnion (fun i => J.filter (fun j => i ∈ Ω j)) := by
      intro j hj
      obtain ⟨i, hiU, hij⟩ := hmeet j hj
      exact Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hij⟩⟩
    calc small.card ≤ (U.biUnion (fun i => J.filter (fun j => i ∈ Ω j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ U, (J.filter (fun j => i ∈ Ω j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ U, μ := Finset.sum_le_sum fun i _ => hμ i
      _ = U.card * μ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ μ * (D * K₀) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hU
  calc D * J.card = D * big.card + D * small.card := by rw [← hsplit, mul_add]
    _ ≤ μ * Fintype.card α + D * (μ * (D * K₀)) :=
        Nat.add_le_add hbig (Nat.mul_le_mul_left _ hsmall)

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
