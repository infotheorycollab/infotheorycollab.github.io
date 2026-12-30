import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma1Local

/-!
# Lemma 1: the potential lower bound

For every closed support `S`, every tree identifying `S`, and every valid collection of marks,
`cost(S) ≥ H(S) − t Z(S) + Val(S, C)` (all unnormalized).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

lemma Hu_of_card_le_one (p : ℝ) {S : Finset (Word n)} (hS : S.card ≤ 1) : Hu p S = 0 := by
  rcases Finset.card_le_one_iff_subset_singleton.1 hS with ⟨x, hx⟩
  rcases Finset.subset_singleton_iff.1 hx with rfl | rfl
  · simp [Hu, W]
  · simp [Hu, W]

lemma Zu_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) : 0 ≤ Zu p S :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp0 hp1 x) (by positivity)

section
variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

/-- **Lemma 1** (collection form). -/
theorem lemma1_val : ∀ (τ : Tree n) (S : Finset (Word n)), Closed S → Identifies S τ →
    ∀ C : Finset (Mark n), Valid S C →
      Hu p S - t * Zu p S + Val (wts p t M N) p S C ≤ cost p S τ
  | .leaf, S, _, hid, C, _ => by
      have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
      simp only [Identifies] at hid
      rw [Hu_of_card_le_one p hid]
      have := Val_nonpos_of_card_le_one h.good hp0 hp1 hid C
      have := mul_nonneg h.t_nonneg (Zu_nonneg hp0 hp1 S)
      simp only [cost]; linarith
  | .node T τ0 τ1, S, hS, hid, C, hC => by
      have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
      obtain ⟨hid0, hid1⟩ := hid
      simp only [cost]
      have hW := W_nonneg hp0 hp1 S
      by_cases h0 : (negS S T).Nonempty
      · by_cases h1 : (posS S T).Nonempty
        · -- informative test
          have hT : Informative S T := ⟨h0, h1⟩
          have hT' : Informative S (T ∩ act S) := by
            rw [Informative, negS_inter_act, posS_inter_act]; exact hT
          obtain ⟨C0, C1, hv0, hv1, hloc⟩ :=
            local_step h hS hT' inter_subset_right hC
          rw [negS_inter_act] at hv0 hloc
          rw [posS_inter_act] at hv1 hloc
          have ih0 := lemma1_val τ0 (negS S T) (closed_negS hS T) hid0 C0 hv0
          have ih1 := lemma1_val τ1 (posS S T) (closed_posS hS T) hid1 C1 hv1
          have hsplit := HZ_split t hS hT (W_pos_of_informative h hT)
          linarith
        · -- every word answers negative
          rw [not_nonempty_iff_eq_empty] at h1
          have hS0 := negS_eq_self_of_posS_empty h1
          rw [hS0] at hid0 ⊢
          have ih := lemma1_val τ0 S hS hid0 C hC
          have := cost_nonneg hp0 hp1 τ1 (posS S T)
          linarith
      · rw [not_nonempty_iff_eq_empty] at h0
        have hS1 := posS_eq_self_of_negS_empty h0
        rw [hS1] at hid1 ⊢
        have ih := lemma1_val τ1 S hS hid1 C hC
        have := cost_nonneg hp0 hp1 τ0 (negS S T)
        linarith

/-- **Lemma 1**: `cost(S) ≥ H(S) − t Z(S) + W(S) V(S)` for every tree identifying `S`. -/
theorem lemma1 (τ : Tree n) {S : Finset (Word n)} (hS : Closed S) (hid : Identifies S τ) :
    Hu p S - t * Zu p S + Vu (wts p t M N) p S ≤ cost p S τ := by
  obtain ⟨C, hC, hval⟩ := exists_Val_eq_Vu (wts p t M N) p S
  rw [← hval]
  exact lemma1_val h τ S hS hid C hC

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
