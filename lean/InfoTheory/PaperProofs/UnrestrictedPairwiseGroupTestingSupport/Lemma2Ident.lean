import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Cert

/-!
# Exact transitions of Lemma 2 as identities

For the transitions that can be optimal, the bound of Lemma 2 at the parent equals one test plus
the bounds of Lemma 2 at the two children, up to an explicit nonnegative excess:

* creating a pair, resolving a pair, testing three fresh items with no triple: excess `0`;
* testing a member of the triple: excess `q(1-2q²)/(1-q³) + (1 - X)((1-a)Kq² + f)`;
* testing a fresh item with no triple: excess `W (1 - X(s-1, r))`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-- The bound of Lemma 2 at a state. -/
noncomputable def LB (p t : ℝ) (S : Finset (Word n)) (Fr : Finset (Fin n))
    (Pr : Finset (Fin n × Fin n)) (Tr : Finset (Fin n)) : ℝ :=
  Phi p t S + Bd p t S Fr Pr Tr

/-- The tie value `q(1-2q²)/(1-q³)`. -/
noncomputable def tieV (p : ℝ) : ℝ := (1 - p) * (1 - 2 * (1 - p) ^ 2) / (1 - (1 - p) ^ 3)

/-- The excess of a triple-member test. -/
noncomputable def triEx (p : ℝ) (s r : ℕ) : ℝ :=
  tieV p + (1 - Xc p s r) * ((1 - ac p) * KK p * (1 - p) ^ 2 + fc p)

lemma Xc_succ_s (p : ℝ) (s r : ℕ) : Xc p (s + 1) r = -(1 - p) * Xc p s r := by
  unfold Xc; split_ifs <;> ring

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)}

lemma combine_eq {T : Finset (Fin n)} (hS : Closed S) (hT : Informative S T)
    (hTA : T ⊆ act S) {V0 V1 R : ℝ}
    (hR : R = W p S * Lk T.card t (W p (negS S T) / W p S) + V0 + V1) :
    Phi p t S + R = W p S + (Phi p t (negS S T) + V0) + (Phi p t (posS S T) + V1) := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hsplit := HZ_split t hS hT hW
  rw [inter_eq_left.2 hTA] at hsplit
  unfold Phi at *
  linarith

/-- Resolving a positive pair. -/
lemma exact_pair (hPS : IsPS S Fr Pr Tr) {c d : Fin n} {e : Fin n × Fin n} (he : e ∈ Pr)
    (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) (hT : Informative S {c})
    (hTA : {c} ⊆ act S) :
    LB p t S Fr Pr Tr = W p S + LB p t (negS S {c}) Fr (Pr.erase e) Tr
      + LB p t (posS S {c}) (insert d Fr) (Pr.erase e) Tr := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hd : d ∈ mem2 Pr := by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [right_mem2 he, left_mem2 he]
  have hdF : d ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFP hF hd
  unfold LB
  refine combine_eq h hPS.closed hT hTA ?_
  have hy := y_pair h hPS he hcd
  have hsplit := W_split p S {c}
  have hr := card_erase_add_one he
  have hs : (insert d Fr).card = Fr.card + 1 := card_insert_of_notMem hdF
  have hF := h.F_pairres Tr Fr.card (Pr.erase e).card
  have hW1 : W p (posS S {c}) = (1 - uu p) * W p S := by linarith
  unfold Bd
  rw [hs, ← hr, card_singleton, hW1, hy, show uu p * W p S / W p S = uu p by field_simp]
  have hD : Dc p t = Lk 1 t (uu p) + (1 - uu p) * Bc p t := rfl
  push_cast
  linear_combination (W p S) * hD - (W p S) * hF

/-- Creating a pair from two fresh items. -/
lemma exact_create (hPS : IsPS S Fr Pr Tr) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ Fr)
    (hb : b ∈ Fr) (hT : Informative S {a, b}) (hTA : {a, b} ⊆ act S) :
    LB p t S Fr Pr Tr = W p S + LB p t (negS S {a, b}) (Fr \ {a, b}) Pr Tr
      + LB p t (posS S {a, b}) (Fr \ {a, b}) (insert (a, b) Pr) Tr := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
  unfold LB
  refine combine_eq h hPS.closed hT hTA ?_
  have hy : W p (negS S {a, b}) = (1 - p) ^ 2 * W p S := by
    rw [fresh_pool_mass h.p_pos h.p_lt hPS.closed _ (fun i hi => hPS.fresh i (hsub hi)),
      card_pair hab]
  have hsplit := W_split p S {a, b}
  have hc : (Fr \ {a, b}).card + 2 = Fr.card := by
    have := card_sdiff_add_card_eq_card hsub; rwa [card_pair hab] at this
  have hP : (insert (a, b) Pr).card = Pr.card + 1 :=
    card_insert_of_notMem (fun hm => Finset.disjoint_left.1 hPS.disjFP ha (left_mem2 hm))
  have hcr := creation t h.p_pos h.p_lt
  have hFc := F_create p t Tr (Fr \ {a, b}).card Pr.card
  have hW1 : W p (posS S {a, b}) = (1 - (1 - p) ^ 2) * W p S := by linarith
  unfold Bd
  rw [hP, ← hc, card_pair hab, hW1, hy,
    show (1 - p) ^ 2 * W p S / W p S = (1 - p) ^ 2 by field_simp]
  push_cast
  linear_combination (-(W p S)) * hcr - (W p S) * hFc

/-- Testing three fresh items with no triple outstanding. -/
lemma exact_pass (hPS : IsPS S Fr Pr ∅) {A : Finset (Fin n)} (hA : A ⊆ Fr)
    (hcard : A.card = 3) (hT : Informative S A) (hTA : A ⊆ act S) :
    LB p t S Fr Pr ∅ = W p S + LB p t (negS S A) (Fr \ A) Pr ∅
      + LB p t (posS S A) (Fr \ A) Pr A := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hAne : A ≠ ∅ := by rintro rfl; simp at hcard
  unfold LB
  refine combine_eq h hPS.closed hT hTA ?_
  have hy : W p (negS S A) = (1 - p) ^ 3 * W p S := by
    rw [fresh_pool_mass h.p_pos h.p_lt hPS.closed _ (fun i hi => hPS.fresh i (hA hi)), hcard]
  have hsplit := W_split p S A
  have hc : (Fr \ A).card + 3 = Fr.card := by
    have := card_sdiff_add_card_eq_card hA; rwa [hcard] at this
  have hpass := h.F_pass (Fr \ A).card Pr.card
  have hSc : Sc p t = Lk 3 t ((1 - p) ^ 3) - 3 * Bc p t := rfl
  have hW1 : W p (posS S A) = (1 - (1 - p) ^ 3) * W p S := by linarith
  unfold Bd
  rw [Fst_empty, Fst_empty, Fst_ne p t hAne, ← hc, hcard, hW1, hy,
    show (1 - p) ^ 3 * W p S / W p S = (1 - p) ^ 3 by field_simp]
  push_cast
  linear_combination (-(W p S)) * hpass + (W p S) * hSc

lemma L2Hyp.F_triple_eq (s r : ℕ) :
    Lk 1 t (ac p) + ac p * (s * Bc p t + (r + 1 : ℕ) * Dc p t + F0 p s (r + 1))
        + (1 - ac p) * ((s + 2 : ℕ) * Bc p t + r * Dc p t + F0 p (s + 2) r)
      = s * Bc p t + r * Dc p t + F1 p t s r + triEx p s r := by
  have hid := h.tie_identity
  unfold F0 F1 triEx tieV
  rw [Xc_succ_r, Xc_add_two]
  push_cast
  linear_combination hid

/-- Testing a member of the positive triple. -/
lemma exact_triple (hPS : IsPS S Fr Pr Tr) (ht : TripleIn S Tr) {i j k : Fin n}
    (hTr : Tr = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : Informative S {i}) (hTA : {i} ⊆ act S) :
    LB p t S Fr Pr Tr + W p S * triEx p Fr.card Pr.card
      = W p S + LB p t (negS S {i}) Fr (insert (j, k) Pr) ∅
        + LB p t (posS S {i}) (insert j (insert k Fr)) Pr ∅ := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hjT : j ∈ Tr := by rw [hTr]; simp
  have hkT : k ∈ Tr := by rw [hTr]; simp
  have hjP : j ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 hPS.disjPT hP hjT
  have hjF : j ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFT hF hjT
  have hkF : k ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFT hF hkT
  unfold LB
  rw [add_assoc (Phi p t S)]
  refine combine_eq h hPS.closed hT hTA ?_
  have hy := y_triple1 h ht (i := i) (by rw [hTr]; simp)
  have hsplit := W_split p S {i}
  have hc1 : (insert (j, k) Pr).card = Pr.card + 1 :=
    card_insert_of_notMem (fun hm => hjP (left_mem2 hm))
  have hc2 : (insert j (insert k Fr)).card = Fr.card + 2 := by
    rw [card_insert_of_notMem (by simp [hjk, hjF]), card_insert_of_notMem hkF]
  have hTne : Tr ≠ ∅ := by rw [hTr]; simp
  have hFT := h.F_triple_eq Fr.card Pr.card
  have hW1 : W p (posS S {i}) = (1 - ac p) * W p S := by linarith
  unfold Bd
  rw [Fst_ne p t hTne, Fst_empty, Fst_empty, hc1, hc2, card_singleton, hW1, hy,
    show ac p * W p S / W p S = ac p by field_simp]
  push_cast at hFT ⊢
  linear_combination (-(W p S)) * hFT

/-- Testing a fresh item with no triple outstanding. -/
lemma exact_fresh (hPS : IsPS S Fr Pr ∅) {f : Fin n} (hf : f ∈ Fr) (hT : Informative S {f})
    (hTA : {f} ⊆ act S) :
    LB p t S Fr Pr ∅ + W p S * (Wc p * (1 - Xc p (Fr.erase f).card Pr.card))
      = W p S + LB p t (negS S {f}) (Fr.erase f) Pr ∅
        + LB p t (posS S {f}) (Fr.erase f) Pr ∅ := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  unfold LB
  rw [add_assoc (Phi p t S)]
  refine combine_eq h hPS.closed hT hTA ?_
  have hy := y_fresh h hPS hf
  have hsplit := W_split p S {f}
  have hc : (Fr.erase f).card + 1 = Fr.card := card_erase_add_one hf
  have hL := h.L1q
  have hWK := h.W_eq
  have hW1 : W p (posS S {f}) = p * W p S := by linarith
  unfold Bd
  simp only [Fst_empty]
  rw [← hc, card_singleton, hW1, hy, show (1 - p) * W p S / W p S = 1 - p by field_simp]
  unfold F0
  rw [Xc_succ_s]
  push_cast
  linear_combination (-(W p S)) * hL - (W p S) * (Xc p (Fr.erase f).card Pr.card) * hWK

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
