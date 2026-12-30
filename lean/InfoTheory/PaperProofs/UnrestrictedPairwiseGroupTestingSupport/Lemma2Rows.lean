import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Exact

/-!
# Lemma 2: the bound cases (fresh singleton and Table III)
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Every element of an informative pool is fresh, a pair member, or a triple member. -/
lemma IsPS.classify {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {l : Fin n} (hl : l ∈ T) :
    l ∈ Fr ∨ l ∈ mem2 Pr ∨ l ∈ Tr := by
  rcases hPS.cover l (hTA hl) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  · exfalso
    obtain ⟨x, hx⟩ := hT.1
    have := (mem_negS.1 hx).2 l hl
    rw [h1 x (negS_subset _ _ hx)] at this
    exact Bool.noConfusion this

lemma pair_of_mem2 {Pr : Finset (Fin n × Fin n)} {c : Fin n} (hc : c ∈ mem2 Pr) :
    ∃ e ∈ Pr, ∃ d, (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1) := by
  obtain ⟨e, he, hce⟩ := mem_mem2.1 hc
  rcases hce with rfl | rfl
  · exact ⟨e, he, e.2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, e.1, Or.inr ⟨rfl, rfl⟩⟩

lemma triple_repr {Tr : Finset (Fin n)} (hc : Tr.card = 3) {i : Fin n} (hi : i ∈ Tr) :
    ∃ j k, Tr = {i, j, k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hc
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨y, z, rfl, hxy, hxz, hyz⟩
  · exact ⟨x, z, by ext; simp; tauto, hxy.symm, hyz, hxz⟩
  · exact ⟨x, y, by ext; simp; tauto, hxz.symm, hyz.symm, hxy⟩

lemma negS_pair_eq (S : Finset (Word n)) (a b : Fin n) :
    negS S {a, b} = negS (negS S {b}) {a} := by
  rw [negS_negS]; congr 1; ext; simp; tauto

lemma card_inter_le_of_subset {T A B : Finset (Fin n)} (h : ∀ l ∈ T, l ∈ A → l ∈ B) :
    (T ∩ A).card ≤ B.card :=
  card_le_card fun l hl => h l (mem_inter.1 hl).1 (mem_inter.1 hl).2

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} {c0 c1 : ℝ} {T : Finset (Fin n)}

lemma y_nonneg : 0 ≤ W p (negS S T) / W p S :=
  div_nonneg (W_nonneg h.p_pos.le h.p_lt.le _) (W_nonneg h.p_pos.le h.p_lt.le _)

lemma y_eq_of {β : ℝ} (hW : 0 < W p S) (hy : W p (negS S T) = β * W p S) :
    W p (negS S T) / W p S = β := by
  rw [hy]; field_simp

lemma y_le_of {β : ℝ} (hW : 0 < W p S) (hy : W p (negS S T) ≤ β * W p S) :
    W p (negS S T) / W p S ≤ β := (div_le_iff₀ hW).2 hy

/-- The common shape of the bound cases. -/
lemma bound_row (hPS : IsPS S Fr Pr Tr) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    {a0 b0 : ℕ} (ha : (T ∩ Fr).card ≤ a0) (hb : (T ∩ mem2 Pr).card ≤ b0) {β : ℝ}
    (hβ : W p (negS S T) ≤ β * W p S) (hβ2 : β ≤ 1 / 2)
    (hineq : a0 * Bc p t + b0 * Dc p t + Fst p t Tr Fr.card Pr.card < g β) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  exact bound_case_lt h hPS hT hTA l0 l1 ha hb (lt_of_lt_of_le hineq
    (Lk_ge_g_of_le h _ (y_nonneg h) (y_le_of h hW hβ) hβ2))

lemma uu_le_half : uu p ≤ 1 / 2 := by
  have := h.u_lt_q; have := h.q_lt; have := h.u_pos
  unfold uu; rw [div_le_iff₀ (by linarith)]; linarith

lemma B_le_D : Bc p t ≤ Dc p t := by have := h.D_B; linarith

lemma q_pow_le_q2 {k : ℕ} (hk : 2 ≤ k) : (1 - p) ^ k ≤ (1 - p) ^ 2 :=
  pow_le_pow_of_le_one h.q_pos.le h.q_lt.le hk

lemma prod_le_half {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hb : b = (1 - p) ^ k) :
    a * b ≤ 1 / 2 := by
  have hq := h.q_pos
  have : b ≤ 1 / 2 := hb ▸ (q_pow_le_q2 h hk).trans h.q_sq_le
  have : 0 ≤ b := hb ▸ by positivity
  nlinarith

/-- A fresh singleton. -/
lemma case_fresh (hPS : IsPS S Fr Pr Tr) {f : Fin n} (hf : f ∈ Fr) (hTe : T = {f})
    (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  subst hTe
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hfP : f ∉ mem2 Pr := Finset.disjoint_left.1 hPS.disjFP hf
  refine bound_case h hPS hT hTA l0 l1 (a0 := 1) (b0 := 0)
    ((card_le_card inter_subset_left).trans (card_singleton f).le)
    (by rw [Finset.singleton_inter_of_notMem hfP]; simp) ?_
  rw [y_eq_of h hW (y_fresh h hPS hf), card_singleton]
  have := h.L1q; have := h.F_le_W Tr Fr.card Pr.card
  push_cast; linarith

/-- Three fresh items while a triple is outstanding. -/
lemma case_three_j1 (hPS : IsPS S Fr Pr Tr) (hTr : Tr ≠ ∅) (hA : T ⊆ Fr) (hcard : T.card = 3)
    (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hy : W p (negS S T) = (1 - p) ^ 3 * W p S := by
    rw [fresh_pool_mass h.p_pos h.p_lt hPS.closed _ (fun i hi => hPS.fresh i (hA hi)), hcard]
  have hTP : T ∩ mem2 Pr = ∅ := by
    ext l; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
    exact fun hl => Finset.disjoint_left.1 hPS.disjFP (hA hl)
  refine bound_case_lt h hPS hT hTA l0 l1 (a0 := 3) (b0 := 0)
    (by rw [← hcard]; exact card_le_card inter_subset_left) (by rw [hTP]; simp) ?_
  rw [y_eq_of h hW hy, hcard, Fst_ne p t hTr]
  have hs : 3 ≤ Fr.card := by rw [← hcard]; exact card_le_card hA
  have := h.F1_lt_S (r := Pr.card) hs
  have hSc : Sc p t = Lk 3 t ((1 - p) ^ 3) - 3 * Bc p t := rfl
  push_cast; linarith

/-- One pair member and one fresh item (fourth row). -/
lemma case_row4 (hPS : IsPS S Fr Pr Tr) {f c d : Fin n} {e : Fin n × Fin n} (hf : f ∈ Fr)
    (he : e ∈ Pr) (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) (hTe : T = {f, c})
    (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hc : c ∈ mem2 Pr := by
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he, right_mem2 he]
  have hfP : f ∉ mem2 Pr := Finset.disjoint_left.1 hPS.disjFP hf
  have hcF : c ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFP hF hc
  have hfc : f ≠ c := fun e => hfP (e ▸ hc)
  have hy : W p (negS S T) = (uu p * (1 - p)) * W p S := by
    rw [hTe, negS_pair_eq, y_fresh h (hPS.neg_pair he hcd) hf, y_pair h hPS he hcd]; ring
  refine bound_case_lt h hPS hT hTA l0 l1 (a0 := 1) (b0 := 1)
    (card_inter_le_of_subset (B := {f}) fun l hl hlF => by
      rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl ⊢
      rcases hl with rfl | rfl
      · rfl
      · exact absurd hlF hcF)
    (card_inter_le_of_subset (B := {c}) fun l hl hlP => by
      rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl ⊢
      rcases hl with rfl | rfl
      · exact absurd hlP hfP
      · rfl) ?_
  rw [y_eq_of h hW hy, hTe, card_pair hfc]
  have hK := h.F_le_K Tr (s := Fr.card) (r := Pr.card) (card_ne_zero_of_mem he)
  have := h.row4
  push_cast; linarith

/-- Two members of different pairs (fifth row). -/
lemma case_row5 (hPS : IsPS S Fr Pr Tr) {a1 b1 a2 b2 : Fin n} {e1 e2 : Fin n × Fin n}
    (he1 : e1 ∈ Pr) (hcd1 : (a1 = e1.1 ∧ b1 = e1.2) ∨ (a1 = e1.2 ∧ b1 = e1.1))
    (he2 : e2 ∈ Pr) (hcd2 : (a2 = e2.1 ∧ b2 = e2.2) ∨ (a2 = e2.2 ∧ b2 = e2.1)) (hc12 : a1 ≠ a2)
    (hTe : T = {a2, a1}) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hpair1 : PairIn S a1 b1 := by
    rcases hcd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPS.pairs e1 he1
    · exact (hPS.pairs e1 he1).symm
  have hne : e1 ≠ e2 := by
    rintro rfl
    have hd : a2 = b1 := by
      rcases hcd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        first | exact absurd rfl hc12 | rfl
    exact not_both_in_pool hT hpair1.2.1 (by rw [hTe]; simp) (by rw [hTe, ← hd]; simp)
  have hc1 : a1 ∈ mem2 Pr := by
    rcases hcd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he1, right_mem2 he1]
  have hc2 : a2 ∈ mem2 Pr := by
    rcases hcd2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he2, right_mem2 he2]
  have hy : W p (negS S T) = (uu p * uu p) * W p S := by
    rw [hTe, negS_pair_eq, y_pair h (hPS.neg_pair he1 hcd1) (mem_erase.2 ⟨hne.symm, he2⟩) hcd2,
      y_pair h hPS he1 hcd1]; ring
  refine bound_row h hPS hT hTA l0 l1 (a0 := 0) (b0 := 2)
    (by
      rw [Finset.card_eq_zero.2]
      ext l; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hl hlF; rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.disjoint_left.1 hPS.disjFP hlF hc2
      · exact Finset.disjoint_left.1 hPS.disjFP hlF hc1)
    (by rw [← card_pair hc12.symm, ← hTe]; exact card_le_card inter_subset_left) hy.le ?_ ?_
  · have := uu_le_half h; have := h.u_pos; nlinarith
  · have hK := h.F_le_K Tr (s := Fr.card) (r := Pr.card) (card_ne_zero_of_mem he1)
    have := h.row5
    push_cast; linarith

/-- One pair member and one triple member (second row). -/
lemma case_row2 (hPS : IsPS S Fr Pr Tr) (ht : TripleIn S Tr) {c d i : Fin n}
    {e : Fin n × Fin n} (he : e ∈ Pr) (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1))
    (hi : i ∈ Tr) (hTe : T = {i, c}) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hc : c ∈ mem2 Pr := by
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he, right_mem2 he]
  have hcT : c ∉ Tr := Finset.disjoint_left.1 hPS.disjPT hc
  have hiP : i ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 hPS.disjPT hP hi
  have hiF : i ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFT hF hi
  have hcF : c ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFP hF hc
  have ht1 : TripleIn (negS S {c}) Tr := ht.neg (by simpa using hcT)
  have hy : W p (negS S T) = (ac p * uu p) * W p S := by
    rw [hTe, negS_pair_eq, y_triple1 h ht1 hi, y_pair h hPS he hcd]; ring
  refine bound_row h hPS hT hTA l0 l1 (a0 := 0) (b0 := 1)
    (by
      rw [Finset.card_eq_zero.2]
      ext l; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hl hlF; rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hiF hlF
      · exact hcF hlF)
    (card_inter_le_of_subset (B := {c}) fun l hl hlP => by
      rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl ⊢
      rcases hl with rfl | rfl
      · exact absurd hlP hiP
      · rfl) hy.le ?_ ?_
  · have := uu_le_half h; have := h.u_pos; have := h.ac_lt_one; have := h.ac_pos; nlinarith
  · have hK := h.F_le_K Tr (s := Fr.card) (r := Pr.card) (card_ne_zero_of_mem he)
    have := h.row2
    push_cast; linarith

lemma bc_le : bc p ≤ (1 - p) ^ 2 := by
  have h3 := h.q3_lt; have hq := h.q_pos; have hq1 := h.q_lt
  unfold bc; rw [div_le_iff₀ h3]
  have : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ (1 - p) ^ 3 * (1 - (1 - p) ^ 2) := mul_nonneg (by positivity) (by linarith)
  have key : (1 - p) ^ 2 * (1 - (1 - p) ^ 3) - ((1 - p) ^ 2 - (1 - p) ^ 3)
      = (1 - p) ^ 3 * (1 - (1 - p) ^ 2) := by ring
  linarith

/-- Two members of the positive triple (first row). -/
lemma case_row1 (hPS : IsPS S Fr Pr Tr) (ht : TripleIn S Tr) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ Tr) (hj : j ∈ Tr) (hTe : T = {i, j}) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hy : W p (negS S T) = bc p * W p S := by rw [hTe]; exact y_triple2 h ht hij hi hj
  have h0 : ∀ B : Finset (Fin n), Disjoint B Tr → (T ∩ B).card ≤ 0 := by
    intro B hB
    rw [Finset.card_eq_zero.2]
    ext l; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hl hlB; rw [hTe] at hl; simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Finset.disjoint_left.1 hB hlB hi
    · exact Finset.disjoint_left.1 hB hlB hj
  refine bound_row h hPS hT hTA l0 l1 (h0 Fr hPS.disjFT) (h0 _ hPS.disjPT) hy.le
    ((bc_le h).trans h.q_sq_le) ?_
  have := h.F_le_W Tr Fr.card Pr.card; have := h.row1
  push_cast; linarith

/-- Pools bounded through a `D`-estimate of the touched marks. -/
lemma case_rowD (hPS : IsPS S Fr Pr Tr) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    {m : ℕ} (hm : (T ∩ Fr).card + (T ∩ mem2 Pr).card ≤ m) {β : ℝ}
    (hβ : W p (negS S T) ≤ β * W p S) (hβ2 : β ≤ 1 / 2) (hg : m * Dc p t + Wc p < g β) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  refine bound_row h hPS hT hTA l0 l1 le_rfl le_rfl hβ hβ2 ?_
  have := h.F_le_W Tr Fr.card Pr.card
  have hBD := B_le_D h
  have hB := h.B_pos
  have hm' : ((T ∩ Fr).card : ℝ) + (T ∩ mem2 Pr).card ≤ m := by exact_mod_cast hm
  have : ((T ∩ Fr).card : ℝ) * Bc p t ≤ (T ∩ Fr).card * Dc p t :=
    mul_le_mul_of_nonneg_left hBD (by positivity)
  have : (((T ∩ Fr).card : ℝ) + (T ∩ mem2 Pr).card) * Dc p t ≤ m * Dc p t :=
    mul_le_mul_of_nonneg_right hm' h.D_pos.le
  nlinarith

/-- Pools touching no pair, bounded through a `B`-estimate. -/
lemma case_rowB (hPS : IsPS S Fr Pr Tr) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    (hb0 : (T ∩ mem2 Pr).card = 0) {m : ℕ} (hm : (T ∩ Fr).card ≤ m) {β : ℝ}
    (hβ : W p (negS S T) ≤ β * W p S) (hβ2 : β ≤ 1 / 2) (hg : m * Bc p t + Wc p < g β) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  refine bound_row h hPS hT hTA l0 l1 hm hb0.le hβ hβ2 ?_
  have := h.F_le_W Tr Fr.card Pr.card
  push_cast; linarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
