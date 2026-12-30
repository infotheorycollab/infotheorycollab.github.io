import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Consts

/-!
# The cases of Lemma 2

`Phi S = H(S) − t Z(S)` (unnormalized) and `Bd S = (s B + r D + F_j(s,r)) W(S)`.
Each lemma proves `Phi S + Bd S ≤ W(S) + c₀ + c₁` from bounds on the children costs `c₀, c₁`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

noncomputable def Phi (p t : ℝ) (S : Finset (Word n)) : ℝ := Hu p S - t * Zu p S

noncomputable def Bd (p t : ℝ) (S : Finset (Word n)) (Fr : Finset (Fin n))
    (Pr : Finset (Fin n × Fin n)) (Tr : Finset (Fin n)) : ℝ :=
  (Fr.card * Bc p t + Pr.card * Dc p t + Fst p t Tr Fr.card Pr.card) * W p S

/-- Pairs met by a pool. -/
def metP (Pr : Finset (Fin n × Fin n)) (T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Pr.filter fun e => e.1 ∈ T ∨ e.2 ∈ T

lemma card_metP_le {Pr : Finset (Fin n × Fin n)}
    (hP : (Pr : Set (Fin n × Fin n)).PairwiseDisjoint fun e => ({e.1, e.2} : Finset (Fin n)))
    (T : Finset (Fin n)) : (metP Pr T).card ≤ (T ∩ mem2 Pr).card := by
  classical
  refine card_le_card_of_injOn (fun e => if e.1 ∈ T then e.1 else e.2) ?_ ?_
  · intro e he
    obtain ⟨heP, hT⟩ := mem_filter.1 he
    simp only [coe_inter, Set.mem_inter_iff, mem_coe]
    split_ifs with h1
    · exact ⟨h1, left_mem2 heP⟩
    · exact ⟨hT.resolve_left h1, right_mem2 heP⟩
  · intro e he e' he' hee
    by_contra hne
    have hd := hP (mem_filter.1 he).1 (mem_filter.1 he').1 hne
    simp only at hee
    have h1 : (if e.1 ∈ T then e.1 else e.2) ∈ ({e.1, e.2} : Finset (Fin n)) := by
      split_ifs <;> simp
    have h2 : (if e'.1 ∈ T then e'.1 else e'.2) ∈ ({e'.1, e'.2} : Finset (Fin n)) := by
      split_ifs <;> simp
    rw [hee] at h1
    exact Finset.disjoint_left.1 hd h1 h2

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

lemma combine {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)} (hT : Informative S T)
    (hTA : T ⊆ act S) {c0 c1 V0 V1 R : ℝ}
    (h0 : Phi p t (negS S T) + V0 ≤ c0) (h1 : Phi p t (posS S T) + V1 ≤ c1)
    (hR : R ≤ W p S * Lk T.card t (W p (negS S T) / W p S) + V0 + V1) :
    Phi p t S + R ≤ W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hsplit := HZ_split t hS hT hW
  rw [inter_eq_left.2 hTA] at hsplit
  unfold Phi at *
  linarith

lemma combine_lt {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)} (hT : Informative S T)
    (hTA : T ⊆ act S) {c0 c1 V0 V1 R : ℝ}
    (h0 : Phi p t (negS S T) + V0 ≤ c0) (h1 : Phi p t (posS S T) + V1 ≤ c1)
    (hR : R < W p S * Lk T.card t (W p (negS S T) / W p S) + V0 + V1) :
    Phi p t S + R < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hsplit := HZ_split t hS hT hW
  rw [inter_eq_left.2 hTA] at hsplit
  unfold Phi at *
  linarith

/-- Children bounded by Lemma 1 with the missed natural marks. -/
lemma bound_case {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {c0 c1 : ℝ}
    (h0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (h1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    {a0 b0 : ℕ} (ha : (T ∩ Fr).card ≤ a0) (hb : (T ∩ mem2 Pr).card ≤ b0)
    (hineq : a0 * Bc p t + b0 * Dc p t + Fst p t Tr Fr.card Pr.card
      ≤ Lk T.card t (W p (negS S T) / W p S)) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  set Q' := Pr.filter fun e => ¬ (e.1 ∈ T ∨ e.2 ∈ T)
  set Nm := natM (Fr \ T) Q'
  have hNm : Valid S Nm := hPS.natM_valid sdiff_subset (filter_subset _ _)
  have hdisj : ∀ m ∈ Nm, Disjoint m.supp T := by
    intro m hm
    rcases mem_natM.1 hm with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [Mark.supp, Finset.disjoint_singleton_left]; exact (mem_sdiff.1 hi).2
    · have := (mem_filter.1 he).2
      push_neg at this
      simp only [Mark.supp]
      rw [Finset.disjoint_left]; intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact this.1
      · exact this.2
  have hsplit := Val_split (wts p t M N) p S hdisj
  have hval := hPS.Val_natM (wts p t M N) p (A := Fr \ T) (Q := Q') sdiff_subset (filter_subset _ _)
  have c1' : (Fr \ T).card + (T ∩ Fr).card = Fr.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter Fr T
  have c2' : (metP Pr T).card + Q'.card = Pr.card :=
    card_filter_add_card_filter_not _
  have hQ := card_metP_le hPS.disjP T
  refine combine h hPS.closed hT hTA (h0 Nm (hNm.mono (negS_subset S T)))
    (h1 Nm (hNm.mono (posS_subset S T))) ?_
  have hsum : Val (wts p t M N) p (negS S T) Nm + Val (wts p t M N) p (posS S T) Nm
      = ((Fr \ T).card * Bc p t + Q'.card * Dc p t) * W p S := by
    rw [← hsplit, hval]; rfl
  unfold Bd
  have hB := h.B_pos; have hD := h.D_pos
  have hcA : ((T ∩ Fr).card : ℝ) ≤ a0 := by exact_mod_cast ha
  have hcQ : ((metP Pr T).card : ℝ) ≤ b0 := by exact_mod_cast hQ.trans hb
  have e1 : (Fr.card : ℝ) = (Fr \ T).card + (T ∩ Fr).card := by exact_mod_cast c1'.symm
  have e2 : (Pr.card : ℝ) = (metP Pr T).card + Q'.card := by exact_mod_cast c2'.symm
  have key : (T ∩ Fr).card * Bc p t + (metP Pr T).card * Dc p t + Fst p t Tr Fr.card Pr.card
      ≤ Lk T.card t (W p (negS S T) / W p S) := by
    nlinarith
  have := mul_le_mul_of_nonneg_left key hW.le
  rw [e1, e2]
  linarith

/-- Strict form of `bound_case`. -/
lemma bound_case_lt {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {c0 c1 : ℝ}
    (h0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (h1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    {a0 b0 : ℕ} (ha : (T ∩ Fr).card ≤ a0) (hb : (T ∩ mem2 Pr).card ≤ b0)
    (hineq : a0 * Bc p t + b0 * Dc p t + Fst p t Tr Fr.card Pr.card
      < Lk T.card t (W p (negS S T) / W p S)) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  set Q' := Pr.filter fun e => ¬ (e.1 ∈ T ∨ e.2 ∈ T)
  set Nm := natM (Fr \ T) Q'
  have hNm : Valid S Nm := hPS.natM_valid sdiff_subset (filter_subset _ _)
  have hdisj : ∀ m ∈ Nm, Disjoint m.supp T := by
    intro m hm
    rcases mem_natM.1 hm with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [Mark.supp, Finset.disjoint_singleton_left]; exact (mem_sdiff.1 hi).2
    · have := (mem_filter.1 he).2
      push_neg at this
      simp only [Mark.supp]
      rw [Finset.disjoint_left]; intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact this.1
      · exact this.2
  have hsplit := Val_split (wts p t M N) p S hdisj
  have hval := hPS.Val_natM (wts p t M N) p (A := Fr \ T) (Q := Q') sdiff_subset (filter_subset _ _)
  have c1' : (Fr \ T).card + (T ∩ Fr).card = Fr.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter Fr T
  have c2' : (metP Pr T).card + Q'.card = Pr.card :=
    card_filter_add_card_filter_not _
  have hQ := card_metP_le hPS.disjP T
  refine combine_lt h hPS.closed hT hTA (h0 Nm (hNm.mono (negS_subset S T)))
    (h1 Nm (hNm.mono (posS_subset S T))) ?_
  have hsum : Val (wts p t M N) p (negS S T) Nm + Val (wts p t M N) p (posS S T) Nm
      = ((Fr \ T).card * Bc p t + Q'.card * Dc p t) * W p S := by
    rw [← hsplit, hval]; rfl
  unfold Bd
  have hB := h.B_pos; have hD := h.D_pos
  have hcA : ((T ∩ Fr).card : ℝ) ≤ a0 := by exact_mod_cast ha
  have hcQ : ((metP Pr T).card : ℝ) ≤ b0 := by exact_mod_cast hQ.trans hb
  have e1 : (Fr.card : ℝ) = (Fr \ T).card + (T ∩ Fr).card := by exact_mod_cast c1'.symm
  have e2 : (Pr.card : ℝ) = (metP Pr T).card + Q'.card := by exact_mod_cast c2'.symm
  have key : (T ∩ Fr).card * Bc p t + (metP Pr T).card * Dc p t + Fst p t Tr Fr.card Pr.card
      < Lk T.card t (W p (negS S T) / W p S) := by
    nlinarith
  have := mul_lt_mul_of_pos_left key hW
  rw [e1, e2]
  linarith

/-! ### Exact masses -/

lemma y_fresh {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {f : Fin n} (hf : f ∈ Fr) :
    W p (negS S {f}) = (1 - p) * W p S :=
  fresh_single_mass h.p_pos h.p_lt hPS.closed (hPS.fresh f hf)

lemma y_pair {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {e : Fin n × Fin n}
    (he : e ∈ Pr) {c d : Fin n} (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) :
    W p (negS S {c}) = uu p * W p S := by
  have hpair : PairIn S c d := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPS.pairs e he
    · exact (hPS.pairs e he).symm
  exact pair_mass h.p_pos h.p_lt hPS.closed hpair

lemma y_triple {S : Finset (Word n)} {Tr : Finset (Fin n)} (ht : TripleIn S Tr) {A : Finset (Fin n)}
    (hA : A ⊆ Tr) :
    W p (negS S A) * (1 - (1 - p) ^ 3) = ((1 - p) ^ A.card - (1 - p) ^ 3) * W p S := by
  obtain ⟨W', -, hW'⟩ := triple_mass h.p_pos h.p_lt ht (p := p)
  have h1 := hW' A hA
  have h2 := hW' ∅ (empty_subset _)
  simp only [negS, card_empty, pow_zero] at h2
  rw [show S.filter (fun x => ∀ i ∈ (∅ : Finset (Fin n)), x i = false) = S by
    rw [filter_true_of_mem]; simp] at h2
  rw [h1, h2]; ring

lemma y_triple1 {S : Finset (Word n)} {Tr : Finset (Fin n)} (ht : TripleIn S Tr) {i : Fin n}
    (hi : i ∈ Tr) : W p (negS S {i}) = ac p * W p S := by
  have := y_triple h ht (A := {i}) (by simpa using hi)
  have h3 := h.q3_lt
  rw [card_singleton, pow_one] at this
  unfold ac
  field_simp
  linarith

lemma y_triple2 {S : Finset (Word n)} {Tr : Finset (Fin n)} (ht : TripleIn S Tr) {i j : Fin n}
    (hij : i ≠ j) (hi : i ∈ Tr) (hj : j ∈ Tr) : W p (negS S {i, j}) = bc p * W p S := by
  have := y_triple h ht (A := {i, j}) (by
    intro l hl; simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption)
  have h3 := h.q3_lt
  rw [card_pair hij] at this
  unfold bc
  field_simp
  linarith

lemma g_le_Lk (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : g y ≤ Lk k t y := by
  unfold Lk; have := h.t_nonneg; have : 0 ≤ (k : ℝ) * t * y := by positivity
  linarith

/-- `L_k(y) ≥ g(b)` whenever `0 ≤ y ≤ b ≤ 1/2`. -/
lemma Lk_ge_g_of_le (k : ℕ) {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b) (hb : b ≤ 1 / 2) :
    g b ≤ Lk k t y :=
  le_trans (g_anti hy hyb hb) (g_le_Lk h k hy)

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
