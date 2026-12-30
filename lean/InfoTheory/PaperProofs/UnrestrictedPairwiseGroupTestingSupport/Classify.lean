import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Step
import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Theorem1

/-!
# Theorem 1: the optimal trees, and Lemma 2's strictness for `j = 1`

`Good p τ S Fr Pr Tr` says that, from the block-product state `(Fr, Pr, Tr)` on support `S`,
the tree `τ` stops exactly when the vector is identified and, ignoring known zeros, every test
is one of the rules of Theorem 1:
1. two fresh items, or one member of a positive pair (no triple outstanding);
2. a fresh item alone, if it is the only unresolved item or if `p = U`;
3. at `p = R`, the last three unresolved items when all three are fresh; after a positive
   answer, one member of the resulting positive triple, and then the preceding rules.

On `[R, U]` a zero-error tree costs `P_n` iff it is `Good` from the root
(`thm1_classification`), and a block-product state with a triple attains the bound of Lemma 2
only if `p = R` and there are no fresh items and no pairs (`lemma2_strict`).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-- The rules of Theorem 1, followed from a block-product state. -/
def Good (p : ℝ) : Tree n → Finset (Word n) → Finset (Fin n) → Finset (Fin n × Fin n) →
    Finset (Fin n) → Prop
  | .leaf, S, _, _, _ => S.card ≤ 1
  | .node T t0 t1, S, Fr, Pr, Tr =>
    (Tr = ∅ ∧ ∃ a b, a ≠ b ∧ a ∈ Fr ∧ b ∈ Fr ∧ T ∩ act S = {a, b} ∧
        Good p t0 (negS S T) (Fr \ {a, b}) Pr Tr ∧
        Good p t1 (posS S T) (Fr \ {a, b}) (insert (a, b) Pr) Tr) ∨
    (Tr = ∅ ∧ ∃ e ∈ Pr, ∃ c d, ((c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) ∧
        T ∩ act S = {c} ∧
        Good p t0 (negS S T) Fr (Pr.erase e) Tr ∧ Good p t1 (posS S T) (insert d Fr) (Pr.erase e) Tr) ∨
    (Tr = ∅ ∧ ∃ f ∈ Fr, (p = Uc ∨ (Fr = {f} ∧ Pr = ∅)) ∧ T ∩ act S = {f} ∧
        Good p t0 (negS S T) (Fr.erase f) Pr ∅ ∧ Good p t1 (posS S T) (Fr.erase f) Pr ∅) ∨
    (p = Rc ∧ Tr = ∅ ∧ Pr = ∅ ∧ Fr.card = 3 ∧ T ∩ act S = Fr ∧
        Good p t0 (negS S T) ∅ ∅ ∅ ∧ Good p t1 (posS S T) ∅ ∅ Fr) ∨
    (p = Rc ∧ Fr = ∅ ∧ Pr = ∅ ∧ ∃ i j k, Tr = {i, j, k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        T ∩ act S = {i} ∧
        Good p t0 (negS S T) ∅ {(j, k)} ∅ ∧ Good p t1 (posS S T) {j, k} ∅ ∅)

/-- States reachable by the rules: no triple, or (at `R`) a lone triple. -/
def Inv (p : ℝ) (Fr : Finset (Fin n)) (Pr : Finset (Fin n × Fin n)) (Tr : Finset (Fin n)) :
    Prop := Tr = ∅ ∨ (p = Rc ∧ Fr = ∅ ∧ Pr = ∅)

/-! ### Supports of size at most one -/

lemma IsPS.empty_of_card_le_one {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr)
    (hS : S.card ≤ 1) (hne : S.Nonempty) : Fr = ∅ ∧ Pr = ∅ ∧ Tr = ∅ := by
  obtain ⟨x, hx⟩ := hne
  have one := card_le_one.1 hS
  refine ⟨?_, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨h0, h1⟩ := hPS.fresh i hi x hx
    have := congrFun (one _ h0 _ h1) i
    simp at this
  · refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hne, -, hfull⟩ := hPS.pairs e he
    obtain ⟨h1, h2, -⟩ := hfull x hx
    have := congrFun (one _ h1 _ h2) e.2
    rw [upd2_j, upd2_j] at this
    exact Bool.noConfusion this
  · rcases hPS.triple with h0 | ⟨hc, S', hS', hf, rfl⟩
    · exact h0
    exfalso
    obtain ⟨hxS', l, hl, hxl⟩ := mem_posS.1 hx
    obtain ⟨l', hl', hll'⟩ : ∃ l' ∈ Tr, l' ≠ l := by
      by_contra hno; push_neg at hno
      have : Tr ⊆ {l} := fun a ha => mem_singleton.2 (hno a ha)
      have := card_le_card this; rw [hc, card_singleton] at this; omega
    have hy : Function.update x l' (!(x l')) ∈ posS S' Tr := by
      refine mem_posS.2 ⟨?_, l, hl, by rw [Function.update_of_ne hll'.symm]; exact hxl⟩
      cases hxl' : x l'
      · exact (hf l' hl' x hxS').2
      · exact (hf l' hl' x hxS').1
    have := congrFun (one _ hy _ hx) l'
    simp at this

lemma Zu_singleton (p : ℝ) (x : Word n) : Zu p ({x} : Finset (Word n)) = 0 := by
  unfold Zu
  rw [sum_singleton]
  have : ((act {x}).filter fun i => x i = false) = ∅ := by
    ext i; simp only [mem_filter, mem_act, mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨⟨y, rfl, hy⟩, h⟩; rw [hy] at h; exact Bool.noConfusion h
  rw [this]; simp

lemma LB_of_card_le_one (p t : ℝ) {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr)
    (hS : S.card ≤ 1) : LB p t S Fr Pr Tr = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [LB, Phi, Bd, Hu, Zu, W]
  obtain ⟨hF, hP, hT⟩ := hPS.empty_of_card_le_one hS hne
  subst hF hP hT
  obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm hS (card_pos.2 hne))
  simp [LB, Phi, Bd, Hu_of_card_le_one p hS, Zu_singleton, Fst, F0, Xc]

/-! ### Informative rules -/

lemma informative_of_fresh {S : Finset (Word n)} {A : Finset (Fin n)}
    (hA : ∀ i ∈ A, FreshIn S i) (hAne : A.Nonempty) (hne : S.Nonempty) : Informative S A := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨?_, ?_⟩
  · have key : ∀ B ⊆ A, ∃ y ∈ S, ∀ i ∈ B, y i = false := by
      intro B
      induction B using Finset.induction_on with
      | empty => exact fun _ => ⟨x, hx, by simp⟩
      | insert a B ha ih =>
        intro hB
        obtain ⟨y, hy, hy0⟩ := ih (fun i hi => hB (mem_insert_of_mem hi))
        refine ⟨Function.update y a false, (hA a (hB (mem_insert_self a B)) y hy).1, ?_⟩
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · simp
        · have : i ≠ a := fun e => ha (e ▸ hi)
          rw [Function.update_of_ne this]; exact hy0 i hi
    obtain ⟨y, hy, hy0⟩ := key A subset_rfl
    exact ⟨y, mem_negS.2 ⟨hy, hy0⟩⟩
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨_, mem_posS.2 ⟨(hA a ha x hx).2, a, ha, by simp⟩⟩

lemma informative_of_pair {S : Finset (Word n)} {c d : Fin n} (h : PairIn S c d)
    (hne : S.Nonempty) : Informative S {c} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hcd, -, hfull⟩ := h
  obtain ⟨h01, h10, -⟩ := hfull x hx
  exact ⟨⟨_, mem_negS.2 ⟨h01, by simp [upd2_i hcd]⟩⟩,
    ⟨_, mem_posS.2 ⟨h10, c, mem_singleton_self c, upd2_i hcd x true false⟩⟩⟩

lemma informative_of_triple {S : Finset (Word n)} {Tr : Finset (Fin n)} (ht : TripleIn S Tr)
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ Tr) (hj : j ∈ Tr) (hne : S.Nonempty) :
    Informative S {i} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨-, S', hS', hf, rfl⟩ := ht
  have hxS' := posS_subset S' Tr hx
  have hy : Function.update x j true ∈ S' := (hf j hj x hxS').2
  have hz : Function.update (Function.update x j true) i false ∈ S' :=
    (hf i hi _ hy).1
  refine ⟨⟨_, mem_negS.2 ⟨mem_posS.2 ⟨hz, j, hj, ?_⟩, by simp⟩⟩,
    ⟨_, mem_posS.2 ⟨mem_posS.2 ⟨(hf i hi x hxS').2, i, hi, by simp⟩, i, mem_singleton_self i,
      by simp⟩⟩⟩
  rw [Function.update_of_ne (Ne.symm hij)]; simp

lemma Wc_formula {p : ℝ} (hp : p < 2) : Wc p = ((1 - p) ^ 2 - p) / (1 + (1 - p)) := by
  have : (1 + (1 - p)) ≠ 0 := by intro h; linarith
  unfold Wc cc; field_simp; ring

lemma Wc_Uc : Wc Uc = 0 := by
  rw [Wc_formula (by linarith [Uc_lt_one])]
  have : (1 - Uc) ^ 2 - Uc = 0 := by
    unfold Uc; have hs := mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith
  rw [this, zero_div]

lemma tieV_Rc : tieV Rc = 0 := by
  unfold tieV Rc
  have : (1 - (1 - 1 / √2)) ^ 2 = (1 / 2 : ℝ) := by
    rw [show 1 - (1 - 1 / √2) = 1 / √2 by ring, div_pow, sq_sqrt (by norm_num)]; norm_num
  rw [this]; norm_num

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

lemma cost_empty (τ : Tree n) : cost p (∅ : Finset (Word n)) τ = 0 := by
  have := cost_eq_sum_depth p τ ∅; simpa using this

/-- Trees following the rules attain the bound of Lemma 2. -/
theorem tight_of_good : ∀ (τ : Tree n) (S : Finset (Word n)) (Fr : Finset (Fin n))
    (Pr : Finset (Fin n × Fin n)) (Tr : Finset (Fin n)), IsPS S Fr Pr Tr →
      Good p τ S Fr Pr Tr → cost p S τ = LB p t S Fr Pr Tr
  | .leaf, S, Fr, Pr, Tr, hPS, hg => by
      simp only [Good] at hg; simp [cost, LB_of_card_le_one p t hPS hg]
  | .node T τ0 τ1, S, Fr, Pr, Tr, hPS, hg => by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [cost_empty h]; simp [LB, Phi, Bd, Hu, Zu, W]
      have e0 : negS S (T ∩ act S) = negS S T := negS_inter_act S T
      have e1 : posS S (T ∩ act S) = posS S T := posS_inter_act S T
      simp only [cost]
      simp only [Good] at hg
      rcases hg with ⟨hTr, a, b, hab, ha, hb, hTe, g0, g1⟩ | ⟨hTr, e, he, c, d, hcd, hTe, g0, g1⟩ |
          ⟨hTr, f, hf, hcase, hTe, g0, g1⟩ | ⟨hpR, hTr, hPr, hcard, hTe, g0, g1⟩ |
          ⟨hpR, hFr, hPr, i, j, k, hTr, hij, hik, hjk, hTe, g0, g1⟩
      · have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := by
          intro i hi; simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        have hT : Informative S {a, b} :=
          informative_of_fresh (fun i hi => hPS.fresh i (hsub hi)) (by simp) hne
        have hTA : ({a, b} : Finset (Fin n)) ⊆ act S := by rw [← hTe]; exact inter_subset_right
        have n0 : negS S {a, b} = negS S T := by rw [← hTe]; exact e0
        have n1 : posS S {a, b} = posS S T := by rw [← hTe]; exact e1
        have hid := exact_create h hPS hab ha hb hT hTA
        have hPS0 := hPS.neg_fresh hsub
        have hPS1 := hPS.pos_fresh2 hab ha hb
        rw [n0, n1] at hid; rw [n0] at hPS0; rw [n1] at hPS1
        rw [tight_of_good τ0 _ _ _ _ hPS0 g0, tight_of_good τ1 _ _ _ _ hPS1 g1, hid]
      · have hpair : PairIn S c d := by
          rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hPS.pairs e he
          · exact (hPS.pairs e he).symm
        have hT : Informative S {c} := informative_of_pair hpair hne
        have hTA : ({c} : Finset (Fin n)) ⊆ act S := by rw [← hTe]; exact inter_subset_right
        have n0 : negS S {c} = negS S T := by rw [← hTe]; exact e0
        have n1 : posS S {c} = posS S T := by rw [← hTe]; exact e1
        have hid := exact_pair h hPS he hcd hT hTA
        have hPS0 := hPS.neg_pair he hcd
        have hPS1 := hPS.pos_pair he hcd
        rw [n0, n1] at hid; rw [n0] at hPS0; rw [n1] at hPS1
        rw [tight_of_good τ0 _ _ _ _ hPS0 g0, tight_of_good τ1 _ _ _ _ hPS1 g1, hid]
      · subst hTr
        have hT : Informative S {f} :=
          informative_of_fresh (fun i hi => hPS.fresh i (by rw [mem_singleton.1 hi]; exact hf))
            (by simp) hne
        have hTA : ({f} : Finset (Fin n)) ⊆ act S := by rw [← hTe]; exact inter_subset_right
        have n0 : negS S {f} = negS S T := by rw [← hTe]; exact e0
        have n1 : posS S {f} = posS S T := by rw [← hTe]; exact e1
        have hid := exact_fresh h hPS hf hT hTA
        have hPS0 := hPS.neg_fresh (A := {f}) (by simpa using hf)
        rw [sdiff_singleton_eq_erase] at hPS0
        have hPS1 := hPS.pos_fresh1 hf
        rw [n0, n1] at hid; rw [n0] at hPS0; rw [n1] at hPS1
        rw [tight_of_good τ0 _ _ _ _ hPS0 g0, tight_of_good τ1 _ _ _ _ hPS1 g1, ← hid]
        have hz : Wc p * (1 - Xc p (Fr.erase f).card Pr.card) = 0 := by
          rcases hcase with hpU | ⟨hF, hP⟩
          · rw [hpU, Wc_Uc, zero_mul]
          · subst hF hP
            simp [Xc]
        rw [hz, mul_zero, add_zero]
      · subst hTr hPr
        have hA : T ∩ act S ⊆ Fr := hTe.le
        have hT : Informative S (T ∩ act S) :=
          informative_of_fresh (fun i hi => hPS.fresh i (hA hi))
            (by rw [← card_pos, hTe, hcard]; norm_num) hne
        have hc3 : (T ∩ act S).card = 3 := by rw [hTe, hcard]
        have hid := exact_pass h hPS hA hc3 hT inter_subset_right
        rw [e0, e1] at hid
        have hPS0 := hPS.neg_fresh hA; rw [e0] at hPS0
        have hPS1 := hPS.pos_fresh3 rfl hA hc3; rw [e1] at hPS1
        rw [hTe, sdiff_self] at hPS0 hPS1 hid
        rw [tight_of_good τ0 _ _ _ _ hPS0 g0, tight_of_good τ1 _ _ _ _ hPS1 g1, hid]
      · subst hFr hPr
        have ht : TripleIn S Tr := hPS.triple.resolve_left (by rw [hTr]; simp)
        have hiT : i ∈ Tr := by rw [hTr]; simp
        have hjT : j ∈ Tr := by rw [hTr]; simp
        have hT : Informative S {i} := informative_of_triple ht hij hiT hjT hne
        have hTA : ({i} : Finset (Fin n)) ⊆ act S := by rw [← hTe]; exact inter_subset_right
        have n0 : negS S {i} = negS S T := by rw [← hTe]; exact e0
        have n1 : posS S {i} = posS S T := by rw [← hTe]; exact e1
        have hid := exact_triple h hPS ht hTr hij hik hjk hT hTA
        have hPS0 := hPS.neg_triple ht hTr hij hik hjk
        have hPS1 := hPS.pos_triple ht hTr hij hik
        rw [n0, n1] at hid; rw [n0] at hPS0; rw [n1] at hPS1
        simp only [insert_empty] at hPS0 hPS1 hid
        rw [tight_of_good τ0 _ _ _ _ hPS0 g0, tight_of_good τ1 _ _ _ _ hPS1 g1, ← hid]
        have h0 : triEx p (∅ : Finset (Fin n)).card (∅ : Finset (Fin n × Fin n)).card = 0 := by
          unfold triEx; simp only [card_empty]; simp only [Xc, if_true, pow_zero, sub_self,
            zero_mul, add_zero]
          rw [hpR, tieV_Rc]
        rw [h0, mul_zero, add_zero]

/-- Trees attaining the bound of Lemma 2 follow the rules, and their states are reachable. -/
theorem good_of_tight (hR : Rc ≤ p) (hU : p ≤ Uc) :
    ∀ (τ : Tree n) (S : Finset (Word n)) (Fr : Finset (Fin n)) (Pr : Finset (Fin n × Fin n))
      (Tr : Finset (Fin n)), IsPS S Fr Pr Tr → S.Nonempty → Identifies S τ →
      cost p S τ ≤ LB p t S Fr Pr Tr → Good p τ S Fr Pr Tr ∧ Inv p Fr Pr Tr
  | .leaf, S, Fr, Pr, Tr, hPS, hne, hid, _ =>
      ⟨hid, Or.inl (hPS.empty_of_card_le_one hid hne).2.2⟩
  | .node T τ0 τ1, S, Fr, Pr, Tr, hPS, hne, hid, hc => by
      obtain ⟨hid0, hid1⟩ := hid
      simp only [cost] at hc
      have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
      have hW := W_pos h.p_pos h.p_lt hne
      by_cases h0 : (negS S T).Nonempty
      · by_cases h1 : (posS S T).Nonempty
        · have e0 : negS S (T ∩ act S) = negS S T := negS_inter_act S T
          have e1 : posS S (T ∩ act S) = posS S T := posS_inter_act S T
          have hT' : Informative S (T ∩ act S) := by rw [Informative, e0, e1]; exact ⟨h0, h1⟩
          have hmove := lemma2_sharp_step h hR hU hPS hT' inter_subset_right
            (c0 := cost p (negS S T) τ0) (c1 := cost p (posS S T) τ1)
            (fun Fr' Pr' Tr' h' => by rw [e0] at h' ⊢; exact lemma2_val h τ0 _ _ _ _ h' hid0)
            (fun Fr' Pr' Tr' h' => by rw [e1] at h' ⊢; exact lemma2_val h τ1 _ _ _ _ h' hid1)
            (fun C hC => by
              rw [e0] at hC ⊢; exact lemma1_val h.toL1Hyp τ0 _ (closed_negS hPS.closed _) hid0 C hC)
            (fun C hC => by
              rw [e1] at hC ⊢; exact lemma1_val h.toL1Hyp τ1 _ (closed_posS hPS.closed _) hid1 C hC)
            (by unfold LB at hc ⊢; linarith)
          unfold Move at hmove
          rw [e0, e1] at hmove
          rcases hmove with ⟨a, b, hab, ha, hb, hTe, hc0, hc1⟩ |
              ⟨e, he, c, d, hcd, hTe, hc0, hc1⟩ | ⟨hTr, f, hf, hcase, hTe, hc0, hc1⟩ |
              ⟨hTr, hTF, hk, hc0, hc1⟩ | ⟨hpR, hFr, hPr, i, j, k, hTr, hij, hik, hjk, hTe, hc0, hc1⟩
          · have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := by
              intro i hi; simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl <;> assumption
            have n0 : negS S {a, b} = negS S T := by rw [← hTe]; exact e0
            have n1 : posS S {a, b} = posS S T := by rw [← hTe]; exact e1
            have hPS0 := hPS.neg_fresh hsub; rw [n0] at hPS0
            have hPS1 := hPS.pos_fresh2 hab ha hb; rw [n1] at hPS1
            obtain ⟨g0, -⟩ := good_of_tight hR hU τ0 _ _ _ _ hPS0 h0 hid0 hc0.le
            obtain ⟨g1, i1⟩ := good_of_tight hR hU τ1 _ _ _ _ hPS1 h1 hid1 hc1.le
            have hTr : Tr = ∅ := i1.resolve_right fun ⟨_, _, hP⟩ => by simp at hP
            simp only [Good]
            exact ⟨Or.inl ⟨hTr, a, b, hab, ha, hb, hTe, g0, g1⟩, Or.inl hTr⟩
          · have n0 : negS S {c} = negS S T := by rw [← hTe]; exact e0
            have n1 : posS S {c} = posS S T := by rw [← hTe]; exact e1
            have hPS0 := hPS.neg_pair he hcd; rw [n0] at hPS0
            have hPS1 := hPS.pos_pair he hcd; rw [n1] at hPS1
            obtain ⟨g0, -⟩ := good_of_tight hR hU τ0 _ _ _ _ hPS0 h0 hid0 hc0.le
            obtain ⟨g1, i1⟩ := good_of_tight hR hU τ1 _ _ _ _ hPS1 h1 hid1 hc1.le
            have hTr : Tr = ∅ := i1.resolve_right fun ⟨_, hF, _⟩ => by simp at hF
            simp only [Good]
            exact ⟨Or.inr (Or.inl ⟨hTr, e, he, c, d, hcd, hTe, g0, g1⟩), Or.inl hTr⟩
          · subst hTr
            have n0 : negS S {f} = negS S T := by rw [← hTe]; exact e0
            have n1 : posS S {f} = posS S T := by rw [← hTe]; exact e1
            have hPS0 := hPS.neg_fresh (A := {f}) (by simpa using hf)
            rw [sdiff_singleton_eq_erase, n0] at hPS0
            have hPS1 := hPS.pos_fresh1 hf; rw [n1] at hPS1
            obtain ⟨g0, -⟩ := good_of_tight hR hU τ0 _ _ _ _ hPS0 h0 hid0 hc0.le
            obtain ⟨g1, -⟩ := good_of_tight hR hU τ1 _ _ _ _ hPS1 h1 hid1 hc1.le
            unfold Good
            exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, f, hf, hcase, hTe, g0, g1⟩)), Or.inl rfl⟩
          · subst hTr
            have hPS0 := hPS.neg_fresh hTF; rw [e0] at hPS0
            have hPS1 := hPS.pos_fresh3 rfl hTF hk; rw [e1] at hPS1
            obtain ⟨g0, -⟩ := good_of_tight hR hU τ0 _ _ _ _ hPS0 h0 hid0 hc0.le
            obtain ⟨g1, i1⟩ := good_of_tight hR hU τ1 _ _ _ _ hPS1 h1 hid1 hc1.le
            have hne3 : T ∩ act S ≠ ∅ := by rintro h'; rw [h'] at hk; simp at hk
            obtain ⟨hpR, hFe, hPe⟩ := i1.resolve_left hne3
            have hFT : Fr = T ∩ act S := le_antisymm (sdiff_eq_empty_iff_subset.1 hFe) hTF
            rw [hFe, hPe] at g0
            rw [hFe, hPe, ← hFT] at g1
            unfold Good
            refine ⟨Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hpR, rfl, hPe, hFT ▸ hk, hFT.symm, g0, g1⟩))), Or.inl rfl⟩
          · subst hFr hPr
            have ht : TripleIn S Tr := hPS.triple.resolve_left (by rw [hTr]; simp)
            have n0 : negS S {i} = negS S T := by rw [← hTe]; exact e0
            have n1 : posS S {i} = posS S T := by rw [← hTe]; exact e1
            have hPS0 := hPS.neg_triple ht hTr hij hik hjk; rw [n0] at hPS0
            have hPS1 := hPS.pos_triple ht hTr hij hik; rw [n1] at hPS1
            simp only [insert_empty] at hPS0 hPS1 hc0 hc1
            obtain ⟨g0, -⟩ := good_of_tight hR hU τ0 _ _ _ _ hPS0 h0 hid0 hc0.le
            obtain ⟨g1, -⟩ := good_of_tight hR hU τ1 _ _ _ _ hPS1 h1 hid1 hc1.le
            unfold Good
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hpR, rfl, rfl, i, j, k, hTr, hij, hik, hjk, hTe, g0, g1⟩))),
              Or.inr ⟨hpR, rfl, rfl⟩⟩
        · exfalso
          rw [not_nonempty_iff_eq_empty] at h1
          have hS0 := negS_eq_self_of_posS_empty h1
          rw [hS0] at hid0 hc
          have := lemma2_val h τ0 S Fr Pr Tr hPS hid0
          have := cost_nonneg hp0 hp1 τ1 (posS S T)
          unfold LB at hc; linarith
      · exfalso
        rw [not_nonempty_iff_eq_empty] at h0
        have hS1 := posS_eq_self_of_negS_empty h0
        rw [hS1] at hid1 hc
        have := lemma2_val h τ1 S Fr Pr Tr hPS hid1
        have := cost_nonneg hp0 hp1 τ0 (negS S T)
        unfold LB at hc; linarith

/-- **Lemma 2, strictness.** In a state with a positive triple, equality in (15) requires
`p = R` and no fresh items and no pairs. -/
theorem lemma2_strict (hR : Rc ≤ p) (hU : p ≤ Uc) {S : Finset (Word n)} {Fr Pr Tr}
    (hPS : IsPS S Fr Pr Tr) (hne : S.Nonempty) (hTr : Tr ≠ ∅) (τ : Tree n) (hid : Identifies S τ)
    (hnot : ¬ (p = Rc ∧ Fr = ∅ ∧ Pr = ∅)) :
    Phi p t S + Bd p t S Fr Pr Tr < cost p S τ := by
  have hle := lemma2_val h τ S Fr Pr Tr hPS hid
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have := (good_of_tight h hR hU τ S Fr Pr Tr hPS hne hid (by unfold LB; linarith)).2
    rcases this with h1 | h1
    · exact hTr h1
    · exact hnot h1

end

/-- **Theorem 1, classification.** On `[R, U]` a zero-error tree is optimal (costs `P_n`) if and
only if it follows the rules (given Lemma 3). -/
theorem thm1_classification (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc)
    (τ : Tree n) (hid : Identifies (univ : Finset (Word n)) τ) :
    cost p univ τ = Pn p n ↔ Good p τ univ univ ∅ ∅ := by
  obtain ⟨t, M, N, ρ, z, h⟩ := exists_L2Hyp hc hR hU
  have hroot : LB p t (univ : Finset (Word n)) univ ∅ ∅ = Pn p n := root_bound h.p_pos h.p_lt t
  constructor
  · intro he
    exact (good_of_tight h hR hU τ univ univ ∅ ∅ isPS_univ univ_nonempty hid
      (by rw [hroot, he])).1
  · intro hg
    rw [tight_of_good h τ univ univ ∅ ∅ isPS_univ hg, hroot]

/-- **Theorem 1, classification (randomized).** A randomized zero-error procedure is optimal iff
almost every seed gives a tree that follows the rules (given Lemma 3). -/
theorem thm1_classification_randomized (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc)
    {μ : PMF (Tree n)} (hμ : ZeroError μ) :
    expCost p μ = Tstar p n ↔ ∀ τ ∈ μ.support, Good p τ univ univ ∅ ∅ := by
  rw [thm1_randomized hc hR hU hμ]
  exact forall₂_congr fun τ hτ => thm1_classification hc hR hU τ (hμ τ hτ)

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
