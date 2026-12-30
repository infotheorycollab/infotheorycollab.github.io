import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.PairClasses

/-!
# Fibre classes for a test on two coordinates outside marked pairs

Classes of the fibre of `{i,j}`: full (`F`), the three nonzero words (`σ`), and those forcing at
least one coordinate (`η`). Then `y W = q² F`, the new pair mark has penalty mass `η` on the
positive branch, and the two singleton penalties sum to at least `2uσ + η`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ} {p : ℝ} {S : Finset (Word n)} {i j : Fin n}

lemma update_i_eq_upd2 (hij : i ≠ j) (x : Word n) (a : Bool) :
    Function.update x i a = upd2 x i j a (x j) := by
  unfold upd2
  have : Function.update x i a j = x j := Function.update_of_ne hij.symm _ _
  rw [← this, Function.update_eq_self]

lemma update_j_eq_upd2 (x : Word n) (b : Bool) :
    Function.update x j b = upd2 x i j (x i) b := by
  unfold upd2; rw [Function.update_eq_self]

lemma two_masses (hp0 : 0 < p) (hp1 : p < 1) (hS : Closed S) (hij : i ≠ j)
    (hi : i ∈ act S) (hj : j ∈ act S) :
    ∃ F σ η : ℝ, 0 ≤ F ∧ 0 ≤ σ ∧ 0 ≤ η ∧
      W p S = F + σ + η ∧
      W p (negS S {i, j}) = (1 - p) ^ 2 * F ∧
      eP p (posS S {i, j}) i j = η ∧
      2 * uu p * σ + η ≤ eS p S i + eS p S j := by
  have hq : 0 < 1 - p := by linarith
  have h0 := fun x => W_nonneg (n := n) hp0.le hp1.le x
  set F := W p (S.filter fun x => m00 S i j x)
  set σ := W p (S.filter fun x => ¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x))
  set η := W p (S.filter fun x => ¬ m00 S i j x ∧ ¬ (m01 S i j x ∧ m10 S i j x))
  have r00_01 : ∀ x ∈ S, m00 S i j x → m01 S i j x := fun x _ h => raise_j hS hij hj false h
  have r00_10 : ∀ x ∈ S, m00 S i j x → m10 S i j x := fun x _ h => raise_i hS hij hi false h
  have r00_11 : ∀ x ∈ S, m00 S i j x → m11 S i j x :=
    fun x hx h => raise_i hS hij hi true (r00_01 x hx h)
  have hW : W p S = F + σ + η := by
    have h1 := W_filter_add p S (m00 S i j)
    have h2 := W_filter_split p S (fun x => ¬ m00 S i j x) (fun x => m01 S i j x ∧ m10 S i j x)
    simp only [F, σ, η]; linarith
  have hidx : ∀ a b, IndepOf2 (fun x => upd2 x i j a b ∈ S) i j := fun a b => m_indep hij a b
  have hΦF : IndepOf2 (m00 S i j) i j := hidx false false
  refine ⟨F, σ, η, h0 _, h0 _, h0 _, hW, ?_, ?_, ?_⟩
  · -- negative mass `q² F`
    rw [negS_pair]
    have e0 : W p (S.filter fun x => x i = false ∧ x j = false)
        = W p (S.filter fun x => m00 S i j x ∧ x i = false ∧ x j = false) :=
      W_congr_filter p S fun x hx => ⟨fun h => ⟨pat_mem hij hx h.1 h.2, h⟩, fun h => h.2⟩
    have hF4 := W_four p S (m00 S i j) i j
    have ra := W_patch_ratio p hij S (m00 S i j) hΦF false false false true
      (fun x hx h => r00_01 x hx h) (fun x _ h => h)
    have rb := W_patch_ratio p hij S (m00 S i j) hΦF false false true false
      (fun x hx h => r00_10 x hx h) (fun x _ h => h)
    have rc := W_patch_ratio p hij S (m00 S i j) hΦF false false true true
      (fun x hx h => r00_11 x hx h) (fun x _ h => h)
    simp only [bf, if_true, if_false, Bool.false_eq_true] at ra rb rc
    rw [e0]
    simp only [F]
    have hqq : 0 < (1 - p) * (1 - p) := mul_pos hq hq
    -- clear denominators: multiply the target by `q²`
    set a00 := W p (S.filter fun x => m00 S i j x ∧ x i = false ∧ x j = false)
    set a01 := W p (S.filter fun x => m00 S i j x ∧ x i = false ∧ x j = true)
    set a10 := W p (S.filter fun x => m00 S i j x ∧ x i = true ∧ x j = false)
    set a11 := W p (S.filter fun x => m00 S i j x ∧ x i = true ∧ x j = true)
    rw [hF4]
    linear_combination ra + rb + rc
  · -- the new pair's penalty on the positive branch
    unfold eP
    rw [posS_pair]
    have e1 : (S.filter fun x => x i = true ∨ x j = true).filter
        (fun x => ¬ fullP (S.filter fun x => x i = true ∨ x j = true) i j x)
        = S.filter fun x => ¬ m00 S i j x ∧ ¬ (m01 S i j x ∧ m10 S i j x) := by
      ext x
      rw [mem_filter, mem_filter, mem_filter]
      unfold fullP m00 m01 m10
      constructor
      · rintro ⟨⟨hx, hxij⟩, hf⟩
        refine ⟨hx, fun h00 => ?_, fun h => hf ⟨mem_filter.2 ⟨h.1, ?_⟩, mem_filter.2 ⟨h.2, ?_⟩,
          mem_filter.2 ⟨raise_i hS hij hi true h.1, ?_⟩⟩⟩
        · exact hf ⟨mem_filter.2 ⟨raise_j hS hij hj false h00, by simp⟩,
            mem_filter.2 ⟨raise_i hS hij hi false h00, by simp [upd2_i hij]⟩,
            mem_filter.2 ⟨raise_i hS hij hi true (raise_j hS hij hj false h00), by simp⟩⟩
        · simp
        · simp [upd2_i hij]
        · simp
      · rintro ⟨hx, h00, h⟩
        refine ⟨⟨hx, ?_⟩, fun hf => h ⟨(mem_filter.1 hf.1).1, (mem_filter.1 hf.2.1).1⟩⟩
        by_contra hc; push_neg at hc
        simp only [ne_eq, Bool.not_eq_true] at hc
        exact h00 (pat_mem hij hx hc.1 hc.2)
    rw [e1]
  · -- the old singleton penalties
    unfold eS
    have hsub : W p (S.filter fun x => ¬ fullS S i x ∨ ¬ fullS S j x)
        ≤ W p (S.filter fun x => ¬ fullS S i x) + W p (S.filter fun x => ¬ fullS S j x) := by
      rw [filter_or]
      have h := Finset.sum_union_inter (s₁ := S.filter fun x => ¬ fullS S i x)
        (s₂ := S.filter fun x => ¬ fullS S j x) (f := wt p)
      have h' := W_nonneg hp0.le hp1.le ((S.filter fun x => ¬ fullS S i x) ∩
        (S.filter fun x => ¬ fullS S j x))
      unfold W at h' ⊢; linarith
    refine le_trans ?_ hsub
    -- the three disjoint pieces
    set s10 := S.filter fun x => (¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) ∧ x i = true ∧ x j = false
    set s01 := S.filter fun x => (¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) ∧ x i = false ∧ x j = true
    set sη := S.filter fun x => ¬ m00 S i j x ∧ ¬ (m01 S i j x ∧ m10 S i j x)
    have hpieces : W p s10 + W p s01 + W p sη
        ≤ W p (S.filter fun x => ¬ fullS S i x ∨ ¬ fullS S j x) := by
      have d1 : Disjoint s10 s01 := by
        rw [Finset.disjoint_left]; intro x hx hx'
        have a1 := (mem_filter.1 hx).2.2.1; have a2 := (mem_filter.1 hx').2.2.1
        rw [a1] at a2; exact absurd a2 (by simp)
      have d2 : Disjoint (s10 ∪ s01) sη := by
        rw [Finset.disjoint_left]; intro x hx hx'
        have hη := (mem_filter.1 hx').2.2
        rcases mem_union.1 hx with hx | hx
        · exact hη (mem_filter.1 hx).2.1.2
        · exact hη (mem_filter.1 hx).2.1.2
      rw [← W_union d1, ← W_union d2]
      refine W_mono hp0.le hp1.le ?_
      intro x hx
      rw [mem_filter]
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨hx, ⟨h00, _⟩, hxi, hxj⟩ := mem_filter.1 hx
          refine ⟨hx, Or.inl fun hf => h00 ?_⟩
          have := hf.1; rw [update_i_eq_upd2 hij, hxj] at this; exact this
        · obtain ⟨hx, ⟨h00, _⟩, hxi, hxj⟩ := mem_filter.1 hx
          refine ⟨hx, Or.inr fun hf => h00 ?_⟩
          have := hf.1; rw [update_j_eq_upd2 (i := i), hxi] at this; exact this
      · obtain ⟨hx, h00, hη⟩ := mem_filter.1 hx
        refine ⟨hx, ?_⟩
        by_contra hc; push_neg at hc
        obtain ⟨hfi, hfj⟩ := hc
        have hxj : x j = true := by
          by_contra hxj; simp only [Bool.not_eq_true] at hxj
          have := hfi.1; rw [update_i_eq_upd2 hij, hxj] at this; exact h00 this
        have hxi : x i = true := by
          by_contra hxi; simp only [Bool.not_eq_true] at hxi
          have := hfj.1; rw [update_j_eq_upd2 (i := i), hxi] at this; exact h00 this
        refine hη ⟨?_, ?_⟩
        · have := hfi.1; rw [update_i_eq_upd2 hij, hxj] at this; exact this
        · have := hfj.1; rw [update_j_eq_upd2 (i := i), hxi] at this; exact this
    refine le_trans ?_ hpieces
    -- `σ10 = σ01 = u σ`
    have hΦσ : IndepOf2 (fun x => ¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) i j := by
      intro x a b; simp only [m00, m01, m10, upd2_upd2 hij]
    have rs1 := W_patch_ratio p hij S (fun x => ¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) hΦσ
      false true true false (fun x _ h => h.2.2) (fun x _ h => h.2.1)
    have rs2 := W_patch_ratio p hij S (fun x => ¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) hΦσ
      false true true true (fun x _ h => raise_i hS hij hi true h.2.1) (fun x _ h => h.2.1)
    have hσ4 := W_four p S (fun x => ¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) i j
    have hσ00 : W p (S.filter fun x => (¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) ∧
        x i = false ∧ x j = false) = 0 := by
      rw [show (S.filter fun x => (¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) ∧
        x i = false ∧ x j = false) = ∅ from ?_, W_empty]
      ext x; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hm hxi hxj; exact hm.1 (pat_mem hij hx hxi hxj)
    rw [hσ00] at hσ4
    simp only [bf, if_true, if_false, Bool.false_eq_true] at rs1 rs2
    have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
    set c01 := W p s01
    set c10 := W p s10
    set c11 := W p (S.filter fun x => (¬ m00 S i j x ∧ (m01 S i j x ∧ m10 S i j x)) ∧
      x i = true ∧ x j = true)
    have e1 : c01 = c10 := by nlinarith [rs1]
    have e2 : c01 * p = c11 * (1 - p) := by
      have := rs2; field_simp at this ⊢; nlinarith [this]
    have hσ' : σ = c01 + c10 + c11 := by simp only [σ]; linarith [hσ4]
    have hu : uu p * σ = c01 := by
      unfold uu
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith), hσ']
      linear_combination (1 - p) * e1.symm - e2
    have : W p sη = η := rfl
    nlinarith [hu, e1]

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
