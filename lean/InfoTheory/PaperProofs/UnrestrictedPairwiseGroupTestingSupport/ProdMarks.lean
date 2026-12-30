import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.ProdState

/-!
# Natural marks of block-product states, and the last transition
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

section
variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} (h : IsPS S Fr Pr Tr)
include h

/-- Positive answer on a triple member `a`: the other two members become fresh. -/
lemma IsPS.pos_triple (ht : TripleIn S Tr) {a b c : Fin n} (hTr : Tr = {a, b, c}) (hab : a ≠ b)
    (hac : a ≠ c) : IsPS (posS S {a}) (insert b (insert c Fr)) Pr ∅ := by
  obtain ⟨-, S', hS', hf, hSS'⟩ := ht
  have haT : a ∈ Tr := by rw [hTr]; simp
  have hbT : b ∈ Tr := by rw [hTr]; simp
  have hcT : c ∈ Tr := by rw [hTr]; simp
  have haP : a ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 h.disjPT hP haT
  have haF : a ∉ Fr := fun hF => Finset.disjoint_left.1 h.disjFT hF haT
  have hfr : ∀ i ∈ Tr, i ≠ a → FreshIn (posS S {a}) i := by
    intro i hi hia x hx
    obtain ⟨hxS, l, hl, hxl⟩ := mem_posS.1 hx
    rw [mem_singleton] at hl; subst hl
    rw [hSS'] at hxS
    have hxS' := posS_subset S' Tr hxS
    have key : ∀ v : Bool, Function.update x i v ∈ S' → Function.update x i v ∈ posS S {l} := by
      intro v hv
      have hl1 : Function.update x i v l = true := by rw [Function.update_of_ne hia.symm]; exact hxl
      refine mem_posS.2 ⟨?_, l, mem_singleton_self l, hl1⟩
      rw [hSS']; exact mem_posS.2 ⟨hv, l, haT, hl1⟩
    exact ⟨key false (hf i hi x hxS').1, key true (hf i hi x hxS').2⟩
  refine ⟨closed_posS h.closed _, ?_,
    h.pairs_filter _ subset_rfl fun i hi =>
      indep_pos (by simp only [mem_singleton]; rintro rfl; exact haP hi),
    Or.inl rfl, h.disjP, ?_, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    fun i hi => ?_⟩
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hfr i hbT (Ne.symm hab)
    rcases mem_insert.1 hi with rfl | hi
    · exact hfr i hcT (Ne.symm hac)
    · exact (h.fresh i hi).filter _ (indep_pos (by
        simp only [mem_singleton]; rintro rfl; exact haF hi))
  · refine Finset.disjoint_insert_left.2 ⟨fun hP => Finset.disjoint_left.1 h.disjPT hP hbT,
      Finset.disjoint_insert_left.2 ⟨fun hP => Finset.disjoint_left.1 h.disjPT hP hcT, h.disjFP⟩⟩
  · rcases h.cover i (act_mono (posS_subset S _) hi) with h1 | h1 | h1 | h1
    · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem h1))
    · exact Or.inr (Or.inl h1)
    · rw [hTr] at h1
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · refine Or.inr (Or.inr (Or.inr fun y hy => ?_))
        obtain ⟨_, l, hl, hyl⟩ := mem_posS.1 hy
        rw [mem_singleton] at hl; subst hl; exact hyl
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
    · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (posS_subset S _ hy)))

end

/-! ### Natural marks -/

/-- Singleton marks on `A` and pair marks on `Q`. -/
def natM (A : Finset (Fin n)) (Q : Finset (Fin n × Fin n)) : Finset (Mark n) :=
  A.image Mark.single ∪ Q.image fun e => Mark.pair e.1 e.2

lemma natM_union (A A' : Finset (Fin n)) (Q Q' : Finset (Fin n × Fin n)) :
    natM (A ∪ A') (Q ∪ Q') = natM A Q ∪ natM A' Q' := by
  unfold natM; rw [image_union, image_union]
  ext m; simp only [mem_union]; tauto

lemma mem_natM {A : Finset (Fin n)} {Q : Finset (Fin n × Fin n)} {m : Mark n} :
    m ∈ natM A Q ↔ (∃ i ∈ A, m = .single i) ∨ (∃ e ∈ Q, m = .pair e.1 e.2) := by
  unfold natM; simp only [mem_union, mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

section
variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} (h : IsPS S Fr Pr Tr)
include h

lemma IsPS.natM_valid {A : Finset (Fin n)} {Q : Finset (Fin n × Fin n)} (hA : A ⊆ Fr)
    (hQ : Q ⊆ Pr) : Valid S (natM A Q) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' hne => ?_⟩
  · rcases mem_natM.1 hm with ⟨i, _, rfl⟩ | ⟨e, he, rfl⟩
    · trivial
    · exact ⟨(h.pairs e (hQ he)).1, (h.pairs e (hQ he)).2.1⟩
  · rcases mem_natM.1 hm with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩ <;>
      rcases mem_natM.1 hm' with ⟨i', hi', rfl⟩ | ⟨e', he', rfl⟩
    · simp only [Function.onFun, Mark.supp, Finset.disjoint_singleton]
      exact fun e => hne (by rw [e])
    · simp only [Function.onFun, Mark.supp]
      rw [Finset.disjoint_singleton_left]
      intro hmem
      have : i ∈ mem2 Pr := by
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact left_mem2 (hQ he')
        · exact right_mem2 (hQ he')
      exact Finset.disjoint_left.1 h.disjFP (hA hi) this
    · simp only [Function.onFun, Mark.supp]
      rw [Finset.disjoint_singleton_right]
      intro hmem
      have : i' ∈ mem2 Pr := by
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact left_mem2 (hQ he)
        · exact right_mem2 (hQ he)
      exact Finset.disjoint_left.1 h.disjFP (hA hi') this
    · have hee : e ≠ e' := fun hee => hne (by rw [hee])
      exact h.disjP (hQ he) (hQ he') hee

lemma IsPS.Val_natM (w : Wts) (p : ℝ) {A : Finset (Fin n)} {Q : Finset (Fin n × Fin n)}
    (hA : A ⊆ Fr) (hQ : Q ⊆ Pr) :
    Val w p S (natM A Q) = (A.card * w.B + Q.card * w.D) * W p S := by
  unfold Val natM
  rw [sum_union (by
    rw [Finset.disjoint_left]; intro m h1 h2
    obtain ⟨i, _, rfl⟩ := mem_image.1 h1
    obtain ⟨e, _, he⟩ := mem_image.1 h2
    cases he)]
  rw [sum_image (fun i _ j _ hij => Mark.single.inj hij),
    sum_image (fun e _ e' _ hee => by
      have := Mark.pair.inj hee; exact Prod.ext this.1 this.2)]
  have h1 : ∀ i ∈ A, val w p S (.single i) = w.B * W p S := by
    intro i hi; simp only [val]; rw [eS_eq_zero_of_fresh (h.fresh i (hA hi))]; ring
  have h2 : ∀ e ∈ Q, val w p S (.pair e.1 e.2) = w.D * W p S := by
    intro e he; simp only [val]; rw [eP_eq_zero_of_pair (h.pairs e (hQ he))]; ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
