import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Fibres

/-!
# Marks and the value `V`

A mark is a singleton or a known-positive pair. A collection of pairwise disjoint marks has
(unnormalized) value `∑ (base · W − penalty · proper-fibre mass)`; `Vu` is the maximum over all
valid collections (the empty collection included).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Singleton and pair marks. -/
inductive Mark (n : ℕ) where
  | single (i : Fin n) : Mark n
  | pair (i j : Fin n) : Mark n
  deriving DecidableEq, Fintype

/-- Coordinates covered by a mark. -/
def Mark.supp : Mark n → Finset (Fin n)
  | .single i => {i}
  | .pair i j => {i, j}

/-- Eligibility: a pair must have distinct members whose OR is known to be one. -/
def Mark.Ok (S : Finset (Word n)) : Mark n → Prop
  | .single _ => True
  | .pair i j => i ≠ j ∧ ∀ x ∈ S, x i = true ∨ x j = true

/-- A valid collection: eligible, pairwise disjoint marks. -/
def Valid (S : Finset (Word n)) (C : Finset (Mark n)) : Prop :=
  (∀ m ∈ C, m.Ok S) ∧ (C : Set (Mark n)).PairwiseDisjoint Mark.supp

/-- Bases and penalty coefficients `(B, D, M, N)`. -/
structure Wts where
  B : ℝ
  D : ℝ
  M : ℝ
  N : ℝ

/-- Unnormalized value of a mark: `B·W − M·e` for singletons, `D·W − N·e` for pairs. -/
noncomputable def val (w : Wts) (p : ℝ) (S : Finset (Word n)) : Mark n → ℝ
  | .single i => w.B * W p S - w.M * eS p S i
  | .pair i j => w.D * W p S - w.N * eP p S i j

/-- Value of a collection. -/
noncomputable def Val (w : Wts) (p : ℝ) (S : Finset (Word n)) (C : Finset (Mark n)) : ℝ :=
  ∑ m ∈ C, val w p S m

lemma valid_empty (S : Finset (Word n)) : Valid S ∅ := ⟨by simp, by simp⟩

/-- Maximal value over valid collections (unnormalized `W · V`). -/
noncomputable def Vu (w : Wts) (p : ℝ) (S : Finset (Word n)) : ℝ := by
  classical
  exact (univ.powerset.filter (Valid S)).sup'
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, valid_empty S⟩⟩ (Val w p S)

lemma Val_le_Vu (w : Wts) (p : ℝ) {S : Finset (Word n)} {C : Finset (Mark n)} (hC : Valid S C) :
    Val w p S C ≤ Vu w p S := by
  classical
  unfold Vu
  exact le_sup' (Val w p S) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hC⟩)

lemma exists_Val_eq_Vu (w : Wts) (p : ℝ) (S : Finset (Word n)) :
    ∃ C, Valid S C ∧ Val w p S C = Vu w p S := by
  classical
  unfold Vu
  obtain ⟨C, hC, h⟩ := exists_mem_eq_sup' (s := univ.powerset.filter (Valid S))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, valid_empty S⟩⟩ (Val w p S)
  exact ⟨C, (mem_filter.1 hC).2, h.symm⟩

lemma Valid.subset_left {S : Finset (Word n)} {C C' : Finset (Mark n)} (h : Valid S C)
    (hC : C' ⊆ C) : Valid S C' :=
  ⟨fun m hm => h.1 m (hC hm), h.2.subset (by exact_mod_cast hC)⟩

lemma Mark.Ok.mono {S S' : Finset (Word n)} (hS : S' ⊆ S) {m : Mark n} (h : m.Ok S) : m.Ok S' := by
  cases m with
  | single i => trivial
  | pair i j => exact ⟨h.1, fun x hx => h.2 x (hS hx)⟩

lemma Valid.mono {S S' : Finset (Word n)} {C : Finset (Mark n)} (h : Valid S C) (hS : S' ⊆ S) :
    Valid S' C := ⟨fun m hm => (h.1 m hm).mono hS, h.2⟩

/-- A mark missed by the test keeps its value in expectation. -/
lemma val_split (w : Wts) (p : ℝ) (S : Finset (Word n)) {T : Finset (Fin n)} {m : Mark n}
    (hm : Disjoint m.supp T) :
    val w p S m = val w p (negS S T) m + val w p (posS S T) m := by
  have hW := W_split p S T
  cases m with
  | single i =>
    have hi : i ∉ T := fun h => Finset.disjoint_left.1 hm (by simp [Mark.supp]) h
    simp only [val]; rw [eS_split p S hi, ← hW]; ring
  | pair i j =>
    have hi : i ∉ T := fun h => Finset.disjoint_left.1 hm (by simp [Mark.supp]) h
    have hj : j ∉ T := fun h => Finset.disjoint_left.1 hm (by simp [Mark.supp]) h
    simp only [val]; rw [eP_split p S hi hj, ← hW]; ring

lemma Val_split (w : Wts) (p : ℝ) (S : Finset (Word n)) {T : Finset (Fin n)} {C : Finset (Mark n)}
    (hC : ∀ m ∈ C, Disjoint m.supp T) :
    Val w p S C = Val w p (negS S T) C + Val w p (posS S T) C := by
  unfold Val; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => val_split w p S (hC m hm)

/-- Hypotheses on the weights used throughout. -/
structure Wts.Good (w : Wts) : Prop where
  B_pos : 0 < w.B
  B_lt_D : w.B < w.D
  B_lt_M : w.B < w.M
  D_lt_N : w.D < w.N

lemma val_le_base {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Word n)) (m : Mark n) : val w p S m ≤ w.D * W p S := by
  have hWn := W_nonneg hp0 hp1 S
  cases m with
  | single i =>
    have := eS_nonneg hp0 hp1 S i
    simp only [val]; nlinarith [hw.B_pos, hw.B_lt_D, hw.B_lt_M]
  | pair i j =>
    have := eP_nonneg hp0 hp1 S i j
    simp only [val]; nlinarith [hw.B_pos, hw.B_lt_D, hw.D_lt_N]

lemma val_single_le {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Word n)) (i : Fin n) : val w p S (.single i) ≤ w.B * W p S := by
  have := eS_nonneg hp0 hp1 S i
  simp only [val]; nlinarith [hw.B_pos, hw.B_lt_M]

/-- At a leaf every mark has a proper fibre, so every value is nonpositive. -/
lemma val_nonpos_of_card_le_one {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Word n)} (hS : S.card ≤ 1) (m : Mark n) : val w p S m ≤ 0 := by
  rcases Finset.card_le_one_iff_subset_singleton.1 hS with ⟨x, hx⟩
  rcases Finset.subset_singleton_iff.1 hx with rfl | rfl
  · cases m <;> simp [val, W_empty, eS, eP]
  · cases m with
    | single i =>
      have he : eS p {x} i = W p {x} := by
        unfold eS; congr 1; ext y
        simp only [mem_filter, mem_singleton, fullS, and_iff_left_iff_imp]
        rintro rfl ⟨h0, h1⟩
        have := congrFun (h0.trans h1.symm) i; simp at this
      simp only [val, he]
      nlinarith [W_nonneg hp0 hp1 {x}, hw.B_lt_M]
    | pair i j =>
      have he : eP p {x} i j = W p {x} := by
        unfold eP; congr 1; ext y
        simp only [mem_filter, mem_singleton, fullP, and_iff_left_iff_imp]
        rintro rfl ⟨h0, h1, _⟩
        have := congrFun (h0.trans h1.symm) j; simp at this
      simp only [val, he]
      nlinarith [W_nonneg hp0 hp1 {x}, hw.D_lt_N]

lemma Val_nonpos_of_card_le_one {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Word n)} (hS : S.card ≤ 1) (C : Finset (Mark n)) : Val w p S C ≤ 0 :=
  Finset.sum_nonpos fun m _ => val_nonpos_of_card_le_one hw hp0 hp1 hS m

/-- Keeping only positive-value marks does not decrease the value. -/
lemma Val_le_Val_pos (w : Wts) (p : ℝ) (S : Finset (Word n)) (C : Finset (Mark n)) :
    Val w p S C ≤ Val w p S (C.filter fun m => 0 < val w p S m) := by
  unfold Val
  rw [← Finset.sum_filter_add_sum_filter_not C (fun m => 0 < val w p S m)]
  have : ∑ m ∈ C.filter (fun m => ¬ 0 < val w p S m), val w p S m ≤ 0 :=
    Finset.sum_nonpos fun m hm => le_of_not_gt (mem_filter.1 hm).2
  linarith

/-- A positive-value singleton mark lies on an active coordinate and has penalty mass `< W`. -/
lemma single_pos_facts {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Word n)} {i : Fin n} (h : 0 < val w p S (.single i)) :
    eS p S i < W p S ∧ i ∈ act S ∧ ∃ x ∈ S, fullS S i x := by
  simp only [val] at h
  have hle := eS_le hp0 hp1 S i
  have he0 := eS_nonneg hp0 hp1 S i
  have hlt : eS p S i < W p S := by
    by_contra hc; push_neg at hc
    have : eS p S i = W p S := le_antisymm hle hc
    rw [this] at h; nlinarith [hw.B_lt_M, W_nonneg hp0 hp1 S]
  have hex : ∃ x ∈ S, fullS S i x := by
    by_contra hc; push_neg at hc
    have : eS p S i = W p S := by
      unfold eS; congr 1; exact Finset.filter_true_of_mem hc
    linarith
  obtain ⟨x, _, hf⟩ := hex
  exact ⟨hlt, mem_act.2 ⟨_, hf.2, by simp⟩, x, by assumption, hf⟩

/-- A positive-value pair mark has both members active and penalty mass `< (D/N) W`. -/
lemma pair_pos_facts {w : Wts} (hw : w.Good) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Word n)} {i j : Fin n} (hij : i ≠ j) (h : 0 < val w p S (.pair i j)) :
    w.N * eP p S i j < w.D * W p S ∧ i ∈ act S ∧ j ∈ act S := by
  simp only [val] at h
  have hle := eP_le hp0 hp1 S i j
  have hlt : eP p S i j < W p S := by
    by_contra hc; push_neg at hc
    have : eP p S i j = W p S := le_antisymm hle hc
    rw [this] at h; nlinarith [hw.D_lt_N, W_nonneg hp0 hp1 S]
  have hex : ∃ x ∈ S, fullP S i j x := by
    by_contra hc; push_neg at hc
    have : eP p S i j = W p S := by
      unfold eP; congr 1; exact Finset.filter_true_of_mem hc
    linarith
  obtain ⟨x, _, h01, h10, _⟩ := hex
  exact ⟨by linarith, mem_act.2 ⟨_, h10, upd2_i hij _ _ _⟩, mem_act.2 ⟨_, h01, upd2_j _ _ _ _ _⟩⟩

/-- Disjoint marks meeting a pool are at most as many as the pool's elements. -/
lemma card_touched_le {C : Finset (Mark n)} (hC : (C : Set (Mark n)).PairwiseDisjoint Mark.supp)
    (T : Finset (Fin n)) :
    (C.filter fun m => ¬ Disjoint m.supp T).card ≤ T.card := by
  classical
  set Ct := C.filter fun m => ¬ Disjoint m.supp T
  have hdisj : (Ct : Set (Mark n)).PairwiseDisjoint fun m => m.supp ∩ T := by
    intro a ha b hb hab
    exact Finset.disjoint_of_subset_left inter_subset_left
      (Finset.disjoint_of_subset_right inter_subset_left
        (hC (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab))
  calc Ct.card = ∑ _m ∈ Ct, 1 := by simp
    _ ≤ ∑ m ∈ Ct, (m.supp ∩ T).card := by
        refine Finset.sum_le_sum fun m hm => ?_
        have := (mem_filter.1 hm).2
        rw [Finset.not_disjoint_iff] at this
        obtain ⟨a, ha, haT⟩ := this
        exact Finset.card_pos.2 ⟨a, mem_inter.2 ⟨ha, haT⟩⟩
    _ = (Ct.biUnion fun m => m.supp ∩ T).card := (card_biUnion hdisj).symm
    _ ≤ T.card := card_le_card (biUnion_subset.2 fun m _ => inter_subset_right)

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
