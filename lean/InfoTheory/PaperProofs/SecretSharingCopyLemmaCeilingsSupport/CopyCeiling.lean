import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.Core

/-!
# Theorem 1: Changing-Spine Multi-Page Copy-Lemma Ceiling

This module proves Theorem 1 (`copy_lemma_ceiling`) and its binary specialization
(`binary_copy_ceiling`, Eq. (6)) of the manuscript, while exposing the parameterized
state `CopyState` and rescaled evaluation `CopyState.eval b D l` for Theorem 2.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

/-! ### 1. Exact Parameter Recurrences -/

/-- `D(m₁, ..., mₖ) = ∏_{j=1}^k (2 m_j - 1)`. -/
def DParam (ms : List ℕ) : ℕ :=
  (ms.map (fun m => 2 * m - 1)).prod

/-- `M(m₁, ..., mₖ) = ∏_{j=1}^k m_j`. -/
def MParam (ms : List ℕ) : ℕ :=
  ms.prod

/-- Extra-singleton budget `l = D - M`. -/
def lParam (ms : List ℕ) : ℕ :=
  DParam ms - MParam ms

/-- Ceiling share value `S(n; m₁, ..., mₖ) = n D + (n - 1)(D - M)`. -/
def copyCeilingShare (n : ℕ) (ms : List ℕ) : ℕ :=
  n * DParam ms + (n - 1) * lParam ms

lemma MParam_pos {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) : 1 ≤ MParam ms := by
  induction ms with
  | nil => simp [MParam]
  | cons m rest ih =>
    simp only [MParam, List.prod_cons]
    have hm : 2 ≤ m := hms m (by simp)
    have hr : 1 ≤ rest.prod := ih (fun x hx => hms x (by simp [hx]))
    exact Nat.mul_le_mul (by omega : 1 ≤ m) hr

lemma MParam_le_DParam {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) : MParam ms ≤ DParam ms := by
  induction ms with
  | nil => simp [MParam, DParam]
  | cons m rest ih =>
    simp only [MParam, DParam, List.map_cons, List.prod_cons]
    have hm : 2 ≤ m := hms m (by simp)
    have hr : MParam rest ≤ DParam rest := ih (fun x hx => hms x (by simp [hx]))
    exact Nat.mul_le_mul (by omega) hr

lemma DParam_pos {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) : 1 ≤ DParam ms :=
  (MParam_pos hms).trans (MParam_le_DParam hms)

/-- Exact recurrence Eq. (7a): `l_a = (m - 1) e + m l_e`. -/
lemma rec_split {m : ℕ} {ms : List ℕ} (hm : 2 ≤ m) (hms : ∀ x ∈ ms, 2 ≤ x) :
    lParam (m :: ms) = (m - 1) * DParam ms + m * lParam ms := by
  have hle : MParam ms ≤ DParam ms := MParam_le_DParam hms
  unfold lParam DParam MParam at hle ⊢
  simp only [List.map_cons, List.prod_cons]
  have hle' : m * ms.prod ≤ (2 * m - 1) * (ms.map (fun x => 2 * x - 1)).prod :=
    Nat.mul_le_mul (by omega) hle
  zify [hle, hle', (by omega : 1 ≤ m), (by omega : 1 ≤ 2 * m)]
  ring

/-- Exact recurrence Eq. (7b): `(2 m - 1) l_e ≤ l_a`. -/
lemma rec_inside {m : ℕ} {ms : List ℕ} (hm : 2 ≤ m) (hms : ∀ x ∈ ms, 2 ≤ x) :
    (2 * m - 1) * lParam ms ≤ lParam (m :: ms) := by
  have hsplit := rec_split hm hms
  have hle2 : lParam ms ≤ DParam ms := Nat.sub_le _ _
  have : (2 * m - 1) * lParam ms = (m - 1) * lParam ms + m * lParam ms := by
    zify [(by omega : 1 ≤ m), (by omega : 1 ≤ 2 * m)]; ring
  rw [hsplit, this]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (m - 1) hle2) _

/-- Exact recurrence Eq. (7c): `l_e ≤ l_a`. -/
lemma rec_outside {m : ℕ} {ms : List ℕ} (hm : 2 ≤ m) (hms : ∀ x ∈ ms, 2 ≤ x) :
    lParam ms ≤ lParam (m :: ms) := by
  have h1 := rec_inside hm hms
  have h2 : 1 ≤ 2 * m - 1 := by omega
  calc lParam ms = 1 * lParam ms := (Nat.one_mul _).symm
    _ ≤ (2 * m - 1) * lParam ms := Nat.mul_le_mul_right _ h2
    _ ≤ lParam (m :: ms) := h1

/-- Closed-form equivalence `S(n; m₁, ..., mₖ) = (2D - M) n - (D - M)` for `n ≥ 1`. -/
lemma copyCeilingShare_eq {n : ℕ} (hn : 1 ≤ n) {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) :
    (copyCeilingShare n ms : ℝ) =
      (2 * (DParam ms : ℝ) - (MParam ms : ℝ)) * (n : ℝ) -
        ((DParam ms : ℝ) - (MParam ms : ℝ)) := by
  unfold copyCeilingShare lParam
  have hle := MParam_le_DParam hms
  push_cast [Nat.cast_sub hle, Nat.cast_sub hn]
  ring

lemma DParam_binary (k : ℕ) : DParam (List.replicate k 2) = 3 ^ k := by
  induction k with
  | zero => simp [DParam]
  | succ k ih =>
    unfold DParam at ih ⊢
    simp [List.replicate_succ, pow_succ', ih]

lemma MParam_binary (k : ℕ) : MParam (List.replicate k 2) = 2 ^ k := by
  induction k with
  | zero => simp [MParam]
  | succ k ih =>
    unfold MParam at ih ⊢
    simp [List.replicate_succ, pow_succ', ih]

/-- Binary specialization Eq. (6): `S_bin(k, n) = (2 · 3^k - 2^k) n - (3^k - 2^k)`. -/
lemma binary_copy_ceiling_formula {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (copyCeilingShare n (List.replicate k 2) : ℝ) =
      (2 * (3 : ℝ) ^ k - (2 : ℝ) ^ k) * (n : ℝ) - ((3 : ℝ) ^ k - (2 : ℝ) ^ k) := by
  have hms : ∀ m ∈ List.replicate k 2, 2 ≤ m := by
    intro m hm; simp only [List.mem_replicate] at hm; omega
  rw [copyCeilingShare_eq hn hms, DParam_binary, MParam_binary]
  push_cast
  rfl

/-! ### 2. Structural State (Invariants I1–I3) -/

/-- A leaf `ℓ ∈ L_j` carrying participant set `P_ℓ`, dealer `d_ℓ`, and monotone indicator `v_ℓ`. -/
structure CopyLeaf (V : Type*) [DecidableEq V] where
  partSet : Finset V
  dealer : V
  v : Finset V → ℕ
  v_empty : v ∅ = 0
  v_partSet : v partSet = 1
  v_mono : ∀ ⦃A B : Finset V⦄, A ⊆ B → v A ≤ v B
  v_le_one : ∀ A : Finset V, v A ≤ 1
  v_inter : ∀ A : Finset V, v (A ∩ partSet) = v A

/-- A dealer class `c ∈ C_j` with monotone flag `q_c(X)`. -/
structure DealerClass (V : Type*) [DecidableEq V] where
  leaves : List (CopyLeaf V)
  nonempty : leaves ≠ []

/-- The monotone `{0, 1}`-valued class flag `q_c(X)`. -/
noncomputable def DealerClass.q {V : Type*} [DecidableEq V]
    (c : DealerClass V) (X : Finset V) : ℕ :=
  by classical exact if ∃ ℓ ∈ c.leaves, ℓ.dealer ∈ X ∨ ℓ.v X = 1 then 1 else 0

lemma DealerClass.q_eq_one_iff {V : Type*} [DecidableEq V] (c : DealerClass V) (X : Finset V) :
    c.q X = 1 ↔ ∃ ℓ ∈ c.leaves, ℓ.dealer ∈ X ∨ ℓ.v X = 1 := by
  unfold DealerClass.q
  split_ifs with h <;> simp [h]

lemma DealerClass.q_eq_zero_iff {V : Type*} [DecidableEq V] (c : DealerClass V) (X : Finset V) :
    c.q X = 0 ↔ ¬ ∃ ℓ ∈ c.leaves, ℓ.dealer ∈ X ∨ ℓ.v X = 1 := by
  unfold DealerClass.q
  split_ifs with h <;> simp [h]

lemma DealerClass.q_empty {V : Type*} [DecidableEq V] (c : DealerClass V) :
    c.q ∅ = 0 := by
  rw [DealerClass.q_eq_zero_iff]
  rintro ⟨ℓ, _, h1 | h2⟩
  · exact Finset.notMem_empty _ h1
  · rw [ℓ.v_empty] at h2; omega

lemma DealerClass.q_univ {V : Type*} [Fintype V] [DecidableEq V] (c : DealerClass V) :
    c.q Finset.univ = 1 := by
  rw [DealerClass.q_eq_one_iff]
  obtain ⟨ℓ, hℓ⟩ := List.exists_mem_of_ne_nil c.leaves c.nonempty
  exact ⟨ℓ, hℓ, Or.inl (Finset.mem_univ _)⟩

lemma DealerClass.q_mono {V : Type*} [DecidableEq V] (c : DealerClass V)
    {A B : Finset V} (hAB : A ⊆ B) : c.q A ≤ c.q B := by
  classical
  unfold DealerClass.q
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso; apply hB
    rcases hA with ⟨ℓ, hℓ, hd | hv⟩
    · exact ⟨ℓ, hℓ, Or.inl (hAB hd)⟩
    · have := ℓ.v_mono hAB
      have := ℓ.v_le_one B
      exact ⟨ℓ, hℓ, Or.inr (by omega)⟩
  · exact Nat.zero_le 1
  · exact le_rfl

/-- An undesignated signed predicate `α` with sign `σ ∈ {-1, +1}` and support `U_α`. -/
structure SignedPred (V : Type*) [DecidableEq V] where
  sign : ℤ
  sign_valid : sign = -1 ∨ sign = 1
  support : Finset V
  v : Finset V → ℕ
  v_empty : v ∅ = 0
  v_mono : ∀ ⦃A B : Finset V⦄, A ⊆ B → v A ≤ v B
  v_le_one : ∀ A : Finset V, v A ≤ 1
  v_inter : ∀ A : Finset V, v (A ∩ support) = v A

/-- Reserved coordinate budget `B_{D, l}(U, X)` of Eq. (8). -/
def predBudget {V : Type*} [DecidableEq V] (D l : ℕ) (U X : Finset V) : ℝ :=
  (D : ℝ) * (∑ u ∈ U, hittingCoord {u} X) +
  ∑ e ∈ U.powersetCard 2,
    ((D : ℝ) * hittingCoord e X + (l : ℝ) * (∑ u ∈ e, hittingCoord {u} X))

lemma predBudget_eq_csirmaz_add {V : Type*} [DecidableEq V] (D l : ℕ) (U X : Finset V) :
    predBudget D l U X =
      (D : ℝ) * (csirmazProfile U X : ℝ) +
      (l : ℝ) * (∑ e ∈ U.powersetCard 2, ∑ u ∈ e, hittingCoord {u} X) := by
  unfold predBudget
  rw [csirmazProfile_eq_singletons_add_pairs, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Evaluation of leftover hitting coordinates `B^left(X)`. -/
def leftoverEval {V : Type*} [DecidableEq V] (L : List (ℕ × Finset V)) (X : Finset V) : ℝ :=
  (L.map fun p => (p.1 : ℝ) * hittingCoord p.2 X).sum

lemma leftoverEval_append {V : Type*} [DecidableEq V] (L₁ L₂ : List (ℕ × Finset V)) (X : Finset V) :
    leftoverEval (L₁ ++ L₂) X = leftoverEval L₁ X + leftoverEval L₂ X := by
  simp [leftoverEval]

lemma leftoverEval_flatMap {V α : Type*} [DecidableEq V]
    (L : List α) (f : α → List (ℕ × Finset V)) (X : Finset V) :
    leftoverEval (L.flatMap f) X = (L.map fun a => leftoverEval (f a) X).sum := by
  induction L with
  | nil => simp [leftoverEval]
  | cons a rest ih => simp [leftoverEval_append, ih]

lemma isPolymatroid_leftoverEval {V : Type*} [DecidableEq V] (L : List (ℕ × Finset V)) :
    IsPolymatroid (leftoverEval L) := by
  induction L with
  | nil =>
    refine ⟨by simp [leftoverEval], fun _ _ _ => by simp [leftoverEval],
      fun _ _ => by simp [leftoverEval]⟩
  | cons p rest ih =>
    have h1 : IsPolymatroid (fun X => (p.1 : ℝ) * hittingCoord p.2 X) :=
      (isPolymatroid_hittingCoord p.2).smul (Nat.cast_nonneg p.1)
    have h2 := h1.add ih
    convert h2 using 1
    funext X; simp [leftoverEval]

/-- Full combinatorial state at stage `j`. -/
structure CopyState (V : Type*) [DecidableEq V] where
  classes : List (DealerClass V)
  undesig : List (SignedPred V)
  leftover : List (ℕ × Finset V)

/-- Base coordinate sum `B_j(X)`. -/
def CopyState.B_eval {V : Type*} [DecidableEq V] (D l : ℕ) (st : CopyState V) (X : Finset V) : ℝ :=
  leftoverEval st.leftover X +
  (st.classes.map fun c => (c.leaves.map fun ℓ => predBudget D l ℓ.partSet X).sum).sum +
  (st.undesig.map fun α => predBudget D l α.support X).sum

/-- Signed predicate sum `F_j(X)` (designated negative predicates from leaves + undesignated). -/
def CopyState.F_eval {V : Type*} [DecidableEq V] (st : CopyState V) (X : Finset V) : ℝ :=
  -(st.classes.map fun c => (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum).sum +
  (st.undesig.map fun α => (α.sign : ℝ) * (α.v X : ℝ)).sum

/-- Dealer-class flag sum `∑_{c ∈ C_j} q_c(X)`. -/
noncomputable def CopyState.Q_eval {V : Type*} [DecidableEq V] (st : CopyState V) (X : Finset V) : ℝ :=
  (st.classes.map fun c => (c.q X : ℝ)).sum

/-- Total evaluation `h_j^{(b)}(X) = b · B_j(X) + F_j(X) + ∑_c q_c(X)` (with `b = 1` for Thm 1,
    `b = b_r` for Thm 2). -/
noncomputable def CopyState.eval {V : Type*} [DecidableEq V]
    (b D l : ℕ) (st : CopyState V) (X : Finset V) : ℝ :=
  (b : ℝ) * st.B_eval D l X + st.F_eval X + st.Q_eval X

/-! ### 3. Polymatroid Verification (Part 4 of Theorem 1 Proof) -/

/-- `g_U(X) + σ v(X)` is a polymatroid for any monotone `{0,1}` predicate `v` on `U` with `v(∅) = 0`. -/
lemma isPolymatroid_csirmaz_add_signed {V : Type*} [DecidableEq V]
    (U : Finset V) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (v : Finset V → ℕ) (hv0 : v ∅ = 0)
    (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B) (hv1 : ∀ A, v A ≤ 1)
    (hvU : ∀ A, v (A ∩ U) = v A) :
    IsPolymatroid (fun X => (csirmazProfile U X : ℝ) + (σ : ℝ) * (v X : ℝ)) where
  empty_eq_zero := by simp [csirmazProfile_empty, hv0]
  mono A B hAB := by
    have h1 := csirmazProfile_marginal_ge U hAB
    have hle := csirmazProfile_mono U hAB
    by_cases hEq : A ∩ U = B ∩ U
    · have hvEq : v A = v B := by rw [← hvU A, ← hvU B, hEq]
      have hgEq : csirmazProfile U A = csirmazProfile U B := by
        simp [csirmazProfile, hEq]
      rw [hvEq, hgEq]
    · have hne : ((B ∩ U) \ (A ∩ U)).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hEq (Finset.Subset.antisymm (Finset.inter_subset_inter_right hAB) hsub)
      have hcard : 1 ≤ ((B ∩ U) \ (A ∩ U)).card := Finset.one_le_card.mpr hne
      have hdiff : 1 ≤ csirmazProfile U B - csirmazProfile U A := hcard.trans h1
      have hdiffR : (csirmazProfile U A : ℝ) + 1 ≤ (csirmazProfile U B : ℝ) := by
        exact_mod_cast (by omega : csirmazProfile U A + 1 ≤ csirmazProfile U B)
      have hvA := hv1 A; have hvB := hv1 B; have hvAB := hvmono hAB
      rcases hσ with rfl | rfl
      · push_cast
        have : (v B : ℝ) ≤ (v A : ℝ) + 1 := by exact_mod_cast (by omega : v B ≤ v A + 1)
        linarith
      · push_cast
        have : (v A : ℝ) ≤ (v B : ℝ) := Nat.cast_le.mpr hvAB
        linarith
  submod A B := by
    have hdef := csirmazProfile_defect_int U A B
    have hdefR : (csirmazProfile U A : ℝ) + (csirmazProfile U B : ℝ) -
        (csirmazProfile U (A ∪ B) : ℝ) - (csirmazProfile U (A ∩ B) : ℝ) =
        (((A ∩ U) \ (B ∩ U)).card : ℝ) * (((B ∩ U) \ (A ∩ U)).card : ℝ) := by
      exact_mod_cast hdef
    by_cases h1 : A ∩ U ⊆ B ∩ U
    · have hUeq : (A ∪ B) ∩ U = B ∩ U := by
        rw [Finset.union_inter_distrib_right, Finset.union_eq_right.mpr h1]
      have hIeq : (A ∩ B) ∩ U = A ∩ U := by
        have : (A ∩ B) ∩ U = (A ∩ U) ∩ (B ∩ U) := by ext x; simp only [Finset.mem_inter]; tauto
        rw [this, Finset.inter_eq_left.mpr h1]
      have hvU_eq : v (A ∪ B) = v B := by rw [← hvU (A ∪ B), hUeq, hvU]
      have hvI_eq : v (A ∩ B) = v A := by rw [← hvU (A ∩ B), hIeq, hvU]
      have hcard0 : ((A ∩ U) \ (B ∩ U)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h1
      rw [hcard0] at hdefR
      simp only [Nat.cast_zero, zero_mul] at hdefR
      rw [hvU_eq, hvI_eq]
      linarith
    · by_cases h2 : B ∩ U ⊆ A ∩ U
      · have hUeq : (A ∪ B) ∩ U = A ∩ U := by
          rw [Finset.union_inter_distrib_right, Finset.union_eq_left.mpr h2]
        have hIeq : (A ∩ B) ∩ U = B ∩ U := by
          have : (A ∩ B) ∩ U = (A ∩ U) ∩ (B ∩ U) := by ext x; simp only [Finset.mem_inter]; tauto
          rw [this, Finset.inter_eq_right.mpr h2]
        have hvU_eq : v (A ∪ B) = v A := by rw [← hvU (A ∪ B), hUeq, hvU]
        have hvI_eq : v (A ∩ B) = v B := by rw [← hvU (A ∩ B), hIeq, hvU]
        have hcard0 : ((B ∩ U) \ (A ∩ U)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h2
        rw [hcard0] at hdefR
        simp only [Nat.cast_zero, mul_zero] at hdefR
        rw [hvU_eq, hvI_eq]
        linarith
      · have hc1 : 1 ≤ ((A ∩ U) \ (B ∩ U)).card :=
          Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr h1)
        have hc2 : 1 ≤ ((B ∩ U) \ (A ∩ U)).card :=
          Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr h2)
        have hprod : (1 : ℝ) ≤ (((A ∩ U) \ (B ∩ U)).card : ℝ) * (((B ∩ U) \ (A ∩ U)).card : ℝ) := by
          have : 1 ≤ ((A ∩ U) \ (B ∩ U)).card * ((B ∩ U) \ (A ∩ U)).card := Nat.mul_le_mul hc1 hc2
          exact_mod_cast this
        have hvA := hv1 A; have hvB := hv1 B; have hvU1 := hv1 (A ∪ B); have hvI1 := hv1 (A ∩ B)
        have hI_le_A : v (A ∩ B) ≤ v A := hvmono Finset.inter_subset_left
        have hA_le_U : v A ≤ v (A ∪ B) := hvmono Finset.subset_union_left
        have hB_le_U : v B ≤ v (A ∪ B) := hvmono Finset.subset_union_right
        have hdv_bound : -1 ≤ (v A : ℝ) + (v B : ℝ) - (v (A ∪ B) : ℝ) - (v (A ∩ B) : ℝ) ∧
            (v A : ℝ) + (v B : ℝ) - (v (A ∪ B) : ℝ) - (v (A ∩ B) : ℝ) ≤ 1 := by
          have h1 : (v A : ℝ) ≤ 1 := by exact_mod_cast hvA
          have h2 : (v B : ℝ) ≤ 1 := by exact_mod_cast hvB
          have h3 : (v (A ∪ B) : ℝ) ≤ 1 := by exact_mod_cast hvU1
          have h4 : (v (A ∩ B) : ℝ) ≤ 1 := by exact_mod_cast hvI1
          have h5 : (v (A ∩ B) : ℝ) ≤ (v A : ℝ) := Nat.cast_le.mpr hI_le_A
          have h6 : (v A : ℝ) ≤ (v (A ∪ B) : ℝ) := Nat.cast_le.mpr hA_le_U
          have h7 : (v B : ℝ) ≤ (v (A ∪ B) : ℝ) := Nat.cast_le.mpr hB_le_U
          have h8 : (0 : ℝ) ≤ (v A : ℝ) := Nat.cast_nonneg _
          have h9 : (0 : ℝ) ≤ (v B : ℝ) := Nat.cast_nonneg _
          have h10 : (0 : ℝ) ≤ (v (A ∩ B) : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith, by linarith⟩
        rcases hσ with rfl | rfl
        · push_cast; linarith
        · push_cast; linarith

/-- Class polymatroid `h_c(X) = q_c(X) + ∑_{ℓ ∈ c} (g_{P_ℓ}(X) - v_ℓ(X))`. -/
lemma isPolymatroid_dealerClass {V : Type*} [DecidableEq V] (c : DealerClass V) :
    IsPolymatroid (fun X => (c.q X : ℝ) +
      (c.leaves.map fun ℓ => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum) := by
  have hleaf : ∀ ℓ ∈ c.leaves,
      IsPolymatroid (fun X => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)) := by
    intro ℓ _
    have h := isPolymatroid_csirmaz_add_signed ℓ.partSet (-1) (Or.inl rfl) ℓ.v
      ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter
    simpa [sub_eq_add_neg] using h
  have hsum_leaf : IsPolymatroid (fun X =>
      (c.leaves.map fun ℓ => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum) := by
    clear hleaf
    induction c.leaves with
    | nil =>
      refine ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
    | cons ℓ rest ih =>
      have h1 : IsPolymatroid (fun X => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)) := by
        have h := isPolymatroid_csirmaz_add_signed ℓ.partSet (-1) (Or.inl rfl) ℓ.v
          ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter
        simpa [sub_eq_add_neg] using h
      simpa using h1.add ih
  refine ⟨?_, ?_, ?_⟩
  · simp [c.q_empty, hsum_leaf.empty_eq_zero]
  · intro A B hAB
    exact add_le_add (Nat.cast_le.mpr (c.q_mono hAB)) (hsum_leaf.mono hAB)
  · intro A B
    by_cases hq : (c.q (A ∪ B) : ℝ) + (c.q (A ∩ B) : ℝ) ≤ (c.q A : ℝ) + (c.q B : ℝ)
    · linarith [hsum_leaf.submod A B]
    · have hqA_le : c.q A ≤ 1 := by classical unfold DealerClass.q; split_ifs <;> omega
      have hqB_le : c.q B ≤ 1 := by classical unfold DealerClass.q; split_ifs <;> omega
      have hqU_le : c.q (A ∪ B) ≤ 1 := by classical unfold DealerClass.q; split_ifs <;> omega
      have hqI_le_A : c.q (A ∩ B) ≤ c.q A := c.q_mono Finset.inter_subset_left
      have hqA_le_U : c.q A ≤ c.q (A ∪ B) := c.q_mono Finset.subset_union_left
      have hqB_le_U : c.q B ≤ c.q (A ∪ B) := c.q_mono Finset.subset_union_right
      have hqA0 : c.q A = 0 := by
        by_contra h
        have h1 : c.q A = 1 := by omega
        have h2 : c.q (A ∪ B) = 1 := by omega
        have h3 : c.q (A ∩ B) ≤ c.q B := c.q_mono Finset.inter_subset_right
        apply hq
        have : (c.q (A ∩ B) : ℝ) ≤ (c.q B : ℝ) := Nat.cast_le.mpr h3
        rw [h1, h2]; linarith
      have hqB0 : c.q B = 0 := by
        by_contra h
        have h1 : c.q B = 1 := by omega
        have h2 : c.q (A ∪ B) = 1 := by omega
        have : (c.q (A ∩ B) : ℝ) ≤ (c.q A : ℝ) := Nat.cast_le.mpr hqI_le_A
        apply hq; rw [h1, h2]; linarith
      have hqI0 : c.q (A ∩ B) = 0 := by omega
      have hqU1 : c.q (A ∪ B) = 1 := by
        by_contra h
        have : c.q (A ∪ B) = 0 := by omega
        apply hq; rw [hqA0, hqB0, hqI0, this]
      have htrig : ∃ ℓ ∈ c.leaves, ℓ.dealer ∈ A ∪ B ∨ ℓ.v (A ∪ B) = 1 :=
        (c.q_eq_one_iff (A ∪ B)).mp hqU1
      obtain ⟨ℓ, hℓmem, hd | hvU⟩ := htrig
      · exfalso
        rw [Finset.mem_union] at hd
        rcases hd with hdA | hdB
        · have : c.q A = 1 := (c.q_eq_one_iff A).mpr ⟨ℓ, hℓmem, Or.inl hdA⟩
          omega
        · have : c.q B = 1 := (c.q_eq_one_iff B).mpr ⟨ℓ, hℓmem, Or.inl hdB⟩
          omega
      · have hvA0 : ℓ.v A = 0 := by
          by_contra h
          have h1 : ℓ.v A = 1 := by have := ℓ.v_le_one A; omega
          have : c.q A = 1 := (c.q_eq_one_iff A).mpr ⟨ℓ, hℓmem, Or.inr h1⟩
          omega
        have hvB0 : ℓ.v B = 0 := by
          by_contra h
          have h1 : ℓ.v B = 1 := by have := ℓ.v_le_one B; omega
          have : c.q B = 1 := (c.q_eq_one_iff B).mpr ⟨ℓ, hℓmem, Or.inr h1⟩
          omega
        have hvI0 : ℓ.v (A ∩ B) = 0 := by
          have := ℓ.v_mono (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
        have hnot1 : ¬ (A ∩ ℓ.partSet ⊆ B ∩ ℓ.partSet) := by
          intro hsub
          have hUeq : (A ∪ B) ∩ ℓ.partSet = B ∩ ℓ.partSet := by
            rw [Finset.union_inter_distrib_right, Finset.union_eq_right.mpr hsub]
          have : ℓ.v (A ∪ B) = ℓ.v B := by rw [← ℓ.v_inter (A ∪ B), hUeq, ℓ.v_inter]
          omega
        have hnot2 : ¬ (B ∩ ℓ.partSet ⊆ A ∩ ℓ.partSet) := by
          intro hsub
          have hUeq : (A ∪ B) ∩ ℓ.partSet = A ∩ ℓ.partSet := by
            rw [Finset.union_inter_distrib_right, Finset.union_eq_left.mpr hsub]
          have : ℓ.v (A ∪ B) = ℓ.v A := by rw [← ℓ.v_inter (A ∪ B), hUeq, ℓ.v_inter]
          omega
        have hg_def : (1 : ℝ) ≤ (csirmazProfile ℓ.partSet A : ℝ) + (csirmazProfile ℓ.partSet B : ℝ) -
            (csirmazProfile ℓ.partSet (A ∪ B) : ℝ) - (csirmazProfile ℓ.partSet (A ∩ B) : ℝ) := by
          have hdefR : (csirmazProfile ℓ.partSet A : ℝ) + (csirmazProfile ℓ.partSet B : ℝ) -
              (csirmazProfile ℓ.partSet (A ∪ B) : ℝ) - (csirmazProfile ℓ.partSet (A ∩ B) : ℝ) =
              (((A ∩ ℓ.partSet) \ (B ∩ ℓ.partSet)).card : ℝ) *
                (((B ∩ ℓ.partSet) \ (A ∩ ℓ.partSet)).card : ℝ) := by
            exact_mod_cast csirmazProfile_defect_int ℓ.partSet A B
          rw [hdefR]
          have hc1 : 1 ≤ ((A ∩ ℓ.partSet) \ (B ∩ ℓ.partSet)).card :=
            Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr hnot1)
          have hc2 : 1 ≤ ((B ∩ ℓ.partSet) \ (A ∩ ℓ.partSet)).card :=
            Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr hnot2)
          exact_mod_cast Nat.mul_le_mul hc1 hc2
        have hlist_def :
            ((csirmazProfile ℓ.partSet A : ℝ) - (ℓ.v A : ℝ)) +
            ((csirmazProfile ℓ.partSet B : ℝ) - (ℓ.v B : ℝ)) -
            ((csirmazProfile ℓ.partSet (A ∪ B) : ℝ) - (ℓ.v (A ∪ B) : ℝ)) -
            ((csirmazProfile ℓ.partSet (A ∩ B) : ℝ) - (ℓ.v (A ∩ B) : ℝ)) ≤
            (c.leaves.map fun ℓ' => (csirmazProfile ℓ'.partSet A : ℝ) - (ℓ'.v A : ℝ)).sum +
            (c.leaves.map fun ℓ' => (csirmazProfile ℓ'.partSet B : ℝ) - (ℓ'.v B : ℝ)).sum -
            (c.leaves.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∪ B) : ℝ) - (ℓ'.v (A ∪ B) : ℝ)).sum -
            (c.leaves.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∩ B) : ℝ) - (ℓ'.v (A ∩ B) : ℝ)).sum := by
          have hgen : ∀ (L : List (CopyLeaf V)),
              (∀ x ∈ L, 0 ≤ ((csirmazProfile x.partSet A : ℝ) - (x.v A : ℝ)) +
                ((csirmazProfile x.partSet B : ℝ) - (x.v B : ℝ)) -
                ((csirmazProfile x.partSet (A ∪ B) : ℝ) - (x.v (A ∪ B) : ℝ)) -
                ((csirmazProfile x.partSet (A ∩ B) : ℝ) - (x.v (A ∩ B) : ℝ))) →
              ℓ ∈ L →
              ((csirmazProfile ℓ.partSet A : ℝ) - (ℓ.v A : ℝ)) +
              ((csirmazProfile ℓ.partSet B : ℝ) - (ℓ.v B : ℝ)) -
              ((csirmazProfile ℓ.partSet (A ∪ B) : ℝ) - (ℓ.v (A ∪ B) : ℝ)) -
              ((csirmazProfile ℓ.partSet (A ∩ B) : ℝ) - (ℓ.v (A ∩ B) : ℝ)) ≤
              (L.map fun ℓ' => (csirmazProfile ℓ'.partSet A : ℝ) - (ℓ'.v A : ℝ)).sum +
              (L.map fun ℓ' => (csirmazProfile ℓ'.partSet B : ℝ) - (ℓ'.v B : ℝ)).sum -
              (L.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∪ B) : ℝ) - (ℓ'.v (A ∪ B) : ℝ)).sum -
              (L.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∩ B) : ℝ) - (ℓ'.v (A ∩ B) : ℝ)).sum := by
            intro L hnn hmem
            induction L with
            | nil => simp at hmem
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hx := hnn x (by simp)
              have hxs_nn : ∀ y ∈ xs, 0 ≤ ((csirmazProfile y.partSet A : ℝ) - (y.v A : ℝ)) +
                ((csirmazProfile y.partSet B : ℝ) - (y.v B : ℝ)) -
                ((csirmazProfile y.partSet (A ∪ B) : ℝ) - (y.v (A ∪ B) : ℝ)) -
                ((csirmazProfile y.partSet (A ∩ B) : ℝ) - (y.v (A ∩ B) : ℝ)) :=
                fun y hy => hnn y (by simp [hy])
              have hxs_sum : 0 ≤ (xs.map fun ℓ' => (csirmazProfile ℓ'.partSet A : ℝ) - (ℓ'.v A : ℝ)).sum +
                (xs.map fun ℓ' => (csirmazProfile ℓ'.partSet B : ℝ) - (ℓ'.v B : ℝ)).sum -
                (xs.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∪ B) : ℝ) - (ℓ'.v (A ∪ B) : ℝ)).sum -
                (xs.map fun ℓ' => (csirmazProfile ℓ'.partSet (A ∩ B) : ℝ) - (ℓ'.v (A ∩ B) : ℝ)).sum := by
                clear ih hmem hx hnn
                induction xs with
                | nil => simp
                | cons y ys ihy =>
                  simp only [List.map_cons, List.sum_cons]
                  have hy := hxs_nn y (by simp)
                  have hys := ihy (fun z hz => hxs_nn z (by simp [hz]))
                  linarith
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · linarith
              · have := ih hxs_nn hmem'
                linarith
          exact hgen c.leaves (fun x hx => by
            have := (hleaf x hx).submod A B; linarith) hℓmem
        rw [hqA0, hqB0, hqI0, hqU1]
        rw [hvA0, hvB0, hvI0, hvU] at hlist_def
        push_cast at hlist_def ⊢
        linarith

/-- Any `CopyState` evaluated at `b ≥ 1`, `D ≥ 1` is a polymatroid. -/
lemma CopyState.isPolymatroid_eval {V : Type*} [DecidableEq V]
    {b D l : ℕ} (hb : 1 ≤ b) (hD : 1 ≤ D) (st : CopyState V) :
    IsPolymatroid (st.eval b D l) := by
  have hpred_excess : ∀ U : Finset V,
      IsPolymatroid (fun X => (b : ℝ) * predBudget D l U X - (csirmazProfile U X : ℝ)) := by
    intro U
    have hEq : (fun X => (b : ℝ) * predBudget D l U X - (csirmazProfile U X : ℝ)) =
        fun X => (((b * D - 1 : ℕ) : ℝ) * (csirmazProfile U X : ℝ)) +
          ((b * l : ℕ) : ℝ) * (∑ e ∈ U.powersetCard 2, ∑ u ∈ e, hittingCoord {u} X) := by
      funext X
      rw [predBudget_eq_csirmaz_add]
      have h1 : 1 ≤ b * D := Nat.mul_le_mul hb hD
      push_cast [Nat.cast_sub h1]
      ring
    rw [hEq]
    have hg : IsPolymatroid (fun X => (csirmazProfile U X : ℝ)) := by
      have h := isPolymatroid_csirmaz_add_signed U 1 (Or.inr rfl) (fun _ => 0)
        rfl (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le 1) (fun _ => rfl)
      simpa using h
    have hextra : IsPolymatroid (fun X => ∑ e ∈ U.powersetCard 2, ∑ u ∈ e, hittingCoord {u} X) :=
      IsPolymatroid.sum _ _ fun e _ => IsPolymatroid.sum _ _ fun u _ => isPolymatroid_hittingCoord {u}
    exact (hg.smul (Nat.cast_nonneg _)).add (hextra.smul (Nat.cast_nonneg _))
  have hclasses : IsPolymatroid (fun X =>
      (st.classes.map fun c =>
        ((c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X).sum) -
        ((c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum) + (c.q X : ℝ)).sum) := by
    induction st.classes with
    | nil => exact ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
    | cons c rest ih =>
      have hc_excess : IsPolymatroid (fun X =>
          (c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X - (csirmazProfile ℓ.partSet X : ℝ)).sum) := by
        induction c.leaves with
        | nil => exact ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
        | cons ℓ ls ihl => simpa using (hpred_excess ℓ.partSet).add ihl
      have hc_tot := hc_excess.add (isPolymatroid_dealerClass c)
      have hc_eq : (fun X =>
          ((c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X).sum) -
          ((c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum) + (c.q X : ℝ)) =
          fun X => (c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X - (csirmazProfile ℓ.partSet X : ℝ)).sum +
            ((c.q X : ℝ) + (c.leaves.map fun ℓ => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum) := by
        funext X
        have hls : ∀ (L : List (CopyLeaf V)),
            (L.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X).sum -
            (L.map fun ℓ => (ℓ.v X : ℝ)).sum =
            (L.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X - (csirmazProfile ℓ.partSet X : ℝ)).sum +
            (L.map fun ℓ => (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum := by
          intro L; induction L with
          | nil => simp
          | cons ℓ ls ihL => simp only [List.map_cons, List.sum_cons]; linarith
        linarith [hls c.leaves]
      rw [← hc_eq] at hc_tot
      simpa using hc_tot.add ih
  have hundesig : IsPolymatroid (fun X =>
      (st.undesig.map fun α =>
        (b : ℝ) * predBudget D l α.support X + (α.sign : ℝ) * (α.v X : ℝ)).sum) := by
    induction st.undesig with
    | nil => exact ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
    | cons α rest ih =>
      have hα1 := hpred_excess α.support
      have hα2 := isPolymatroid_csirmaz_add_signed α.support α.sign α.sign_valid α.v
        α.v_empty α.v_mono α.v_le_one α.v_inter
      have hα : IsPolymatroid (fun X => (b : ℝ) * predBudget D l α.support X + (α.sign : ℝ) * (α.v X : ℝ)) := by
        have := hα1.add hα2
        convert this using 1; funext X; ring
      simpa using hα.add ih
  have hleft : IsPolymatroid (fun X => (b : ℝ) * leftoverEval st.leftover X) :=
    (isPolymatroid_leftoverEval st.leftover).smul (Nat.cast_nonneg b)
  have hall := (hleft.add hclasses).add hundesig
  convert hall using 1
  funext X
  unfold CopyState.eval CopyState.B_eval CopyState.F_eval CopyState.Q_eval
  have hc_split : ∀ (C : List (DealerClass V)),
      (C.map fun c =>
        (c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X).sum -
        (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum + (c.q X : ℝ)).sum =
      (b : ℝ) * (C.map fun c => (c.leaves.map fun ℓ => predBudget D l ℓ.partSet X).sum).sum -
      (C.map fun c => (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum).sum +
      (C.map fun c => (c.q X : ℝ)).sum := by
    intro C; induction C with
    | nil => simp
    | cons c cs ihC =>
      have hmul : (c.leaves.map fun ℓ => (b : ℝ) * predBudget D l ℓ.partSet X).sum =
          (b : ℝ) * (c.leaves.map fun ℓ => predBudget D l ℓ.partSet X).sum := by
        induction c.leaves with
        | nil => simp
        | cons ℓ ls ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
      simp only [List.map_cons, List.sum_cons, hmul, ihC]
      ring
  have hu_split : ∀ (U : List (SignedPred V)),
      (U.map fun α => (b : ℝ) * predBudget D l α.support X + (α.sign : ℝ) * (α.v X : ℝ)).sum =
      (b : ℝ) * (U.map fun α => predBudget D l α.support X).sum +
      (U.map fun α => (α.sign : ℝ) * (α.v X : ℝ)).sum := by
    intro U; induction U with
    | nil => simp
    | cons α us ihU => simp only [List.map_cons, List.sum_cons, ihU]; ring
  rw [hc_split, hu_split]
  ring

/-! ### 4. Ordinary Lift and Split-Pair Coordinate Reallocation (Step 3c) -/

/-- Helper: sum of `flatMap` over a list. -/
lemma list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Helper: sum over `List.finRange m` equals `Finset.sum` over `Fin m`. -/
lemma list_sum_finRange_map (m : ℕ) (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [Fin.sum_univ_def]

/-- Helper: `powersetCard` commutes with injective `Finset.image`. -/
lemma powersetCard_image_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (k : ℕ) (s : Finset α) :
    (s.image f).powersetCard k = (s.powersetCard k).image (Finset.image f) := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨ht, hcard⟩
    refine ⟨s.filter (fun a => f a ∈ t), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · have himg : (s.filter (fun a => f a ∈ t)).image f = t := by
        ext b
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
        · intro hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb)
          exact ⟨a, ⟨ha, hb⟩, rfl⟩
      calc (s.filter (fun a => f a ∈ t)).card
        _ = ((s.filter (fun a => f a ∈ t)).image f).card := (Finset.card_image_of_injective _ hf).symm
        _ = t.card := by rw [himg]
        _ = k := hcard
    · ext b
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
      · intro hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb)
        exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨u, ⟨hus, hucard⟩, rfl⟩
    exact ⟨Finset.image_subset_image hus, by rw [Finset.card_image_of_injective _ hf, hucard]⟩

/-- Helper: split a sum over `U` into `U ∩ Z` and `U \ Z`. -/
lemma sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (U Z : Finset α) (f : α → ℝ) :
    (∑ u ∈ U ∩ Z, f u) + (∑ u ∈ U \ Z, f u) = ∑ u ∈ U, f u := by
  have hd : Disjoint (U ∩ Z) (U \ Z) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hu : (U ∩ Z) ∪ (U \ Z) = U := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ Z <;> simp [h]
  rw [← Finset.sum_union hd, hu]

lemma hittingCoord_singleton {V : Type*} [DecidableEq V] (u : V) (X : Finset V) :
    hittingCoord {u} X = if u ∈ X then 1 else 0 := by
  unfold hittingCoord
  by_cases h : u ∈ X
  · have hne : (X ∩ {u}).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
    simp [h, hne]
  · have hne : ¬ (X ∩ {u}).Nonempty := by
      rintro ⟨x, hx⟩; rw [Finset.mem_inter, Finset.mem_singleton] at hx; exact h (hx.2 ▸ hx.1)
    simp [h, hne]

lemma predBudget_univ {W : Type*} [Fintype W] [DecidableEq W] (D l : ℕ) (S : Finset W) :
    predBudget D l S Finset.univ =
      (D : ℝ) * (S.card : ℝ) + ((D : ℝ) + 2 * (l : ℝ)) * ((S.powersetCard 2).card : ℝ) := by
  unfold predBudget
  have h1 : ∑ u ∈ S, hittingCoord {u} (Finset.univ : Finset W) = (S.card : ℝ) := by
    simp [hittingCoord_singleton]
  have h2 : ∑ e2 ∈ S.powersetCard 2, ((D : ℝ) * hittingCoord e2 Finset.univ +
      (l : ℝ) * ∑ u ∈ e2, hittingCoord {u} Finset.univ) =
      ((D : ℝ) + 2 * (l : ℝ)) * ((S.powersetCard 2).card : ℝ) := by
    have hcongr : ∀ e2 ∈ S.powersetCard 2,
        (D : ℝ) * hittingCoord e2 Finset.univ + (l : ℝ) * ∑ u ∈ e2, hittingCoord {u} Finset.univ =
        (D : ℝ) + 2 * (l : ℝ) := by
      intro e2 he2
      have h2c : e2.card = 2 := (Finset.mem_powersetCard.mp he2).2
      have hne : e2.Nonempty := Finset.card_pos.mp (by omega)
      have hs : ∑ u ∈ e2, hittingCoord {u} (Finset.univ : Finset W) = 2 := by
        simp [hittingCoord_singleton, h2c]
      have hhe2 : hittingCoord e2 Finset.univ = 1 := by simp [hittingCoord, hne]
      rw [hhe2, hs]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, h2]

/-- Ordinary lift of a single hitting coordinate `(w, E)` along spine `Z` with `m` pages. -/
def liftCoord {V : Type*} [DecidableEq V] (Z : Finset V) (m : ℕ) (w : ℕ) (E : Finset V) :
    List (ℕ × Finset (GluedExt V Z m)) :=
  if (E ∩ Z).Nonempty then
    [(w, Finset.univ.biUnion (fun i : Fin m => E.image (GluedExt.embed Z m i)))]
  else
    (List.finRange m).map (fun i => (w, E.image (GluedExt.embed Z m i)))

lemma liftCoord_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (w : ℕ) (E : Finset V)
    (i : Fin m) (Y : Finset V) :
    leftoverEval (liftCoord Z m w E) (Y.image (GluedExt.embed Z m i)) =
      (w : ℝ) * hittingCoord E Y := by
  unfold liftCoord
  split_ifs with hEZ
  · simp only [leftoverEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    unfold hittingCoord
    have hiff : (Y.image (GluedExt.embed Z m i) ∩
        Finset.univ.biUnion (fun j : Fin m => E.image (GluedExt.embed Z m j))).Nonempty ↔
        (Y ∩ E).Nonempty := by
      constructor
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_image, Finset.mem_biUnion] at hx
        obtain ⟨⟨y, hyY, rfl⟩, j, _, hxE⟩ := hx
        rw [Finset.mem_image] at hxE
        obtain ⟨e, heE, heq⟩ := hxE
        by_cases hyZ : y ∈ Z <;> by_cases heZ : e ∈ Z
        · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_mem Z m heZ] at heq
          injection heq with hsub
          have hye : e = y := congrArg Subtype.val hsub
          exact ⟨y, Finset.mem_inter.mpr ⟨hyY, hye ▸ heE⟩⟩
        · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
          exact absurd heq (by simp)
        · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_mem Z m heZ] at heq
          exact absurd heq (by simp)
        · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
          injection heq with _ hsub
          have hye : e = y := congrArg Subtype.val hsub
          exact ⟨y, Finset.mem_inter.mpr ⟨hyY, hye ▸ heE⟩⟩
      · rintro ⟨y, hy⟩
        rw [Finset.mem_inter] at hy
        refine ⟨GluedExt.embed Z m i y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_image_of_mem _ hy.1
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hy.2⟩
    by_cases h : (Y ∩ E).Nonempty <;> simp [hiff, h]
  · simp only [leftoverEval, List.map_map]
    have hsum : (List.map (Function.comp (fun p : ℕ × Finset (GluedExt V Z m) =>
        (p.1 : ℝ) * hittingCoord p.2 (Y.image (GluedExt.embed Z m i)))
        (fun j : Fin m => (w, E.image (GluedExt.embed Z m j)))) (List.finRange m)).sum =
        ∑ j : Fin m, (w : ℝ) * hittingCoord (E.image (GluedExt.embed Z m j))
          (Y.image (GluedExt.embed Z m i)) := by
      rw [Fin.sum_univ_def]; rfl
    rw [hsum, Finset.sum_eq_single i]
    · congr 1
      unfold hittingCoord
      have hiff : (Y.image (GluedExt.embed Z m i) ∩ E.image (GluedExt.embed Z m i)).Nonempty ↔
          (Y ∩ E).Nonempty := by
        rw [← Finset.image_inter _ _ (GluedExt.embed Z m i).injective]
        exact Finset.image_nonempty
      by_cases h : (Y ∩ E).Nonempty <;> simp [hiff, h]
    · intro j _ hji
      have hzero : hittingCoord (E.image (GluedExt.embed Z m j))
          (Y.image (GluedExt.embed Z m i)) = 0 := by
        unfold hittingCoord
        have hdisj : ¬ (Y.image (GluedExt.embed Z m i) ∩
            E.image (GluedExt.embed Z m j)).Nonempty := by
          rintro ⟨x, hx⟩
          rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
          obtain ⟨⟨y, _, rfl⟩, ⟨e, heE, heq⟩⟩ := hx
          by_cases heZ : e ∈ Z
          · exact hEZ ⟨e, Finset.mem_inter.mpr ⟨heE, heZ⟩⟩
          · by_cases hyZ : y ∈ Z
            · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
              exact absurd heq (by simp)
            · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
              injection heq with hji' _
              exact hji hji'
        simp [hdisj]
      simp [hzero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

lemma liftCoord_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (w : ℕ) (E : Finset V) :
    leftoverEval (liftCoord Z m w E) Finset.univ =
      (m : ℝ) * ((w : ℝ) * hittingCoord E Finset.univ) -
      ((m : ℝ) - 1) * ((w : ℝ) * hittingCoord E Z) := by
  have hm0 : 0 < m := by omega
  unfold liftCoord
  split_ifs with hEZ
  · have hEne : E.Nonempty := hEZ.mono Finset.inter_subset_left
    have hEne' : (Finset.univ.biUnion (fun i : Fin m => E.image (GluedExt.embed Z m i))).Nonempty := by
      obtain ⟨e, he⟩ := hEne
      exact ⟨GluedExt.embed Z m ⟨0, hm0⟩ e,
        Finset.mem_biUnion.mpr ⟨⟨0, hm0⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩⟩
    have hEZ' : (Z ∩ E).Nonempty := by rwa [Finset.inter_comm]
    simp only [leftoverEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hittingCoord, Finset.univ_inter, hEne, hEne', hEZ', ↓reduceIte]
    ring
  · simp only [leftoverEval, List.map_map]
    have hsum : (List.map (Function.comp (fun p : ℕ × Finset (GluedExt V Z m) =>
        (p.1 : ℝ) * hittingCoord p.2 Finset.univ)
        (fun j : Fin m => (w, E.image (GluedExt.embed Z m j)))) (List.finRange m)).sum =
        ∑ j : Fin m, (w : ℝ) * hittingCoord (E.image (GluedExt.embed Z m j)) Finset.univ := by
      rw [Fin.sum_univ_def]; rfl
    have hEZ' : ¬ (Z ∩ E).Nonempty := by rwa [Finset.inter_comm]
    rw [hsum]
    by_cases hEne : E.Nonempty
    · have himg : ∀ j : Fin m, (E.image (GluedExt.embed Z m j)).Nonempty :=
        fun j => Finset.image_nonempty.mpr hEne
      simp [hittingCoord, hEne, himg, hEZ']
    · have himg : ∀ j : Fin m, ¬ (E.image (GluedExt.embed Z m j)).Nonempty :=
        fun j h => hEne (Finset.image_nonempty.mp h)
      simp [hittingCoord, hEne, himg, hEZ']

/-- Helper: sum over `s.toList` equals `Finset.sum` over `s`. -/
lemma sum_toList_eq_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- Partition of `U.powersetCard 2` into pairs inside `Z`, pairs outside `Z`, and split pairs. -/
lemma sum_powersetCard_two_partition {V : Type*} [DecidableEq V]
    (U Z : Finset V) (f : Finset V → ℝ) :
    ∑ e ∈ U.powersetCard 2, f e =
      (∑ e ∈ (U ∩ Z).powersetCard 2, f e) +
      (∑ e ∈ (U \ Z).powersetCard 2, f e) +
      (∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, f {p, q}) := by
  have hsplit_bij : ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, f {p, q} =
      ∑ e ∈ (U.powersetCard 2).filter (fun e => (e ∩ Z).Nonempty ∧ (e \ Z).Nonempty), f e := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun pq => {pq.1, pq.2}) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro pq hpq
      rw [Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hpq
      have hne : pq.1 ≠ pq.2 := fun h => hpq.2.2 (h ▸ hpq.1.2)
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair hne⟩, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hpq.1.1
        · exact hpq.2.1
      · exact ⟨pq.1, Finset.mem_inter.mpr ⟨by simp, hpq.1.2⟩⟩
      · exact ⟨pq.2, Finset.mem_sdiff.mpr ⟨by simp, hpq.2.2⟩⟩
    · intro pq₁ hpq₁ pq₂ hpq₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hpq₁ hpq₂
      have h1 : pq₁.1 ∈ ({pq₂.1, pq₂.2} : Finset V) := by
        rw [← heq]; simp
      have h2 : pq₁.2 ∈ ({pq₂.1, pq₂.2} : Finset V) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hfst : pq₁.1 = pq₂.1 := by
        rcases h1 with h | h
        · exact h
        · exact absurd (h ▸ hpq₁.1.2) hpq₂.2.2
      have hsnd : pq₁.2 = pq₂.2 := by
        rcases h2 with h | h
        · exact absurd (h ▸ hpq₂.1.2) hpq₁.2.2
        · exact h
      exact Prod.ext hfst hsnd
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨⟨heU, he2⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩ := he
      rw [Finset.mem_inter] at hp
      rw [Finset.mem_sdiff] at hq
      have hpq : p ≠ q := fun h => hq.2 (h ▸ hp.2)
      refine ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨heU hp.1, hp.2⟩,
        Finset.mem_sdiff.mpr ⟨heU hq.1, hq.2⟩⟩), ?_⟩
      have hsub : ({p, q} : Finset V) ⊆ e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp.1
        · exact hq.1
      exact Finset.eq_of_subset_of_card_le hsub (by rw [he2, Finset.card_pair hpq])
  rw [hsplit_bij]
  have h1 : (U ∩ Z).powersetCard 2 =
      (U.powersetCard 2).filter (fun e => ¬ (e \ Z).Nonempty) := by
    ext e; simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.not_nonempty_iff_eq_empty,
      Finset.sdiff_eq_empty_iff_subset]
    constructor
    · rintro ⟨he, h2⟩; exact ⟨⟨he.trans Finset.inter_subset_left, h2⟩, he.trans Finset.inter_subset_right⟩
    · rintro ⟨⟨he, h2⟩, heZ⟩; exact ⟨Finset.subset_inter he heZ, h2⟩
  have h2 : (U \ Z).powersetCard 2 =
      (U.powersetCard 2).filter (fun e => ¬ (e ∩ Z).Nonempty) := by
    ext e; simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨he, h2⟩
      refine ⟨⟨he.trans Finset.sdiff_subset, h2⟩, ?_⟩
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxe hxZ; exact (Finset.mem_sdiff.mp (he hxe)).2 hxZ
    · rintro ⟨⟨he, h2⟩, hdisj⟩
      refine ⟨?_, h2⟩
      intro x hxe
      rw [Finset.mem_sdiff]
      refine ⟨he hxe, fun hxZ => ?_⟩
      have : x ∈ e ∩ Z := Finset.mem_inter.mpr ⟨hxe, hxZ⟩
      rw [hdisj] at this; exact Finset.notMem_empty x this
  rw [h1, h2]
  have hd12 : Disjoint ((U.powersetCard 2).filter (fun e => ¬ (e \ Z).Nonempty))
      ((U.powersetCard 2).filter (fun e => ¬ (e ∩ Z).Nonempty)) := by
    rw [Finset.disjoint_filter]
    intro e he hno1 hno2
    rw [Finset.mem_powersetCard] at he
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    by_cases hxZ : x ∈ Z
    · exact hno2 ⟨x, Finset.mem_inter.mpr ⟨hx, hxZ⟩⟩
    · exact hno1 ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxZ⟩⟩
  rw [← Finset.sum_union hd12]
  have hd123 : Disjoint (((U.powersetCard 2).filter (fun e => ¬ (e \ Z).Nonempty)) ∪
      ((U.powersetCard 2).filter (fun e => ¬ (e ∩ Z).Nonempty)))
      ((U.powersetCard 2).filter (fun e => (e ∩ Z).Nonempty ∧ (e \ Z).Nonempty)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_union, Finset.mem_filter] at he1 he2
    rcases he1 with ⟨_, hno⟩ | ⟨_, hno⟩
    · exact hno he2.2.2
    · exact hno he2.2.1
  rw [← Finset.sum_union hd123]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hA : (e ∩ Z).Nonempty <;> by_cases hB : (e \ Z).Nonempty <;> simp [hA, hB]

/-- Leftover coordinates generated by a single predicate budget transition `U` from `(a, l_a)` to `(e, l_e)`. -/
noncomputable def predBudgetLeftover {V : Type*} [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (e l_e a l_a : ℕ) (U : Finset V) :
    List (ℕ × Finset (GluedExt V Z m)) :=
  -- 1. Primary singletons outside Z: (a - e) copies of {embed i u}
  ((U \ Z).toList.flatMap fun u =>
    (List.finRange m).map fun i => (a - e, {GluedExt.embed Z m i u})) ++
  -- 2. Pairs inside Z: (l_a - (2m - 1) * l_e) extra singletons at each endpoint
  (((U ∩ Z).powersetCard 2).toList.flatMap fun e2 =>
    e2.toList.map fun u =>
      (l_a - (2 * m - 1) * l_e, {GluedExt.embed Z m ⟨0, by omega⟩ u})) ++
  -- 3. Pairs outside Z: (a - e) pairs and (l_a - l_e) extra singletons on each page i
  (((U \ Z).powersetCard 2).toList.flatMap fun e2 =>
    (List.finRange m).flatMap fun i =>
      (a - e, e2.image (GluedExt.embed Z m i)) ::
      (e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u}))) ++
  -- 4. Split pairs (p ∈ U ∩ Z, q ∈ U \ Z):
  --    (l_a - l_e) singletons at embed i q for each i, and (a - e) multi-page coords E_all
  ((U ∩ Z).toList.flatMap fun p =>
    (U \ Z).toList.flatMap fun q =>
      (a - e, insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
        (Finset.univ.image fun i : Fin m => GluedExt.embed Z m i q)) ::
      ((List.finRange m).map fun i => (l_a - l_e, {GluedExt.embed Z m i q})))

lemma hittingCoord_image_embed_same {V : Type*} [DecidableEq V]
    (Z : Finset V) (m : ℕ) (i : Fin m) (E Y : Finset V) :
    hittingCoord (E.image (GluedExt.embed Z m i)) (Y.image (GluedExt.embed Z m i)) =
      hittingCoord E Y := by
  unfold hittingCoord
  have hiff : (Y.image (GluedExt.embed Z m i) ∩ E.image (GluedExt.embed Z m i)).Nonempty ↔
      (Y ∩ E).Nonempty := by
    rw [← Finset.image_inter _ _ (GluedExt.embed Z m i).injective]
    exact Finset.image_nonempty
  by_cases h : (Y ∩ E).Nonempty <;> simp [hiff, h]

lemma hittingCoord_image_embed_ne {V : Type*} [DecidableEq V]
    (Z : Finset V) (m : ℕ) {i j : Fin m} (hij : j ≠ i) (E Y : Finset V) :
    hittingCoord (E.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) =
      hittingCoord (E ∩ Z) Y := by
  unfold hittingCoord
  have hiff : (Y.image (GluedExt.embed Z m i) ∩ E.image (GluedExt.embed Z m j)).Nonempty ↔
      (Y ∩ (E ∩ Z)).Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
      obtain ⟨⟨y, hyY, rfl⟩, ⟨e, heE, heq⟩⟩ := hx
      by_cases hyZ : y ∈ Z <;> by_cases heZ : e ∈ Z
      · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_mem Z m heZ] at heq
        injection heq with hsub
        have hye : e = y := congrArg Subtype.val hsub
        exact ⟨y, Finset.mem_inter.mpr ⟨hyY, Finset.mem_inter.mpr ⟨hye ▸ heE, hyZ⟩⟩⟩
      · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
        exact absurd heq (by simp)
      · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_mem Z m heZ] at heq
        exact absurd heq (by simp)
      · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m heZ] at heq
        injection heq with hji _
        exact absurd hji hij
    · rintro ⟨y, hy⟩
      rw [Finset.mem_inter, Finset.mem_inter] at hy
      refine ⟨GluedExt.embed Z m i y, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy.1, ?_⟩⟩
      rw [GluedExt.embed_eq_of_mem Z m (j := j) hy.2.2]
      exact Finset.mem_image_of_mem _ hy.2.1
  by_cases h : (Y ∩ (E ∩ Z)).Nonempty <;> simp [hiff, h]

lemma hittingCoord_singleton_mem_embed {V : Type*} [DecidableEq V]
    (Z : Finset V) (m : ℕ) (i j : Fin m) {u : V} (hu : u ∈ Z) (Y : Finset V) :
    hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) =
      hittingCoord {u} Y := by
  rw [← GluedExt.embed_eq_of_mem Z m (i := i) (j := j) hu]
  simpa using hittingCoord_image_embed_same Z m i {u} Y

lemma hittingCoord_singleton_notMem_embed_ne {V : Type*} [DecidableEq V]
    (Z : Finset V) (m : ℕ) {i j : Fin m} (hij : j ≠ i) {u : V} (hu : u ∉ Z) (Y : Finset V) :
    hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) = 0 := by
  have h := hittingCoord_image_embed_ne Z m hij {u} Y
  have hinter : ({u} : Finset V) ∩ Z = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact hu
  simpa [hinter, hittingCoord] using h

lemma predBudget_image_embed_same {V : Type*} [DecidableEq V]
    (Z : Finset V) (m e l_e : ℕ) (i : Fin m) (U Y : Finset V) :
    predBudget e l_e (U.image (GluedExt.embed Z m i)) (Y.image (GluedExt.embed Z m i)) =
      predBudget e l_e U Y := by
  unfold predBudget
  congr 1
  · congr 1
    rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m i).injective h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simpa using hittingCoord_image_embed_same Z m i {u} Y
  · rw [powersetCard_image_of_injective (GluedExt.embed Z m i).injective]
    rw [Finset.sum_image (fun a _ b _ h => Finset.image_injective (GluedExt.embed Z m i).injective h)]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    rw [hittingCoord_image_embed_same]
    congr 1
    congr 1
    rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m i).injective h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simpa using hittingCoord_image_embed_same Z m i {u} Y

lemma predBudget_image_embed_ne {V : Type*} [DecidableEq V]
    (Z : Finset V) (m e l_e : ℕ) {i j : Fin m} (hij : j ≠ i) (U Y : Finset V) :
    predBudget e l_e (U.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) =
      predBudget e l_e (U ∩ Z) Y +
      ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((e : ℝ) + (l_e : ℝ)) * hittingCoord {p} Y := by
  unfold predBudget
  rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m j).injective h)]
  rw [powersetCard_image_of_injective (GluedExt.embed Z m j).injective]
  rw [Finset.sum_image (fun a _ b _ h => Finset.image_injective (GluedExt.embed Z m j).injective h)]
  have hsing : ∑ u ∈ U, hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) =
      ∑ u ∈ U ∩ Z, hittingCoord {u} Y := by
    rw [← sum_inter_add_sum_sdiff U Z]
    have h1 : ∑ u ∈ U ∩ Z, hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) =
        ∑ u ∈ U ∩ Z, hittingCoord {u} Y :=
      Finset.sum_congr rfl fun u hu => hittingCoord_singleton_mem_embed Z m i j (Finset.mem_inter.mp hu).2 Y
    have h2 : ∑ u ∈ U \ Z, hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) = 0 :=
      Finset.sum_eq_zero fun u hu =>
        hittingCoord_singleton_notMem_embed_ne Z m hij (Finset.mem_sdiff.mp hu).2 Y
    rw [h1, h2, add_zero]
  rw [hsing, sum_powersetCard_two_partition U Z]
  have hp_in : ∑ e2 ∈ (U ∩ Z).powersetCard 2,
      ((e : ℝ) * hittingCoord (e2.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) +
        (l_e : ℝ) * ∑ u ∈ e2.image (GluedExt.embed Z m j), hittingCoord {u} (Y.image (GluedExt.embed Z m i))) =
      ∑ e2 ∈ (U ∩ Z).powersetCard 2,
        ((e : ℝ) * hittingCoord e2 Y + (l_e : ℝ) * ∑ u ∈ e2, hittingCoord {u} Y) := by
    refine Finset.sum_congr rfl fun e2 he2 => ?_
    have he2Z : e2 ⊆ Z := (Finset.mem_powersetCard.mp he2).1.trans Finset.inter_subset_right
    rw [hittingCoord_image_embed_ne Z m hij, Finset.inter_eq_left.mpr he2Z]
    congr 2
    rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m j).injective h)]
    exact Finset.sum_congr rfl fun u hu => hittingCoord_singleton_mem_embed Z m i j (he2Z hu) Y
  have hp_out : ∑ e2 ∈ (U \ Z).powersetCard 2,
      ((e : ℝ) * hittingCoord (e2.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) +
        (l_e : ℝ) * ∑ u ∈ e2.image (GluedExt.embed Z m j), hittingCoord {u} (Y.image (GluedExt.embed Z m i))) = 0 := by
    refine Finset.sum_eq_zero fun e2 he2 => ?_
    have he2d : e2 ∩ Z = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxZ; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp he2).1 hx)).2 hxZ
    rw [hittingCoord_image_embed_ne Z m hij, he2d]
    have h0 : hittingCoord (∅ : Finset V) Y = 0 := by simp [hittingCoord]
    rw [h0, mul_zero, zero_add]
    rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m j).injective h)]
    have hsum0 : ∑ u ∈ e2, hittingCoord {GluedExt.embed Z m j u} (Y.image (GluedExt.embed Z m i)) = 0 :=
      Finset.sum_eq_zero fun u hu =>
        hittingCoord_singleton_notMem_embed_ne Z m hij (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp he2).1 hu)).2 Y
    rw [hsum0, mul_zero]
  have hp_split : ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
      ((e : ℝ) * hittingCoord (({p, q} : Finset V).image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) +
        (l_e : ℝ) * ∑ u ∈ ({p, q} : Finset V).image (GluedExt.embed Z m j), hittingCoord {u} (Y.image (GluedExt.embed Z m i))) =
      ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((e : ℝ) + (l_e : ℝ)) * hittingCoord {p} Y := by
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have hpZ : p ∈ Z := (Finset.mem_inter.mp hp).2
    have hqZ : q ∉ Z := (Finset.mem_sdiff.mp hq).2
    have hpq : p ≠ q := fun h => hqZ (h ▸ hpZ)
    have hinter : ({p, q} : Finset V) ∩ Z = {p} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxZ⟩
        · rfl
        · exact absurd hxZ hqZ
      · rintro rfl; exact ⟨Or.inl rfl, hpZ⟩
    rw [hittingCoord_image_embed_ne Z m hij, hinter]
    rw [Finset.sum_image (fun a _ b _ h => (GluedExt.embed Z m j).injective h)]
    rw [Finset.sum_pair hpq]
    rw [hittingCoord_singleton_mem_embed Z m i j hpZ Y,
        hittingCoord_singleton_notMem_embed_ne Z m hij hqZ Y]
    ring
  rw [hp_in, hp_out, hp_split]
  ring

/-- Key single-page marginal identity for a predicate budget transition (Step 3c). -/
lemma predBudget_step_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m)
    (ha : a = (2 * m - 1) * e)
    (hsplit : l_a = (m - 1) * e + m * l_e)
    (hinside : (2 * m - 1) * l_e ≤ l_a)
    (houtside : l_e ≤ l_a)
    (U : Finset V) (i : Fin m) (Y : Finset V) :
    (∑ j : Fin m, predBudget e l_e (U.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i))) +
    ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) (Y.image (GluedExt.embed Z m i)) +
    leftoverEval (predBudgetLeftover Z hm e l_e a l_a U) (Y.image (GluedExt.embed Z m i)) =
    predBudget a l_a U Y := by
  have he_le_a : e ≤ a := by
    have h1 : 1 ≤ 2 * m - 1 := by omega
    rw [ha]
    exact (Nat.one_mul e).symm.trans_le (Nat.mul_le_mul_right e h1)
  -- 1. Evaluate the m page budgets
  have hpages : ∑ j : Fin m, predBudget e l_e (U.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) =
      predBudget e l_e U Y +
      ((m - 1 : ℕ) : ℝ) * (predBudget e l_e (U ∩ Z) Y +
        ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((e : ℝ) + (l_e : ℝ)) * hittingCoord {p} Y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [predBudget_image_embed_same]
    congr 1
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        predBudget e l_e (U.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) =
        predBudget e l_e (U ∩ Z) Y +
          ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((e : ℝ) + (l_e : ℝ)) * hittingCoord {p} Y := by
      intro j hj
      exact predBudget_image_embed_ne Z m e l_e (Finset.ne_of_mem_erase hj) U Y
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- 2. Evaluate the (m - 1) spine budgets (since U ∩ Z ⊆ Z, embed 0 = embed i on U ∩ Z)
  have hspine_img : (U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩) =
      (U ∩ Z).image (GluedExt.embed Z m i) := by
    refine Finset.image_congr fun u hu => ?_
    exact GluedExt.embed_eq_of_mem Z m (Finset.mem_inter.mp hu).2
  have hspine : predBudget e l_e ((U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩))
      (Y.image (GluedExt.embed Z m i)) = predBudget e l_e (U ∩ Z) Y := by
    rw [hspine_img, predBudget_image_embed_same]
  -- 3. Evaluate the 4 leftover blocks
  have hleft : leftoverEval (predBudgetLeftover Z hm e l_e a l_a U) (Y.image (GluedExt.embed Z m i)) =
      (((a - e : ℕ) : ℝ) * ∑ u ∈ U \ Z, hittingCoord {u} Y) +
      (((l_a - (2 * m - 1) * l_e : ℕ) : ℝ) * ∑ e2 ∈ (U ∩ Z).powersetCard 2, ∑ u ∈ e2, hittingCoord {u} Y) +
      (∑ e2 ∈ (U \ Z).powersetCard 2,
        (((a - e : ℕ) : ℝ) * hittingCoord e2 Y + ((l_a - l_e : ℕ) : ℝ) * ∑ u ∈ e2, hittingCoord {u} Y)) +
      (∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
        (((a - e : ℕ) : ℝ) * hittingCoord {p, q} Y + ((l_a - l_e : ℕ) : ℝ) * hittingCoord {q} Y)) := by
    unfold predBudgetLeftover
    simp only [leftoverEval_append, leftoverEval_flatMap, sum_toList_eq_sum]
    congr 1; congr 1; congr 1
    · -- Block 1: primary singletons outside Z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huZ : u ∉ Z := (Finset.mem_sdiff.mp hu).2
      simp only [leftoverEval, List.map_map]
      have hsum : (List.map (Function.comp (fun p : ℕ × Finset (GluedExt V Z m) =>
          (p.1 : ℝ) * hittingCoord p.2 (Y.image (GluedExt.embed Z m i)))
          (fun j : Fin m => (a - e, {GluedExt.embed Z m j u}))) (List.finRange m)).sum =
          ∑ j : Fin m, ((a - e : ℕ) : ℝ) * hittingCoord {GluedExt.embed Z m j u}
            (Y.image (GluedExt.embed Z m i)) := by
        rw [Fin.sum_univ_def]; rfl
      rw [hsum, Finset.sum_eq_single i]
      · congr 1; simpa using hittingCoord_image_embed_same Z m i {u} Y
      · intro j _ hji
        rw [hittingCoord_singleton_notMem_embed_ne Z m hji huZ Y, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · -- Block 2: pairs inside Z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 he2 => ?_
      have he2Z : e2 ⊆ Z := (Finset.mem_powersetCard.mp he2).1.trans Finset.inter_subset_right
      rw [Finset.mul_sum]
      simp only [leftoverEval, List.map_map]
      rw [sum_toList_eq_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [Function.comp_apply]
      rw [hittingCoord_singleton_mem_embed Z m i ⟨0, by omega⟩ (he2Z hu) Y]
    · -- Block 3: pairs outside Z
      refine Finset.sum_congr rfl fun e2 he2 => ?_
      have he2d : ∀ u ∈ e2, u ∉ Z := fun u hu => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp he2).1 hu)).2
      have he2Z : e2 ∩ Z = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hx hxZ; exact he2d x hx hxZ
      have hsum : (List.map (fun j : Fin m => leftoverEval
          ((a - e, e2.image (GluedExt.embed Z m j)) ::
            e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m j u}))
          (Y.image (GluedExt.embed Z m i))) (List.finRange m)).sum =
          ∑ j : Fin m, leftoverEval
            ((a - e, e2.image (GluedExt.embed Z m j)) ::
              e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m j u}))
            (Y.image (GluedExt.embed Z m i)) := by
        rw [Fin.sum_univ_def]
      rw [hsum, Finset.sum_eq_single i]
      · simp only [leftoverEval, List.map_cons, List.sum_cons, List.map_map]
        rw [hittingCoord_image_embed_same, sum_toList_eq_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Function.comp_apply]
        congr 1; simpa using hittingCoord_image_embed_same Z m i {u} Y
      · intro j _ hji
        simp only [leftoverEval, List.map_cons, List.sum_cons, List.map_map]
        rw [hittingCoord_image_embed_ne Z m hji, he2Z]
        have h0 : hittingCoord (∅ : Finset V) Y = 0 := by simp [hittingCoord]
        rw [h0, mul_zero, zero_add, sum_toList_eq_sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        dsimp only [Function.comp_apply]
        rw [hittingCoord_singleton_notMem_embed_ne Z m hji (he2d u hu) Y, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · -- Block 4: split pairs
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      have hpZ : p ∈ Z := (Finset.mem_inter.mp hp).2
      have hqZ : q ∉ Z := (Finset.mem_sdiff.mp hq).2
      simp only [leftoverEval, List.map_cons, List.sum_cons, List.map_map]
      have hEall : hittingCoord (insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
          (Finset.univ.image fun j : Fin m => GluedExt.embed Z m j q))
          (Y.image (GluedExt.embed Z m i)) = hittingCoord {p, q} Y := by
        unfold hittingCoord
        have hiff : (Y.image (GluedExt.embed Z m i) ∩
            insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
              (Finset.univ.image fun j : Fin m => GluedExt.embed Z m j q)).Nonempty ↔
            (Y ∩ {p, q}).Nonempty := by
          constructor
          · rintro ⟨x, hx⟩
            rw [Finset.mem_inter, Finset.mem_image, Finset.mem_insert, Finset.mem_image] at hx
            obtain ⟨⟨y, hyY, rfl⟩, hpEq | ⟨j, _, hqEq⟩⟩ := hx
            · by_cases hyZ : y ∈ Z
              · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_mem Z m hpZ] at hpEq
                injection hpEq with hsub
                have hyp : y = p := congrArg Subtype.val hsub
                exact ⟨p, Finset.mem_inter.mpr ⟨hyp ▸ hyY, by simp⟩⟩
              · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_mem Z m hpZ] at hpEq
                exact absurd hpEq (by simp)
            · by_cases hyZ : y ∈ Z
              · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m hqZ] at hqEq
                exact absurd hqEq (by simp)
              · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m hqZ] at hqEq
                injection hqEq with _ hsub
                have hyq : q = y := congrArg Subtype.val hsub
                exact ⟨q, Finset.mem_inter.mpr ⟨hyq ▸ hyY, by simp⟩⟩
          · rintro ⟨y, hy⟩
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy.2 with rfl | rfl
            · refine ⟨GluedExt.embed Z m i y, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy.1, ?_⟩⟩
              exact Finset.mem_insert.mpr (Or.inl (GluedExt.embed_eq_of_mem Z m (j := ⟨0, by omega⟩) hpZ))
            · refine ⟨GluedExt.embed Z m i y, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy.1, ?_⟩⟩
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        by_cases h : (Y ∩ {p, q}).Nonempty <;> simp [hiff, h]
      have hqsing : (List.map (Function.comp (fun x : ℕ × Finset (GluedExt V Z m) =>
          (x.1 : ℝ) * hittingCoord x.2 (Y.image (GluedExt.embed Z m i)))
          (fun j : Fin m => (l_a - l_e, {GluedExt.embed Z m j q}))) (List.finRange m)).sum =
          ((l_a - l_e : ℕ) : ℝ) * hittingCoord {q} Y := by
        have hsum : (List.map (Function.comp (fun x : ℕ × Finset (GluedExt V Z m) =>
            (x.1 : ℝ) * hittingCoord x.2 (Y.image (GluedExt.embed Z m i)))
            (fun j : Fin m => (l_a - l_e, {GluedExt.embed Z m j q}))) (List.finRange m)).sum =
            ∑ j : Fin m, ((l_a - l_e : ℕ) : ℝ) * hittingCoord {GluedExt.embed Z m j q}
              (Y.image (GluedExt.embed Z m i)) := by
          rw [Fin.sum_univ_def]; rfl
        rw [hsum, Finset.sum_eq_single i]
        · congr 1; simpa using hittingCoord_image_embed_same Z m i {q} Y
        · intro j _ hji
          rw [hittingCoord_singleton_notMem_embed_ne Z m hji hqZ Y, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hEall, hqsing]
  -- 4. Combine all terms and match predBudget a l_a U Y!
  rw [hpages, hspine, hleft]
  unfold predBudget
  rw [← sum_inter_add_sum_sdiff U Z (fun u => hittingCoord {u} Y)]
  rw [sum_powersetCard_two_partition U Z (fun e2 => (e : ℝ) * hittingCoord e2 Y + (l_e : ℝ) * ∑ u ∈ e2, hittingCoord {u} Y)]
  rw [sum_powersetCard_two_partition U Z (fun e2 => (a : ℝ) * hittingCoord e2 Y + (l_a : ℝ) * ∑ u ∈ e2, hittingCoord {u} Y)]
  -- Simplify split-pair sums using sum_pair
  have hsp1 : ∀ (c1 c2 : ℝ),
      ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, (c1 * hittingCoord {p, q} Y + c2 * ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Y) =
      c1 * (∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, hittingCoord {p, q} Y) +
      c2 * (∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, hittingCoord {p} Y) +
      c2 * (∑ _p ∈ U ∩ Z, ∑ q ∈ U \ Z, hittingCoord {q} Y) := by
    intro c1 c2
    have hpair : ∀ p ∈ U ∩ Z, ∀ q ∈ U \ Z,
        ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Y = hittingCoord {p} Y + hittingCoord {q} Y := by
      intro p hp q hq
      have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ (Finset.mem_inter.mp hp).2)
      exact Finset.sum_pair hpq
    calc ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, (c1 * hittingCoord {p, q} Y + c2 * ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Y)
      _ = ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, (c1 * hittingCoord {p, q} Y + c2 * hittingCoord {p} Y + c2 * hittingCoord {q} Y) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          rw [hpair p hp q hq]; ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsp1 (e : ℝ) (l_e : ℝ), hsp1 (a : ℝ) (l_a : ℝ)]
  -- Distribute sums cleanly
  have hdist_in : ∀ c1 c2 : ℝ,
      ∑ e2 ∈ (U ∩ Z).powersetCard 2, (c1 * hittingCoord e2 Y + c2 * ∑ u ∈ e2, hittingCoord {u} Y) =
      c1 * (∑ e2 ∈ (U ∩ Z).powersetCard 2, hittingCoord e2 Y) +
      c2 * (∑ e2 ∈ (U ∩ Z).powersetCard 2, ∑ u ∈ e2, hittingCoord {u} Y) := by
    intro c1 c2; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdist_out : ∀ c1 c2 : ℝ,
      ∑ e2 ∈ (U \ Z).powersetCard 2, (c1 * hittingCoord e2 Y + c2 * ∑ u ∈ e2, hittingCoord {u} Y) =
      c1 * (∑ e2 ∈ (U \ Z).powersetCard 2, hittingCoord e2 Y) +
      c2 * (∑ e2 ∈ (U \ Z).powersetCard 2, ∑ u ∈ e2, hittingCoord {u} Y) := by
    intro c1 c2; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdist_in, hdist_in, hdist_out, hdist_out, hdist_out]
  have hsp_rem : ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
      (((a - e : ℕ) : ℝ) * hittingCoord {p, q} Y + ((l_a - l_e : ℕ) : ℝ) * hittingCoord {q} Y) =
      ((a - e : ℕ) : ℝ) * (∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, hittingCoord {p, q} Y) +
      ((l_a - l_e : ℕ) : ℝ) * (∑ _p ∈ U ∩ Z, ∑ q ∈ U \ Z, hittingCoord {q} Y) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsp_p : ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((e : ℝ) + (l_e : ℝ)) * hittingCoord {p} Y =
      ((e : ℝ) + (l_e : ℝ)) * (∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, hittingCoord {p} Y) := by
    simp only [← Finset.mul_sum]
  rw [hsp_rem, hsp_p]
  have hm1 : 1 ≤ m := by omega
  have h2m1 : 1 ≤ 2 * m := by omega
  have ha_R : (a : ℝ) = (2 * (m : ℝ) - 1) * (e : ℝ) := by
    have : (a : ℝ) = ((2 * m - 1) * e : ℕ) := by exact_mod_cast ha
    rw [this]; push_cast [Nat.cast_sub h2m1]; ring
  have hsplit_R : (l_a : ℝ) = ((m : ℝ) - 1) * (e : ℝ) + (m : ℝ) * (l_e : ℝ) := by
    have : (l_a : ℝ) = ((m - 1) * e + m * l_e : ℕ) := by exact_mod_cast hsplit
    rw [this]; push_cast [Nat.cast_sub hm1]; ring
  push_cast [Nat.cast_sub hm1, Nat.cast_sub he_le_a, Nat.cast_sub hinside,
    Nat.cast_sub houtside, Nat.cast_sub h2m1]
  rw [ha_R, hsplit_R]
  ring

/-- Key full-union CI identity for a predicate budget transition (Step 3c). -/
lemma predBudget_step_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m)
    (ha : a = (2 * m - 1) * e)
    (hsplit : l_a = (m - 1) * e + m * l_e)
    (hinside : (2 * m - 1) * l_e ≤ l_a)
    (houtside : l_e ≤ l_a)
    (U : Finset V) :
    (∑ j : Fin m, predBudget e l_e (U.image (GluedExt.embed Z m j)) Finset.univ) +
    ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) Finset.univ +
    leftoverEval (predBudgetLeftover Z hm e l_e a l_a U) Finset.univ =
    (m : ℝ) * predBudget a l_a U Finset.univ - ((m : ℝ) - 1) * predBudget a l_a U Z := by
  have he_le_a : e ≤ a := by
    have h1 : 1 ≤ 2 * m - 1 := by omega
    rw [ha]
    exact (Nat.one_mul e).symm.trans_le (Nat.mul_le_mul_right e h1)
  -- Evaluate predBudget a l_a U Z
  have hpb_Z : predBudget a l_a U Z =
      (a : ℝ) * ((U ∩ Z).card : ℝ) +
      ((a : ℝ) + 2 * (l_a : ℝ)) * (((U ∩ Z).powersetCard 2).card : ℝ) +
      ((a : ℝ) + (l_a : ℝ)) * (((U ∩ Z).card : ℝ) * ((U \ Z).card : ℝ)) := by
    unfold predBudget
    rw [← sum_inter_add_sum_sdiff U Z]
    have hs1 : ∑ u ∈ U ∩ Z, hittingCoord {u} Z = ((U ∩ Z).card : ℝ) := by
      have : ∀ u ∈ U ∩ Z, hittingCoord {u} Z = 1 := fun u hu => by
        simp [hittingCoord_singleton, (Finset.mem_inter.mp hu).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs2 : ∑ u ∈ U \ Z, hittingCoord {u} Z = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [hittingCoord_singleton, (Finset.mem_sdiff.mp hu).2]
    rw [hs1, hs2, add_zero, sum_powersetCard_two_partition U Z]
    have hp1 : ∑ e2 ∈ (U ∩ Z).powersetCard 2,
        ((a : ℝ) * hittingCoord e2 Z + (l_a : ℝ) * ∑ u ∈ e2, hittingCoord {u} Z) =
        ((a : ℝ) + 2 * (l_a : ℝ)) * (((U ∩ Z).powersetCard 2).card : ℝ) := by
      have hcongr : ∀ e2 ∈ (U ∩ Z).powersetCard 2,
          (a : ℝ) * hittingCoord e2 Z + (l_a : ℝ) * ∑ u ∈ e2, hittingCoord {u} Z =
          (a : ℝ) + 2 * (l_a : ℝ) := by
        intro e2 he2
        have hsub : e2 ⊆ Z := (Finset.mem_powersetCard.mp he2).1.trans Finset.inter_subset_right
        have h2c : e2.card = 2 := (Finset.mem_powersetCard.mp he2).2
        have hne : (Z ∩ e2).Nonempty := by
          rw [Finset.inter_eq_right.mpr hsub]; exact Finset.card_pos.mp (by omega)
        have hu : ∑ u ∈ e2, hittingCoord {u} Z = 2 := by
          have : ∀ u ∈ e2, hittingCoord {u} Z = 1 := fun u hu => by simp [hittingCoord_singleton, hsub hu]
          rw [Finset.sum_congr rfl this, Finset.sum_const, h2c]; norm_num
        have he2Z : hittingCoord e2 Z = 1 := by simp [hittingCoord, hne]
        rw [he2Z, hu]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hp2 : ∑ e2 ∈ (U \ Z).powersetCard 2,
        ((a : ℝ) * hittingCoord e2 Z + (l_a : ℝ) * ∑ u ∈ e2, hittingCoord {u} Z) = 0 := by
      refine Finset.sum_eq_zero fun e2 he2 => ?_
      have hd : ∀ u ∈ e2, u ∉ Z := fun u hu => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp he2).1 hu)).2
      have hdisj : ¬ (Z ∩ e2).Nonempty := by
        rintro ⟨x, hx⟩; exact hd x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      have hu : ∑ u ∈ e2, hittingCoord {u} Z = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [hittingCoord_singleton, hd u hu]
      have he2Z : hittingCoord e2 Z = 0 := by simp [hittingCoord, hdisj]
      rw [he2Z, hu]; ring
    have hp3 : ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
        ((a : ℝ) * hittingCoord {p, q} Z + (l_a : ℝ) * ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Z) =
        ((a : ℝ) + (l_a : ℝ)) * (((U ∩ Z).card : ℝ) * ((U \ Z).card : ℝ)) := by
      have hcongr : ∀ p ∈ U ∩ Z, ∀ q ∈ U \ Z,
          (a : ℝ) * hittingCoord {p, q} Z + (l_a : ℝ) * ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Z =
          (a : ℝ) + (l_a : ℝ) := by
        intro p hp q hq
        have hpZ : p ∈ Z := (Finset.mem_inter.mp hp).2
        have hqZ : q ∉ Z := (Finset.mem_sdiff.mp hq).2
        have hpq : p ≠ q := fun h => hqZ (h ▸ hpZ)
        have hne : (Z ∩ {p, q}).Nonempty := ⟨p, Finset.mem_inter.mpr ⟨hpZ, by simp⟩⟩
        rw [Finset.sum_pair hpq]
        have hpairZ : hittingCoord ({p, q} : Finset V) Z = 1 := by simp [hittingCoord, hne]
        rw [hpairZ, hittingCoord_singleton, hittingCoord_singleton]
        simp only [hpZ, hqZ, ↓reduceIte]; ring
      calc ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z, ((a : ℝ) * hittingCoord {p, q} Z + (l_a : ℝ) * ∑ u ∈ ({p, q} : Finset V), hittingCoord {u} Z)
        _ = ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, ((a : ℝ) + (l_a : ℝ)) :=
            Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hcongr p hp q hq
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hp1, hp2, hp3]; ring
  -- Evaluate leftoverEval on Finset.univ
  have hleft_univ : leftoverEval (predBudgetLeftover Z hm e l_e a l_a U) Finset.univ =
      (m : ℝ) * ((a - e : ℕ) : ℝ) * ((U \ Z).card : ℝ) +
      2 * ((l_a - (2 * m - 1) * l_e : ℕ) : ℝ) * (((U ∩ Z).powersetCard 2).card : ℝ) +
      (m : ℝ) * (((a - e : ℕ) : ℝ) + 2 * ((l_a - l_e : ℕ) : ℝ)) * (((U \ Z).powersetCard 2).card : ℝ) +
      (((a - e : ℕ) : ℝ) + (m : ℝ) * ((l_a - l_e : ℕ) : ℝ)) * (((U ∩ Z).card : ℝ) * ((U \ Z).card : ℝ)) := by
    unfold predBudgetLeftover
    simp only [leftoverEval_append, leftoverEval_flatMap, sum_toList_eq_sum]
    have hb1 : ∑ u ∈ U \ Z, leftoverEval ((List.finRange m).map fun i => (a - e, {GluedExt.embed Z m i u})) Finset.univ =
        (m : ℝ) * ((a - e : ℕ) : ℝ) * ((U \ Z).card : ℝ) := by
      have h1 : ∀ u ∈ U \ Z, leftoverEval ((List.finRange m).map fun i => (a - e, {GluedExt.embed Z m i u})) Finset.univ =
          (m : ℝ) * ((a - e : ℕ) : ℝ) := by
        intro u _
        simp only [leftoverEval, List.map_map]
        have hsum : (List.map (Function.comp (fun x : ℕ × Finset (GluedExt V Z m) =>
            (x.1 : ℝ) * hittingCoord x.2 Finset.univ)
            (fun i : Fin m => (a - e, {GluedExt.embed Z m i u}))) (List.finRange m)).sum =
            ∑ i : Fin m, ((a - e : ℕ) : ℝ) * hittingCoord {GluedExt.embed Z m i u} Finset.univ := by
          rw [Fin.sum_univ_def]; rfl
        rw [hsum]; simp [hittingCoord]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have hb2 : ∑ e2 ∈ (U ∩ Z).powersetCard 2,
        leftoverEval (e2.toList.map fun u => (l_a - (2 * m - 1) * l_e, {GluedExt.embed Z m ⟨0, by omega⟩ u})) Finset.univ =
        2 * ((l_a - (2 * m - 1) * l_e : ℕ) : ℝ) * (((U ∩ Z).powersetCard 2).card : ℝ) := by
      have h1 : ∀ e2 ∈ (U ∩ Z).powersetCard 2,
          leftoverEval (e2.toList.map fun u => (l_a - (2 * m - 1) * l_e, {GluedExt.embed Z m ⟨0, by omega⟩ u})) Finset.univ =
          2 * ((l_a - (2 * m - 1) * l_e : ℕ) : ℝ) := by
        intro e2 he2
        simp only [leftoverEval, List.map_map]
        rw [sum_toList_eq_sum]
        have h2c : e2.card = 2 := (Finset.mem_powersetCard.mp he2).2
        simp [hittingCoord, h2c]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have hb3 : ∑ e2 ∈ (U \ Z).powersetCard 2,
        (List.map (fun i : Fin m => leftoverEval
          ((a - e, e2.image (GluedExt.embed Z m i)) ::
            e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u})) Finset.univ)
          (List.finRange m)).sum =
        (m : ℝ) * (((a - e : ℕ) : ℝ) + 2 * ((l_a - l_e : ℕ) : ℝ)) * (((U \ Z).powersetCard 2).card : ℝ) := by
      have h1 : ∀ e2 ∈ (U \ Z).powersetCard 2,
          (List.map (fun i : Fin m => leftoverEval
            ((a - e, e2.image (GluedExt.embed Z m i)) ::
              e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u})) Finset.univ)
            (List.finRange m)).sum =
          (m : ℝ) * (((a - e : ℕ) : ℝ) + 2 * ((l_a - l_e : ℕ) : ℝ)) := by
        intro e2 he2
        have h2c : e2.card = 2 := (Finset.mem_powersetCard.mp he2).2
        have hne : e2.Nonempty := Finset.card_pos.mp (by omega)
        have hsum : (List.map (fun i : Fin m => leftoverEval
            ((a - e, e2.image (GluedExt.embed Z m i)) ::
              e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u})) Finset.univ)
            (List.finRange m)).sum =
            ∑ i : Fin m, leftoverEval
              ((a - e, e2.image (GluedExt.embed Z m i)) ::
                e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u})) Finset.univ := by
          rw [Fin.sum_univ_def]
        rw [hsum]
        have hinner : ∀ i : Fin m, leftoverEval
            ((a - e, e2.image (GluedExt.embed Z m i)) ::
              e2.toList.map fun u => (l_a - l_e, {GluedExt.embed Z m i u})) Finset.univ =
            ((a - e : ℕ) : ℝ) + 2 * ((l_a - l_e : ℕ) : ℝ) := by
          intro i
          simp only [leftoverEval, List.map_cons, List.sum_cons, List.map_map]
          have hhi : hittingCoord (e2.image (GluedExt.embed Z m i)) Finset.univ = 1 := by
            simp [hittingCoord, Finset.image_nonempty.mpr hne]
          rw [hhi, mul_one, sum_toList_eq_sum]
          simp [hittingCoord_singleton, h2c]
        simp [hinner]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have hb4 : ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
        leftoverEval ((a - e, insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
          (Finset.univ.image fun i : Fin m => GluedExt.embed Z m i q)) ::
          (List.finRange m).map fun i => (l_a - l_e, {GluedExt.embed Z m i q})) Finset.univ =
        (((a - e : ℕ) : ℝ) + (m : ℝ) * ((l_a - l_e : ℕ) : ℝ)) * (((U ∩ Z).card : ℝ) * ((U \ Z).card : ℝ)) := by
      have h1 : ∀ p ∈ U ∩ Z, ∀ q ∈ U \ Z,
          leftoverEval ((a - e, insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
            (Finset.univ.image fun i : Fin m => GluedExt.embed Z m i q)) ::
            (List.finRange m).map fun i => (l_a - l_e, {GluedExt.embed Z m i q})) Finset.univ =
          ((a - e : ℕ) : ℝ) + (m : ℝ) * ((l_a - l_e : ℕ) : ℝ) := by
        intro p _ q _
        simp only [leftoverEval, List.map_cons, List.sum_cons, List.map_map]
        have hhi : hittingCoord (insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
            (Finset.univ.image fun i : Fin m => GluedExt.embed Z m i q)) Finset.univ = 1 := by
          simp [hittingCoord]
        rw [hhi, mul_one]
        have hsum : (List.map (Function.comp (fun x : ℕ × Finset (GluedExt V Z m) =>
            (x.1 : ℝ) * hittingCoord x.2 Finset.univ)
            (fun i : Fin m => (l_a - l_e, {GluedExt.embed Z m i q}))) (List.finRange m)).sum =
            ∑ i : Fin m, ((l_a - l_e : ℕ) : ℝ) * hittingCoord {GluedExt.embed Z m i q} Finset.univ := by
          rw [Fin.sum_univ_def]; rfl
        rw [hsum]; simp [hittingCoord]
      calc ∑ p ∈ U ∩ Z, ∑ q ∈ U \ Z,
          leftoverEval ((a - e, insert (GluedExt.embed Z m ⟨0, by omega⟩ p)
            (Finset.univ.image fun i : Fin m => GluedExt.embed Z m i q)) ::
            (List.finRange m).map fun i => (l_a - l_e, {GluedExt.embed Z m i q})) Finset.univ
        _ = ∑ p ∈ U ∩ Z, ∑ _q ∈ U \ Z, (((a - e : ℕ) : ℝ) + (m : ℝ) * ((l_a - l_e : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hb1, hb2, hb3, hb4]
  -- Card identities for U and U.powersetCard 2
  have hcard_U : (U.card : ℝ) = ((U ∩ Z).card : ℝ) + ((U \ Z).card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff U Z).symm
  have hcard_p2 : ((U.powersetCard 2).card : ℝ) =
      (((U ∩ Z).powersetCard 2).card : ℝ) + (((U \ Z).powersetCard 2).card : ℝ) +
      ((U ∩ Z).card : ℝ) * ((U \ Z).card : ℝ) := by
    have := sum_powersetCard_two_partition U Z (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  -- Evaluate LHS sums using hpb_univ
  have hlhs_pages : ∑ j : Fin m, predBudget e l_e (U.image (GluedExt.embed Z m j)) Finset.univ =
      (m : ℝ) * ((e : ℝ) * (U.card : ℝ) + ((e : ℝ) + 2 * (l_e : ℝ)) * ((U.powersetCard 2).card : ℝ)) := by
    have hcongr : ∀ j : Fin m, predBudget e l_e (U.image (GluedExt.embed Z m j)) Finset.univ =
        (e : ℝ) * (U.card : ℝ) + ((e : ℝ) + 2 * (l_e : ℝ)) * ((U.powersetCard 2).card : ℝ) := by
      intro j
      rw [predBudget_univ, Finset.card_image_of_injective _ (GluedExt.embed Z m j).injective,
        Finset.card_powersetCard, Finset.card_image_of_injective _ (GluedExt.embed Z m j).injective,
        ← Finset.card_powersetCard]
    simp [hcongr]; ring
  have hlhs_spine : predBudget e l_e ((U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) Finset.univ =
      (e : ℝ) * ((U ∩ Z).card : ℝ) + ((e : ℝ) + 2 * (l_e : ℝ)) * (((U ∩ Z).powersetCard 2).card : ℝ) := by
    rw [predBudget_univ, Finset.card_image_of_injective _ (GluedExt.embed Z m ⟨0, by omega⟩).injective,
      Finset.card_powersetCard, Finset.card_image_of_injective _ (GluedExt.embed Z m ⟨0, by omega⟩).injective,
      ← Finset.card_powersetCard]
  rw [hlhs_pages, hlhs_spine, hleft_univ, predBudget_univ, hpb_Z, hcard_U, hcard_p2]
  have hm1 : 1 ≤ m := by omega
  have h2m1 : 1 ≤ 2 * m := by omega
  have ha_R : (a : ℝ) = (2 * (m : ℝ) - 1) * (e : ℝ) := by
    have : (a : ℝ) = ((2 * m - 1) * e : ℕ) := by exact_mod_cast ha
    rw [this]; push_cast [Nat.cast_sub h2m1]; ring
  have hsplit_R : (l_a : ℝ) = ((m : ℝ) - 1) * (e : ℝ) + (m : ℝ) * (l_e : ℝ) := by
    have : (l_a : ℝ) = ((m - 1) * e + m * l_e : ℕ) := by exact_mod_cast hsplit
    rw [this]; push_cast [Nat.cast_sub hm1]; ring
  push_cast [Nat.cast_sub hm1, Nat.cast_sub he_le_a, Nat.cast_sub hinside,
    Nat.cast_sub houtside, Nat.cast_sub h2m1]
  rw [ha_R, hsplit_R]
  ring

/-! ### 5. Inductive Copy Step (Steps 3a–3c) -/

/-- Lift a single leaf `ℓ` to page `i` of `GluedExt V Z m`. -/
def CopyLeaf.liftPage {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) (m : ℕ) (i : Fin m) (ℓ : CopyLeaf V) : CopyLeaf (GluedExt V Z m) where
  partSet := ℓ.partSet.image (GluedExt.embed Z m i)
  dealer := GluedExt.embed Z m i ℓ.dealer
  v X := ℓ.v (GluedExt.pageProj Z m i X)
  v_empty := by
    have : GluedExt.pageProj Z m i ∅ = ∅ := by ext x; simp [GluedExt.mem_pageProj]
    rw [this, ℓ.v_empty]
  v_partSet := by
    rw [GluedExt.pageProj_embed_same, ℓ.v_partSet]
  v_mono A B hAB := ℓ.v_mono fun x hx => by
    rw [GluedExt.mem_pageProj] at hx ⊢; exact hAB hx
  v_le_one A := ℓ.v_le_one _
  v_inter A := by
    have hEq : GluedExt.pageProj Z m i (A ∩ ℓ.partSet.image (GluedExt.embed Z m i)) =
        GluedExt.pageProj Z m i A ∩ ℓ.partSet := by
      ext x
      simp only [GluedExt.mem_pageProj, Finset.mem_inter, GluedExt.mem_image_embed_iff]
    rw [hEq, ℓ.v_inter]

/-- Lift an undesignated predicate `α` to page `i`. -/
def SignedPred.liftPage {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) (m : ℕ) (i : Fin m) (α : SignedPred V) : SignedPred (GluedExt V Z m) where
  sign := α.sign
  sign_valid := α.sign_valid
  support := α.support.image (GluedExt.embed Z m i)
  v X := α.v (GluedExt.pageProj Z m i X)
  v_empty := by
    have : GluedExt.pageProj Z m i ∅ = ∅ := by ext x; simp [GluedExt.mem_pageProj]
    rw [this, α.v_empty]
  v_mono A B hAB := α.v_mono fun x hx => by
    rw [GluedExt.mem_pageProj] at hx ⊢; exact hAB hx
  v_le_one A := α.v_le_one _
  v_inter A := by
    have hEq : GluedExt.pageProj Z m i (A ∩ α.support.image (GluedExt.embed Z m i)) =
        GluedExt.pageProj Z m i A ∩ α.support := by
      ext x
      simp only [GluedExt.mem_pageProj, Finset.mem_inter, GluedExt.mem_image_embed_iff]
    rw [hEq, α.v_inter]

/-- Create a spine copy of a predicate `(σ, U, v)` with opposite sign `-σ` and support `U ∩ Z`. -/
def mkSpinePred {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m)
    (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (U : Finset V) (v : Finset V → ℕ)
    (hv0 : v ∅ = 0) (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B)
    (hv1 : ∀ A, v A ≤ 1) (hvU : ∀ A, v (A ∩ U) = v A) :
    SignedPred (GluedExt V Z m) where
  sign := -σ
  sign_valid := by rcases hσ with rfl | rfl <;> simp
  support := (U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)
  v X := v (GluedExt.spineTrace Z m X)
  v_empty := by
    have : GluedExt.spineTrace Z m (∅ : Finset (GluedExt V Z m)) = ∅ := by
      ext x; simp [GluedExt.mem_spineTrace]
    rw [this, hv0]
  v_mono A B hAB := hvmono fun x hx => by
    rw [GluedExt.mem_spineTrace] at hx ⊢
    exact ⟨hx.1, hAB hx.2⟩
  v_le_one A := hv1 _
  v_inter A := by
    have hEq : GluedExt.spineTrace Z m (A ∩ (U ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) =
        GluedExt.spineTrace Z m A ∩ U := by
      ext x
      simp only [GluedExt.mem_spineTrace, Finset.mem_inter]
      constructor
      · rintro ⟨hxZ, hxA, hxImg⟩
        refine ⟨⟨hxZ, hxA⟩, ?_⟩
        rw [← GluedExt.embed_of_mem Z m (i := ⟨0, by omega⟩) hxZ,
          GluedExt.mem_image_embed_iff, Finset.mem_inter] at hxImg
        exact hxImg.1
      · rintro ⟨⟨hxZ, hxA⟩, hxU⟩
        refine ⟨hxZ, hxA, ?_⟩
        rw [← GluedExt.embed_of_mem Z m (i := ⟨0, by omega⟩) hxZ,
          GluedExt.mem_image_embed_iff, Finset.mem_inter]
        exact ⟨hxU, hxZ⟩
    rw [hEq, hvU]

/-- Step 3a: lift a dealer class `c` along spine `Z` (merge if `q_c(Z) = 1`, split if `q_c(Z) = 0`). -/
noncomputable def DealerClass.step {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (c : DealerClass V) :
    List (DealerClass (GluedExt V Z m)) :=
  if c.q Z = 1 then
    [{ leaves := c.leaves.flatMap fun ℓ => (List.finRange m).map fun i => ℓ.liftPage Z m i
       nonempty := by
         obtain ⟨ℓ, hℓ⟩ := List.exists_mem_of_ne_nil c.leaves c.nonempty
         intro h
         have : ℓ.liftPage Z m ⟨0, by omega⟩ ∈
             c.leaves.flatMap fun ℓ => (List.finRange m).map fun i => ℓ.liftPage Z m i :=
           List.mem_flatMap.mpr ⟨ℓ, hℓ, List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩⟩
         rw [h] at this; simp at this }]
  else
    (List.finRange m).map fun i =>
      { leaves := c.leaves.map fun ℓ => ℓ.liftPage Z m i
        nonempty := by simp [c.nonempty] }

lemma DealerClass.step_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (c : DealerClass V)
    (i : Fin m) (Y : Finset V) :
    ((c.step Z hm).map fun c' => (c'.q (Y.image (GluedExt.embed Z m i)) : ℝ)).sum =
      (c.q Y : ℝ) := by
  classical
  unfold DealerClass.step
  split_ifs with hqZ
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    unfold DealerClass.q
    have hiff : (∃ ℓ' ∈ c.leaves.flatMap (fun ℓ => (List.finRange m).map fun j => ℓ.liftPage Z m j),
        ℓ'.dealer ∈ Y.image (GluedExt.embed Z m i) ∨ ℓ'.v (Y.image (GluedExt.embed Z m i)) = 1) ↔
        (∃ ℓ ∈ c.leaves, ℓ.dealer ∈ Y ∨ ℓ.v Y = 1) := by
      constructor
      · rintro ⟨_, hmem, htrig⟩
        rw [List.mem_flatMap] at hmem
        obtain ⟨ℓ, hℓ, hjmem⟩ := hmem
        rw [List.mem_map] at hjmem
        obtain ⟨j, _, rfl⟩ := hjmem
        rcases htrig with hd | hv
        · dsimp [CopyLeaf.liftPage] at hd
          by_cases hji : j = i
          · subst hji
            rw [GluedExt.mem_image_embed_iff] at hd
            exact ⟨ℓ, hℓ, Or.inl hd⟩
          · rw [Finset.mem_image] at hd
            obtain ⟨y, hyY, heq⟩ := hd
            by_cases hdZ : ℓ.dealer ∈ Z <;> by_cases hyZ : y ∈ Z
            · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_mem Z m hdZ] at heq
              injection heq with hsub
              have : y = ℓ.dealer := congrArg Subtype.val hsub
              exact ⟨ℓ, hℓ, Or.inl (this ▸ hyY)⟩
            · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_mem Z m hdZ] at heq
              exact absurd heq (by simp)
            · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m hdZ] at heq
              exact absurd heq (by simp)
            · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m hdZ] at heq
              injection heq with hij _
              exact absurd hij.symm hji
        · dsimp [CopyLeaf.liftPage] at hv
          by_cases hji : j = i
          · subst hji
            rw [GluedExt.pageProj_embed_same] at hv
            exact ⟨ℓ, hℓ, Or.inr hv⟩
          · rw [GluedExt.pageProj_embed_ne Z m hji] at hv
            have hmono := ℓ.v_mono (Finset.inter_subset_left (s₁ := Y) (s₂ := Z))
            have hle1 := ℓ.v_le_one Y
            exact ⟨ℓ, hℓ, Or.inr (by omega)⟩
      · rintro ⟨ℓ, hℓ, hd | hv⟩
        · refine ⟨ℓ.liftPage Z m i, List.mem_flatMap.mpr ⟨ℓ, hℓ,
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩, Or.inl ?_⟩
          dsimp [CopyLeaf.liftPage]
          exact Finset.mem_image_of_mem _ hd
        · refine ⟨ℓ.liftPage Z m i, List.mem_flatMap.mpr ⟨ℓ, hℓ,
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩, Or.inr ?_⟩
          dsimp [CopyLeaf.liftPage]
          rwa [GluedExt.pageProj_embed_same]
    simp only [hiff]
  · simp only [List.map_map]
    have hsum : (List.map (Function.comp (fun c' : DealerClass (GluedExt V Z m) =>
        (c'.q (Y.image (GluedExt.embed Z m i)) : ℝ))
        (fun j : Fin m => DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m j)
          (by simp [c.nonempty]))) (List.finRange m)).sum =
        ∑ j : Fin m, ((DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m j)
          (by simp [c.nonempty])).q (Y.image (GluedExt.embed Z m i)) : ℝ) := by
      rw [Fin.sum_univ_def]; rfl
    rw [hsum, Finset.sum_eq_single i]
    · congr 1
      unfold DealerClass.q
      have hiff : (∃ ℓ' ∈ c.leaves.map (fun ℓ => ℓ.liftPage Z m i),
          ℓ'.dealer ∈ Y.image (GluedExt.embed Z m i) ∨ ℓ'.v (Y.image (GluedExt.embed Z m i)) = 1) ↔
          (∃ ℓ ∈ c.leaves, ℓ.dealer ∈ Y ∨ ℓ.v Y = 1) := by
        simp [CopyLeaf.liftPage, GluedExt.pageProj_embed_same]
      simp only [hiff]
    · intro j _ hji
      have h0 : (DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m j)
          (by simp [c.nonempty])).q (Y.image (GluedExt.embed Z m i)) = 0 := by
        rw [DealerClass.q_eq_zero_iff]
        rintro ⟨_, hmem, htrig⟩
        rw [List.mem_map] at hmem
        obtain ⟨ℓ, hℓ, rfl⟩ := hmem
        rcases htrig with hd | hv
        · dsimp [CopyLeaf.liftPage] at hd
          rw [Finset.mem_image] at hd
          obtain ⟨y, _, heq⟩ := hd
          by_cases hdZ : ℓ.dealer ∈ Z
          · exact hqZ ((c.q_eq_one_iff Z).mpr ⟨ℓ, hℓ, Or.inl hdZ⟩)
          · by_cases hyZ : y ∈ Z
            · rw [GluedExt.embed_of_mem Z m hyZ, GluedExt.embed_of_notMem Z m hdZ] at heq
              exact absurd heq (by simp)
            · rw [GluedExt.embed_of_notMem Z m hyZ, GluedExt.embed_of_notMem Z m hdZ] at heq
              injection heq with hij _
              exact hji hij.symm
        · dsimp [CopyLeaf.liftPage] at hv
          rw [GluedExt.pageProj_embed_ne Z m hji] at hv
          have hmono := ℓ.v_mono (Finset.inter_subset_right (s₁ := Y) (s₂ := Z))
          have hle1 := ℓ.v_le_one Z
          exact hqZ ((c.q_eq_one_iff Z).mpr ⟨ℓ, hℓ, Or.inr (by omega)⟩)
      simp [h0]
    · intro hi; exact absurd (Finset.mem_univ i) hi

lemma DealerClass.step_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (c : DealerClass V) :
    ((c.step Z hm).map fun c' => (c'.q Finset.univ : ℝ)).sum =
      (m : ℝ) * (c.q Finset.univ : ℝ) - ((m : ℝ) - 1) * (c.q Z : ℝ) := by
  unfold DealerClass.step
  split_ifs with hqZ
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      DealerClass.q_univ, hqZ, Nat.cast_one]
    ring
  · have hqZ0 : c.q Z = 0 := by
      classical unfold DealerClass.q at hqZ ⊢; split_ifs at hqZ ⊢ <;> omega
    simp only [List.map_map]
    have hsum : (List.map (Function.comp (fun c' : DealerClass (GluedExt V Z m) =>
        (c'.q Finset.univ : ℝ))
        (fun j : Fin m => DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m j)
          (by simp [c.nonempty]))) (List.finRange m)).sum =
        ∑ j : Fin m, ((DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m j)
          (by simp [c.nonempty])).q Finset.univ : ℝ) := by
      rw [Fin.sum_univ_def]; rfl
    rw [hsum]
    simp [DealerClass.q_univ, hqZ0]

/-- Full inductive state transition `stepState` from `(a, l_a)` to `(e, l_e)` along spine `Z`. -/
noncomputable def CopyState.step {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (e l_e a l_a : ℕ) (st : CopyState V) :
    CopyState (GluedExt V Z m) where
  classes := st.classes.flatMap fun c => c.step Z hm
  undesig :=
    (st.classes.flatMap fun c => c.leaves.flatMap fun ℓ =>
      List.replicate (m - 1) (mkSpinePred Z hm (-1) (Or.inl rfl) ℓ.partSet ℓ.v
        ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter)) ++
    (st.undesig.flatMap fun α =>
      ((List.finRange m).map fun i => α.liftPage Z m i) ++
      List.replicate (m - 1) (mkSpinePred Z hm α.sign α.sign_valid α.support α.v
        α.v_empty α.v_mono α.v_le_one α.v_inter))
  leftover :=
    (st.leftover.flatMap fun p => liftCoord Z m p.1 p.2) ++
    (st.classes.flatMap fun c => c.leaves.flatMap fun ℓ =>
      predBudgetLeftover Z hm e l_e a l_a ℓ.partSet) ++
    (st.undesig.flatMap fun α =>
      predBudgetLeftover Z hm e l_e a l_a α.support)

/-- Helper: flattening leaves of `c.step` gives all page copies of `c.leaves` in either case. -/
lemma DealerClass.step_leaves_sum {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m : ℕ} (hm : 2 ≤ m) (c : DealerClass V)
    (f : CopyLeaf (GluedExt V Z m) → ℝ) :
    ((c.step Z hm).map fun c' => (c'.leaves.map f).sum).sum =
      (c.leaves.map fun ℓ => ∑ i : Fin m, f (ℓ.liftPage Z m i)).sum := by
  unfold DealerClass.step
  split_ifs
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_flatMap, list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    simp only [List.map_map]
    rw [Fin.sum_univ_def]; rfl
  · simp only [List.map_map]
    have hsum : (List.map (Function.comp (fun c' : DealerClass (GluedExt V Z m) => (c'.leaves.map f).sum)
        (fun i : Fin m => DealerClass.mk (c.leaves.map fun ℓ => ℓ.liftPage Z m i)
          (by simp [c.nonempty]))) (List.finRange m)).sum =
        ∑ i : Fin m, (c.leaves.map fun ℓ => f (ℓ.liftPage Z m i)).sum := by
      rw [Fin.sum_univ_def]
      simp [Function.comp_def]
    rw [hsum]
    clear * -
    induction c.leaves with
    | nil => simp
    | cons ℓ rest ih => simp [Finset.sum_add_distrib, ih]

/-- `Q_eval` preserves single-page marginals and full-union CI. -/
lemma CopyState.step_Q_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m) (st : CopyState V)
    (i : Fin m) (Y : Finset V) :
    (st.step Z hm e l_e a l_a).Q_eval (Y.image (GluedExt.embed Z m i)) = st.Q_eval Y := by
  unfold CopyState.Q_eval CopyState.step
  simp only [List.map_flatMap, list_sum_flatMap]
  congr 1
  exact List.map_congr_left fun c _ => c.step_marginals Z hm i Y

lemma CopyState.step_Q_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m) (st : CopyState V) :
    (st.step Z hm e l_e a l_a).Q_eval Finset.univ =
      (m : ℝ) * st.Q_eval Finset.univ - ((m : ℝ) - 1) * st.Q_eval Z := by
  unfold CopyState.Q_eval CopyState.step
  simp only [List.map_flatMap, list_sum_flatMap]
  have h : ∀ (C : List (DealerClass V)),
      (C.map fun c => ((c.step Z hm).map fun c' => (c'.q Finset.univ : ℝ)).sum).sum =
      (m : ℝ) * (C.map fun c => (c.q Finset.univ : ℝ)).sum -
      ((m : ℝ) - 1) * (C.map fun c => (c.q Z : ℝ)).sum := by
    intro C; induction C with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, c.step_fullCI Z hm, ih]; ring
  exact h st.classes

/-- `F_eval` satisfies Eq. (9): `F_j(X) = ∑_i F_{j-1}(X_i) - (m - 1) F_{j-1}(T)`. -/
lemma CopyState.step_F_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m) (st : CopyState V)
    (X : Finset (GluedExt V Z m)) :
    (st.step Z hm e l_e a l_a).F_eval X =
      (∑ i : Fin m, st.F_eval (GluedExt.pageProj Z m i X)) -
      ((m - 1 : ℕ) : ℝ) * st.F_eval (GluedExt.spineTrace Z m X) := by
  unfold CopyState.F_eval CopyState.step
  simp only [List.map_flatMap, list_sum_flatMap, List.map_append, List.sum_append,
    List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hc_step : (st.classes.map fun c =>
      ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum).sum).sum =
      ∑ i : Fin m, (st.classes.map fun c =>
        (c.leaves.map fun ℓ => (ℓ.v (GluedExt.pageProj Z m i X) : ℝ)).sum).sum := by
    have h1 : ∀ c : DealerClass V,
        ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum).sum =
        (c.leaves.map fun ℓ => ∑ i : Fin m, (ℓ.v (GluedExt.pageProj Z m i X) : ℝ)).sum :=
      fun c => c.step_leaves_sum Z hm (fun ℓ => (ℓ.v X : ℝ))
    simp only [h1]
    clear h1
    induction st.classes with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      clear ih
      induction c.leaves with
      | nil => simp
      | cons ℓ ls ihl => simp [Finset.sum_add_distrib, ihl]
  have hc_spine : (st.classes.map fun c => (c.leaves.map fun ℓ =>
      ((m - 1 : ℕ) : ℝ) * ((mkSpinePred Z hm (-1) (Or.inl rfl) ℓ.partSet ℓ.v
        ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter).sign *
        ((mkSpinePred Z hm (-1) (Or.inl rfl) ℓ.partSet ℓ.v
          ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter).v X : ℝ))).sum).sum =
      ((m - 1 : ℕ) : ℝ) * (st.classes.map fun c =>
        (c.leaves.map fun ℓ => (ℓ.v (GluedExt.spineTrace Z m X) : ℝ)).sum).sum := by
    simp only [mkSpinePred, neg_neg, Int.cast_one, one_mul]
    clear hc_step
    induction st.classes with
    | nil => simp
    | cons c cs ih =>
      have hls : (c.leaves.map fun ℓ => ((m - 1 : ℕ) : ℝ) * (ℓ.v (GluedExt.spineTrace Z m X) : ℝ)).sum =
          ((m - 1 : ℕ) : ℝ) * (c.leaves.map fun ℓ => (ℓ.v (GluedExt.spineTrace Z m X) : ℝ)).sum := by
        induction c.leaves with
        | nil => simp
        | cons ℓ ls ihl => simp only [List.map_cons, List.sum_cons, ihl]; ring
      simp only [List.map_cons, List.sum_cons, hls, ih]; ring
  have hu_step : (st.undesig.map fun α =>
      (((List.finRange m).map fun i => α.liftPage Z m i).map fun α' => (α'.sign : ℝ) * (α'.v X : ℝ)).sum +
      ((m - 1 : ℕ) : ℝ) * ((mkSpinePred Z hm α.sign α.sign_valid α.support α.v
        α.v_empty α.v_mono α.v_le_one α.v_inter).sign *
        ((mkSpinePred Z hm α.sign α.sign_valid α.support α.v
          α.v_empty α.v_mono α.v_le_one α.v_inter).v X : ℝ))).sum =
      (∑ i : Fin m, (st.undesig.map fun α => (α.sign : ℝ) * (α.v (GluedExt.pageProj Z m i X) : ℝ)).sum) -
      ((m - 1 : ℕ) : ℝ) * (st.undesig.map fun α => (α.sign : ℝ) * (α.v (GluedExt.spineTrace Z m X) : ℝ)).sum := by
    simp only [mkSpinePred, Int.cast_neg]
    clear hc_step hc_spine
    induction st.undesig with
    | nil => simp
    | cons α rest ih =>
      have hfin : (((List.finRange m).map fun i => α.liftPage Z m i).map fun α' =>
          (α'.sign : ℝ) * (α'.v X : ℝ)).sum =
          ∑ i : Fin m, (α.sign : ℝ) * (α.v (GluedExt.pageProj Z m i X) : ℝ) := by
        simp only [List.map_map]; rw [Fin.sum_univ_def]; rfl
      simp only [List.map_cons, List.sum_cons, hfin, ih, Finset.sum_add_distrib]
      ring
  rw [hc_step, hc_spine, hu_step]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

lemma CopyState.step_F_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m) (st : CopyState V)
    (i : Fin m) (Y : Finset V) :
    (st.step Z hm e l_e a l_a).F_eval (Y.image (GluedExt.embed Z m i)) = st.F_eval Y := by
  rw [st.step_F_eq Z hm, GluedExt.spineTrace_embed]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), GluedExt.pageProj_embed_same]
  have hcongr : ∀ j ∈ Finset.univ.erase i,
      st.F_eval (GluedExt.pageProj Z m j (Y.image (GluedExt.embed Z m i))) = st.F_eval (Y ∩ Z) :=
    fun j hj => by rw [GluedExt.pageProj_embed_ne Z m (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma CopyState.step_F_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m) (st : CopyState V) :
    (st.step Z hm e l_e a l_a).F_eval Finset.univ =
      (m : ℝ) * st.F_eval Finset.univ - ((m : ℝ) - 1) * st.F_eval Z := by
  rw [st.step_F_eq Z hm, GluedExt.spineTrace_univ]
  have hm1 : 1 ≤ m := by omega
  simp [GluedExt.pageProj_univ, Nat.cast_sub hm1]

/-- `B_eval` preserves single-page marginals. -/
lemma CopyState.step_B_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m)
    (ha : a = (2 * m - 1) * e)
    (hsplit : l_a = (m - 1) * e + m * l_e)
    (hinside : (2 * m - 1) * l_e ≤ l_a)
    (houtside : l_e ≤ l_a)
    (st : CopyState V) (i : Fin m) (Y : Finset V) :
    (st.step Z hm e l_e a l_a).B_eval e l_e (Y.image (GluedExt.embed Z m i)) =
      st.B_eval a l_a Y := by
  unfold CopyState.B_eval CopyState.step
  simp only [leftoverEval_append, leftoverEval_flatMap, List.map_flatMap, list_sum_flatMap,
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hL : (st.leftover.map fun p => leftoverEval (liftCoord Z m p.1 p.2)
      (Y.image (GluedExt.embed Z m i))).sum = leftoverEval st.leftover Y := by
    unfold leftoverEval
    congr 1
    exact List.map_congr_left fun p _ => liftCoord_marginals Z p.1 p.2 i Y
  have hC : (st.classes.map fun c =>
      ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => predBudget e l_e ℓ.partSet (Y.image (GluedExt.embed Z m i))).sum).sum).sum +
      (st.classes.map fun c => (c.leaves.map fun ℓ =>
        ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((ℓ.partSet ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩))
          (Y.image (GluedExt.embed Z m i))).sum).sum +
      (st.classes.map fun c => (c.leaves.map fun ℓ =>
        leftoverEval (predBudgetLeftover Z hm e l_e a l_a ℓ.partSet) (Y.image (GluedExt.embed Z m i))).sum).sum =
      (st.classes.map fun c => (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Y).sum).sum := by
    have hstep_c : ∀ c : DealerClass V,
        ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => predBudget e l_e ℓ.partSet (Y.image (GluedExt.embed Z m i))).sum).sum =
        (c.leaves.map fun ℓ => ∑ j : Fin m, predBudget e l_e (ℓ.partSet.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i))).sum :=
      fun c => c.step_leaves_sum Z hm (fun ℓ => predBudget e l_e ℓ.partSet (Y.image (GluedExt.embed Z m i)))
    simp only [hstep_c]
    clear hstep_c hL
    induction st.classes with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hls : (c.leaves.map fun ℓ => ∑ j : Fin m, predBudget e l_e (ℓ.partSet.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i))).sum +
          (c.leaves.map fun ℓ => ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((ℓ.partSet ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) (Y.image (GluedExt.embed Z m i))).sum +
          (c.leaves.map fun ℓ => leftoverEval (predBudgetLeftover Z hm e l_e a l_a ℓ.partSet) (Y.image (GluedExt.embed Z m i))).sum =
          (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Y).sum := by
        induction c.leaves with
        | nil => simp
        | cons ℓ ls ihl =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := predBudget_step_marginals Z hm ha hsplit hinside houtside ℓ.partSet i Y
          linarith
      linarith
  have hU : (st.undesig.map fun α =>
      (((List.finRange m).map fun j => α.liftPage Z m j).map fun α' =>
        predBudget e l_e α'.support (Y.image (GluedExt.embed Z m i))).sum +
      ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((α.support ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩))
        (Y.image (GluedExt.embed Z m i))).sum +
      (st.undesig.map fun α =>
        leftoverEval (predBudgetLeftover Z hm e l_e a l_a α.support) (Y.image (GluedExt.embed Z m i))).sum =
      (st.undesig.map fun α => predBudget a l_a α.support Y).sum := by
    clear hL hC
    induction st.undesig with
    | nil => simp
    | cons α rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hfin : (((List.finRange m).map fun j => α.liftPage Z m j).map fun α' =>
          predBudget e l_e α'.support (Y.image (GluedExt.embed Z m i))).sum =
          ∑ j : Fin m, predBudget e l_e (α.support.image (GluedExt.embed Z m j)) (Y.image (GluedExt.embed Z m i)) := by
        simp only [List.map_map]; rw [Fin.sum_univ_def]; rfl
      rw [hfin]
      have h1 := predBudget_step_marginals Z hm ha hsplit hinside houtside α.support i Y
      linarith
  dsimp only [mkSpinePred] at *
  linarith

/-- `B_eval` satisfies full-union CI. -/
lemma CopyState.step_B_fullCI {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {m e l_e a l_a : ℕ} (hm : 2 ≤ m)
    (ha : a = (2 * m - 1) * e)
    (hsplit : l_a = (m - 1) * e + m * l_e)
    (hinside : (2 * m - 1) * l_e ≤ l_a)
    (houtside : l_e ≤ l_a)
    (st : CopyState V) :
    (st.step Z hm e l_e a l_a).B_eval e l_e Finset.univ =
      (m : ℝ) * st.B_eval a l_a Finset.univ - ((m : ℝ) - 1) * st.B_eval a l_a Z := by
  unfold CopyState.B_eval CopyState.step
  simp only [leftoverEval_append, leftoverEval_flatMap, List.map_flatMap, list_sum_flatMap,
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hL : (st.leftover.map fun p => leftoverEval (liftCoord Z m p.1 p.2) Finset.univ).sum =
      (m : ℝ) * leftoverEval st.leftover Finset.univ - ((m : ℝ) - 1) * leftoverEval st.leftover Z := by
    induction st.leftover with
    | nil => simp [leftoverEval]
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, leftoverEval] at ih ⊢
      have hp := liftCoord_fullCI Z hm p.1 p.2
      unfold leftoverEval at hp
      linarith
  have hC : (st.classes.map fun c =>
      ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => predBudget e l_e ℓ.partSet Finset.univ).sum).sum).sum +
      (st.classes.map fun c => (c.leaves.map fun ℓ =>
        ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((ℓ.partSet ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩))
          Finset.univ).sum).sum +
      (st.classes.map fun c => (c.leaves.map fun ℓ =>
        leftoverEval (predBudgetLeftover Z hm e l_e a l_a ℓ.partSet) Finset.univ).sum).sum =
      (m : ℝ) * (st.classes.map fun c => (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Finset.univ).sum).sum -
      ((m : ℝ) - 1) * (st.classes.map fun c => (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Z).sum).sum := by
    have hstep_c : ∀ c : DealerClass V,
        ((c.step Z hm).map fun c' => (c'.leaves.map fun ℓ => predBudget e l_e ℓ.partSet Finset.univ).sum).sum =
        (c.leaves.map fun ℓ => ∑ j : Fin m, predBudget e l_e (ℓ.partSet.image (GluedExt.embed Z m j)) Finset.univ).sum :=
      fun c => c.step_leaves_sum Z hm (fun ℓ => predBudget e l_e ℓ.partSet Finset.univ)
    simp only [hstep_c]
    clear hstep_c hL
    induction st.classes with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hls : (c.leaves.map fun ℓ => ∑ j : Fin m, predBudget e l_e (ℓ.partSet.image (GluedExt.embed Z m j)) Finset.univ).sum +
          (c.leaves.map fun ℓ => ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((ℓ.partSet ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩)) Finset.univ).sum +
          (c.leaves.map fun ℓ => leftoverEval (predBudgetLeftover Z hm e l_e a l_a ℓ.partSet) Finset.univ).sum =
          (m : ℝ) * (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Finset.univ).sum -
          ((m : ℝ) - 1) * (c.leaves.map fun ℓ => predBudget a l_a ℓ.partSet Z).sum := by
        induction c.leaves with
        | nil => simp
        | cons ℓ ls ihl =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := predBudget_step_fullCI Z hm ha hsplit hinside houtside ℓ.partSet
          linarith
      linarith
  have hU : (st.undesig.map fun α =>
      (((List.finRange m).map fun j => α.liftPage Z m j).map fun α' =>
        predBudget e l_e α'.support Finset.univ).sum +
      ((m - 1 : ℕ) : ℝ) * predBudget e l_e ((α.support ∩ Z).image (GluedExt.embed Z m ⟨0, by omega⟩))
        Finset.univ).sum +
      (st.undesig.map fun α =>
        leftoverEval (predBudgetLeftover Z hm e l_e a l_a α.support) Finset.univ).sum =
      (m : ℝ) * (st.undesig.map fun α => predBudget a l_a α.support Finset.univ).sum -
      ((m : ℝ) - 1) * (st.undesig.map fun α => predBudget a l_a α.support Z).sum := by
    clear hL hC
    induction st.undesig with
    | nil => simp
    | cons α rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hfin : (((List.finRange m).map fun j => α.liftPage Z m j).map fun α' =>
          predBudget e l_e α'.support Finset.univ).sum =
          ∑ j : Fin m, predBudget e l_e (α.support.image (GluedExt.embed Z m j)) Finset.univ := by
        simp only [List.map_map]; rw [Fin.sum_univ_def]; rfl
      rw [hfin]
      have h1 := predBudget_step_fullCI Z hm ha hsplit hinside houtside α.support
      linarith
  dsimp only [mkSpinePred] at *
  linarith

/-- Combined one-step multi-page copy extension theorem for any scaling factor `b ≥ 1`. -/
lemma CopyState.step_isMultiPageCopyExtension {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) {b m : ℕ} {ms : List ℕ}
    (hb : 1 ≤ b) (hm : 2 ≤ m) (hms : ∀ x ∈ ms, 2 ≤ x) (st : CopyState V) :
    IsMultiPageCopyExtension (st.eval b (DParam (m :: ms)) (lParam (m :: ms))) Z m
      ((st.step Z hm (DParam ms) (lParam ms) (DParam (m :: ms)) (lParam (m :: ms))).eval
        b (DParam ms) (lParam ms)) := by
  have ha : DParam (m :: ms) = (2 * m - 1) * DParam ms := by simp [DParam]
  have hsplit := rec_split hm hms
  have hinside := rec_inside hm hms
  have houtside := rec_outside hm hms
  refine ⟨CopyState.isPolymatroid_eval hb (DParam_pos hms) _, ?_, ?_⟩
  · intro i Y
    unfold CopyState.eval
    rw [st.step_B_marginals Z hm ha hsplit hinside houtside i Y,
        st.step_F_marginals Z hm i Y,
        st.step_Q_marginals Z hm i Y]
  · unfold CopyState.eval
    rw [st.step_B_fullCI Z hm ha hsplit hinside houtside,
        st.step_F_fullCI Z hm,
        st.step_Q_fullCI Z hm]
    ring

/-- Inductive chain theorem: any `CopyState` at `(DParam ms, lParam ms)` extends along
    every depth-`k` copy history `H : CopyHistory V ms` (for any `b ≥ 1`). -/
lemma CopyState.extends_all_histories {V : Type} [Fintype V] [DecidableEq V]
    {b : ℕ} (hb : 1 ≤ b) :
    ∀ {ms : List ℕ}, (∀ m ∈ ms, 2 ≤ m) →
      ∀ (H : CopyHistory V ms) (st : CopyState V),
        CopyExtensionChain H (st.eval b (DParam ms) (lParam ms))
  | [], _, .nil, st =>
      CopyState.isPolymatroid_eval hb (by simp [DParam]) st
  | m :: ms, hms, .cons Z rest, st => by
      have hm : 2 ≤ m := hms m (by simp)
      have hms' : ∀ x ∈ ms, 2 ≤ x := fun x hx => hms x (by simp [hx])
      refine ⟨CopyState.isPolymatroid_eval hb (DParam_pos hms) st,
        (st.step Z hm (DParam ms) (lParam ms) (DParam (m :: ms)) (lParam (m :: ms))).eval
          b (DParam ms) (lParam ms),
        st.step_isMultiPageCopyExtension Z hb hm hms' ,
        CopyState.extends_all_histories hb hms' rest _⟩

/-! ### 6. Base Case (`j = 0`) and Theorem 1 -/

/-- Base leaf at `j = 0` on `Option P`. -/
noncomputable def initCopyLeaf {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) : CopyLeaf (Option P) where
  partSet := Finset.univ.image some
  dealer := none
  v X := Γ.indicator (Finset.univ.filter fun p => some p ∈ X)
  v_empty := by
    have : (Finset.univ.filter fun p : P => some p ∈ (∅ : Finset (Option P))) = ∅ := by
      ext p; simp
    rw [this, Γ.indicator_empty]
  v_partSet := by
    have : (Finset.univ.filter fun p : P => some p ∈ Finset.univ.image some) = Finset.univ := by
      ext p; simp
    rw [this, Γ.indicator_univ]
  v_mono A B hAB := Γ.indicator_mono fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hAB hp
  v_le_one A := Γ.indicator_le_one _
  v_inter A := by congr 1; ext p; simp

/-- Base dealer class at `j = 0`. -/
noncomputable def initDealerClass {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) : DealerClass (Option P) where
  leaves := [initCopyLeaf Γ]
  nonempty := by simp

/-- Base state at `j = 0` on `Option P` (`none` = dealer `d`, `some p` = participant `p`). -/
noncomputable def initCopyState {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) : CopyState (Option P) where
  classes := [initDealerClass Γ]
  undesig := []
  leftover := []

lemma initCopyState_eval_participants {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (b D l : ℕ) (A : Finset P) :
    (initCopyState Γ).eval b D l (A.image some) =
      (b : ℝ) * predBudget D l (Finset.univ.image some) (A.image some) := by
  classical
  unfold CopyState.eval CopyState.B_eval CopyState.F_eval CopyState.Q_eval
    initCopyState leftoverEval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  have hfilt : (Finset.univ.filter fun p : P => some p ∈ A.image some) = A := by
    ext p; simp
  have hq : (initDealerClass Γ).q (A.image some) = Γ.indicator A := by
    unfold DealerClass.q initDealerClass initCopyLeaf
    have hnone : (none : Option P) ∉ A.image some := by simp
    simp only [List.mem_singleton, exists_eq_left, hnone, false_or, hfilt]
    unfold MonotoneAccessStructure.indicator
    split_ifs with h1 h2 h2 <;> simp_all
  rw [hq]
  simp only [initDealerClass, initCopyLeaf, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hfilt]
  ring

lemma initCopyState_eval_with_dealer {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (b D l : ℕ) (A : Finset P) :
    (initCopyState Γ).eval b D l (insert none (A.image some)) =
      (b : ℝ) * predBudget D l (Finset.univ.image some) (A.image some) +
      (1 - (Γ.indicator A : ℝ)) := by
  classical
  unfold CopyState.eval CopyState.B_eval CopyState.F_eval CopyState.Q_eval
    initCopyState leftoverEval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  have hfilt : (Finset.univ.filter fun p : P => some p ∈ insert none (A.image some)) = A := by
    ext p; simp
  have hpb : predBudget D l (Finset.univ.image some) (insert none (A.image some)) =
      predBudget D l (Finset.univ.image some) (A.image some) := by
    have hhit : ∀ E : Finset (Option P), E ⊆ Finset.univ.image some →
        hittingCoord E (insert none (A.image some)) = hittingCoord E (A.image some) := by
      intro E hE
      unfold hittingCoord
      have hEq : insert none (A.image some) ∩ E = A.image some ∩ E := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxE⟩
          · have := hE hxE; simp at this
          · exact ⟨hx, hxE⟩
        · rintro ⟨hx, hxE⟩; exact ⟨Or.inr hx, hxE⟩
      rw [hEq]
    unfold predBudget
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun u hu => hhit {u} (Finset.singleton_subset_iff.mpr hu)
    · refine Finset.sum_congr rfl fun e he => ?_
      have hesub : e ⊆ Finset.univ.image some := (Finset.mem_powersetCard.mp he).1
      rw [hhit e hesub]
      congr 2
      exact Finset.sum_congr rfl fun u hu => hhit {u} (Finset.singleton_subset_iff.mpr (hesub hu))
  have hq : (initDealerClass Γ).q (insert none (A.image some)) = 1 := by
    rw [DealerClass.q_eq_one_iff]
    exact ⟨initCopyLeaf Γ, List.mem_singleton_self _, Or.inl (Finset.mem_insert_self _ _)⟩
  rw [hq]
  simp only [initDealerClass, initCopyLeaf, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hpb, hfilt]
  push_cast
  ring

lemma initCopyState_singleton_share {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (b : ℕ) (ms : List ℕ) (p : P) :
    (initCopyState Γ).eval b (DParam ms) (lParam ms) {some p} =
      (b : ℝ) * (copyCeilingShare (Fintype.card P) ms : ℝ) := by
  have himg : ({p} : Finset P).image some = {some p} := by simp
  rw [← himg, initCopyState_eval_participants, himg, predBudget_eq_csirmaz_add]
  have hcard : (Finset.univ.image (some : P → Option P)).card = Fintype.card P := by
    rw [Finset.card_image_of_injective _ (Option.some_injective P), Finset.card_univ]
  have hg : csirmazProfile (Finset.univ.image (some : P → Option P)) {some p} = Fintype.card P := by
    rw [csirmazProfile_singleton (by simp), hcard]
  have hpairs : ∑ e ∈ (Finset.univ.image (some : P → Option P)).powersetCard 2,
      ∑ u ∈ e, hittingCoord {u} {some p} = ((Fintype.card P - 1 : ℕ) : ℝ) := by
    have hinner : ∀ e ∈ (Finset.univ.image (some : P → Option P)).powersetCard 2,
        ∑ u ∈ e, hittingCoord {u} {some p} = if some p ∈ e then 1 else 0 := by
      intro e _
      have h1 : ∀ u ∈ e, hittingCoord {u} {some p} = if u = some p then 1 else 0 := by
        intro u _
        unfold hittingCoord
        by_cases h : u = some p <;> simp [h]
      rw [Finset.sum_congr rfl h1]
      by_cases hp : some p ∈ e
      · rw [Finset.sum_eq_single (some p)]
        · simp [hp]
        · intro u _ hne; simp [hne]
        · intro h; exact absurd hp h
      · simp only [hp, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu => by
          have : u ≠ some p := fun h => hp (h ▸ hu)
          simp [this]
    rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
    congr 1
    have hbij : ((Finset.univ.image (some : P → Option P)).powersetCard 2).filter (fun e => some p ∈ e) =
        ((Finset.univ.image (some : P → Option P)).erase (some p)).image (fun q => ({some p, q} : Finset (Option P))) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hesub, he2⟩, hpe⟩
        have hcard_er : (e.erase (some p)).card = 1 := by
          rw [Finset.card_erase_of_mem hpe, he2]
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard_er
        have hqmem : q ∈ e.erase (some p) := by rw [hq]; simp
        have hqne : q ≠ some p := (Finset.mem_erase.mp hqmem).1
        have hqe : q ∈ e := (Finset.mem_erase.mp hqmem).2
        refine ⟨q, ⟨hqne, Finset.mem_image.mp (hesub hqe)⟩, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact hpe
          · exact hqe
        · intro hx
          by_cases hxp : x = some p
          · exact Or.inl hxp
          · have : x ∈ e.erase (some p) := Finset.mem_erase.mpr ⟨hxp, hx⟩
            rw [hq, Finset.mem_singleton] at this
            exact Or.inr this
      · rintro ⟨q, ⟨hqne, hqU⟩, rfl⟩
        refine ⟨⟨?_, Finset.card_pair hqne.symm⟩, by simp⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · exact Finset.mem_image.mpr hqU
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (by simp), hcard]
    · intro x hx y hy hxy
      have hxne : x ≠ some p := (Finset.mem_erase.mp hx).1
      have hmem : x ∈ ({some p, y} : Finset (Option P)) := by
        have : ({some p, x} : Finset (Option P)) = {some p, y} := hxy
        rw [← this]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd h hxne
      · exact h
  rw [hg, hpairs]
  unfold copyCeilingShare
  push_cast
  ring

lemma initCopyState_isNormalizedGammaPolymatroid {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) {b : ℕ} (hb : 1 ≤ b)
    {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) :
    IsNormalizedGammaPolymatroid Γ ((initCopyState Γ).eval b (DParam ms) (lParam ms)) where
  polymatroid := CopyState.isPolymatroid_eval hb (DParam_pos hms) _
  secret_pos := zero_lt_one
  dealer_entropy := by
    have h0 := initCopyState_eval_with_dealer Γ b (DParam ms) (lParam ms) ∅
    have hpb0 : predBudget (DParam ms) (lParam ms) (Finset.univ.image some)
        (∅ : Finset (Option P)) = 0 := by
      simp [predBudget, hittingCoord]
    have hins : insert (none : Option P) (∅ : Finset (Option P)) = {none} := rfl
    simp only [Finset.image_empty, hins, hpb0, mul_zero, zero_add,
      Γ.indicator_empty, Nat.cast_zero, sub_zero] at h0
    exact h0
  access_eq A := by
    rw [initCopyState_eval_with_dealer, initCopyState_eval_participants]
    ring

/-- **Theorem 1 (Changing-Spine Multi-Page Copy-Lemma Ceiling):**
    For every monotone access structure `Γ` on `n ≥ 1` participants and page counts
    `m₁, ..., mₖ ≥ 2`, there exists a single normalized `Γ`-polymatroid `h₀` on `Option P`
    with `h₀({p}) = S(n; m₁, ..., mₖ)` for every `p ∈ P` that extends through every
    depth-`k` changing-spine copy history with page counts `ms`. -/
theorem copy_lemma_ceiling {P : Type} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m) :
    ∃ h₀ : Finset (Option P) → ℝ,
      IsNormalizedGammaPolymatroid Γ h₀ ∧
      (∀ p : P, h₀ {some p} = (copyCeilingShare (Fintype.card P) ms : ℝ)) ∧
      (∀ H : CopyHistory (Option P) ms, CopyExtensionChain H h₀) := by
  refine ⟨(initCopyState Γ).eval 1 (DParam ms) (lParam ms),
    initCopyState_isNormalizedGammaPolymatroid Γ le_rfl hms, ?_, ?_⟩
  · intro p
    simpa using initCopyState_singleton_share Γ 1 ms p
  · intro H
    exact CopyState.extends_all_histories le_rfl hms H (initCopyState Γ)

/-- **Theorem 1 Binary Specialization (Eq. (6)):**
    For `k` binary copies (`m₁ = ... = mₖ = 2`), the uniform share ceiling is
    `(2 · 3^k - 2^k) n - (3^k - 2^k)`. -/
theorem binary_copy_ceiling {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (Γ : MonotoneAccessStructure P) (k : ℕ) :
    ∃ h₀ : Finset (Option P) → ℝ,
      IsNormalizedGammaPolymatroid Γ h₀ ∧
      (∀ p : P, h₀ {some p} =
        (2 * (3 : ℝ) ^ k - (2 : ℝ) ^ k) * (Fintype.card P : ℝ) -
          ((3 : ℝ) ^ k - (2 : ℝ) ^ k)) ∧
      (∀ H : CopyHistory (Option P) (List.replicate k 2), CopyExtensionChain H h₀) := by
  have hms : ∀ m ∈ List.replicate k 2, 2 ≤ m := by
    intro m hm; simp only [List.mem_replicate] at hm; omega
  obtain ⟨h₀, hnorm, hshare, hext⟩ := copy_lemma_ceiling Γ hms
  refine ⟨h₀, hnorm, ?_, hext⟩
  intro p
  rw [hshare p, binary_copy_ceiling_formula Fintype.card_pos k]

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
