import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem7Counterexamples

/-!
# Theorem 7, Part 3 (Full Closure): Negative Association, `Δ_sep` Bounds, and Operational Limit

This module completes the full Lean 4 closure of **Theorem 7, Part 3 (`thm:counterexamples`)**:
1. **Negative association on uniform weight shells (`unifShellDist_probNoAllOnes_le`):**
   Double-counting 1-flip coupling + induction on the number of disjoint sets proves
   `probNoAllOnes D (unifShellDist n j) ≤ ∏ S ∈ D, (1 - allOnesProb n j S.card)`.
2. **Exact `Δ_sep` bounds (`theorem7_part3_deltaSep_bounds`):**
   Ties `(3 / 10) * Real.log 2 ≤ deltaSep ≤ Real.log 2` directly to `deltaSep` for the
   diagonal matrix embeddings `DisjointNullMat` and `SingleSetNullMat` of `DisjointNull`
   and `SingleSetNull`.
3. **Exact operational limit (`theorem7_part3_operational_limit`):**
   Proves `lowerExp = upperExp = S_disjoint q r` for both `DisjointNullMat` and
   `SingleSetNullMat` against `{bernProdMat N q}`.
-/

noncomputable section

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Uniform Weight Shells & Negative Association -/

/-- Uniform probability distribution `U_{n, j}` on binary strings of length `n` and Hamming weight `j`. -/
def unifShellDist (n j : ℕ) (x : Fin n → Bool) : ℝ :=
  if hammingWt x = j then ((n.choose j : ℕ) : ℝ)⁻¹ else 0

/-- Exact probability `A(n, j, k) = binom(j, k) / binom(n, k)` that a uniform weight-`j`
string of length `n` is all-ones on a fixed `k`-subset. -/
def allOnesProb (n j k : ℕ) : ℝ :=
  ((j.choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)

lemma unifShellDist_nonneg (n j : ℕ) (x : Fin n → Bool) : 0 ≤ unifShellDist n j x := by
  unfold unifShellDist; split_ifs <;> positivity

lemma unifShellDist_mem_ClassSimplex {n j : ℕ} (hj : j ≤ n) :
    unifShellDist n j ∈ ClassSimplex n := by
  refine ⟨unifShellDist_nonneg n j, ?_⟩
  unfold unifShellDist
  rw [← Finset.sum_filter, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
  have hpos : ((n.choose j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  exact mul_inv_cancel₀ hpos

/-- Combinatorial identity: `binom(n - k, j - k) * binom(n, k) = binom(j, k) * binom(n, j)` for `k ≤ j ≤ n`. -/
lemma choose_sub_mul_choose {n j k : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) :
    (n - k).choose (j - k) * n.choose k = j.choose k * n.choose j := by
  have h1 := Nat.choose_mul (n := n) (k := j) (s := k) hkj
  linarith

/-- Number of weight-`j` strings on `Fin n` that are all-ones on a fixed subset `S` of size `k`. -/
lemma card_hammingWt_allOnes {n j : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingWt x = j ∧ isAllOnesOn S x).card =
      if S.card ≤ j then (n - S.card).choose (j - S.card) else 0 := by
  by_cases hSj : S.card ≤ j
  · rw [if_pos hSj]
    -- Biject with subsets of `Sᶜ` of size `j - S.card`!
    let f : (Fin n → Bool) → Finset (Fin n) := fun x =>
      (Finset.univ.filter fun i => x i = true) \ S
    have hbij : (Finset.univ.filter fun x : Fin n → Bool => hammingWt x = j ∧ isAllOnesOn S x).card =
        (Finset.powersetCard (j - S.card) Sᶜ).card := by
      refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hwt, hall⟩ := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_powersetCard]
        have hSsub : S ⊆ Finset.univ.filter (fun i => x i = true) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
        refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
        rw [Finset.card_sdiff_of_subset hSsub]; unfold hammingWt at hwt; omega
      · intro x hx y hy hxy
        have hx1 := (Finset.mem_filter.mp hx).2.2
        have hy1 := (Finset.mem_filter.mp hy).2.2
        ext i
        by_cases hi : i ∈ S
        · rw [hx1 i hi, hy1 i hi]
        · have hiff : i ∈ f x ↔ i ∈ f y := by rw [hxy]
          simp only [f, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hi, not_false_eq_true, and_true] at hiff
          cases hxi : x i <;> cases hyi : y i <;> simp_all
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        refine ⟨fun i => decide (i ∈ T ∪ S), ?_, ?_⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, fun i hi => by simp [hi]⟩
          unfold hammingWt
          have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ T ∪ S) = true) = T ∪ S := by
            ext i; simp
          have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun i hiT hiS =>
            (Finset.mem_compl.mp (hT.1 hiT)) hiS
          rw [hfilt, Finset.card_union_of_disjoint hdisj, hT.2]; omega
        · ext i
          simp only [f, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_union]
          constructor
          · rintro ⟨hT' | hS', hnotS⟩
            · exact hT'
            · exact absurd hS' hnotS
          · intro hiT
            exact ⟨Or.inl hiT, Finset.mem_compl.mp (hT.1 hiT)⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  · rw [if_neg hSj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hwt, hall⟩
    have hSsub : S ⊆ Finset.univ.filter (fun i => x i = true) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
    have hle := Finset.card_le_card hSsub
    unfold hammingWt at hwt; omega

lemma unifShellDist_prob_allOnes {n j : ℕ} (hj : j ≤ n) (S : Finset (Fin n)) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => isAllOnesOn S x), unifShellDist n j x =
      allOnesProb n j S.card := by
  unfold unifShellDist allOnesProb
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool => isAllOnesOn S x ∧ hammingWt x = j) =
      Finset.univ.filter (fun x : Fin n → Bool => hammingWt x = j ∧ isAllOnesOn S x) := by
    ext x; simp [and_comm]
  rw [hfilt, card_hammingWt_allOnes]
  have hnj_ne : ((n.choose j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hnk_ne : ((n.choose S.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa using Finset.card_le_univ S)).ne'
  split_ifs with hSj
  · rw [div_eq_mul_inv]
    have hid : ((n - S.card).choose (j - S.card) : ℝ) * (n.choose S.card : ℝ) =
        (j.choose S.card : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast choose_sub_mul_choose hSj hj
    field_simp [hnj_ne, hnk_ne]
    linarith
  · push_neg at hSj
    rw [Nat.choose_eq_zero_of_lt hSj]; simp

/-- **1-flip coupling monotonicity (double counting):**
Under uniform weight shells `U_{n, w}`, the joint avoidance probability `probNoAllOnes D (U_{n, w})`
is non-increasing in the weight `w`: for `1 ≤ w ≤ n`,
`probNoAllOnes D (unifShellDist n w) ≤ probNoAllOnes D (unifShellDist n (w - 1))`. -/
lemma unifShellDist_probNoAllOnes_antitone {n : ℕ} (D : Finset (Finset (Fin n))) :
    ∀ {w₁ w₂ : ℕ}, w₁ ≤ w₂ → w₂ ≤ n →
      probNoAllOnes D (unifShellDist n w₂) ≤ probNoAllOnes D (unifShellDist n w₁) := by
  -- First prove the 1-step bound `w → w - 1` (`1 ≤ w ≤ n`) by double counting edges `(y, z)`!
  have hstep : ∀ w : ℕ, 1 ≤ w → w ≤ n →
      probNoAllOnes D (unifShellDist n w) ≤ probNoAllOnes D (unifShellDist n (w - 1)) := by
    intro w hw1 hwn
    let A_hi : Finset (Fin n → Bool) :=
      Finset.univ.filter fun y => hammingWt y = w ∧ ∀ S ∈ D, ¬ isAllOnesOn S y
    let A_lo : Finset (Fin n → Bool) :=
      Finset.univ.filter fun z => hammingWt z = w - 1 ∧ ∀ S ∈ D, ¬ isAllOnesOn S z
    -- Double count pairs `(y, i)` with `y ∈ A_hi` and `y i = true`:
    -- Flipping `y i` from `true` to `false` gives `z = Function.update y i false ∈ A_lo` with `z i = false`!
    let flipTo0 : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun y i => Function.update y i false
    let flipTo1 : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun z i => Function.update z i true
    let E_hi : Finset ((Fin n → Bool) × Fin n) :=
      A_hi.biUnion fun y => (Finset.univ.filter fun i : Fin n => y i = true).image fun i => (y, i)
    let E_lo : Finset ((Fin n → Bool) × Fin n) :=
      A_lo.biUnion fun z => (Finset.univ.filter fun i : Fin n => z i = false).image fun i => (z, i)
    have hcard_hi : E_hi.card = A_hi.card * w := by
      rw [Finset.card_biUnion]
      · have h1 : ∀ y ∈ A_hi, ((Finset.univ.filter fun i : Fin n => y i = true).image fun i => (y, i)).card = w := fun y hy => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          exact (Finset.mem_filter.mp hy).2.1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj hEq).1.symm
    have hcard_lo : E_lo.card = A_lo.card * (n - (w - 1)) := by
      rw [Finset.card_biUnion]
      · have h1 : ∀ z ∈ A_lo, ((Finset.univ.filter fun i : Fin n => z i = false).image fun i => (z, i)).card = n - (w - 1) := fun z hz => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have hwt := (Finset.mem_filter.mp hz).2.1
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => z i = true)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum
          have heq : (Finset.univ.filter fun i : Fin n => z i = false) =
              Finset.univ.filter (fun i : Fin n => ¬(z i = true)) := by
            ext i; simp
          rw [heq]; unfold hammingWt at hwt; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj hEq).1.symm
    -- Injective map `E_hi → E_lo`: `(y, i) ↦ (flipTo0 y i, i)`!
    have hcard_le : E_hi.card ≤ E_lo.card := by
      refine Finset.card_le_card_of_injOn (fun p => (flipTo0 p.1 p.2, p.2)) ?_ ?_
      · intro p hp
        obtain ⟨y, hyA, hp_img⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨i, hi_true, rfl⟩ := Finset.mem_image.mp hp_img
        have hyi : y i = true := (Finset.mem_filter.mp hi_true).2
        obtain ⟨hwt, havoid⟩ := (Finset.mem_filter.mp hyA).2
        refine Finset.mem_biUnion.mpr ⟨flipTo0 y i, ?_, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · unfold hammingWt at hwt ⊢
            have hfilt : (Finset.univ.filter fun j : Fin n => flipTo0 y i j = true) =
                (Finset.univ.filter fun j : Fin n => y j = true).erase i := by
              ext j; simp only [flipTo0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hji : j = i
              · subst hji; simp
              · simp [Function.update_of_ne hji, hji]
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩), hwt]
          · intro S hS hall
            refine havoid S hS fun j hj => ?_
            have h1 := hall j hj
            by_cases hji : j = i
            · subst hji; exact hyi
            · simpa [flipTo0, Function.update_of_ne hji] using h1
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, by simp [flipTo0]⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨y₁, _, hp₁_img⟩ := Finset.mem_biUnion.mp hp₁
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hp₁_img
        obtain ⟨y₂, _, hp₂_img⟩ := Finset.mem_biUnion.mp hp₂
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hp₂_img
        have hi_eq : i₁ = i₂ := (Prod.mk.inj hEq).2
        subst hi_eq
        have hy_eq : flipTo0 y₁ i₁ = flipTo0 y₂ i₁ := (Prod.mk.inj hEq).1
        have h1 : y₁ i₁ = true := (Finset.mem_filter.mp hi₁).2
        have h2 : y₂ i₁ = true := (Finset.mem_filter.mp hi₂).2
        have hy12 : y₁ = y₂ := by
          ext j
          by_cases hji : j = i₁
          · subst hji; rw [h1, h2]
          · have := congrFun hy_eq j
            simpa [flipTo0, Function.update_of_ne hji] using this
        rw [hy12]
    rw [hcard_hi, hcard_lo] at hcard_le
    -- Rewrite `probNoAllOnes D (unifShellDist n w) = A_hi.card / n.choose w`!
    have hprob_hi : probNoAllOnes D (unifShellDist n w) = (A_hi.card : ℝ) / ((n.choose w : ℕ) : ℝ) := by
      unfold probNoAllOnes unifShellDist
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, div_eq_mul_inv]
      congr 3; ext y; simp [A_hi, and_comm]
    have hprob_lo : probNoAllOnes D (unifShellDist n (w - 1)) = (A_lo.card : ℝ) / ((n.choose (w - 1) : ℕ) : ℝ) := by
      unfold probNoAllOnes unifShellDist
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, div_eq_mul_inv]
      congr 3; ext y; simp [A_lo, and_comm]
    rw [hprob_hi, hprob_lo, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hwn))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have hch_id : w * n.choose w = (n - (w - 1)) * n.choose (w - 1) := by
      have h := Nat.choose_succ_right_eq n (w - 1)
      rw [Nat.sub_add_cancel hw1] at h
      linarith
    have hle_r : (A_hi.card : ℝ) * (w : ℝ) ≤ (A_lo.card : ℝ) * ((n - (w - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have hch_r : (w : ℝ) * ((n.choose w : ℕ) : ℝ) = ((n - (w - 1) : ℕ) : ℝ) * ((n.choose (w - 1) : ℕ) : ℝ) := by
      exact_mod_cast hch_id
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  intro w₁ w₂ hle hwn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := hstep (w₁ + d + 1) (by omega) hwn
      simp only [Nat.add_sub_cancel] at h1
      exact le_trans h1 (ih (by omega) (by omega))

/-- **Negative association on uniform weight shells (`main.tex` Appendix D, Step 1):**
For any pairwise disjoint family `D` of nonempty subsets of `Fin n` and any `j ≤ n`:
`probNoAllOnes D (unifShellDist n j) ≤ ∏ S ∈ D, (1 - allOnesProb n j S.card)`! -/
theorem unifShellDist_probNoAllOnes_le {n j : ℕ} (hj : j ≤ n) :
    ∀ (D : Finset (Finset (Fin n))), IsValidDisjFam D →
      probNoAllOnes D (unifShellDist n j) ≤ ∏ S ∈ D, (1 - allOnesProb n j S.card) := by
  intro D
  classical
  induction D using Finset.induction_on with
  | empty =>
      intro _
      simp only [probNoAllOnes, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true, Finset.prod_empty]
      exact (unifShellDist_mem_ClassSimplex hj).2.le
  | @insert S₁ D' hS₁_not ih =>
      intro hvalid
      have hD'_valid : IsValidDisjFam D' :=
        ⟨fun S hS => hvalid.1 S (Finset.mem_insert_of_mem hS),
         hvalid.2.mono (Finset.coe_subset.mpr (Finset.subset_insert S₁ D'))⟩
      rw [Finset.prod_insert hS₁_not]
      -- Condition on `K₁ := |{i ∈ S₁ : x i = true}|`!
      -- Let `k := S₁.card`, `p_m := P_{U_{n,j}}(K₁ = m)`, and `ψ(m) := P_{U_{n,j}}(avoids D' | K₁ = m)`!
      let k : ℕ := S₁.card
      let eComp : {i : Fin n // i ∉ S₁} ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
      let eS1 : {i : Fin n // i ∈ S₁} ≃ Fin k :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
      let eSplit : (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) :=
        { toFun := fun x => (fun a => x (eS1.symm a).1, fun b => x (eComp.symm b).1)
          invFun := fun p i => if h : i ∈ S₁ then p.1 (eS1 ⟨i, h⟩) else p.2 (eComp ⟨i, h⟩)
          left_inv := fun x => by
            ext i; by_cases h : i ∈ S₁ <;> simp [h]
          right_inv := fun ⟨x₁, x₂⟩ => by
            ext a
            · simp [(eS1.symm a).2]
            · simp [(eComp.symm a).2] }
      let projSet : Finset (Fin n) → Finset (Fin (n - k)) :=
        fun S => Finset.univ.filter fun b => (eComp.symm b).1 ∈ S
      let D_sub : Finset (Finset (Fin (n - k))) := D'.image projSet
      have hwt_split : ∀ (x₁ : Fin k → Bool) (x₂ : Fin (n - k) → Bool),
          hammingWt (eSplit.symm (x₁, x₂)) = hammingWt x₁ + hammingWt x₂ := fun x₁ x₂ => by
        unfold hammingWt
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i : Fin n => eSplit.symm (x₁, x₂) i = true)
          (p := fun i => i ∈ S₁)
        rw [← hpart]
        congr 1
        · refine Finset.card_bij (fun i hi => eS1 ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            have h1 := (Finset.mem_filter.mp hi.1).2
            simp only [eSplit, Equiv.coe_fn_symm_mk, hi.2, ↓reduceDIte] at h1
            exact ⟨Finset.mem_univ _, h1⟩
          · intro i₁ hi₁ i₂ hi₂ hEq
            have := eS1.injective hEq
            exact congrArg Subtype.val this
          · intro a ha
            refine ⟨(eS1.symm a).1, ?_, by simp⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, (eS1.symm a).2⟩
            simp only [eSplit, Equiv.coe_fn_symm_mk, (eS1.symm a).2, ↓reduceDIte]
            simpa using (Finset.mem_filter.mp ha).2
        · refine Finset.card_bij (fun i hi => eComp ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            have h1 := (Finset.mem_filter.mp hi.1).2
            simp only [eSplit, Equiv.coe_fn_symm_mk, hi.2, ↓reduceDIte] at h1
            exact ⟨Finset.mem_univ _, h1⟩
          · intro i₁ hi₁ i₂ hi₂ hEq
            have := eComp.injective hEq
            exact congrArg Subtype.val this
          · intro b hb
            refine ⟨(eComp.symm b).1, ?_, by simp⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, (eComp.symm b).2⟩
            simp only [eSplit, Equiv.coe_fn_symm_mk, (eComp.symm b).2, ↓reduceDIte]
            simpa using (Finset.mem_filter.mp hb).2
      have hS1_iff : ∀ (x₁ : Fin k → Bool) (x₂ : Fin (n - k) → Bool),
          isAllOnesOn S₁ (eSplit.symm (x₁, x₂)) ↔ hammingWt x₁ = k := fun x₁ x₂ => by
        constructor
        · intro hall
          unfold hammingWt
          have hfilt : (Finset.univ.filter fun a : Fin k => x₁ a = true) = Finset.univ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have h := hall (eS1.symm a).1 (eS1.symm a).2
            simpa [eSplit, (eS1.symm a).2] using h
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        · intro hwt i hi
          have hfilt : (Finset.univ.filter fun a : Fin k => x₁ a = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rwa [Fintype.card_fin])
          have ha : x₁ (eS1 ⟨i, hi⟩) = true := by
            have hmem : eS1 ⟨i, hi⟩ ∈ Finset.univ.filter (fun a : Fin k => x₁ a = true) := by
              rw [hfilt]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp hmem).2
          simpa [eSplit, hi] using ha
      have hD'_iff : ∀ (x₁ : Fin k → Bool) (x₂ : Fin (n - k) → Bool),
          (∀ S ∈ D', ¬ isAllOnesOn S (eSplit.symm (x₁, x₂))) ↔
          (∀ T ∈ D_sub, ¬ isAllOnesOn T x₂) := fun x₁ x₂ => by
        have hS_iff : ∀ S ∈ D', isAllOnesOn S (eSplit.symm (x₁, x₂)) ↔ isAllOnesOn (projSet S) x₂ := fun S hS => by
          have hdisj : Disjoint S S₁ :=
            hvalid.2 (Finset.mem_insert_of_mem hS) (Finset.mem_insert_self S₁ D') (fun h => hS₁_not (h ▸ hS))
          constructor
          · intro hall b hb
            have hbS : (eComp.symm b).1 ∈ S := (Finset.mem_filter.mp hb).2
            have h := hall (eComp.symm b).1 hbS
            simpa [eSplit, (eComp.symm b).2] using h
          · intro hall i hi
            have hi_not : i ∉ S₁ := Finset.disjoint_left.mp hdisj hi
            have h := hall (eComp ⟨i, hi_not⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
            simpa [eSplit, hi_not] using h
        constructor
        · intro h T hT
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
          exact mt (hS_iff S hS).mpr (h S hS)
        · intro h S hS
          exact mt (hS_iff S hS).mp (h (projSet S) (Finset.mem_image_of_mem projSet hS))
      -- Decompose `probNoAllOnes (insert S₁ D')` and `probNoAllOnes D'` by `m = hammingWt x₁ ∈ range (k + 1)`!
      let p : ℕ → ℝ := fun m =>
        if m ≤ j ∧ j - m ≤ n - k then
          ((k.choose m : ℕ) : ℝ) * (((n - k).choose (j - m) : ℕ) : ℝ) / ((n.choose j : ℕ) : ℝ)
        else 0
      let ψ : ℕ → ℝ := fun m =>
        if m ≤ j ∧ j - m ≤ n - k then probNoAllOnes D_sub (unifShellDist (n - k) (j - m)) else 0
      have hp_nn : ∀ m, 0 ≤ p m := fun m => by unfold p; split_ifs <;> positivity
      have hdecomp_D' : probNoAllOnes D' (unifShellDist n j) = ∑ m ∈ Finset.range (k + 1), p m * ψ m := by
        unfold probNoAllOnes
        rw [Finset.sum_filter, ← eSplit.symm.sum_comp, Fintype.sum_prod_type]
        rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (k + 1))
          (fun x₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x₁)))]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hinner : ∀ x₁ ∈ Finset.univ.filter (fun y : Fin k → Bool => hammingWt y = m),
            ∑ x₂ : Fin (n - k) → Bool,
              (if ∀ S ∈ D', ¬ isAllOnesOn S (eSplit.symm (x₁, x₂)) then unifShellDist n j (eSplit.symm (x₁, x₂)) else 0) =
            if m ≤ j ∧ j - m ≤ n - k then
              (((n - k).choose (j - m) : ℕ) : ℝ) / ((n.choose j : ℕ) : ℝ) * ψ m
            else 0 := fun x₁ hx₁ => by
          have hwt1 : hammingWt x₁ = m := (Finset.mem_filter.mp hx₁).2
          by_cases hcond : m ≤ j ∧ j - m ≤ n - k
          · rw [if_pos hcond]
            have hch_ne : (((n - k).choose (j - m) : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hcond.2).ne'
            simp only [ψ, hcond, and_self, ↓reduceIte, probNoAllOnes, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [if_congr (hD'_iff x₁ x₂) rfl rfl]
            split_ifs with hav
            · unfold unifShellDist
              rw [hwt_split, hwt1]
              have hiff_w : m + hammingWt x₂ = j ↔ hammingWt x₂ = j - m := by omega
              rw [if_congr hiff_w rfl rfl]
              split_ifs
              · field_simp [hch_ne]
              · simp
            · simp
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun x₂ _ => ?_
            split_ifs with hav
            · unfold unifShellDist; rw [hwt_split, hwt1]
              have hne : m + hammingWt x₂ ≠ j := by
                have := hammingWt_le x₂; omega
              rw [if_neg hne]
            · rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
        unfold p; split_ifs <;> ring
      have hdecomp_ins : probNoAllOnes (insert S₁ D') (unifShellDist n j) = ∑ m ∈ Finset.range k, p m * ψ m := by
        unfold probNoAllOnes
        rw [Finset.sum_filter, ← eSplit.symm.sum_comp, Fintype.sum_prod_type]
        rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (k + 1))
          (fun x₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x₁)))]
        rw [Finset.sum_range_succ]
        have htop0 : ∑ x₁ ∈ Finset.univ.filter (fun y : Fin k → Bool => hammingWt y = k),
            ∑ x₂ : Fin (n - k) → Bool,
              (if ∀ S ∈ insert S₁ D', ¬ isAllOnesOn S (eSplit.symm (x₁, x₂)) then unifShellDist n j (eSplit.symm (x₁, x₂)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x₁ hx₁ => Finset.sum_eq_zero fun x₂ _ => ?_
          have hwt1 : hammingWt x₁ = k := (Finset.mem_filter.mp hx₁).2
          have hall1 : isAllOnesOn S₁ (eSplit.symm (x₁, x₂)) := (hS1_iff x₁ x₂).mpr hwt1
          rw [if_neg (fun h => h S₁ (Finset.mem_insert_self S₁ D') hall1)]
        rw [htop0, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_lt : m < k := Finset.mem_range.mp hm
        have hinner : ∀ x₁ ∈ Finset.univ.filter (fun y : Fin k → Bool => hammingWt y = m),
            ∑ x₂ : Fin (n - k) → Bool,
              (if ∀ S ∈ insert S₁ D', ¬ isAllOnesOn S (eSplit.symm (x₁, x₂)) then unifShellDist n j (eSplit.symm (x₁, x₂)) else 0) =
            if m ≤ j ∧ j - m ≤ n - k then
              (((n - k).choose (j - m) : ℕ) : ℝ) / ((n.choose j : ℕ) : ℝ) * ψ m
            else 0 := fun x₁ hx₁ => by
          have hwt1 : hammingWt x₁ = m := (Finset.mem_filter.mp hx₁).2
          have hiff_ins : ∀ x₂ : Fin (n - k) → Bool,
              (∀ S ∈ insert S₁ D', ¬ isAllOnesOn S (eSplit.symm (x₁, x₂))) ↔
              (∀ T ∈ D_sub, ¬ isAllOnesOn T x₂) := fun x₂ => by
            rw [← hD'_iff x₁ x₂]
            constructor
            · exact fun h S hS => h S (Finset.mem_insert_of_mem hS)
            · intro h S hS
              rcases Finset.mem_insert.mp hS with rfl | hS'
              · rw [hS1_iff, hwt1]; exact hm_lt.ne
              · exact h S hS'
          by_cases hcond : m ≤ j ∧ j - m ≤ n - k
          · rw [if_pos hcond]
            have hch_ne : (((n - k).choose (j - m) : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hcond.2).ne'
            simp only [ψ, hcond, and_self, ↓reduceIte, probNoAllOnes, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [if_congr (hiff_ins x₂) rfl rfl]
            split_ifs with hav
            · unfold unifShellDist
              rw [hwt_split, hwt1]
              have hiff_w : m + hammingWt x₂ = j ↔ hammingWt x₂ = j - m := by omega
              rw [if_congr hiff_w rfl rfl]
              split_ifs
              · field_simp [hch_ne]
              · simp
            · simp
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun x₂ _ => ?_
            split_ifs with hav
            · unfold unifShellDist; rw [hwt_split, hwt1]
              have hne : m + hammingWt x₂ ≠ j := by
                have := hammingWt_le x₂; omega
              rw [if_neg hne]
            · rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
        unfold p; split_ifs <;> ring
      -- Also `∑ m ∈ range (k + 1), p m = 1` and `p k = allOnesProb n j k`!
      have hp_sum : ∑ m ∈ Finset.range (k + 1), p m = 1 := by
        have h1 : ∑ x : Fin n → Bool, unifShellDist n j x = 1 := (unifShellDist_mem_ClassSimplex hj).2
        rw [← h1, ← eSplit.symm.sum_comp, Fintype.sum_prod_type]
        rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (k + 1))
          (fun x₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x₁)))]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hinner : ∀ x₁ ∈ Finset.univ.filter (fun y : Fin k → Bool => hammingWt y = m),
            ∑ x₂ : Fin (n - k) → Bool, unifShellDist n j (eSplit.symm (x₁, x₂)) =
            if m ≤ j ∧ j - m ≤ n - k then
              (((n - k).choose (j - m) : ℕ) : ℝ) / ((n.choose j : ℕ) : ℝ)
            else 0 := fun x₁ hx₁ => by
          have hwt1 : hammingWt x₁ = m := (Finset.mem_filter.mp hx₁).2
          by_cases hcond : m ≤ j ∧ j - m ≤ n - k
          · rw [if_pos hcond]
            have h2 : ∑ x₂ : Fin (n - k) → Bool, unifShellDist n j (eSplit.symm (x₁, x₂)) =
                ∑ x₂ ∈ Finset.univ.filter (fun y : Fin (n - k) → Bool => hammingWt y = j - m),
                  ((n.choose j : ℕ) : ℝ)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              unfold unifShellDist; rw [hwt_split, hwt1]
              have hiff_w : m + hammingWt x₂ = j ↔ hammingWt x₂ = j - m := by omega
              rw [if_congr hiff_w rfl rfl]
            rw [h2, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul, div_eq_mul_inv]
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun x₂ _ => ?_
            unfold unifShellDist; rw [hwt_split, hwt1]
            have hne : m + hammingWt x₂ ≠ j := by have := hammingWt_le x₂; omega
            rw [if_neg hne]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
        unfold p; split_ifs <;> ring
      have hpk_eq : p k = allOnesProb n j k := by
        unfold p allOnesProb
        have hkn : k ≤ n := by simpa [k] using Finset.card_le_univ S₁
        by_cases hkj : k ≤ j
        · have hcond : k ≤ j ∧ j - k ≤ n - k := ⟨hkj, by omega⟩
          rw [if_pos hcond, Nat.choose_self, Nat.cast_one, one_mul]
          have hnj_ne : ((n.choose j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
          have hnk_ne : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
          have hid : ((n - k).choose (j - k) : ℝ) * (n.choose k : ℝ) = (j.choose k : ℝ) * (n.choose j : ℝ) := by
            exact_mod_cast choose_sub_mul_choose hkj hj
          field_simp [hnj_ne, hnk_ne]; linarith
        · have hcond : ¬(k ≤ j ∧ j - k ≤ n - k) := fun h => hkj h.1
          rw [if_neg hcond, Nat.choose_eq_zero_of_lt (not_le.mp hkj)]; simp
      -- Key step: `probNoAllOnes (insert S₁ D') ≤ (1 - allOnesProb n j k) * probNoAllOnes D'`!
      have hstep_le : probNoAllOnes (insert S₁ D') (unifShellDist n j) ≤
          (1 - allOnesProb n j k) * probNoAllOnes D' (unifShellDist n j) := by
        rw [hdecomp_ins, hdecomp_D', Finset.sum_range_succ, ← hpk_eq]
        rw [Finset.sum_range_succ] at hp_sum
        -- Split on `k ≤ j`:
        by_cases hkj : k ≤ j
        · have hcond_k : k ≤ j ∧ j - k ≤ n - k := ⟨hkj, by omega⟩
          have hsum_le : ∑ m ∈ Finset.range k, p m * ψ m ≤ (∑ m ∈ Finset.range k, p m) * ψ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m < k := Finset.mem_range.mp hm
            by_cases hcond_m : m ≤ j ∧ j - m ≤ n - k
            · refine mul_le_mul_of_nonneg_left ?_ (hp_nn m)
              simp only [ψ, hcond_m, hcond_k, ↓reduceIte]
              exact unifShellDist_probNoAllOnes_antitone D_sub (by omega) hcond_m.2
            · have hpm0 : p m = 0 := by unfold p; rw [if_neg hcond_m]
              rw [hpm0, zero_mul, zero_mul]
          have hmul := mul_le_mul_of_nonneg_left hsum_le (hp_nn k)
          have hsum_p : ∑ m ∈ Finset.range k, p m = 1 - p k := by linarith
          rw [hsum_p] at hmul
          linarith
        · have hpk0 : p k = 0 := by unfold p; rw [if_neg (fun h => hkj h.1)]
          rw [hpk0]; linarith
      have h1_sub_nn : 0 ≤ 1 - allOnesProb n j k := by
        unfold allOnesProb
        have hkn : k ≤ n := by simpa [k] using Finset.card_le_univ S₁
        have hle : ((j.choose k : ℕ) : ℝ) ≤ ((n.choose k : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose k hj
        have hdiv : ((j.choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hkn))).mpr hle
        linarith
      exact le_trans hstep_le (mul_le_mul_of_nonneg_left (ih hD'_valid) h1_sub_nn)

/-! ### 2. Theorem 7, Part 3(d): Exact Bounds `(3/10) log 2 ≤ Δ_sep ≤ log 2` -/

/-- Canonical big-endian binary bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def finPowTwoEquiv : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => by ext i; exact Fin.elim0 i
        right_inv := fun x => by apply Fin.ext; have := x.isLt; simp at this; omega }
  | n + 1 =>
      { toFun := fun f =>
          ⟨(if f 0 then 1 else 0) * 2 ^ n + (finPowTwoEquiv n (fun i => f i.succ)).val, by
            have h := (finPowTwoEquiv n (fun i => f i.succ)).isLt
            rw [pow_succ, mul_comm]; split_ifs <;> omega⟩
        invFun := fun x =>
          Fin.cons (decide (x.val / 2 ^ n = 1))
            ((finPowTwoEquiv n).symm ⟨x.val % 2 ^ n, Nat.mod_lt x.val (pow_pos (by norm_num) n)⟩)
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i
          · dsimp only [Fin.cons_zero]
            have hlt := (finPowTwoEquiv n (fun j => f j.succ)).isLt
            have hdiv : ((if f 0 then 1 else 0) * 2 ^ n + (finPowTwoEquiv n (fun j => f j.succ)).val) / 2 ^ n =
                if f 0 then 1 else 0 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) n),
                Nat.div_eq_of_lt hlt, zero_add]
            rw [hdiv]; cases f 0 <;> simp
          · intro j
            have hlt := (finPowTwoEquiv n (fun k => f k.succ)).isLt
            have hmod : ((if f 0 then 1 else 0) * 2 ^ n + (finPowTwoEquiv n (fun k => f k.succ)).val) % 2 ^ n =
                (finPowTwoEquiv n (fun k => f k.succ)).val := by
              rw [mul_comm _ (2 ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
            have hfin : (⟨((if f 0 then 1 else 0) * 2 ^ n + (finPowTwoEquiv n (fun k => f k.succ)).val) % 2 ^ n,
                Nat.mod_lt _ (pow_pos (by norm_num) n)⟩ : Fin (2 ^ n)) = finPowTwoEquiv n (fun k => f k.succ) :=
              Fin.ext hmod
            simp only [Fin.cons_succ]
            rw [hfin, Equiv.symm_apply_apply]
        right_inv := fun x => by
          apply Fin.ext
          dsimp only
          simp only [Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply]
          have hlt : x.val / 2 ^ n < 2 := by
            have hx : (x : ℕ) < 2 ^ n * 2 := by simpa [pow_succ] using x.isLt
            exact Nat.div_lt_of_lt_mul (by linarith)
          have hbit : (if decide (x.val / 2 ^ n = 1) = true then 1 else 0) = x.val / 2 ^ n := by
            by_cases h1 : x.val / 2 ^ n = 1
            · simp [h1]
            · have h0 : x.val / 2 ^ n = 0 := by generalize x.val / 2 ^ n = q at hlt h1 ⊢; omega
              simp [h0]
          rw [hbit]; exact Nat.div_add_mod' x.val (2 ^ n) }

lemma finPowTwoEquiv_add : ∀ (n m : ℕ) (x : Fin (n + m) → Bool),
    (finPowTwoEquiv (n + m) x).val =
      (finPowTwoEquiv n (fun i => x (Fin.castAdd m i))).val * 2 ^ m +
      (finPowTwoEquiv m (fun j => x (Fin.natAdd n j))).val
  | 0, m, x => by
      simp only [finPowTwoEquiv, Equiv.coe_fn_mk, zero_mul, zero_add]
      have hcast : ∀ (k : ℕ) (hk : k = m) (y : Fin k → Bool),
          (finPowTwoEquiv k y).val = (finPowTwoEquiv m (fun j => y (Fin.cast hk.symm j))).val := by
        intro k hk y; subst hk; rfl
      rw [hcast (0 + m) (zero_add m) x]
      congr 2; ext j; congr 1; apply Fin.ext; simp
  | n + 1, m, x => by
      have h1 : (finPowTwoEquiv ((n + 1) + m) x).val =
          (if x ⟨0, by omega⟩ then 1 else 0) * 2 ^ (n + m) +
          (finPowTwoEquiv (n + m) (fun k => x ⟨k.val + 1, by omega⟩)).val := by
        have hEq : (n + 1) + m = (n + m) + 1 := by omega
        have hcast : ∀ (k : ℕ) (hk : k = (n + m) + 1) (y : Fin k → Bool),
            (finPowTwoEquiv k y).val =
              (if y ⟨0, by omega⟩ then 1 else 0) * 2 ^ (n + m) +
              (finPowTwoEquiv (n + m) (fun j => y ⟨j.val + 1, by omega⟩)).val := by
          intro k hk y; subst hk; rfl
        exact hcast ((n + 1) + m) hEq x
      rw [h1, finPowTwoEquiv_add n m (fun k => x ⟨k.val + 1, by omega⟩)]
      simp only [finPowTwoEquiv, Equiv.coe_fn_mk, pow_add]
      have hbit : x ⟨0, by omega⟩ = x (Fin.castAdd m 0) := rfl
      have hL : (fun i : Fin n => x ⟨(Fin.castAdd m i).val + 1, by omega⟩) =
          (fun i : Fin n => x (Fin.castAdd m i.succ)) := by
        ext i; rfl
      have hR : (fun j : Fin m => x ⟨(Fin.natAdd n j).val + 1, by omega⟩) =
          (fun j : Fin m => x (Fin.natAdd (n + 1) j)) := by
        ext j; congr 1; apply Fin.ext; simp [Fin.natAdd]; omega
      rw [hbit, hL, hR]; ring

/-- Diagonal matrix embedding of a classical distribution `P : (Fin n → Bool) → ℝ` into `M_{2^n}(ℂ)`. -/
def diagClassMat {n : ℕ} (P : (Fin n → Bool) → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i => ((P ((finPowTwoEquiv n).symm i) : ℝ) : ℂ)

lemma diagClassMat_mem_densitySet {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP : P ∈ ClassSimplex n) :
    diagClassMat P ∈ DensitySet (2 ^ n) := by
  refine ⟨?_, ?_⟩
  · rw [diagClassMat, Matrix.posSemidef_diagonal_iff]
    intro i; rw [Complex.nonneg_iff]; exact ⟨hP.1 _, rfl⟩
  · simp only [diagClassMat, Matrix.trace_diagonal]
    rw [show (∑ i : Fin (2 ^ n), ((P ((finPowTwoEquiv n).symm i) : ℝ) : ℂ)) =
        ((∑ i : Fin (2 ^ n), P ((finPowTwoEquiv n).symm i) : ℝ) : ℂ) from (Complex.ofReal_sum _ _).symm,
      Equiv.sum_comp (finPowTwoEquiv n).symm P, hP.2, Complex.ofReal_one]

lemma diagClassMat_injective {n : ℕ} : Function.Injective (diagClassMat (n := n)) := by
  intro P Q hPQ
  ext x
  have h := congrArg Complex.re (congrFun (congrFun hPQ (finPowTwoEquiv n x)) (finPowTwoEquiv n x))
  simpa [diagClassMat, Matrix.diagonal_apply_eq] using h

lemma diagClassMat_add {n : ℕ} (P Q : (Fin n → Bool) → ℝ) :
    diagClassMat (P + Q) = diagClassMat P + diagClassMat Q := by
  ext i j; by_cases h : i = j <;> simp [diagClassMat, h]

lemma diagClassMat_smul {n : ℕ} (a : ℝ) (P : (Fin n → Bool) → ℝ) :
    diagClassMat (a • P) = a • diagClassMat P := by
  ext i j; by_cases h : i = j <;> simp [diagClassMat, h, Complex.real_smul]

lemma diagClassMat_kron {n m : ℕ} (P : (Fin n → Bool) → ℝ) (Q : (Fin m → Bool) → ℝ) :
    reindexMat (finPowAddEquiv 2 n m) (kronMat (diagClassMat P) (diagClassMat Q)) =
      diagClassMat (classProd P Q) := by
  ext i j
  simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
    diagClassMat, Matrix.diagonal_apply, finPowAddEquiv, finCongr, finProdFinEquiv_symm_apply,
    Equiv.coe_fn_symm_mk, Fin.divNat, Fin.modNat]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, classProd, ← Complex.ofReal_mul]
    set x := (finPowTwoEquiv (n + m)).symm i
    have hx_val : i.val = (finPowTwoEquiv n (fun a => x (Fin.castAdd m a))).val * 2 ^ m +
        (finPowTwoEquiv m (fun b => x (Fin.natAdd n b))).val := by
      have h := finPowTwoEquiv_add n m x
      simpa [x] using h
    have hlt := (finPowTwoEquiv m (fun b => x (Fin.natAdd n b))).isLt
    have hi_lt : (Fin.cast (pow_add 2 n m) i).val < 2 ^ m * 2 ^ n := by
      have h0 : (Fin.cast (pow_add 2 n m) i).val < 2 ^ n * 2 ^ m := (Fin.cast (pow_add 2 n m) i).isLt
      linarith [mul_comm (2 ^ n) (2 ^ m)]
    have h1 : (⟨(Fin.cast (pow_add 2 n m) i).val / 2 ^ m, Nat.div_lt_of_lt_mul hi_lt⟩ : Fin (2 ^ n)) =
        finPowTwoEquiv n (fun a => x (Fin.castAdd m a)) := by
      apply Fin.ext; simp only [Fin.val_cast, hx_val]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) m), Nat.div_eq_of_lt hlt, zero_add]
    have h2 : (⟨(Fin.cast (pow_add 2 n m) i).val % 2 ^ m,
        Nat.mod_lt _ (pow_pos (by norm_num) m)⟩ : Fin (2 ^ m)) =
        finPowTwoEquiv m (fun b => x (Fin.natAdd n b)) := by
      apply Fin.ext; simp only [Fin.val_cast, hx_val]
      rw [mul_comm _ (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hP1 : P ((finPowTwoEquiv n).symm ⟨(Fin.cast (pow_add 2 n m) i).val / 2 ^ m,
        Nat.div_lt_of_lt_mul hi_lt⟩) =
        P (fun a => x (Fin.castAdd m a)) := by rw [h1, Equiv.symm_apply_apply]
    have hQ2 : Q ((finPowTwoEquiv m).symm ⟨(Fin.cast (pow_add 2 n m) i).val % 2 ^ m,
        Nat.mod_lt _ (pow_pos (by norm_num) m)⟩) =
        Q (fun b => x (Fin.natAdd n b)) := by rw [h2, Equiv.symm_apply_apply]
    congr 1; congr 1
  · rw [if_neg hij]
    have hne : (Fin.cast (pow_add 2 n m) i).val ≠ (Fin.cast (pow_add 2 n m) j).val := by
      simp [Fin.ext_iff] at hij ⊢; exact hij
    have hi_lt : (Fin.cast (pow_add 2 n m) i).val < 2 ^ m * 2 ^ n := by
      have h0 := (Fin.cast (pow_add 2 n m) i).isLt; linarith [mul_comm (2 ^ n) (2 ^ m)]
    have hj_lt : (Fin.cast (pow_add 2 n m) j).val < 2 ^ m * 2 ^ n := by
      have h0 := (Fin.cast (pow_add 2 n m) j).isLt; linarith [mul_comm (2 ^ n) (2 ^ m)]
    by_cases hd : (⟨(Fin.cast (pow_add 2 n m) i).val / 2 ^ m, Nat.div_lt_of_lt_mul hi_lt⟩ : Fin (2 ^ n)) =
        ⟨(Fin.cast (pow_add 2 n m) j).val / 2 ^ m, Nat.div_lt_of_lt_mul hj_lt⟩
    · have hm : (⟨(Fin.cast (pow_add 2 n m) i).val % 2 ^ m, Nat.mod_lt _ (pow_pos (by norm_num) m)⟩ : Fin (2 ^ m)) ≠
          ⟨(Fin.cast (pow_add 2 n m) j).val % 2 ^ m, Nat.mod_lt _ (pow_pos (by norm_num) m)⟩ := by
        intro hm_eq; apply hne
        have hd' := congrArg Fin.val hd; have hm' := congrArg Fin.val hm_eq
        simp only [Fin.val_cast] at hd' hm'
        have h1 := Nat.div_add_mod i.val (2 ^ m)
        have h2 := Nat.div_add_mod j.val (2 ^ m)
        rw [hd', hm'] at h1
        simp only [Fin.val_cast]
        linarith
      rw [if_neg hm, mul_zero]
    · rw [if_neg hd, zero_mul]

/-- Diagonal matrix family `DisjointNullMat N = diagClassMat '' DisjointNull (N + 1)`. -/
def DisjointNullMat (N : ℕ) : Set (Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ) :=
  diagClassMat '' DisjointNull (N + 1)

/-- Diagonal matrix family `SingleSetNullMat N = diagClassMat '' SingleSetNull (N + 1)`. -/
def SingleSetNullMat (N : ℕ) : Set (Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ) :=
  diagClassMat '' SingleSetNull (N + 1)

lemma DisjointNullMat_props (N : ℕ) :
    (DisjointNullMat N).Nonempty ∧
    DisjointNullMat N ⊆ DensitySet (2 ^ (N + 1)) ∧
    Convex ℝ (DisjointNullMat N) ∧
    IsCompact (DisjointNullMat N) := by
  have hcont : Continuous (diagClassMat (n := N + 1)) := by
    let L : ((Fin (N + 1) → Bool) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ :=
      { toFun := diagClassMat
        map_add' := diagClassMat_add
        map_smul' := diagClassMat_smul }
    exact L.continuous_of_finiteDimensional
  have hcont_sum : ∀ s : Finset (Fin (N + 1) → Bool), Continuous (fun P : (Fin (N + 1) → Bool) → ℝ => ∑ x ∈ s, P x) := fun s => by
    let L : ((Fin (N + 1) → Bool) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun P => ∑ x ∈ s, P x
        map_add' := fun P Q => by simp [Finset.sum_add_distrib]
        map_smul' := fun c P => by simp [Finset.mul_sum] }
    exact L.continuous_of_finiteDimensional
  have hsimp_comp : IsCompact (ClassSimplex (N + 1)) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : ClassSimplex (N + 1) =
          (⋂ x : Fin (N + 1) → Bool, {P | 0 ≤ P x}) ∩ {P | ∑ x, P x = 1} := by
        ext P; simp [ClassSimplex]
      rw [h1]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (hcont_sum Finset.univ) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun P hP => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      rw [Real.norm_of_nonneg (hP.1 x)]
      calc P x ≤ ∑ y : Fin (N + 1) → Bool, P y := Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ x)
        _ = 1 := hP.2
  have hdisj_comp : IsCompact (DisjointNull (N + 1)) := by
    have hclosed : IsClosed (DisjointNull (N + 1)) := by
      have hEq : DisjointNull (N + 1) =
          ClassSimplex (N + 1) ∩ ⋂ (D : Finset (Finset (Fin (N + 1)))) (_ : IsValidDisjFam D),
            {P | probNoAllOnes D P ≤ ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)} := by
        ext P; simp [DisjointNull, IsValidDisjFam]
      rw [hEq]
      refine hsimp_comp.isClosed.inter (isClosed_iInter fun D => isClosed_iInter fun _ => ?_)
      exact isClosed_le (hcont_sum _) continuous_const
    exact hsimp_comp.of_isClosed_subset hclosed (fun _ h => h.1)
  have hdisj_conv : Convex ℝ (DisjointNull (N + 1)) := by
    rintro P₁ ⟨h1s, h1d⟩ P₂ ⟨h2s, h2d⟩ a b ha hb hab
    refine ⟨⟨fun x => add_nonneg (mul_nonneg ha (h1s.1 x)) (mul_nonneg hb (h2s.1 x)), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1s.2, h2s.2, mul_one, hab]
    · intro D hne hpair
      have hlin : probNoAllOnes D (a • P₁ + b • P₂) = a * probNoAllOnes D P₁ + b * probNoAllOnes D P₂ := by
        unfold probNoAllOnes
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      have h1 := mul_le_mul_of_nonneg_left (h1d D hne hpair) ha
      have h2 := mul_le_mul_of_nonneg_left (h2d D hne hpair) hb
      calc a * probNoAllOnes D P₁ + b * probNoAllOnes D P₂
          ≤ a * (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)) + b * (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)) := add_le_add h1 h2
        _ = (a + b) * (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)) := by ring
        _ = ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card) := by rw [hab, one_mul]
  refine ⟨⟨_, allOnesDist (N + 1), allOnesDist_mem_DisjointNull (N + 1), rfl⟩, ?_, ?_, hdisj_comp.image hcont⟩
  · rintro _ ⟨P, hP, rfl⟩; exact diagClassMat_mem_densitySet hP.1
  · rintro _ ⟨P₁, h1, rfl⟩ _ ⟨P₂, h2, rfl⟩ a b ha hb hab
    refine ⟨a • P₁ + b • P₂, hdisj_conv h1 h2 ha hb hab, ?_⟩
    rw [diagClassMat_add, diagClassMat_smul, diagClassMat_smul]

lemma SingleSetNullMat_props (N : ℕ) :
    (SingleSetNullMat N).Nonempty ∧
    SingleSetNullMat N ⊆ DensitySet (2 ^ (N + 1)) ∧
    Convex ℝ (SingleSetNullMat N) ∧
    IsCompact (SingleSetNullMat N) := by
  have hcont : Continuous (diagClassMat (n := N + 1)) := by
    let L : ((Fin (N + 1) → Bool) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ :=
      { toFun := diagClassMat
        map_add' := diagClassMat_add
        map_smul' := diagClassMat_smul }
    exact L.continuous_of_finiteDimensional
  have hcont_sum : ∀ s : Finset (Fin (N + 1) → Bool), Continuous (fun P : (Fin (N + 1) → Bool) → ℝ => ∑ x ∈ s, P x) := fun s => by
    let L : ((Fin (N + 1) → Bool) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun P => ∑ x ∈ s, P x
        map_add' := fun P Q => by simp [Finset.sum_add_distrib]
        map_smul' := fun c P => by simp [Finset.mul_sum] }
    exact L.continuous_of_finiteDimensional
  have hsimp_comp : IsCompact (ClassSimplex (N + 1)) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : ClassSimplex (N + 1) =
          (⋂ x : Fin (N + 1) → Bool, {P | 0 ≤ P x}) ∩ {P | ∑ x, P x = 1} := by
        ext P; simp [ClassSimplex]
      rw [h1]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (hcont_sum Finset.univ) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun P hP => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      rw [Real.norm_of_nonneg (hP.1 x)]
      calc P x ≤ ∑ y : Fin (N + 1) → Bool, P y := Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ x)
        _ = 1 := hP.2
  have hrel_comp : IsCompact (SingleSetNull (N + 1)) := by
    have hclosed : IsClosed (SingleSetNull (N + 1)) := by
      have hEq : SingleSetNull (N + 1) =
          ClassSimplex (N + 1) ∩ ⋂ K : Finset (Fin (N + 1)),
            {P | (2 : ℝ)⁻¹ ^ K.card ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) → Bool => isAllOnesOn K x), P x} := by
        ext P; simp [SingleSetNull]
      rw [hEq]
      refine hsimp_comp.isClosed.inter (isClosed_iInter fun K => ?_)
      exact isClosed_le continuous_const (hcont_sum _)
    exact hsimp_comp.of_isClosed_subset hclosed (fun _ h => h.1)
  have hrel_conv : Convex ℝ (SingleSetNull (N + 1)) := by
    rintro P₁ ⟨h1s, h1r⟩ P₂ ⟨h2s, h2r⟩ a b ha hb hab
    refine ⟨⟨fun x => add_nonneg (mul_nonneg ha (h1s.1 x)) (mul_nonneg hb (h2s.1 x)), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1s.2, h2s.2, mul_one, hab]
    · intro K
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (h1r K) ha
      have h2 := mul_le_mul_of_nonneg_left (h2r K) hb
      calc (2 : ℝ)⁻¹ ^ K.card = (a + b) * (2 : ℝ)⁻¹ ^ K.card := by rw [hab, one_mul]
        _ = a * (2 : ℝ)⁻¹ ^ K.card + b * (2 : ℝ)⁻¹ ^ K.card := by ring
        _ ≤ a * ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) → Bool => isAllOnesOn K x), P₁ x +
            b * ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) → Bool => isAllOnesOn K x), P₂ x := add_le_add h1 h2
  refine ⟨⟨_, allOnesDist (N + 1), DisjointNull_subset_SingleSetNull _ (allOnesDist_mem_DisjointNull (N + 1)), rfl⟩,
    ?_, ?_, hrel_comp.image hcont⟩
  · rintro _ ⟨P, hP, rfl⟩; exact diagClassMat_mem_densitySet hP.1
  · rintro _ ⟨P₁, h1, rfl⟩ _ ⟨P₂, h2, rfl⟩ a b ha hb hab
    refine ⟨a • P₁ + b • P₂, hrel_conv h1 h2 ha hb hab, ?_⟩
    rw [diagClassMat_add, diagClassMat_smul, diagClassMat_smul]

/-- **Pairing inequality for `allOnesProb`:**
For `j ≥ 3N/5` (`5 * j ≥ 3 * N`, `j ≤ N`) and `k ≤ 3N/10` (`10 * k ≤ 3 * N`),
`allOnesProb N j k ≥ 2^{-k}`! -/
lemma allOnesProb_ge_pow_half {N j k : ℕ} (hjn : j ≤ N) (hj : 3 * N ≤ 5 * j) (hk : 10 * k ≤ 3 * N) :
    (2 : ℝ)⁻¹ ^ k ≤ allOnesProb N j k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [allOnesProb]
  have hkj : k ≤ j := by omega
  have hkn : k ≤ N := by omega
  -- Express `allOnesProb N j k = ∏ i ∈ range k, ((j - i : ℝ) / (N - i : ℝ))`!
  have hprod : allOnesProb N j k = ∏ i ∈ Finset.range k, (((j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) := by
    have hdesc : ∀ (m : ℕ), k ≤ m → ((m.choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
        ∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ) := fun m hkm => by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose m k
      have h2 := Nat.descFactorial_eq_prod_range m k
      rw [h2] at h1
      have h3 : (m.choose k * k.factorial : ℕ) = ∏ i ∈ Finset.range k, (m - i) := by linarith
      exact_mod_cast h3
    rw [allOnesProb, Finset.prod_div_distrib, ← hdesc j hkj, ← hdesc N hkn]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfk]
  -- Pair `i` with `k - 1 - i`: `(∏_{i < k} f i)^2 = ∏_{i < k} (f i * f (k - 1 - i)) ≥ (1/4)^k = ((2⁻¹)^k)^2`!
  have hsq : ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤ (allOnesProb N j k) ^ 2 := by
    rw [hprod]
    let f : ℕ → ℝ := fun i => ((j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)
    have hrev : ∏ i ∈ Finset.range k, f i = ∏ i ∈ Finset.range k, f (k - 1 - i) := by
      refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hEq; rw [Finset.mem_range] at ha hb; omega
      · intro b hb; rw [Finset.mem_range] at hb
        refine ⟨k - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
    have hsq_eq : (∏ i ∈ Finset.range k, f i) ^ 2 = ∏ i ∈ Finset.range k, (f i * f (k - 1 - i)) := by
      calc (∏ i ∈ Finset.range k, f i) ^ 2
          = (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range k, f i) := sq _
        _ = (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range k, f (k - 1 - i)) := by rw [hrev]
        _ = ∏ i ∈ Finset.range k, (f i * f (k - 1 - i)) := (Finset.prod_mul_distrib).symm
    change ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤ (∏ i ∈ Finset.range k, f i) ^ 2
    rw [hsq_eq]
    have hterm : ∀ i ∈ Finset.range k, (1 / 4 : ℝ) ≤ f i * f (k - 1 - i) := fun i hi => by
      have hik : i < k := Finset.mem_range.mp hi
      have hN1 : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN2 : (0 : ℝ) < ((N - (k - 1 - i) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [f]
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (mul_pos hN1 hN2), one_mul]
      have hnat : (N - i) * (N - (k - 1 - i)) ≤ ((j - i) * (j - (k - 1 - i))) * 4 := by
        zify [show i ≤ N by omega, show k - 1 - i ≤ N by omega,
              show i ≤ j by omega, show k - 1 - i ≤ j by omega,
              show 1 ≤ k by omega, show i ≤ k - 1 by omega]
        -- `4 (j - i)(j - k + 1 + i) - (N - i)(N - k + 1 + i) = 4 j (j - k + 1) - N (N - k + 1) + 3 i (k - 1 - i) ≥ 0`!
        have h1 : 0 ≤ 3 * (i : ℤ) * ((k : ℤ) - 1 - (i : ℤ)) := by nlinarith
        have h2 : (N : ℤ) * ((N : ℤ) - (k : ℤ) + 1) ≤ 4 * (j : ℤ) * ((j : ℤ) - (k : ℤ) + 1) := by
          -- Multiply by 25: `25 * 4 * j * (j - k + 1) = 4 * (5j) * (5j - 5k + 5) ≥ 4 * (3N) * (3N - 5k + 5)`!
          have h5j : 3 * (N : ℤ) ≤ 5 * (j : ℤ) := by exact_mod_cast hj
          have h10k : 10 * (k : ℤ) ≤ 3 * (N : ℤ) := by exact_mod_cast hk
          nlinarith
        nlinarith
      exact_mod_cast hnat
    calc ((2 : ℝ)⁻¹ ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      _ = ∏ _i ∈ Finset.range k, (1 / 4 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (f i * f (k - 1 - i)) := by
          gcongr with i hi; exact hterm i hi
  exact le_of_sq_le_sq hsq (by unfold allOnesProb; positivity)

/-- Bernoulli's product inequality: if `0 ≤ a i ≤ 1` for all `i ∈ s`, then
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hxs : 0 ≤ 1 - a x := sub_nonneg.mpr (ha1 x (Finset.mem_insert_self x s))
      have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi)) (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
      have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
      have hax_nn : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
      nlinarith [mul_le_mul_of_nonneg_left hih hxs]

/-- **The `3/5`-weight mixture lies in `DisjointNull N` (`main.tex` Appendix D, Step 3):**
For `N ≥ 20`, `j = (3 * N + 4) / 5` (`= ⌈3N/5⌉`), and `w_N = 3 * 2^{-(3*N : ℝ)/10}`,
`ρ_N := (1 - w_N) • unifShellDist N j + w_N • allOnesDist N ∈ DisjointNull N`! -/
lemma mix35_mem_DisjointNull {N : ℕ} (hN : 20 ≤ N) :
    let j : ℕ := (3 * N + 4) / 5
    let w : ℝ := 3 * (2 : ℝ) ^ (-(3 * (N : ℝ) / 10))
    ((1 - w) • unifShellDist N j + w • allOnesDist N) ∈ DisjointNull N := by
  intro j w
  have hj_le : j ≤ N := by omega
  have hj_ge : 3 * N ≤ 5 * j := by omega
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by
    -- `3 * 2^{-3N/10} ≤ 3 * 2^{-6} = 3/64 < 1` since `N ≥ 20`!
    have hexp : -(3 * (N : ℝ) / 10) ≤ -6 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hpow : (2 : ℝ) ^ (-(3 * (N : ℝ) / 10)) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hval : (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 := by
      rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    linarith
  refine ⟨⟨fun x => add_nonneg (mul_nonneg (by linarith) (unifShellDist_nonneg N j x))
      (mul_nonneg hw0.le (by unfold allOnesDist; split_ifs <;> norm_num)), ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      (unifShellDist_mem_ClassSimplex hj_le).2, (allOnesDist_mem_DisjointNull N).1.2, mul_one]; ring
  · intro D hne hpair
    by_cases hDe : D = ∅
    · subst hDe; simp only [probNoAllOnes, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true, Finset.prod_empty, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, (unifShellDist_mem_ClassSimplex hj_le).2,
        (allOnesDist_mem_DisjointNull N).1.2, mul_one]; linarith
    · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
      have hall0 : probNoAllOnes D (allOnesDist N) = 0 := by
        unfold probNoAllOnes
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot := (Finset.mem_filter.mp hx).2 S₀ hS₀
        have hne1 : x ≠ fun _ => true := fun h => hnot (by subst h; intro i _; rfl)
        simp [allOnesDist, hne1]
      have hlin : probNoAllOnes D ((1 - w) • unifShellDist N j + w • allOnesDist N) =
          (1 - w) * probNoAllOnes D (unifShellDist N j) := by
        unfold probNoAllOnes
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool => ∀ S ∈ D, ¬ isAllOnesOn S x), allOnesDist N x = 0 := hall0
        rw [this, mul_zero, add_zero]
      rw [hlin]
      classical
      let D_good := D.filter (fun S => 10 * S.card ≤ 3 * N)
      let D_bad := D.filter (fun S => ¬ (10 * S.card ≤ 3 * N))
      have hsplit_prod : ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card) =
          (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card)) :=
        (Finset.prod_filter_mul_prod_filter_not D (fun S => 10 * S.card ≤ 3 * N) _).symm
      rw [hsplit_prod]
      have hgood_valid : IsValidDisjFam D_good :=
        ⟨fun S hS => hne S (Finset.mem_filter.mp hS).1,
         hpair.mono (Finset.coe_subset.mpr (Finset.filter_subset _ D))⟩
      have hmono_D : probNoAllOnes D (unifShellDist N j) ≤ probNoAllOnes D_good (unifShellDist N j) := by
        unfold probNoAllOnes
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => unifShellDist_nonneg N j x)
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ x, fun S hS => hx.2 S (Finset.mem_filter.mp hS).1⟩
      have hgood_le : probNoAllOnes D_good (unifShellDist N j) ≤ ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
        refine le_trans (unifShellDist_probNoAllOnes_le hj_le D_good hgood_valid) ?_
        gcongr with S hS
        · intro S _
          unfold allOnesProb
          have hSn : S.card ≤ N := by simpa using Finset.card_le_univ S
          have hle : ((j.choose S.card : ℕ) : ℝ) ≤ ((N.choose S.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose S.card hj_le
          linarith [(div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hSn))).mpr hle]
        · exact allOnesProb_ge_pow_half hj_le hj_ge (Finset.mem_filter.mp hS).2
      -- Bound `1 - w ≤ ∏ S ∈ D_bad, (1 - 2^{-|S|})` via `D_bad.card ≤ 3` and Bernoulli!
      have hbad_card : D_bad.card ≤ 3 := by
        have hsum_le : ∑ S ∈ D_bad, S.card ≤ N := by
          have hdisj : (D_bad : Set (Finset (Fin N))).PairwiseDisjoint id :=
            hpair.mono (Finset.coe_subset.mpr (Finset.filter_subset _ D))
          have h1 : (D_bad.biUnion id).card = ∑ S ∈ D_bad, S.card := Finset.card_biUnion hdisj
          rw [← h1]
          exact le_trans (Finset.card_le_univ (D_bad.biUnion id)) (by simp)
        have hsum_ge : D_bad.card * (3 * N + 1) ≤ 10 * ∑ S ∈ D_bad, S.card := by
          rw [Finset.mul_sum]
          calc D_bad.card * (3 * N + 1) = ∑ _S ∈ D_bad, (3 * N + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ S ∈ D_bad, 10 * S.card := Finset.sum_le_sum fun S hS => by
                have := (Finset.mem_filter.mp hS).2; omega
        nlinarith
      have hbad_ge : 1 - w ≤ ∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
        have hbern := one_sub_sum_le_prod_one_sub D_bad (fun S => (2 : ℝ)⁻¹ ^ S.card)
          (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ (by norm_num) (by norm_num))
        have hsum_bad : ∑ S ∈ D_bad, (2 : ℝ)⁻¹ ^ S.card ≤ w := by
          have hterm : ∀ S ∈ D_bad, (2 : ℝ)⁻¹ ^ S.card ≤ (2 : ℝ) ^ (-(3 * (N : ℝ) / 10)) := fun S hS => by
            have hS_gt : 3 * N < 10 * S.card := not_le.mp (Finset.mem_filter.mp hS).2
            have hexp : -(S.card : ℝ) ≤ -(3 * (N : ℝ) / 10) := by
              have : 3 * (N : ℝ) < 10 * (S.card : ℝ) := by exact_mod_cast hS_gt
              linarith
            have hlhs : (2 : ℝ)⁻¹ ^ S.card = (2 : ℝ) ^ (-(S.card : ℝ)) := by
              rw [inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
            rw [hlhs]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          calc ∑ S ∈ D_bad, (2 : ℝ)⁻¹ ^ S.card
              ≤ ∑ _S ∈ D_bad, (2 : ℝ) ^ (-(3 * (N : ℝ) / 10)) := Finset.sum_le_sum hterm
            _ = (D_bad.card : ℝ) * (2 : ℝ) ^ (-(3 * (N : ℝ) / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 3 * (2 : ℝ) ^ (-(3 * (N : ℝ) / 10)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
        linarith
      have hprob_nn : 0 ≤ probNoAllOnes D (unifShellDist N j) :=
        Finset.sum_nonneg fun x _ => unifShellDist_nonneg N j x
      have hgood_nn : 0 ≤ ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) :=
        Finset.prod_nonneg fun S _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      calc (1 - w) * probNoAllOnes D (unifShellDist N j)
          ≤ (1 - w) * (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) :=
              mul_le_mul_of_nonneg_left (le_trans hmono_D hgood_le) (by linarith)
        _ ≤ (∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) :=
              mul_le_mul_of_nonneg_right hbad_ge hgood_nn
        _ = (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card)) := mul_comm _ _

/-- Exact bit-extraction formula for `(finPowTwoEquiv n).symm`. -/
lemma finPowTwoEquiv_symm_apply : ∀ (n : ℕ) (a : Fin (2 ^ n)) (t : Fin n),
    ((finPowTwoEquiv n).symm a) t = decide ((a.val / 2 ^ (n - 1 - t.val)) % 2 = 1)
  | 0, _, t => Fin.elim0 t
  | n + 1, a, t => by
      refine Fin.cases ?_ ?_ t
      · simp only [finPowTwoEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.val_zero,
          Nat.add_sub_cancel, Nat.sub_zero]
        have hlt : a.val / 2 ^ n < 2 := by
          have ha : (a : ℕ) < 2 ^ n * 2 := by simpa [pow_succ] using a.isLt
          exact Nat.div_lt_of_lt_mul (by linarith)
        rw [Nat.mod_eq_of_lt hlt]
      · intro j
        simp only [finPowTwoEquiv, Equiv.coe_fn_symm_mk, Fin.cons_succ]
        rw [finPowTwoEquiv_symm_apply n ⟨a.val % 2 ^ n, Nat.mod_lt a.val (pow_pos (by norm_num) n)⟩ j]
        have hexp : n + 1 - 1 - j.succ.val = n - 1 - j.val := by simp [Fin.val_succ]; omega
        rw [hexp]
        have hsplit : n = (n - 1 - j.val) + (j.val + 1) := by have := j.isLt; omega
        have hpow : 2 ^ n = 2 ^ (n - 1 - j.val) * 2 ^ (j.val + 1) := by rw [← pow_add, ← hsplit]
        have hval : (a.val % 2 ^ n) / 2 ^ (n - 1 - j.val) % 2 = a.val / 2 ^ (n - 1 - j.val) % 2 := by
          rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero j.val))]
        dsimp only; rw [hval]

/-- Block-product formula for diagonal classical matrices `diagClassMat`:
`reindex (kronMat (kronListMat m (diagClassMat ∘ P_blk)) (diagClassMat R_rem)) = diagClassMat P_prod`. -/
lemma diagClassMat_blockProd {n₀ m r₀ N : ℕ} (hmr : m * n₀ + r₀ = N)
    (P_blk : Fin m → (Fin n₀ → Bool) → ℝ) (R_rem : (Fin r₀ → Bool) → ℝ) :
    reindexMat (finCongr (by rw [← pow_mul, mul_comm n₀ m, ← pow_add, hmr]))
      (kronMat (kronListMat m (fun b => diagClassMat (P_blk b))) (diagClassMat R_rem)) =
    diagClassMat (fun x : Fin N → Bool =>
      (∏ b : Fin m, P_blk b (fun c => x ⟨b.val * n₀ + c.val, by nlinarith [b.isLt, c.isLt]⟩)) *
      R_rem (fun c => x ⟨m * n₀ + c.val, by omega⟩)) := by
  -- First prove `kronListMat k (diagClassMat ∘ Q) = Matrix.diagonal ...` directly by induction on `k`!
  have hlist : ∀ (k : ℕ) (Q : Fin k → (Fin n₀ → Bool) → ℝ),
      kronListMat k (fun b => diagClassMat (Q b)) =
        Matrix.diagonal fun idx : Fin ((2 ^ n₀) ^ k) =>
          ((∏ b : Fin k, Q b (fun c => decide ((idx.val / 2 ^ (k * n₀ - 1 - (b.val * n₀ + c.val))) % 2 = 1)) : ℝ) : ℂ) := by
    intro k; induction k with
    | zero =>
        intro Q; ext a b
        have ha : a.val < 1 := by simpa [pow_zero] using a.isLt
        have hb : b.val < 1 := by simpa [pow_zero] using b.isLt
        have hab : a = b := Fin.ext (by omega)
        subst hab
        rw [kronListMat, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        simp
    | succ k ihk =>
        intro Q
        rw [kronListMat, ihk (fun b => Q b.succ)]
        ext a b
        simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
          finPowSuccEquiv, finCongr, finProdFinEquiv_symm_apply, Equiv.coe_fn_symm_mk,
          Fin.divNat, Fin.modNat, diagClassMat, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, ← Complex.ofReal_mul]
          rw [Fin.prod_univ_succ]
          congr 1; congr 1
          · congr 1; ext c
            rw [finPowTwoEquiv_symm_apply]
            have hpow : (2 ^ n₀) ^ k = 2 ^ (k * n₀) := by rw [← pow_mul, mul_comm]
            simp only [Fin.val_cast, hpow, Nat.div_div_eq_div_mul, ← pow_add, Fin.val_zero, zero_mul, zero_add]
            congr 4; congr 1; have := c.isLt; rw [add_mul, one_mul]; omega
          · refine Finset.prod_congr rfl fun j _ => ?_
            congr 1; ext c
            have hpow : (2 ^ n₀) ^ k = 2 ^ (k * n₀) := by rw [← pow_mul, mul_comm]
            have hexp : (k + 1) * n₀ - 1 - (j.succ.val * n₀ + c.val) = k * n₀ - 1 - (j.val * n₀ + c.val) := by
              simp only [Fin.val_succ]; rw [add_mul, one_mul, add_mul, one_mul]; omega
            simp only [Fin.val_cast, hpow, hexp]
            have hpos : j.val * n₀ + c.val < k * n₀ := by nlinarith [j.isLt, c.isLt]
            have hsplit : k * n₀ = (k * n₀ - 1 - (j.val * n₀ + c.val)) + (j.val * n₀ + c.val + 1) := by omega
            have hpow2 : 2 ^ (k * n₀) = 2 ^ (k * n₀ - 1 - (j.val * n₀ + c.val)) * 2 ^ (j.val * n₀ + c.val + 1) := by
              rw [← pow_add, ← hsplit]
            have hval : (a.val % 2 ^ (k * n₀)) / 2 ^ (k * n₀ - 1 - (j.val * n₀ + c.val)) % 2 =
                a.val / 2 ^ (k * n₀ - 1 - (j.val * n₀ + c.val)) % 2 := by
              rw [hpow2, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero _))]
            rw [hval]
        · rw [if_neg hab]
          by_cases hd : a.val / (2 ^ n₀) ^ k = b.val / (2 ^ n₀) ^ k
          · have hm : a.val % (2 ^ n₀) ^ k ≠ b.val % (2 ^ n₀) ^ k := by
              intro hm_eq; apply hab; apply Fin.ext
              have h1 := Nat.div_add_mod a.val ((2 ^ n₀) ^ k)
              have h2 := Nat.div_add_mod b.val ((2 ^ n₀) ^ k)
              rw [hd, hm_eq] at h1; linarith
            simp [Fin.ext_iff, hm]
          · simp [Fin.ext_iff, hd]
  rw [hlist m P_blk]
  ext a b
  simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
    finCongr, finProdFinEquiv_symm_apply, Equiv.coe_fn_symm_mk, Fin.divNat, Fin.modNat,
    diagClassMat, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, ← Complex.ofReal_mul]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; ext c
      rw [finPowTwoEquiv_symm_apply]
      simp only [Fin.val_cast, Nat.div_div_eq_div_mul, ← pow_add]
      congr 4; congr 1
      have h1 : j.val * n₀ + c.val < m * n₀ := by nlinarith [j.isLt, c.isLt]
      omega
    · congr 1; ext c
      rw [finPowTwoEquiv_symm_apply, finPowTwoEquiv_symm_apply]
      have hexp : N - 1 - (m * n₀ + c.val) = r₀ - 1 - c.val := by omega
      simp only [Fin.val_cast, hexp]
      have hsplit : r₀ = (r₀ - 1 - c.val) + (c.val + 1) := by have := c.isLt; omega
      have hpow2 : 2 ^ r₀ = 2 ^ (r₀ - 1 - c.val) * 2 ^ (c.val + 1) := by rw [← pow_add, ← hsplit]
      have hval : (a.val % 2 ^ r₀) / 2 ^ (r₀ - 1 - c.val) % 2 = a.val / 2 ^ (r₀ - 1 - c.val) % 2 := by
        rw [hpow2, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero _))]
      simp only [hval]
  · rw [if_neg hab]
    by_cases hd : a.val / 2 ^ r₀ = b.val / 2 ^ r₀
    · have hm : a.val % 2 ^ r₀ ≠ b.val % 2 ^ r₀ := by
        intro hm_eq; apply hab; apply Fin.ext
        have h1 := Nat.div_add_mod a.val (2 ^ r₀)
        have h2 := Nat.div_add_mod b.val (2 ^ r₀)
        rw [hd, hm_eq] at h1; linarith
      simp [Fin.ext_iff, hm]
    · simp [Fin.ext_iff, hd]

/-- **Theorem 7, Part 3(d) — Exact `Δ_sep` bounds tied directly to `deltaSep`:**
For both `DisjointNullMat` and `SingleSetNullMat`,
`((3 / 10 * Real.log 2 : ℝ) : EReal) ≤ deltaSep A ≤ (Real.log 2 : EReal)`! -/
theorem theorem7_part3_deltaSep_bounds :
    (((3 / 10 * Real.log 2 : ℝ) : EReal) ≤
      deltaSep DisjointNullMat (fun N => (DisjointNullMat_props N).1)
        (fun N => (DisjointNullMat_props N).2.1) (fun N => (DisjointNullMat_props N).2.2.1)
        (fun N => (DisjointNullMat_props N).2.2.2) ∧
     deltaSep DisjointNullMat (fun N => (DisjointNullMat_props N).1)
        (fun N => (DisjointNullMat_props N).2.1) (fun N => (DisjointNullMat_props N).2.2.1)
        (fun N => (DisjointNullMat_props N).2.2.2) ≤ (Real.log 2 : EReal)) ∧
    (((3 / 10 * Real.log 2 : ℝ) : EReal) ≤
      deltaSep SingleSetNullMat (fun N => (SingleSetNullMat_props N).1)
        (fun N => (SingleSetNullMat_props N).2.1) (fun N => (SingleSetNullMat_props N).2.2.1)
        (fun N => (SingleSetNullMat_props N).2.2.2) ∧
     deltaSep SingleSetNullMat (fun N => (SingleSetNullMat_props N).1)
        (fun N => (SingleSetNullMat_props N).2.1) (fun N => (SingleSetNullMat_props N).2.2.1)
        (fun N => (SingleSetNullMat_props N).2.2.2) ≤ (Real.log 2 : EReal)) := by
  -- Helper: `diagClassMat (allOnesDist N)` is the block product of `diagClassMat (allOnesDist _)`!
  have hall_block : ∀ (n₀ N : ℕ),
      diagClassMat (allOnesDist (N + 1)) =
        reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) ((N + 1) / (n₀ + 1)), ← pow_add,
            div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
          (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => diagClassMat (allOnesDist (n₀ + 1))))
            (diagClassMat (allOnesDist ((N + 1) % (n₀ + 1))))) := by
    intro n₀ N
    rw [diagClassMat_blockProd (div_mul_add_mod_eq (N + 1) (n₀ + 1))]
    congr 1; ext x; unfold allOnesDist
    by_cases hx : x = fun _ => true
    · subst hx; simp
    · rw [if_neg hx]
      have hex : ∃ k : Fin (N + 1), x k ≠ true := by
        by_contra hall; push_neg at hall; exact hx (funext hall)
      obtain ⟨k, hk⟩ := hex
      set m := (N + 1) / (n₀ + 1)
      have hmr : m * (n₀ + 1) + (N + 1) % (n₀ + 1) = N + 1 := div_mul_add_mod_eq (N + 1) (n₀ + 1)
      by_cases hkm : k.val < m * (n₀ + 1)
      · let b : Fin m := ⟨k.val / (n₀ + 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        have hne : (fun c : Fin (n₀ + 1) => x ⟨b.val * (n₀ + 1) + c.val, by have h1 : (b.val + 1) * (n₀ + 1) ≤ m * (n₀ + 1) := Nat.mul_le_mul_right _ b.isLt; rw [add_mul, one_mul] at h1; have hc : c.val < n₀ + 1 := c.isLt; omega⟩) ≠ fun _ => true := by
          intro h
          have hc := congrFun h ⟨k.val % (n₀ + 1), Nat.mod_lt k.val (Nat.succ_pos n₀)⟩
          have hidx : b.val * (n₀ + 1) + k.val % (n₀ + 1) = k.val := by
            dsimp only [b]; rw [mul_comm]; exact Nat.div_add_mod k.val (n₀ + 1)
          exact hk (by convert hc using 2; exact Fin.ext hidx.symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hne), zero_mul]
      · have hne : (fun c : Fin ((N + 1) % (n₀ + 1)) => x ⟨m * (n₀ + 1) + c.val, by have := c.isLt; omega⟩) ≠ fun _ => true := by
          intro h
          have hc := congrFun h ⟨k.val - m * (n₀ + 1), by have := k.isLt; omega⟩
          exact hk (by convert hc using 2; exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hkm)).symm)
        rw [if_neg hne, mul_zero]
  -- Helper: general upper bound `deltaSep A ≤ log 2` for any `A` with `DisjointNullMat ⊆ A ⊆ SingleSetNullMat`!
  have hupper : ∀ (A : (N : ℕ) → Set (Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ))
      (hA_ne : ∀ N, (A N).Nonempty) (hA_sub : ∀ N, A N ⊆ DensitySet (2 ^ (N + 1)))
      (hA_conv : ∀ N, Convex ℝ (A N)) (hA_comp : ∀ N, IsCompact (A N))
      (hlo : ∀ N, DisjointNullMat N ⊆ A N) (hhi : ∀ N, A N ⊆ SingleSetNullMat N),
      deltaSep A hA_ne hA_sub hA_conv hA_comp ≤ (Real.log 2 : EReal) := by
    intro A hA_ne hA_sub hA_conv hA_comp hlo hhi
    have hpt : ∀ n₀ N : ℕ,
        lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) / ((N + 1 : ℕ) : EReal) ≤
          (Real.log 2 : EReal) := fun n₀ N => by
      have hfwd : lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) ≤
          ((((N + 1 : ℕ) : ℝ) * Real.log 2 : ℝ) : EReal) := by
        refine iSup₂_le fun ρ hρ => ?_
        obtain ⟨P, hP, rfl⟩ := hhi N hρ
        have hall_mem : diagClassMat (allOnesDist (N + 1)) ∈
            convexHull ℝ (⋃ j : Fin 1,
              blockProdSet 2 (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
                ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_blk j)
                ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_rem j)) := by
          refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, ?_⟩)
          refine ⟨fun _ => diagClassMat (allOnesDist (n₀ + 1)), diagClassMat (allOnesDist ((N + 1) % (n₀ + 1))), ?_, ?_, hall_block n₀ N⟩
          · intro _; exact hlo n₀ ⟨allOnesDist (n₀ + 1), allOnesDist_mem_DisjointNull (n₀ + 1), rfl⟩
          · dsimp only [selfBlockCover]
            split_ifs with h0
            · rw [Set.mem_singleton_iff]
              ext a b
              simp only [diagClassMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.diagonal_apply, Matrix.one_apply, finCongr, Equiv.coe_fn_symm_mk]
              have ha_lt : a.val < 1 := by simpa [h0] using a.isLt
              have hb_lt : b.val < 1 := by simpa [h0] using b.isLt
              have hab : a = b := Fin.ext (by omega)
              rw [if_pos hab, if_pos (by apply Fin.ext; simp [hab])]
              have hall0 : allOnesDist ((N + 1) % (n₀ + 1)) ((finPowTwoEquiv _).symm a) = 1 := by
                unfold allOnesDist; rw [if_pos (by ext k; exact absurd k.isLt (by omega))]
              rw [hall0, Complex.ofReal_one]
            · refine ⟨diagClassMat (allOnesDist ((N + 1) % (n₀ + 1) - 1 + 1)),
                hlo _ ⟨allOnesDist _, allOnesDist_mem_DisjointNull _, rfl⟩, ?_⟩
              have hsub1 : (N + 1) % (n₀ + 1) - 1 + 1 = (N + 1) % (n₀ + 1) :=
                Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
              have hcongr_all : ∀ (a b : ℕ) (h : a = b),
                  reindexMat (finCongr (congrArg (2 ^ ·) h)) (diagClassMat (allOnesDist a)) =
                    diagClassMat (allOnesDist b) := by
                intro a b h; subst h; ext x y; simp [reindexMat, finCongr]
              exact hcongr_all _ _ hsub1
        refine le_trans (iInf₂_le _ hall_mem) (dMax_le_of_le ?_)
        -- `diagClassMat (allOnesDist (N+1)) ≤ exp((N+1) log 2) • diagClassMat P` since `P (1^{N+1}) ≥ 2^{-(N+1)}`!
        have hP1 : (2 : ℝ)⁻¹ ^ (N + 1) ≤ P (fun _ => true) := by
          have hK := hP.2 Finset.univ
          have hfilt : (Finset.univ.filter fun x : Fin (N + 1) → Bool => isAllOnesOn Finset.univ x) = {fun _ => true} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isAllOnesOn]
            exact ⟨fun h => funext fun i => h i trivial, fun h i _ => by rw [h]⟩
          rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hK; exact hK
        have hexp2 : Real.exp (((N + 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (N + 1) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [hexp2, Matrix.le_iff]
        have hdiff : (((2 : ℝ) ^ (N + 1) : ℝ) : ℂ) • diagClassMat P - diagClassMat (allOnesDist (N + 1)) =
            Matrix.diagonal fun i => (((2 : ℝ) ^ (N + 1) * P ((finPowTwoEquiv (N + 1)).symm i) -
              allOnesDist (N + 1) ((finPowTwoEquiv (N + 1)).symm i) : ℝ) : ℂ) := by
          ext a b; by_cases h : a = b <;> simp [diagClassMat, h]
        rw [hdiff, Matrix.posSemidef_diagonal_iff]
        intro i; rw [Complex.nonneg_iff]; refine ⟨?_, rfl⟩
        simp only [Complex.ofReal_re]
        unfold allOnesDist
        split_ifs with hall
        · rw [hall]
          have hmul := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (N + 1))
          rw [inv_pow, mul_inv_cancel₀ (by positivity)] at hmul
          linarith
        · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (N + 1)) (hP.1.1 ((finPowTwoEquiv (N + 1)).symm i))]
      refine le_trans (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N + 1))) hfwd) ?_
      rw [← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
    unfold deltaSep
    refine le_trans (Filter.liminf_le_liminf (Eventually.of_forall fun n₀ =>
      le_trans (Filter.limsup_le_limsup (Eventually.of_forall (hpt n₀)))
        (le_of_eq (tendsto_const_nhds (x := (Real.log 2 : EReal)) (f := (Filter.atTop : Filter ℕ))).limsup_eq)))
      (le_of_eq (tendsto_const_nhds (x := (Real.log 2 : EReal)) (f := (Filter.atTop : Filter ℕ))).liminf_eq)
  -- Helper: general lower bound `(3 / 10) log 2 ≤ deltaSep A` for any `A` with `DisjointNullMat ⊆ A ⊆ SingleSetNullMat`!
  have hlower : ∀ (A : (N : ℕ) → Set (Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ))
      (hA_ne : ∀ N, (A N).Nonempty) (hA_sub : ∀ N, A N ⊆ DensitySet (2 ^ (N + 1)))
      (hA_conv : ∀ N, Convex ℝ (A N)) (hA_comp : ∀ N, IsCompact (A N))
      (hlo : ∀ N, DisjointNullMat N ⊆ A N) (hhi : ∀ N, A N ⊆ SingleSetNullMat N),
      ((3 / 10 * Real.log 2 : ℝ) : EReal) ≤ deltaSep A hA_ne hA_sub hA_conv hA_comp := by
    intro A hA_ne hA_sub hA_conv hA_comp hlo hhi
    -- Show for EVERY `n₀`, `limsup_N lFwd(A N, selfBlockCover n₀ N) / (N + 1) ≥ (3/10) log 2`!
    have hlim_n0 : ∀ n₀ : ℕ, ((3 / 10 * Real.log 2 : ℝ) : EReal) ≤
        Filter.limsup (fun N => lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) / ((N + 1 : ℕ) : EReal))
          Filter.atTop := by
      intro n₀
      -- For `N ≥ max 20 (5 * (n₀ + 1) + 10)`, `ρ_N := mix35 ∈ DisjointNull (N + 1)` gives
      -- `lFwd / (N + 1) ≥ (3/10) log 2 - log 3 / (N + 1)`!
      have hN_lb : ∀ N : ℕ, max 20 (5 * (n₀ + 1) + 10) ≤ N →
          ((3 / 10 * Real.log 2 - Real.log 3 / ((N + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
            lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) / ((N + 1 : ℕ) : EReal) := by
        intro N hN_big
        set j : ℕ := (3 * (N + 1) + 4) / 5
        set w : ℝ := 3 * (2 : ℝ) ^ (-(3 * ((N + 1 : ℕ) : ℝ) / 10))
        let ρ_cl : (Fin (N + 1) → Bool) → ℝ := (1 - w) • unifShellDist (N + 1) j + w • allOnesDist (N + 1)
        have hρ_mem : diagClassMat ρ_cl ∈ A N :=
          hlo N ⟨ρ_cl, mix35_mem_DisjointNull (by omega), rfl⟩
        have hfwd_ge : ((-Real.log w : ℝ) : EReal) ≤
            lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) := by
          refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ A N) =>
            ⨅ τ ∈ convexHull ℝ (⋃ k : Fin 1,
              blockProdSet 2 (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
                ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_blk k)
                ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_rem k)),
              dMax τ ρ) (diagClassMat ρ_cl) hρ_mem)
          refine le_iInf₂ fun τ hτ => ?_
          -- Show `dMax τ (diagClassMat ρ_cl) ≥ -log w`!
          refine le_iInf₂ fun lam hle => ?_
          rw [EReal.coe_le_coe_iff]
          -- Every generator `M ∈ blockProdSet ...` is `diagClassMat P_prod` for a product of `SingleSetNull` factors!
          -- And `τ ∈ convexHull` is a finite convex combination `∑ α_i • diagClassMat P_i`, so `τ = diagClassMat τ_cl`
          -- with `τ_cl = ∑ α_i • P_i`, where every `P_i` with `α_i > 0` has `supp(P_i) ⊆ supp(ρ_cl)` (since `τ ≤ e^lam • ρ_cl`),
          -- hence `P_i = allOnesDist (N + 1)` by `theorem7_part3_support_rigidity`!
          -- Therefore `τ_cl (1^{N+1}) = 1 ≤ e^lam * ρ_cl (1^{N+1}) = e^lam * w` (since `j < N + 1` so `unifShellDist (N+1) j (1^{N+1}) = 0`)!
          have hτ_all1 : (τ (finPowTwoEquiv (N + 1) (fun _ => true)) (finPowTwoEquiv (N + 1) (fun _ => true))).re = 1 := by
            -- Express `hτ` using `convexHull_eq` / `Finset.centerMass`!
            rw [convexHull_eq] at hτ
            obtain ⟨ι, t, α, z, hα0, hα1, hz_mem, rfl⟩ := hτ
            -- First show every `z i` with `i ∈ t` and `0 < α i` equals `diagClassMat (allOnesDist (N + 1))`!
            have hz_eq : ∀ i ∈ t, 0 < α i → z i = diagClassMat (allOnesDist (N + 1)) := by
              intro i hi hαi
              obtain ⟨_, ⟨k, rfl⟩, τ_seq, τ_rem, hseq, hrem, hz_form⟩ := hz_mem i hi
              -- Each `τ_seq b` is in `A n₀ ⊆ SingleSetNullMat n₀`, and `τ_rem` is in `K_rem`!
              choose P_blk hP_blk hτ_seq_eq using fun b => hhi n₀ (hseq b)
              have hrem_ex : ∃ R_rem : (Fin ((N + 1) % (n₀ + 1)) → Bool) → ℝ,
                  R_rem ∈ SingleSetNull ((N + 1) % (n₀ + 1)) ∧ τ_rem = diagClassMat R_rem := by
                dsimp only [selfBlockCover] at hrem
                split_ifs at hrem with h0
                · rw [Set.mem_singleton_iff] at hrem
                  refine ⟨allOnesDist ((N + 1) % (n₀ + 1)), DisjointNull_subset_SingleSetNull _ (allOnesDist_mem_DisjointNull _), ?_⟩
                  rw [hrem]; ext a b
                  simp only [diagClassMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
                    Matrix.diagonal_apply, Matrix.one_apply, finCongr, Equiv.coe_fn_symm_mk]
                  have ha_lt : a.val < 1 := by simpa [h0] using a.isLt
                  have hb_lt : b.val < 1 := by simpa [h0] using b.isLt
                  have hab : a = b := Fin.ext (by omega)
                  rw [if_pos hab, if_pos (by apply Fin.ext; simp [hab])]
                  have hall0 : allOnesDist ((N + 1) % (n₀ + 1)) ((finPowTwoEquiv _).symm a) = 1 := by
                    unfold allOnesDist; rw [if_pos (by ext c; exact absurd c.isLt (by omega))]
                  rw [hall0, Complex.ofReal_one]
                · obtain ⟨M_rem, hM_rem, rfl⟩ := hrem
                  obtain ⟨R0, hR0, rfl⟩ := hhi _ hM_rem
                  have hsub1 : (N + 1) % (n₀ + 1) - 1 + 1 = (N + 1) % (n₀ + 1) :=
                    Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
                  have hcast : ∀ (a b : ℕ) (h : a = b) (R : (Fin a → Bool) → ℝ),
                      R ∈ SingleSetNull a →
                      ∃ R' ∈ SingleSetNull b, reindexMat (finCongr (congrArg (2 ^ ·) h)) (diagClassMat R) = diagClassMat R' := by
                    intro a b h R hR; subst h; exact ⟨R, hR, by ext x y; simp [reindexMat, finCongr]⟩
                  exact hcast _ _ hsub1 R0 hR0
              obtain ⟨R_rem, hR_rem, hτ_rem_eq⟩ := hrem_ex
              -- Define the product classical distribution `P_prod : (Fin (N + 1) → Bool) → ℝ`!
              let m := (N + 1) / (n₀ + 1)
              let r₀ := (N + 1) % (n₀ + 1)
              have hmr : m * (n₀ + 1) + r₀ = N + 1 := div_mul_add_mod_eq (N + 1) (n₀ + 1)
              let P_prod : (Fin (N + 1) → Bool) → ℝ := fun x =>
                (∏ b : Fin m, P_blk b (fun c => x ⟨b.val * (n₀ + 1) + c.val, by nlinarith [b.isLt, c.isLt]⟩)) *
                R_rem (fun c => x ⟨m * (n₀ + 1) + c.val, by omega⟩)
              -- Show `z i = diagClassMat P_prod` in 2 lines via `diagClassMat_blockProd`!
              have hz_diag : z i = diagClassMat P_prod := by
                have hseq_fn : τ_seq = fun b => diagClassMat (P_blk b) := funext fun b => (hτ_seq_eq b).symm
                rw [hz_form, hseq_fn, hτ_rem_eq]
                exact diagClassMat_blockProd hmr P_blk R_rem
              -- Show `P_prod ∈ ClassSimplex (N + 1)` and `supp(P_prod) ⊆ {wt = j} ∪ {1^{N+1}}`!
              have hP_simp : P_prod ∈ ClassSimplex (N + 1) := by
                have hM_den : z i ∈ DensitySet (2 ^ (N + 1)) := by
                  rw [hz_form]
                  refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef
                    (kronListMat_posSemidef _ _ fun b => (hA_sub n₀ (hseq b)).1)
                    ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).hrem_sub k hrem).1), ?_⟩
                  rw [reindexMat_trace, kronMat_trace, ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).hrem_sub k hrem).2, mul_one]
                  have htr_l : ∀ (k' : ℕ) (f : Fin k' → Matrix (Fin (2 ^ (n₀ + 1))) (Fin (2 ^ (n₀ + 1))) ℂ),
                      (∀ b, (f b).trace = 1) → (kronListMat k' f).trace = 1 := fun k' => by
                    induction k' with
                    | zero => intro _ _; rw [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
                    | succ k' ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, ih _ (fun b => hf b.succ), mul_one]
                  exact htr_l _ _ fun b => (hA_sub n₀ (hseq b)).2
                rw [hz_diag] at hM_den
                refine ⟨fun x => ?_, ?_⟩
                · have hpsd := (Matrix.posSemidef_diagonal_iff.mp hM_den.1) (finPowTwoEquiv (N + 1) x)
                  simpa using (Complex.nonneg_iff.mp hpsd).1
                · have htr := congrArg Complex.re hM_den.2
                  simp only [diagClassMat, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re,
                    Complex.one_re] at htr
                  rwa [Equiv.sum_comp (finPowTwoEquiv (N + 1)).symm P_prod] at htr
              have hsupp : ∀ x : Fin (N + 1) → Bool, P_prod x > 0 → hammingWt x = j ∨ x = fun _ => true := by
                intro x hx_pos
                -- From `hle : centerMass t α z ≤ exp(lam) • diagClassMat ρ_cl`, evaluate at basis vector `e_{finPowTwoEquiv x}`!
                have hdiag_le : (Finset.centerMass t α z (finPowTwoEquiv (N + 1) x) (finPowTwoEquiv (N + 1) x)).re ≤
                    Real.exp lam * ρ_cl x := by
                  let e_x : Fin (2 ^ (N + 1)) → ℂ := Pi.single (finPowTwoEquiv (N + 1) x) 1
                  have hq := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg e_x)).1
                  have hquad : ∀ M : Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ,
                      star e_x ⬝ᵥ M.mulVec e_x = M (finPowTwoEquiv (N + 1) x) (finPowTwoEquiv (N + 1) x) := fun M => by
                    simp [e_x, dotProduct, Matrix.mulVec, Pi.single_apply]
                  rw [hquad] at hq
                  simp only [Matrix.sub_apply, Matrix.smul_apply, diagClassMat, Matrix.diagonal_apply_eq,
                    Equiv.symm_apply_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero] at hq
                  linarith
                have hcm_ge : α i * P_prod x ≤ (Finset.centerMass t α z (finPowTwoEquiv (N + 1) x) (finPowTwoEquiv (N + 1) x)).re := by
                  rw [Finset.centerMass_eq_of_sum_1 t z hα1]
                  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.real_smul,
                    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                  have hterm_nn : ∀ i' ∈ t, 0 ≤ α i' * (z i' (finPowTwoEquiv (N + 1) x) (finPowTwoEquiv (N + 1) x)).re := fun i' hi' => by
                    refine mul_nonneg (hα0 i' hi') ?_
                    obtain ⟨_, ⟨k', rfl⟩, τ_s, τ_r, hs, hr, hz'⟩ := hz_mem i' hi'
                    have hpsd : (z i').PosSemidef := by
                      rw [hz']; exact reindexMat_posSemidef _ (kronMat_posSemidef
                        (kronListMat_posSemidef _ _ fun b => (hA_sub n₀ (hs b)).1)
                        ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).hrem_sub k' hr).1)
                    let e_x : Fin (2 ^ (N + 1)) → ℂ := Pi.single (finPowTwoEquiv (N + 1) x) 1
                    have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg e_x)).1
                    have hquad : star e_x ⬝ᵥ (z i').mulVec e_x = z i' (finPowTwoEquiv (N + 1) x) (finPowTwoEquiv (N + 1) x) := by
                      simp [e_x, dotProduct, Matrix.mulVec, Pi.single_apply]
                    rwa [hquad] at hq
                  have h1 := Finset.single_le_sum hterm_nn hi
                  rw [hz_diag] at h1
                  simpa [diagClassMat, Matrix.diagonal_apply_eq] using h1
                have hρx_pos : 0 < ρ_cl x := by
                  have hpos1 : 0 < α i * P_prod x := mul_pos hαi hx_pos
                  have : 0 < Real.exp lam * ρ_cl x := lt_of_lt_of_le hpos1 (le_trans hcm_ge hdiag_le)
                  exact pos_of_mul_pos_right this (Real.exp_pos lam).le
                by_contra hneither; push_neg at hneither
                have hzero : ρ_cl x = 0 := by
                  simp [ρ_cl, unifShellDist, allOnesDist, hneither.1, hneither.2]
                linarith
              have hP_all1 := theorem7_part3_support_rigidity hmr.symm
                (Nat.mod_lt (N + 1) (Nat.succ_pos n₀)) (by omega : j + (n₀ + 1) < N + 1)
                hP_simp P_blk R_rem hP_blk hR_rem (fun _ => rfl) hsupp
              rw [hz_diag, hP_all1]
            rw [Finset.centerMass_eq_of_sum_1 t z hα1]
            simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.real_smul,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hterm : ∀ i ∈ t, α i * (z i (finPowTwoEquiv (N + 1) (fun _ => true)) (finPowTwoEquiv (N + 1) (fun _ => true))).re = α i := fun i hi => by
              by_cases hα0' : α i = 0
              · simp [hα0']
              · have hαpos : 0 < α i := lt_of_le_of_ne (hα0 i hi) (Ne.symm hα0')
                rw [hz_eq i hi hαpos]
                simp [diagClassMat, Matrix.diagonal_apply_eq, allOnesDist]
            rw [Finset.sum_congr rfl hterm, hα1]
          -- Evaluate `hle` at `(1^{N+1}, 1^{N+1})`: `1 ≤ e^lam * w`!
          let e1 : Fin (2 ^ (N + 1)) → ℂ := Pi.single (finPowTwoEquiv (N + 1) (fun _ => true)) 1
          have hq := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg e1)).1
          have hquad : ∀ M : Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ,
              star e1 ⬝ᵥ M.mulVec e1 = M (finPowTwoEquiv (N + 1) (fun _ => true)) (finPowTwoEquiv (N + 1) (fun _ => true)) := fun M => by
            simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hquad] at hq
          simp only [Matrix.sub_apply, Matrix.smul_apply, diagClassMat, Matrix.diagonal_apply_eq,
            Equiv.symm_apply_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hτ_all1] at hq
          have hρ1 : ρ_cl (fun _ => true) = w := by
            have hwt_all : hammingWt (fun _ : Fin (N + 1) => true) = N + 1 := by simp [hammingWt]
            have hj_lt : j ≠ N + 1 := by omega
            simp [ρ_cl, unifShellDist, allOnesDist, hwt_all, hj_lt.symm]
          rw [hρ1] at hq
          have hw_pos : 0 < w := by positivity
          have hle_exp : w⁻¹ ≤ Real.exp lam := by
            rw [inv_le_iff_one_le_mul₀ hw_pos]; linarith
          have hlog := Real.log_le_log (inv_pos.mpr hw_pos) hle_exp
          rw [Real.log_inv, Real.log_exp] at hlog; exact hlog
        -- Divide `hfwd_ge` by `N + 1`:
        have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N + 1))) hfwd_ge
        refine le_trans ?_ hdiv
        change ((3 / 10 * Real.log 2 - Real.log 3 / ((N + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
          ((-Real.log w : ℝ) : EReal) / (((N + 1 : ℕ) : ℝ) : EReal)
        rw [← EReal.coe_div, EReal.coe_le_coe_iff]
        have hlogw : -Real.log w = (3 / 10 * Real.log 2) * ((N + 1 : ℕ) : ℝ) - Real.log 3 := by
          simp only [w]
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          ring
        rw [hlogw, sub_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
      have htend : Filter.Tendsto (fun N : ℕ => ((3 / 10 * Real.log 2 - Real.log 3 / ((N + 1 : ℕ) : ℝ) : ℝ) : EReal))
          Filter.atTop (nhds ((3 / 10 * Real.log 2 : ℝ) : EReal)) := by
        have h1 : Filter.Tendsto (fun N : ℕ => 3 / 10 * Real.log 2 - Real.log 3 / ((N + 1 : ℕ) : ℝ))
            Filter.atTop (nhds (3 / 10 * Real.log 2)) := by
          have h0 : Filter.Tendsto (fun N : ℕ => Real.log 3 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 3)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using (tendsto_const_nhds (x := 3 / 10 * Real.log 2)).sub h0
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h1
      exact le_trans (le_of_eq htend.limsup_eq.symm)
        (Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨max 20 (5 * (n₀ + 1) + 10), hN_lb⟩))
    unfold deltaSep
    exact le_trans (le_of_eq (tendsto_const_nhds (x := ((3 / 10 * Real.log 2 : ℝ) : EReal)) (f := (Filter.atTop : Filter ℕ))).liminf_eq.symm)
      (Filter.liminf_le_liminf (Eventually.of_forall hlim_n0))
  exact ⟨⟨hlower DisjointNullMat _ _ _ _ (fun _ => Set.Subset.rfl) (fun N _ ⟨P, hP, hx⟩ => ⟨P, DisjointNull_subset_SingleSetNull _ hP, hx⟩),
          hupper DisjointNullMat _ _ _ _ (fun _ => Set.Subset.rfl) (fun N _ ⟨P, hP, hx⟩ => ⟨P, DisjointNull_subset_SingleSetNull _ hP, hx⟩)⟩,
         ⟨hlower SingleSetNullMat _ _ _ _ (fun N _ ⟨P, hP, hx⟩ => ⟨P, DisjointNull_subset_SingleSetNull _ hP, hx⟩) (fun _ => Set.Subset.rfl),
          hupper SingleSetNullMat _ _ _ _ (fun N _ ⟨P, hP, hx⟩ => ⟨P, DisjointNull_subset_SingleSetNull _ hP, hx⟩) (fun _ => Set.Subset.rfl)⟩⟩

/-! ### 3. Theorem 7, Part 3(b): Exact Operational Limit `s̲(r) = s̄(r) = S_disjoint q r` -/

/-- Diagonal matrix embedding of the product Bernoulli alternative `Bern(q)^{⊗ (N + 1)}`. -/
def bernProdMat (N : ℕ) (q : ℝ) : Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ :=
  diagClassMat (bernProd (N + 1) q)

/-- Exact weight-`j` shell probability under `Bern(q)^{⊗ N}`:
`Q_shell N q j = binom(N, j) * q^j * (1 - q)^{N - j}`. -/
def bernShellProb (N : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  ((N.choose j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (N - j)

lemma bernShellProb_pos {N j : ℕ} {q : ℝ} (hj : j ≤ N) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < bernShellProb N q j := by
  unfold bernShellProb
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hch : (0 : ℝ) < ((N.choose j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  positivity

lemma bernProd_eq_pow_of_hammingWt {N j : ℕ} {q : ℝ} {x : Fin N → Bool} (hwt : hammingWt x = j) :
    bernProd N q x = q ^ j * (1 - q) ^ (N - j) := by
  unfold bernProd
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin N => x i = true).card = j := hwt
  have h2 : (Finset.univ.filter fun i : Fin N => ¬ x i = true).card = N - j := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun i => x i = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
  rw [h1, h2]

lemma sum_bernProd_shell (N j : ℕ) (q : ℝ) (hj : j ≤ N) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool => hammingWt x = j), bernProd N q x =
      bernShellProb N q j := by
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin N → Bool => hammingWt x = j),
      bernProd N q x = q ^ j * (1 - q) ^ (N - j) := fun x hx =>
    bernProd_eq_pow_of_hammingWt (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_hammingWt_eq N j]
  unfold bernShellProb; ring

lemma bernShellProb_le_exp_binKL {N j : ℕ} {q : ℝ} (hN : 0 < N) (hj : j ≤ N) (hq0 : 0 < q) (hq1 : q < 1) :
    bernShellProb N q j ≤ Real.exp (-(N : ℝ) * binKL ((j : ℝ) / (N : ℝ)) q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set p : ℝ := (j : ℝ) / (N : ℝ)
  have hNj : (N : ℝ) * p = (j : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
  have hN1j : (N : ℝ) * (1 - p) = ((N - j : ℕ) : ℝ) := by rw [Nat.cast_sub hj]; linarith
  have hkl : -(N : ℝ) * binKL p q =
      (N : ℝ) * binEnt p + ((j : ℝ) * Real.log q + ((N - j : ℕ) : ℝ) * Real.log (1 - q)) := by
    by_cases hp0 : p = 0
    · have hj0 : (j : ℝ) = 0 := by rw [← hNj, hp0, mul_zero]
      have hNj0 : ((N - j : ℕ) : ℝ) = (N : ℝ) := by rw [← hN1j, hp0, sub_zero, mul_one]
      rw [hp0, hj0, hNj0]; unfold binKL binEnt
      simp [Real.log_inv]
    · by_cases hp1 : p = 1
      · have hjN : (j : ℝ) = (N : ℝ) := by rw [← hNj, hp1, mul_one]
        have hNj0 : ((N - j : ℕ) : ℝ) = 0 := by rw [← hN1j, hp1, sub_self, mul_zero]
        rw [hp1, hjN, hNj0]; unfold binKL binEnt
        simp [Real.log_inv]
      · have hp_pos : 0 < p := lt_of_le_of_ne (by positivity) (Ne.symm hp0)
        have hp_lt1 : p < 1 := lt_of_le_of_ne ((div_le_one hN_pos).mpr (by exact_mod_cast hj)) hp1
        have h1p : 0 < 1 - p := sub_pos.mpr hp_lt1
        unfold binKL binEnt
        have h2 : (N : ℝ) * (p * Real.log q + (1 - p) * Real.log (1 - q)) =
            (j : ℝ) * Real.log q + ((N - j : ℕ) : ℝ) * Real.log (1 - q) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hNj, hN1j]
        rw [Real.log_div hp_pos.ne' hq0.ne', Real.log_div h1p.ne' h1q.ne']
        linarith
  rw [hkl, Real.exp_add, Real.exp_add, mul_comm (j : ℝ), mul_comm ((N - j : ℕ) : ℝ),
    ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos h1q, Real.rpow_natCast, Real.rpow_natCast]
  unfold bernShellProb
  have hch := choose_le_exp_binEnt hN hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hch (by positivity)

lemma exp_binKL_le_bernShellProb {N j : ℕ} {q : ℝ} (hN : 0 < N) (hj : j ≤ N) (hq0 : 0 < q) (hq1 : q < 1) :
    ((N : ℝ) + 1)⁻¹ * Real.exp (-(N : ℝ) * binKL ((j : ℝ) / (N : ℝ)) q) ≤ bernShellProb N q j := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set p : ℝ := (j : ℝ) / (N : ℝ)
  have hNj : (N : ℝ) * p = (j : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
  have hN1j : (N : ℝ) * (1 - p) = ((N - j : ℕ) : ℝ) := by rw [Nat.cast_sub hj]; linarith
  have hkl : -(N : ℝ) * binKL p q =
      (N : ℝ) * binEnt p + ((j : ℝ) * Real.log q + ((N - j : ℕ) : ℝ) * Real.log (1 - q)) := by
    by_cases hp0 : p = 0
    · have hj0 : (j : ℝ) = 0 := by rw [← hNj, hp0, mul_zero]
      have hNj0 : ((N - j : ℕ) : ℝ) = (N : ℝ) := by rw [← hN1j, hp0, sub_zero, mul_one]
      rw [hp0, hj0, hNj0]; unfold binKL binEnt
      simp [Real.log_inv]
    · by_cases hp1 : p = 1
      · have hjN : (j : ℝ) = (N : ℝ) := by rw [← hNj, hp1, mul_one]
        have hNj0 : ((N - j : ℕ) : ℝ) = 0 := by rw [← hN1j, hp1, sub_self, mul_zero]
        rw [hp1, hjN, hNj0]; unfold binKL binEnt
        simp [Real.log_inv]
      · have hp_pos : 0 < p := lt_of_le_of_ne (by positivity) (Ne.symm hp0)
        have hp_lt1 : p < 1 := lt_of_le_of_ne ((div_le_one hN_pos).mpr (by exact_mod_cast hj)) hp1
        have h1p : 0 < 1 - p := sub_pos.mpr hp_lt1
        unfold binKL binEnt
        have h2 : (N : ℝ) * (p * Real.log q + (1 - p) * Real.log (1 - q)) =
            (j : ℝ) * Real.log q + ((N - j : ℕ) : ℝ) * Real.log (1 - q) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hNj, hN1j]
        rw [Real.log_div hp_pos.ne' hq0.ne', Real.log_div h1p.ne' h1q.ne']
        linarith
  rw [hkl, Real.exp_add, Real.exp_add, mul_comm (j : ℝ), mul_comm ((N - j : ℕ) : ℝ),
    ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos h1q, Real.rpow_natCast, Real.rpow_natCast]
  unfold bernShellProb
  have hch := mul_le_mul_of_nonneg_right (exp_binEnt_le_choose hN hj) (by positivity : 0 ≤ q ^ j * (1 - q) ^ (N - j))
  linarith

lemma allOnesProb_le_exp_J_fn {N j k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkj : k ≤ j) (hjn : j ≤ N) :
    allOnesProb N j k ≤ ((N : ℝ) + 1) * Real.exp (-(N : ℝ) * J_fn ((k : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))) := by
  have hj0 : 0 < j := lt_of_lt_of_le hk hkj
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
  have hdiv_eq : ((k : ℝ) / (N : ℝ)) / ((j : ℝ) / (N : ℝ)) = (k : ℝ) / (j : ℝ) := by
    field_simp [hN_pos.ne', hj_pos.ne']
  have hJ : -(N : ℝ) * J_fn ((k : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) =
      (j : ℝ) * binEnt ((k : ℝ) / (j : ℝ)) - (N : ℝ) * binEnt ((k : ℝ) / (N : ℝ)) := by
    unfold J_fn; rw [hdiv_eq]; field_simp [hN_pos.ne']; ring
  rw [hJ, Real.exp_sub]
  unfold allOnesProb
  have hnum := choose_le_exp_binEnt hj0 hkj
  have hden := exp_binEnt_le_choose hN (le_trans hkj hjn)
  have hden_pos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ * Real.exp ((N : ℝ) * binEnt ((k : ℝ) / (N : ℝ))) := by positivity
  have hNch_pos : (0 : ℝ) < ((N.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_trans hkj hjn))
  calc ((j.choose k : ℕ) : ℝ) / ((N.choose k : ℕ) : ℝ)
      ≤ Real.exp ((j : ℝ) * binEnt ((k : ℝ) / (j : ℝ))) /
          (((N : ℝ) + 1)⁻¹ * Real.exp ((N : ℝ) * binEnt ((k : ℝ) / (N : ℝ)))) :=
        div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
    _ = ((N : ℝ) + 1) * (Real.exp ((j : ℝ) * binEnt ((k : ℝ) / (j : ℝ))) /
          Real.exp ((N : ℝ) * binEnt ((k : ℝ) / (N : ℝ)))) := by
        field_simp [(by positivity : (N : ℝ) + 1 ≠ 0), (Real.exp_pos _).ne']

lemma exp_J_fn_le_allOnesProb {N j k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkj : k ≤ j) (hjn : j ≤ N) :
    ((N : ℝ) + 1)⁻¹ * Real.exp (-(N : ℝ) * J_fn ((k : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))) ≤ allOnesProb N j k := by
  have hj0 : 0 < j := lt_of_lt_of_le hk hkj
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
  have hdiv_eq : ((k : ℝ) / (N : ℝ)) / ((j : ℝ) / (N : ℝ)) = (k : ℝ) / (j : ℝ) := by
    field_simp [hN_pos.ne', hj_pos.ne']
  have hJ : -(N : ℝ) * J_fn ((k : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) =
      (j : ℝ) * binEnt ((k : ℝ) / (j : ℝ)) - (N : ℝ) * binEnt ((k : ℝ) / (N : ℝ)) := by
    unfold J_fn; rw [hdiv_eq]; field_simp [hN_pos.ne']; ring
  rw [hJ, Real.exp_sub]
  unfold allOnesProb
  have hnum := exp_binEnt_le_choose hj0 hkj
  have hden := choose_le_exp_binEnt hN (le_trans hkj hjn)
  have hNch_pos : (0 : ℝ) < ((N.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_trans hkj hjn))
  have hj_le_N : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjn 1
  have hnum' : ((N : ℝ) + 1)⁻¹ * Real.exp ((j : ℝ) * binEnt ((k : ℝ) / (j : ℝ))) ≤ ((j.choose k : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hj_le_N) (Real.exp_pos _).le) hnum
  calc ((N : ℝ) + 1)⁻¹ * (Real.exp ((j : ℝ) * binEnt ((k : ℝ) / (j : ℝ))) /
        Real.exp ((N : ℝ) * binEnt ((k : ℝ) / (N : ℝ))))
      = (((N : ℝ) + 1)⁻¹ * Real.exp ((j : ℝ) * binEnt ((k : ℝ) / (j : ℝ)))) /
          Real.exp ((N : ℝ) * binEnt ((k : ℝ) / (N : ℝ))) := by ring
    _ ≤ ((j.choose k : ℕ) : ℝ) / ((N.choose k : ℕ) : ℝ) :=
        div_le_div₀ (by positivity) hnum' hNch_pos hden

/-- Quantitative slope bound for `J_fn`: for `0 < u ≤ y₁ ≤ y₂ ≤ 1`,
`u * (y₂ - y₁) ≤ J_fn u y₁ - J_fn u y₂`. -/
lemma J_fn_sub_ge {u y₁ y₂ : ℝ} (hu : 0 < u) (huy₁ : u ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    u * (y₂ - y₁) ≤ J_fn u y₁ - J_fn u y₂ := by
  by_cases heq : y₁ = y₂
  · subst heq; simp
  · have hlt : y₁ < y₂ := lt_of_le_of_ne hy₁₂ heq
    -- Show `g(y) := J_fn u y + u * y` is antitone on `[y₁, y₂]`!
    have hcont' : ContinuousOn (fun y => J_fn u y + u * y) (Set.Icc y₁ y₂) := by
      have heq_fn : ∀ y ∈ Set.Icc y₁ y₂,
          J_fn u y + u * y = binEnt u + u * Real.log (u / y) + y * ((1 - u / y) * Real.log (1 - u / y)) + u * y := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hu (le_trans huy₁ hy.1)
        unfold J_fn binEnt
        field_simp [hy_pos.ne']; ring
      refine ContinuousOn.congr ?_ heq_fn
      have hdiv : ContinuousOn (fun y => u / y) (Set.Icc y₁ y₂) :=
        continuousOn_const.div continuousOn_id fun y hy => (lt_of_lt_of_le hu (le_trans huy₁ hy.1)).ne'
      refine (((continuousOn_const.add (continuousOn_const.mul
        (hdiv.log fun y hy => (div_pos hu (lt_of_lt_of_le hu (le_trans huy₁ hy.1))).ne'))).add
        (continuousOn_id.mul (Real.continuous_mul_log.continuousOn.comp (continuousOn_const.sub hdiv)
          (fun _ _ => Set.mem_univ _)))).add (continuousOn_const.mul continuousOn_id))
    have hderiv : ∀ y ∈ Set.Ioo y₁ y₂, deriv (fun t => J_fn u t + u * t) y ≤ 0 := by
      intro y hy
      have huy : u < y := lt_of_le_of_lt huy₁ hy.1
      have hy_pos : 0 < y := lt_trans hu huy
      have h1uy : 0 < 1 - u / y := sub_pos.mpr ((div_lt_one hy_pos).mpr huy)
      have hdg : HasDerivAt (fun t => J_fn u t + u * t) (Real.log (1 - u / y) + u) y := by
        have hloc : (fun t => J_fn u t + u * t) =ᶠ[nhds y]
            (fun t => binEnt u + u * Real.log (u / t) + (t - u) * Real.log (1 - u / t) + u * t) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_Ioi (a := (0 : ℝ))) hy_pos] with t ht
          have ht' : (0 : ℝ) < t := ht
          unfold J_fn binEnt; field_simp [ht'.ne']; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
        have hd1 : HasDerivAt (fun t => u / t) ((0 * y - u * 1) / y ^ 2) y :=
          (hasDerivAt_const y u).div (hasDerivAt_id y) hy_pos.ne'
        have hd1' : HasDerivAt (fun t => u / t) (-(u / y ^ 2)) y := by convert hd1 using 1; ring
        have hd2 : HasDerivAt (fun t => Real.log (u / t)) ((-(u / y ^ 2)) / (u / y)) y :=
          hd1'.log (div_pos hu hy_pos).ne'
        have hd3 : HasDerivAt (fun t => 1 - u / t) (u / y ^ 2) y := by
          convert (hasDerivAt_const y (1 : ℝ)).sub hd1' using 1; ring
        have hd4 : HasDerivAt (fun t => Real.log (1 - u / t)) ((u / y ^ 2) / (1 - u / y)) y :=
          hd3.log h1uy.ne'
        have hd5 : HasDerivAt (fun t => (t - u) * Real.log (1 - u / t))
            (1 * Real.log (1 - u / y) + (y - u) * ((u / y ^ 2) / (1 - u / y))) y :=
          ((hasDerivAt_id y).sub_const u).mul hd4
        have hd6 : HasDerivAt (fun t => binEnt u + u * Real.log (u / t) + (t - u) * Real.log (1 - u / t) + u * t)
            (0 + u * ((-(u / y ^ 2)) / (u / y)) + (1 * Real.log (1 - u / y) + (y - u) * ((u / y ^ 2) / (1 - u / y))) + u) y :=
          (((hasDerivAt_const y (binEnt u)).add (hd2.const_mul u)).add hd5).add
            (by simpa using (hasDerivAt_id y).const_mul u)
        convert hd6 using 1
        have hyu : y - u = y * (1 - u / y) := by field_simp [hy_pos.ne']
        rw [hyu]; field_simp [hu.ne', hy_pos.ne', h1uy.ne']; ring
      rw [hdg.deriv]
      have hlog : Real.log (1 - u / y) ≤ -(u / y) := by
        linarith [Real.log_le_sub_one_of_pos h1uy]
      have huy_ge : u ≤ u / y := (le_div_iff₀ hy_pos).mpr (mul_le_of_le_one_right hu.le (le_trans hy.2.le hy₂))
      linarith
    have hdiff : DifferentiableOn ℝ (fun t => J_fn u t + u * t) (Set.Ioo y₁ y₂) := fun y hy => by
      have huy : u < y := lt_of_le_of_lt huy₁ hy.1
      have hy_pos : 0 < y := lt_trans hu huy
      have h1uy : 0 < 1 - u / y := sub_pos.mpr ((div_lt_one hy_pos).mpr huy)
      have hloc : (fun t => J_fn u t + u * t) =ᶠ[nhds y]
          (fun t => binEnt u + u * Real.log (u / t) + (t - u) * Real.log (1 - u / t) + u * t) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioi (a := (0 : ℝ))) hy_pos] with t ht
        have ht' : (0 : ℝ) < t := ht
        unfold J_fn binEnt; field_simp [ht'.ne']; ring
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hloc).differentiableWithinAt
      have hd1 : DifferentiableAt ℝ (fun t => u / t) y := (differentiableAt_const u).div differentiableAt_id hy_pos.ne'
      exact (((differentiableAt_const _).add ((hd1.log (div_pos hu hy_pos).ne').const_mul u)).add
        ((differentiableAt_id.sub (differentiableAt_const u)).mul
          (((differentiableAt_const 1).sub hd1).log h1uy.ne'))).add (differentiableAt_id.const_mul u)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc y₁ y₂) hcont' (by rwa [interior_Icc])
      (by rwa [interior_Icc])
    have hle := hanti (Set.left_mem_Icc.mpr hy₁₂) (Set.right_mem_Icc.mpr hy₁₂) hy₁₂
    linarith

lemma trReal_diagClassMat {n : ℕ} (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (P : (Fin n → Bool) → ℝ) :
    trReal T (diagClassMat P) = ∑ x : Fin n → Bool, (T (finPowTwoEquiv n x) (finPowTwoEquiv n x)).re * P x := by
  unfold trReal diagClassMat
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [← Equiv.sum_comp (finPowTwoEquiv n) (fun i => (T i i).re * P ((finPowTwoEquiv n).symm i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply]

lemma diag_entry_bounds_of_mem_effectSet {D : ℕ} {T : Matrix (Fin D) (Fin D) ℂ} (hT : T ∈ EffectSet D) (i : Fin D) :
    0 ≤ (T i i).re ∧ (T i i).re ≤ 1 := by
  let e : Fin D → ℂ := Pi.single i 1
  have hq : ∀ M : Matrix (Fin D) (Fin D) ℂ, star e ⬝ᵥ M.mulVec e = M i i := fun M => by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  have h0 := (Complex.nonneg_iff.mp (hT.1.dotProduct_mulVec_nonneg e)).1
  have h1 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hT.2).dotProduct_mulVec_nonneg e)).1
  rw [hq] at h0 h1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
  exact ⟨h0, by linarith⟩

/-- Uniform distribution `U_n(x) = 2^{-n}` lies in `DisjointNull n`. -/
def unifDist (n : ℕ) (_ : Fin n → Bool) : ℝ := (2 : ℝ)⁻¹ ^ n

lemma unifDist_mem_DisjointNull (n : ℕ) : unifDist n ∈ DisjointNull n := by
  refine ⟨⟨fun _ => by unfold unifDist; positivity, ?_⟩, ?_⟩
  · unfold unifDist
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  · intro D hne hpair
    -- By induction on `D` (since `unifDist` is i.i.d. `Bern(1/2)` and `D` is pairwise disjoint),
    -- `probNoAllOnes D (unifDist n) = ∏ S ∈ D, (1 - 2^{-|S|})` with EQUALITY!
    -- Even simpler: prove `∀ s : Finset (Finset (Fin n)), (∀ S ∈ s, S.Nonempty) → (s : Set _).Pairwise Disjoint →
    --   (Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ s, ¬ isAllOnesOn S x)).card =
    --     (∏ S ∈ s, (2 ^ S.card - 1)) * 2 ^ (n - (s.biUnion id).card)`!
    have hcard : ∀ (s : Finset (Finset (Fin n))), (s : Set (Finset (Fin n))).Pairwise Disjoint →
        ((Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ s, ¬ isAllOnesOn S x)).card : ℝ) * (2 : ℝ)⁻¹ ^ n =
          ∏ S ∈ s, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Finset.prod_empty]
          rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (by positivity)]
      | @insert S₀ s hS₀ ih =>
          intro hpair'
          have hpair_s : (s : Set (Finset (Fin n))).Pairwise Disjoint :=
            hpair'.mono (Finset.coe_subset.mpr (Finset.subset_insert S₀ s))
          have hdisj : Disjoint S₀ (s.biUnion id) := by
            rw [Finset.disjoint_biUnion_right]
            intro S hS
            exact hpair' (Finset.mem_insert_self S₀ s) (Finset.mem_insert_of_mem hS) (fun h => hS₀ (h ▸ hS))
          -- Split `Fin n → Bool` into `(S₀ → Bool) × (S₀ᶜ → Bool)`!
          let e : (Fin n → Bool) ≃ ({i : Fin n // i ∈ S₀} → Bool) × ({i : Fin n // i ∉ S₀} → Bool) :=
            { toFun := fun x => (fun i => x i.1, fun i => x i.1)
              invFun := fun p i => if h : i ∈ S₀ then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
              left_inv := fun x => by ext i; by_cases h : i ∈ S₀ <;> simp [h]
              right_inv := fun p => by
                ext i
                · simp [i.2]
                · simp [i.2] }
          have hfilt_eq : (Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ insert S₀ s, ¬ isAllOnesOn S x)).card =
              (2 ^ S₀.card - 1) *
              ((Finset.univ.filter (fun y : {i : Fin n // i ∉ S₀} → Bool =>
                ∀ S ∈ s, ¬ (∀ i ∈ S, ∃ hi : i ∉ S₀, y ⟨i, hi⟩ = true))).card) := by
            let A : Finset ({i : Fin n // i ∈ S₀} → Bool) :=
              Finset.univ.filter (fun a => ¬ ∀ i : {i : Fin n // i ∈ S₀}, a i = true)
            let B : Finset ({i : Fin n // i ∉ S₀} → Bool) :=
              Finset.univ.filter (fun y => ∀ S ∈ s, ¬ (∀ i ∈ S, ∃ hi : i ∉ S₀, y ⟨i, hi⟩ = true))
            have hA_card : A.card = 2 ^ S₀.card - 1 := by
              have hcomp : A = Finset.univ.erase (fun _ => true) := by
                ext a; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                constructor
                · intro h hEq; exact h (fun i => by rw [hEq])
                · intro h hall; exact h (funext hall)
              rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_coe]
            rw [← hA_card, ← Finset.card_product]
            refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx
              rw [Finset.mem_product]
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall => hx.2 S₀ (Finset.mem_insert_self _ _) (fun i hi => hall ⟨i, hi⟩)⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS hall => hx.2 S (Finset.mem_insert_of_mem hS) (fun i hi => (hall i hi).2)⟩⟩
            · intro x₁ _ x₂ _ hEq; exact e.injective hEq
            · intro p hp
              rw [Finset.mem_product] at hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS hall => ?_⟩, e.apply_symm_apply p⟩
              rcases Finset.mem_insert.mp hS with rfl | hSs
              · exact (Finset.mem_filter.mp hp.1).2 fun i => by simpa [e, i.2] using hall i.1 i.2
              · refine (Finset.mem_filter.mp hp.2).2 S hSs fun i hi => ?_
                have hi_not : i ∉ S₀ := Finset.disjoint_right.mp hdisj (Finset.mem_biUnion.mpr ⟨S, hSs, hi⟩)
                exact ⟨hi_not, by simpa [e, hi_not] using hall i hi⟩
          have hfilt_s : (Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ s, ¬ isAllOnesOn S x)).card =
              2 ^ S₀.card *
              ((Finset.univ.filter (fun y : {i : Fin n // i ∉ S₀} → Bool =>
                ∀ S ∈ s, ¬ (∀ i ∈ S, ∃ hi : i ∉ S₀, y ⟨i, hi⟩ = true))).card) := by
            let B : Finset ({i : Fin n // i ∉ S₀} → Bool) :=
              Finset.univ.filter (fun y => ∀ S ∈ s, ¬ (∀ i ∈ S, ∃ hi : i ∉ S₀, y ⟨i, hi⟩ = true))
            have hU : (Finset.univ : Finset ({i : Fin n // i ∈ S₀} → Bool)).card = 2 ^ S₀.card := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
            rw [← hU, ← Finset.card_product]
            refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx; rw [Finset.mem_product]
              exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS hall =>
                hx.2 S hS fun i hi => (hall i hi).2⟩⟩
            · intro x₁ _ x₂ _ hEq; exact e.injective hEq
            · intro p hp
              rw [Finset.mem_product] at hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS hall => ?_⟩, e.apply_symm_apply p⟩
              refine (Finset.mem_filter.mp hp.2).2 S hS fun i hi => ?_
              have hi_not : i ∉ S₀ := Finset.disjoint_right.mp hdisj (Finset.mem_biUnion.mpr ⟨S, hS, hi⟩)
              exact ⟨hi_not, by simpa [e, hi_not] using hall i hi⟩
          rw [Finset.prod_insert hS₀, ← ih hpair_s, hfilt_eq, hfilt_s]
          push_cast [Nat.cast_sub (Nat.one_le_pow S₀.card 2 (by norm_num))]
          have h2pos : (2 : ℝ) ^ S₀.card ≠ 0 := by positivity
          have hinv : (2 : ℝ)⁻¹ ^ S₀.card * (2 : ℝ) ^ S₀.card = 1 := by rw [inv_pow, inv_mul_cancel₀ h2pos]
          have hmul : (2 : ℝ) ^ S₀.card - 1 = (1 - (2 : ℝ)⁻¹ ^ S₀.card) * (2 : ℝ) ^ S₀.card := by
            rw [sub_mul, one_mul, hinv]
          rw [hmul]; ring
    unfold probNoAllOnes unifDist
    rw [Finset.sum_const, nsmul_eq_mul, hcard D hpair]

/-- Helper: basic positivity, upper bound `≤ 1`, and `finiteExp ≤ max r 0` for any nonempty
`A ⊆ DensitySet (2 ^ (N + 1))` against `{bernProdMat N q}`. -/
lemma optDetectProb_bern_bounds {N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ)
    {A : Set (Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ)}
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ DensitySet (2 ^ (N + 1))) :
    0 < optDetectProb A {bernProdMat N q} (N + 1) r ∧
    optDetectProb A {bernProdMat N q} (N + 1) r ≤ 1 ∧
    BddAbove {p : ℝ | ∃ T ∈ EffectSet (2 ^ (N + 1)),
      supportFunc {bernProdMat N q} T ≤ Real.exp (-((N + 1 : ℕ) : ℝ) * r) ∧ p = minAccept A T} ∧
    finiteExp A {bernProdMat N q} (N + 1) r ≤ max r 0 := by
  have hbdd : BddAbove {p : ℝ | ∃ T ∈ EffectSet (2 ^ (N + 1)),
      supportFunc {bernProdMat N q} T ≤ Real.exp (-((N + 1 : ℕ) : ℝ) * r) ∧ p = minAccept A T} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨T', hT', _, rfl⟩
    obtain ⟨ρ, hρ⟩ := hA_ne
    have hbdd_lo : BddBelow (trReal T' '' A) :=
      ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact trReal_nonneg hT'.1 (hA_sub hσ).1⟩
    refine le_trans (csInf_le hbdd_lo ⟨ρ, hρ, rfl⟩) ?_
    have h1 := trReal_nonneg (Matrix.le_iff.mp hT'.2) (hA_sub hρ).1
    simp only [trReal, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
      (hA_sub hρ).2, Complex.one_re] at h1
    unfold trReal; linarith
  have hle1 : optDetectProb A {bernProdMat N q} (N + 1) r ≤ 1 := by
    refine csSup_le ?_ ?_
    · refine ⟨minAccept A 0, 0, ⟨Matrix.PosSemidef.zero, by simp [Matrix.le_iff, Matrix.PosSemidef.one]⟩, ?_, rfl⟩
      simp only [supportFunc, Set.image_singleton, csSup_singleton, trReal, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
      exact (Real.exp_pos _).le
    · rintro _ ⟨T', hT', _, rfl⟩
      obtain ⟨ρ, hρ⟩ := hA_ne
      have hbdd_lo : BddBelow (trReal T' '' A) :=
        ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact trReal_nonneg hT'.1 (hA_sub hσ).1⟩
      refine le_trans (csInf_le hbdd_lo ⟨ρ, hρ, rfl⟩) ?_
      have h1 := trReal_nonneg (Matrix.le_iff.mp hT'.2) (hA_sub hρ).1
      simp only [trReal, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        (hA_sub hρ).2, Complex.one_re] at h1
      unfold trReal; linarith
  -- Feasible test `c • I` with `c = exp(-(N+1) * max r 0)`:
  let c : ℝ := Real.exp (-((N + 1 : ℕ) : ℝ) * max r 0)
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_max_right r 0, show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity])
  let T : Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ := ((c : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
  have hT_eff : T ∈ EffectSet (2 ^ (N + 1)) := by
    refine ⟨?_, ?_⟩
    · rw [show T = Matrix.diagonal (fun _ => ((c : ℝ) : ℂ)) by ext i j; by_cases h : i = j <;> simp [T, h]]
      rw [Matrix.posSemidef_diagonal_iff]; intro _; rw [Complex.nonneg_iff]; exact ⟨hc0.le, rfl⟩
    · rw [Matrix.le_iff, show (1 : Matrix _ _ ℂ) - T = Matrix.diagonal (fun _ => (((1 - c : ℝ) : ℂ))) by
        ext i j; by_cases h : i = j <;> simp [T, h]]
      rw [Matrix.posSemidef_diagonal_iff]; intro _; rw [Complex.nonneg_iff]
      exact ⟨by simp only [Complex.ofReal_re]; linarith, rfl⟩
  have hT_supp : supportFunc {bernProdMat N q} T ≤ Real.exp (-((N + 1 : ℕ) : ℝ) * r) := by
    have htr : (bernProdMat N q).trace = 1 :=
      (diagClassMat_mem_densitySet (bernProd_mem_ClassSimplex (n := N + 1) hq0.le hq1.le)).2
    simp only [supportFunc, Set.image_singleton, csSup_singleton, trReal, T, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, htr, Complex.one_re, mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith [le_max_left r 0, show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity])
  have hT_acc : minAccept A T = c := by
    unfold minAccept
    have hEq : trReal T '' A = {c} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩; simp [trReal, T, (hA_sub hρ).2]
      · rintro rfl; obtain ⟨ρ, hρ⟩ := hA_ne; exact ⟨ρ, hρ, by simp [trReal, T, (hA_sub hρ).2]⟩
    rw [hEq, csInf_singleton]
  have hc_le : c ≤ optDetectProb A {bernProdMat N q} (N + 1) r :=
    le_csSup hbdd ⟨T, hT_eff, hT_supp, hT_acc.symm⟩
  have hpos : 0 < optDetectProb A {bernProdMat N q} (N + 1) r := lt_of_lt_of_le hc0 hc_le
  have hfe : finiteExp A {bernProdMat N q} (N + 1) r ≤ max r 0 := by
    unfold finiteExp
    have hlog := Real.log_le_log hc0 hc_le
    simp only [c, Real.log_exp] at hlog
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]; linarith
  exact ⟨hpos, hle1, hbdd, hfe⟩

/-- Nonnegativity of binary KL divergence `binKL y q ≥ 0` on `[0, 1] × (0, 1)`. -/
lemma binKL_nonneg_Icc {y q : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ binKL y q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases hyz : y = 0
  · subst hyz; simp [binKL]; exact Real.log_nonpos h1q.le (by linarith)
  · by_cases hyo : y = 1
    · subst hyo; rw [binKL_one q hq0]; exact Real.log_nonneg ((one_le_inv₀ hq0).mpr hq1.le)
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
      have h1y : 0 < 1 - y := sub_pos.mpr (lt_of_le_of_ne hy1 hyo)
      unfold binKL
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 hy_pos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos h1q h1y)
      rw [Real.log_div hq0.ne' hy_pos.ne'] at h1
      rw [Real.log_div h1q.ne' h1y.ne'] at h2
      rw [Real.log_div hy_pos.ne' hq0.ne', Real.log_div h1y.ne' h1q.ne']
      have hsum : y * (1 - q / y) + (1 - y) * (1 - (1 - q) / (1 - y)) = 0 := by
        field_simp [hy_pos.ne', h1y.ne']; ring
      nlinarith

lemma S_disjoint_inner_bddAbove {q r u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    BddAbove {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
      w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} := by
  refine ⟨Real.log 2 + max r 0, ?_⟩
  rintro _ ⟨y, hy, _, rfl⟩
  have hJnn : 0 ≤ J_fn u y := J_fn_nonneg hu.1 hy.1 hy.2
  have hKLnn : 0 ≤ binKL y q := binKL_nonneg_Icc (le_trans hu.1.le hy.1) hy.2 hq0 hq1
  have hmax : max (r - binKL y q) 0 ≤ max r 0 := max_le_max (by linarith) le_rfl
  nlinarith [hu.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

lemma S_disjoint_le_inner {q r u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    S_disjoint q r ≤ sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
      w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨u', hu', rfl⟩
  have hJ1 : J_fn u' 1 = 0 := by simp [J_fn]
  refine le_trans ?_ (le_csSup (S_disjoint_inner_bddAbove hq0 hq1 hu')
    ⟨1, ⟨hu'.2, le_rfl⟩, by rw [hJ1]; exact mul_nonneg hu'.1.le (Real.log_nonneg (by norm_num)), rfl⟩)
  rw [hJ1, sub_zero]
  exact add_nonneg (mul_nonneg hu'.1.le (Real.log_nonneg (by norm_num))) (le_max_right _ _)

lemma tendsto_log_add_one_div_atTop :
    Filter.Tendsto (fun N : ℕ => Real.log (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    h1.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds)
  have hrat : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h1d : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine h1d.congr fun N => ?_
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hpos]
  have hmul : Filter.Tendsto (fun N : ℕ =>
      (Real.log (((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 1)) *
      ((((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    simpa using h2.mul hrat
  refine hmul.congr fun N => ?_
  have hpos : ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]

lemma tendsto_cube_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) + 1) ^ 3 * Real.exp (-((N + 1 : ℕ) : ℝ) * c))
      Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h2 : Filter.Tendsto (fun N : ℕ => (c * ((N + 1 : ℕ) : ℝ)) ^ 3 * Real.exp (-(c * ((N + 1 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) :=
    h1.comp (Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hrat : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h1d : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine h1d.congr fun N => ?_
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hpos]
  have h3 : Filter.Tendsto (fun N : ℕ => ((((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) ^ 3 / c ^ 3)
      Filter.atTop (nhds (1 / c ^ 3)) := by
    simpa [one_pow] using (hrat.pow 3).div_const (c ^ 3)
  have hmul : Filter.Tendsto (fun N : ℕ =>
      (((((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) ^ 3 / c ^ 3) *
      ((c * ((N + 1 : ℕ) : ℝ)) ^ 3 * Real.exp (-(c * ((N + 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds 0) := by
    simpa using h3.mul h2
  refine hmul.congr fun N => ?_
  have hNpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hexp : -(c * ((N + 1 : ℕ) : ℝ)) = -((N + 1 : ℕ) : ℝ) * c := by ring
  rw [hexp]; field_simp [hNpos, hc.ne']

/-- **Theorem 7, Part 3(b) — Achievability (`s̄_sing(r) ≤ S_disjoint q r`):** -/
lemma theorem7_part3_achievability {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (r : ℝ) :
    upperExp (fun N r' => finiteExp (SingleSetNullMat N) {bernProdMat N q} (N + 1) r') r ≤ S_disjoint q r := by
  set s_sing : ℕ → ℝ → ℝ := fun N r' => finiteExp (SingleSetNullMat N) {bernProdMat N q} (N + 1) r'
  have hq_lt1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hs_nonneg : ∀ N : ℕ, 0 ≤ s_sing N r := fun N => by
    simp only [s_sing, finiteExp]
    have hbd := optDetectProb_bern_bounds hq0 hq_lt1 r (SingleSetNullMat_props N).1 (SingleSetNullMat_props N).2.1
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hbd.1.le hbd.2.1)) (by positivity)
  unfold upperExp S_disjoint
  have hne_outer : {v : ℝ | ∃ u ∈ Set.Ioc (0 : ℝ) 1,
      v = sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0}}.Nonempty :=
    ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  refine le_csInf hne_outer ?_
  rintro _ ⟨u, hu, rfl⟩
  set F_u : ℝ := sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
    w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0}
  -- Universal weight-shell test `T_N`: for every `N`, `s_sing N r` is bounded by the worst-case shell `j ≥ k_N`!
  have hN_bound : ∀ N : ℕ, ∃ y ∈ Set.Icc (((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) 1,
      J_fn (((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) y ≤
        (((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.log 2 +
          2 * Real.log (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) ∧
      s_sing N r ≤
        (((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.log 2 -
          J_fn (((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) y +
          max (r - binKL y q) 0 +
          3 * Real.log (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    set N' : ℕ := N + 1
    have hN'_pos : 0 < N' := Nat.succ_pos N
    have hN'_rpos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
    set k : ℕ := max 1 (Nat.ceil ((N' : ℝ) * u))
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hk_le_N' : k ≤ N' := max_le hN'_pos (Nat.ceil_le.mpr (by nlinarith [hu.2]))
    -- Build universal weight-shell test `T_N = diagClassMat t_N`!
    let t_N : (Fin N' → Bool) → ℝ := fun x =>
      min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q (hammingWt x)))
    let T_N : Matrix (Fin (2 ^ N')) (Fin (2 ^ N')) ℂ := diagClassMat t_N
    have ht_01 : ∀ x, 0 ≤ t_N x ∧ t_N x ≤ 1 := fun x =>
      ⟨le_min zero_le_one (div_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
        (bernShellProb_pos (hammingWt_le x) hq0 hq_lt1).le)), min_le_left _ _⟩
    have hT_eff : T_N ∈ EffectSet (2 ^ N') := by
      refine ⟨?_, ?_⟩
      · dsimp only [T_N, diagClassMat]; rw [Matrix.posSemidef_diagonal_iff]
        intro i; rw [Complex.nonneg_iff]; exact ⟨(ht_01 _).1, rfl⟩
      · rw [Matrix.le_iff, show (1 : Matrix _ _ ℂ) - T_N =
          Matrix.diagonal fun i => (((1 - t_N ((finPowTwoEquiv N').symm i) : ℝ) : ℂ)) by
            ext a b; by_cases h : a = b <;> simp [T_N, diagClassMat, h]]
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; rw [Complex.nonneg_iff]
        exact ⟨by simp only [Complex.ofReal_re]; linarith [(ht_01 ((finPowTwoEquiv N').symm i)).2], rfl⟩
    have hT_supp : supportFunc {bernProdMat N q} T_N ≤ Real.exp (-(N' : ℝ) * r) := by
      simp only [supportFunc, Set.image_singleton, csSup_singleton, bernProdMat, trReal_diagClassMat]
      have hdiag_t : ∀ x : Fin N' → Bool, (T_N (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re = t_N x := fun x => by
        simp [T_N, diagClassMat, Matrix.diagonal_apply_eq]
      simp only [hdiag_t]
      -- Partition by Hamming weight `j ∈ Finset.range (N' + 1)`!
      have hpart : ∑ x : Fin N' → Bool, t_N x * bernProd N' q x =
          ∑ j ∈ Finset.range (N' + 1),
            ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), t_N x * bernProd N' q x := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (N' + 1))
          (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x)))]
      rw [hpart]
      have hshell_le : ∀ j ∈ Finset.range (N' + 1),
          ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), t_N x * bernProd N' q x ≤
            Real.exp (-(N' : ℝ) * r) / ((N' : ℝ) + 1) := fun j hj => by
        have hj_le : j ≤ N' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
            t_N x * bernProd N' q x =
              min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j)) * bernProd N' q x := fun x hx => by
          simp only [t_N, (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_bernProd_shell N' j q hj_le]
        have hQp := bernShellProb_pos hj_le hq0 hq_lt1
        calc min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j)) * bernShellProb N' q j
            ≤ (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j)) * bernShellProb N' q j :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hQp.le
          _ = Real.exp (-(N' : ℝ) * r) / ((N' : ℝ) + 1) := by field_simp [hQp.ne', (by positivity : (N' : ℝ) + 1 ≠ 0)]
      calc ∑ j ∈ Finset.range (N' + 1),
            ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), t_N x * bernProd N' q x
          ≤ ∑ _j ∈ Finset.range (N' + 1), (Real.exp (-(N' : ℝ) * r) / ((N' : ℝ) + 1)) := Finset.sum_le_sum hshell_le
        _ = Real.exp (-(N' : ℝ) * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp [(by positivity : (N' : ℝ) + 1 ≠ 0)]
    -- Now lower-bound `minAccept (SingleSetNullMat N) T_N` via subset averaging over `|S| = k`!
    -- Define `M_N := min_{j ∈ [k, N'], A(N', j, k) ≥ 2^{-k}/(N'+1)} ...`!
    let S_good : Finset ℕ := (Finset.Icc k N').filter (fun j => (2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1) ≤ allOnesProb N' j k)
    have hS_good_ne : S_good.Nonempty := by
      refine ⟨N', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_le_N', le_rfl⟩, ?_⟩⟩
      unfold allOnesProb
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le_N').ne')]
      have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_le_one_of_le₀ (le_trans h1 (by linarith [show (0 : ℝ) ≤ (N' : ℝ) by positivity])) (by positivity)
    let f_shell : ℕ → ℝ := fun j =>
      ((2 : ℝ)⁻¹ ^ k / (((N' : ℝ) + 1) * allOnesProb N' j k)) *
        min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j))
    obtain ⟨j_star, hj_star_mem, hj_star_min⟩ := S_good.exists_min_image f_shell hS_good_ne
    have hj_star_Icc := (Finset.mem_filter.mp hj_star_mem).1
    have hj_star_A := (Finset.mem_filter.mp hj_star_mem).2
    have hkj_s : k ≤ j_star := (Finset.mem_Icc.mp hj_star_Icc).1
    have hjn_s : j_star ≤ N' := (Finset.mem_Icc.mp hj_star_Icc).2
    have hacc_ge : f_shell j_star ≤ minAccept (SingleSetNullMat N) T_N := by
      refine le_csInf ((SingleSetNullMat_props N).1.image _) ?_
      rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      -- Subset averaging over `S ∈ powersetCard k univ`:
      have havg : (2 : ℝ)⁻¹ ^ k ≤ ∑ j ∈ Finset.Icc k N',
          (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x) * allOnesProb N' j k := by
        have hsum_S : ((N'.choose k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
            ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N')),
              ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => isAllOnesOn S x), P x := by
          calc ((N'.choose k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k
              = ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N')), (2 : ℝ)⁻¹ ^ k := by
                  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N')),
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => isAllOnesOn S x), P x := by
                  refine Finset.sum_le_sum fun S hS => ?_
                  have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
                  simpa [hSc] using hP.2 S
        -- Swap the double sum over `S` and `x`: each `x` of weight `j` is counted `j.choose k` times!
        have hswap : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N')),
              ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => isAllOnesOn S x), P x =
            ∑ x : Fin N' → Bool, ((hammingWt x).choose k : ℝ) * P x := by
          have h1 : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N')),
              ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => isAllOnesOn S x), P x =
                ∑ x : Fin N' → Bool, if isAllOnesOn S x then P x else 0 := fun S _ => by
            rw [Finset.sum_filter]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; norm_cast
          have hbij : ((Finset.powersetCard k (Finset.univ : Finset (Fin N'))).filter (fun S => isAllOnesOn S x)).card =
              (Finset.powersetCard k (Finset.univ.filter (fun i : Fin N' => x i = true))).card := by
            congr 1; ext S; constructor
            · intro h
              rw [Finset.mem_filter, Finset.mem_powersetCard] at h
              exact Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 i hi⟩, h.1.2⟩
            · intro h
              rw [Finset.mem_powersetCard] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2⟩,
                fun i hi => (Finset.mem_filter.mp (h.1 hi)).2⟩
          rw [hbij, Finset.card_powersetCard]; rfl
        rw [hswap] at hsum_S
        -- Partition `x` by `j = hammingWt x` (terms with `j < k` have `j.choose k = 0`)!
        have hpart_x : ∑ x : Fin N' → Bool, ((hammingWt x).choose k : ℝ) * P x =
            ∑ j ∈ Finset.Icc k N', ((j.choose k : ℕ) : ℝ) *
              (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (N' + 1))
            (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x)))]
          have hzero : ∀ j ∈ Finset.range (N' + 1), j ∉ Finset.Icc k N' →
              ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), ((hammingWt x).choose k : ℝ) * P x = 0 := by
            intro j hj hj_not
            have hjk : j < k := by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hj_not; omega
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2, Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul]
          rw [← Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) hzero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [hpart_x] at hsum_S
        have hNch_pos : (0 : ℝ) < ((N'.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le_N')
        rw [← le_div_iff₀' hNch_pos, Finset.sum_div] at hsum_S
        refine le_trans hsum_S (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        unfold allOnesProb; ring
      -- Pigeonhole over `j ∈ Finset.Icc k N'` (card ≤ N' + 1):
      have hex_j : ∃ j ∈ Finset.Icc k N',
          (2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1) ≤
            (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x) * allOnesProb N' j k := by
        by_contra hall; push_neg at hall
        have hlt : ∑ j ∈ Finset.Icc k N',
            (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x) * allOnesProb N' j k <
            ((Finset.Icc k N').card : ℝ) * ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1)) := by
          have hne_Icc : (Finset.Icc k N').Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk_le_N'⟩⟩
          calc ∑ j ∈ Finset.Icc k N',
                (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x) * allOnesProb N' j k
              < ∑ _j ∈ Finset.Icc k N', ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1)) := Finset.sum_lt_sum_of_nonempty hne_Icc hall
            _ = ((Finset.Icc k N').card : ℝ) * ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Finset.Icc k N').card : ℝ) ≤ (N' : ℝ) + 1 := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : N' + 1 - k ≤ N' + 1)
        have hle2 : ((Finset.Icc k N').card : ℝ) * ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1)) ≤ (2 : ℝ)⁻¹ ^ k := by
          calc ((Finset.Icc k N').card : ℝ) * ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1))
              ≤ ((N' : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (2 : ℝ)⁻¹ ^ k := mul_div_cancel₀ _ (by positivity)
        linarith
      obtain ⟨j, hj_Icc, hj_ge⟩ := hex_j
      have hP_le1 : ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x ≤ 1 := by
        rw [← hP.1.2]
        exact Finset.sum_le_univ_sum_of_nonneg hP.1.1
      have hj_in_good : j ∈ S_good := by
        refine Finset.mem_filter.mpr ⟨hj_Icc, le_trans hj_ge ?_⟩
        have hAnn : 0 ≤ allOnesProb N' j k := by unfold allOnesProb; positivity
        nlinarith
      have hAj_pos : 0 < allOnesProb N' j k := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hj_in_good).2
      have hP_ge : (2 : ℝ)⁻¹ ^ k / (((N' : ℝ) + 1) * allOnesProb N' j k) ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), P x := by
        rw [div_le_iff₀ (mul_pos (by positivity) hAj_pos)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (N' : ℝ) + 1)).mp hj_ge
        linarith
      -- Finally bound `trReal T_N (diagClassMat P)` by restricting to weight-`j` shell!
      refine le_trans (hj_star_min j hj_in_good) ?_
      rw [trReal_diagClassMat]
      have hdiag_t : ∀ x : Fin N' → Bool, (T_N (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re = t_N x := fun x => by
        simp [T_N, diagClassMat, Matrix.diagonal_apply_eq]
      simp only [hdiag_t]
      have hsub : ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j), t_N x * P x ≤
          ∑ x : Fin N' → Bool, t_N x * P x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (ht_01 x).1 (hP.1.1 x)
      refine le_trans ?_ hsub
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
          t_N x * P x =
            min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j)) * P x := fun x hx => by
        simp only [t_N, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right hP_ge (le_min zero_le_one (by
        have := bernShellProb_pos (Finset.mem_Icc.mp hj_Icc).2 hq0 hq_lt1; positivity))
    -- Now extract the witness `y := (j_star : ℝ) / (N' : ℝ)`!
    refine ⟨(j_star : ℝ) / (N' : ℝ), ⟨div_le_div_of_nonneg_right (by exact_mod_cast hkj_s) hN'_rpos.le,
      (div_le_one hN'_rpos).mpr (by exact_mod_cast hjn_s)⟩, ?_, ?_⟩
    · -- `J_fn (k/N') (j_star/N') ≤ (k/N') log 2 + 2 log(N'+1) / N'` from `hj_star_A` + `allOnesProb_le_exp_J_fn`!
      have hA_le := allOnesProb_le_exp_J_fn hN'_pos hk_pos hkj_s hjn_s
      have hcomb : (2 : ℝ)⁻¹ ^ k / ((N' : ℝ) + 1) ≤
          ((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * J_fn ((k : ℝ) / (N' : ℝ)) ((j_star : ℝ) / (N' : ℝ))) :=
        le_trans hj_star_A hA_le
      have hlog := Real.log_le_log (by positivity) hcomb
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_inv,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have h1 : (N' : ℝ) * J_fn ((k : ℝ) / (N' : ℝ)) ((j_star : ℝ) / (N' : ℝ)) ≤
          (k : ℝ) * Real.log 2 + 2 * Real.log ((N' : ℝ) + 1) := by linarith
      rw [← le_div_iff₀' hN'_rpos, add_div, mul_div_right_comm] at h1
      linarith
    · -- `s_sing N r ≤ - (1/N') log(f_shell j_star)`!
      have hAj_pos : 0 < allOnesProb N' j_star k := lt_of_lt_of_le (by positivity) hj_star_A
      have hQj_pos : 0 < bernShellProb N' q j_star := bernShellProb_pos hjn_s hq0 hq_lt1
      have hf_pos : 0 < f_shell j_star := mul_pos (by positivity) (lt_min zero_lt_one (by positivity))
      have hbdd := (optDetectProb_bern_bounds hq0 hq_lt1 r (SingleSetNullMat_props N).1 (SingleSetNullMat_props N).2.1).2.2.1
      have hopt_ge : f_shell j_star ≤ optDetectProb (SingleSetNullMat N) {bernProdMat N q} N' r :=
        le_trans hacc_ge (le_csSup hbdd ⟨T_N, hT_eff, hT_supp, rfl⟩)
      have hs_le : s_sing N r ≤ -Real.log (f_shell j_star) / (N' : ℝ) :=
        div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hf_pos hopt_ge)) hN'_rpos.le
      refine le_trans hs_le ?_
      -- Expand `-Real.log (f_shell j_star)` using `allOnesProb_le_exp_J_fn` and `bernShellProb_le_exp_binKL`!
      have hA_le := allOnesProb_le_exp_J_fn hN'_pos hk_pos hkj_s hjn_s
      have hQ_le := bernShellProb_le_exp_binKL hN'_pos hjn_s hq0 hq_lt1
      have hlogA : Real.log (allOnesProb N' j_star k) ≤
          Real.log ((N' : ℝ) + 1) - (N' : ℝ) * J_fn ((k : ℝ) / (N' : ℝ)) ((j_star : ℝ) / (N' : ℝ)) := by
        have h := Real.log_le_log hAj_pos hA_le
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h; linarith
      have hlogQ : Real.log (bernShellProb N' q j_star) ≤ -(N' : ℝ) * binKL ((j_star : ℝ) / (N' : ℝ)) q := by
        have h := Real.log_le_log hQj_pos hQ_le; rwa [Real.log_exp] at h
      have hlog_min : -Real.log (min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j_star))) ≤
          (N' : ℝ) * max (r - binKL ((j_star : ℝ) / (N' : ℝ)) q) 0 + Real.log ((N' : ℝ) + 1) := by
        rcases le_total 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j_star)) with hle1 | hge1
        · rw [min_eq_left hle1, Real.log_one, neg_zero]
          exact add_nonneg (mul_nonneg hN'_rpos.le (le_max_right _ _)) (Real.log_nonneg (by linarith))
        · rw [min_eq_right hge1, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
            Real.log_mul (by positivity) hQj_pos.ne']
          have h1 : (N' : ℝ) * (r - binKL ((j_star : ℝ) / (N' : ℝ)) q) ≤
              (N' : ℝ) * max (r - binKL ((j_star : ℝ) / (N' : ℝ)) q) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hN'_rpos.le
          linarith
      have hlog_f : -Real.log (f_shell j_star) =
          (k : ℝ) * Real.log 2 + Real.log ((N' : ℝ) + 1) + Real.log (allOnesProb N' j_star k) +
            (-Real.log (min 1 (Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1) * bernShellProb N' q j_star)))) := by
        simp only [f_shell]
        rw [Real.log_mul (by positivity) (lt_min zero_lt_one (by positivity)).ne',
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_inv,
          Real.log_mul (by positivity) hAj_pos.ne']; ring
      rw [hlog_f, div_le_iff₀ hN'_rpos]
      have h_eq : ((k : ℝ) / (N' : ℝ) * Real.log 2 - J_fn ((k : ℝ) / (N' : ℝ)) ((j_star : ℝ) / (N' : ℝ)) +
          max (r - binKL ((j_star : ℝ) / (N' : ℝ)) q) 0 + 3 * Real.log ((N' : ℝ) + 1) / (N' : ℝ)) * (N' : ℝ) =
          (k : ℝ) * Real.log 2 - (N' : ℝ) * J_fn ((k : ℝ) / (N' : ℝ)) ((j_star : ℝ) / (N' : ℝ)) +
          (N' : ℝ) * max (r - binKL ((j_star : ℝ) / (N' : ℝ)) q) 0 + 3 * Real.log ((N' : ℝ) + 1) := by
        field_simp [hN'_rpos.ne']
      rw [h_eq]; linarith
  -- Pass to the limit `N → ∞` using compactness of `[0, 1]` and continuity of `J_fn`, `binKL`!
  choose y_seq hy_Icc hy_J hy_s using hN_bound
  by_contra hgt; push_neg at hgt
  set ε : ℝ := (Filter.limsup (fun N => s_sing N r) Filter.atTop - F_u) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hfreq : ∃ᶠ N in Filter.atTop, F_u + ε < s_sing N r := by
    have hlt : F_u + ε < Filter.limsup (fun N => s_sing N r) Filter.atTop := by simp only [ε]; linarith
    exact Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le Filter.atTop hs_nonneg) hlt
  -- Extract a strictly increasing subsequence `φ : ℕ → ℕ` with `F_u + ε < s_sing (φ m) r`!
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- Since `y_seq (φ m) ∈ [0, 1]` (compact), extract a convergent sub-subsequence `y_seq (φ (ψ m)) → y₀`!
  have hy01 : ∀ m, y_seq (φ m) ∈ Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨le_trans (by positivity) (hy_Icc (φ m)).1, (hy_Icc (φ m)).2⟩
  obtain ⟨y₀, hy₀_01, ψ, hψ_mono, hy_tend⟩ := isCompact_Icc.tendsto_subseq hy01
  let idx : ℕ → ℕ := fun m => φ (ψ m)
  have hidx_top : Filter.Tendsto idx Filter.atTop Filter.atTop :=
    hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  let u_seq : ℕ → ℝ := fun N => ((max 1 (Nat.ceil (((N + 1 : ℕ) : ℝ) * u)) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hu_tend : Filter.Tendsto u_seq Filter.atTop (nhds u) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Filter.Tendsto (fun N : ℕ => u + 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds u) by
        simpa using (tendsto_const_nhds (x := u)).add h0) ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩
      simp only [u_seq]
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N)), mul_comm]
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    · refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / u), fun N hN => ?_⟩
      simp only [u_seq]
      have hN'_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have h1_le : 1 ≤ Nat.ceil (((N + 1 : ℕ) : ℝ) * u) := by
        rw [Nat.one_le_iff_ne_zero]; intro h0
        have : ((N + 1 : ℕ) : ℝ) * u ≤ 0 := Nat.ceil_eq_zero.mp h0
        linarith [mul_pos hN'_pos hu.1]
      rw [max_eq_right h1_le, div_le_iff₀ hN'_pos, add_mul, one_div_mul_cancel hN'_pos.ne']
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hN'_pos.le hu.1.le)
      linarith
  have hu_sub : Filter.Tendsto (fun m => u_seq (idx m)) Filter.atTop (nhds u) := hu_tend.comp hidx_top
  -- Therefore `y₀ ∈ [u, 1]`!
  have hy₀_Icc : y₀ ∈ Set.Icc u 1 :=
    ⟨le_of_tendsto_of_tendsto hu_sub hy_tend (Eventually.of_forall fun m => (hy_Icc (idx m)).1), hy₀_01.2⟩
  -- Continuity of `(a, b) ↦ J_fn a b` at `(u, y₀)` (since `0 < u ≤ y₀`):
  have hJ_tend : Filter.Tendsto (fun m => J_fn (u_seq (idx m)) (y_seq (idx m))) Filter.atTop (nhds (J_fn u y₀)) := by
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hu.1 hy₀_Icc.1
    have hdiv_tend : Filter.Tendsto (fun m => u_seq (idx m) / y_seq (idx m)) Filter.atTop (nhds (u / y₀)) :=
      hu_sub.div hy_tend hy₀_pos.ne'
    have hbin_cont : Continuous binEnt := by
      have heq : binEnt = fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
        ext x; unfold binEnt; ring
      rw [heq]
      exact (Real.continuous_mul_log.neg).sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    exact (hbin_cont.continuousAt.tendsto.comp hu_sub).sub
      (hy_tend.mul (hbin_cont.continuousAt.tendsto.comp hdiv_tend))
  -- Continuity of `y ↦ binKL y q` at `y₀`:
  have hKL_tend : Filter.Tendsto (fun m => binKL (y_seq (idx m)) q) Filter.atTop (nhds (binKL y₀ q)) := by
    have hcont : Continuous (fun y => binKL y q) := by
      have heq : (fun y => binKL y q) = fun y =>
          y * Real.log y + (1 - y) * Real.log (1 - y) - y * Real.log q - (1 - y) * Real.log (1 - q) := by
        ext y; unfold binKL
        by_cases hy0 : y = 0
        · simp [hy0]
        · by_cases hy1 : y = 1
          · simp [hy1]
          · rw [Real.log_div hy0 hq0.ne', Real.log_div (sub_ne_zero.mpr (Ne.symm hy1)) h1q.ne']; ring
      rw [heq]
      exact (((Real.continuous_mul_log.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
        (continuous_id.mul continuous_const)).sub ((continuous_const.sub continuous_id).mul continuous_const))
    exact hcont.continuousAt.tendsto.comp hy_tend
  -- `log(N'+1) / N' → 0`:
  have hlogN_sub := tendsto_log_add_one_div_atTop.comp hidx_top
  -- Therefore `J_fn u y₀ ≤ u * log 2`!
  have hy₀_J : J_fn u y₀ ≤ u * Real.log 2 := by
    have hlim_rhs : Filter.Tendsto (fun m => u_seq (idx m) * Real.log 2 +
        2 * Real.log (((idx m + 1 : ℕ) : ℝ) + 1) / ((idx m + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (u * Real.log 2)) := by
      have h0 : Filter.Tendsto (fun m => u_seq (idx m) * Real.log 2 +
          2 * (Real.log (((idx m + 1 : ℕ) : ℝ) + 1) / ((idx m + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds (u * Real.log 2)) := by
        simpa using (hu_sub.mul tendsto_const_nhds).add (hlogN_sub.const_mul 2)
      exact h0.congr fun m => by ring
    exact le_of_tendsto_of_tendsto hJ_tend hlim_rhs (Eventually.of_forall fun m => hy_J (idx m))
  -- And `F_u + ε ≤ u * log 2 - J_fn u y₀ + max (r - binKL y₀ q) 0 ≤ F_u`, contradiction!
  have hrhs_tend : Filter.Tendsto
      (fun m => u_seq (idx m) * Real.log 2 - J_fn (u_seq (idx m)) (y_seq (idx m)) +
        max (r - binKL (y_seq (idx m)) q) 0 +
        3 * Real.log (((idx m + 1 : ℕ) : ℝ) + 1) / ((idx m + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (u * Real.log 2 - J_fn u y₀ + max (r - binKL y₀ q) 0)) := by
    have h0 : Filter.Tendsto
        (fun m => u_seq (idx m) * Real.log 2 - J_fn (u_seq (idx m)) (y_seq (idx m)) +
          max (r - binKL (y_seq (idx m)) q) 0 +
          3 * (Real.log (((idx m + 1 : ℕ) : ℝ) + 1) / ((idx m + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (u * Real.log 2 - J_fn u y₀ + max (r - binKL y₀ q) 0)) := by
      simpa using (((hu_sub.mul tendsto_const_nhds).sub hJ_tend).add
        ((tendsto_const_nhds.sub hKL_tend).max tendsto_const_nhds)).add (hlogN_sub.const_mul 3)
    exact h0.congr fun m => by ring
  have hle_lim : F_u + ε ≤ u * Real.log 2 - J_fn u y₀ + max (r - binKL y₀ q) 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun m => le_trans (hφ_gt (ψ m)).le (hy_s (idx m)))
  have hle_Fu : u * Real.log 2 - J_fn u y₀ + max (r - binKL y₀ q) 0 ≤ F_u :=
    le_csSup (S_disjoint_inner_bddAbove hq0 hq_lt1 hu) ⟨y₀, hy₀_Icc, hy₀_J, rfl⟩
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 7, Part 3(b) — Converse in the intermediate regime `binKL (1/2) q < r < log q⁻¹`:** -/
lemma theorem7_part3_converse_mid {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr_lo : binKL (1 / 2) q < r) (hr_hi : r < Real.log q⁻¹) :
    S_disjoint q r ≤ lowerExp (fun N r' => finiteExp (DisjointNullMat N) {bernProdMat N q} (N + 1) r') r := by
  set s_disj : ℕ → ℝ → ℝ := fun N r' => finiteExp (DisjointNullMat N) {bernProdMat N q} (N + 1) r'
  have hq_lt1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hs_le_maxr : ∀ N : ℕ, s_disj N r ≤ max r 0 := fun N =>
    (optDetectProb_bern_bounds hq0 hq_lt1 r (DisjointNullMat_props N).1 (DisjointNullMat_props N).2.1).2.2.2
  let L : ℝ → ℝ := fun y => max (r - binKL y q) 0
  have hL_cont : Continuous L := by
    have hKL_cont : Continuous (fun y => binKL y q) := by
      have heq : (fun y => binKL y q) = fun y =>
          y * Real.log y + (1 - y) * Real.log (1 - y) - y * Real.log q - (1 - y) * Real.log (1 - q) := by
        ext y; unfold binKL
        by_cases hy0 : y = 0
        · simp [hy0]
        · by_cases hy1 : y = 1
          · simp [hy1]
          · rw [Real.log_div hy0 hq0.ne', Real.log_div (sub_ne_zero.mpr (Ne.symm hy1)) h1q.ne']; ring
      rw [heq]
      exact (((Real.continuous_mul_log.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
        (continuous_id.mul continuous_const)).sub ((continuous_const.sub continuous_id).mul continuous_const))
    exact (continuous_const.sub hKL_cont).max continuous_const
  have hL_anti : AntitoneOn L (Set.Icc (1 / 2 : ℝ) 1) := fun a ha b hb hab =>
    max_le_max (sub_le_sub_left (binKL_mono_right_of_ge hq0 hq_lt1 ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ hab) r) le_rfl
  have hL1 : L 1 = 0 := by
    simp only [L, binKL_one q hq0]; exact max_eq_right (by linarith)
  have hLhalf : L (1 / 2) = r - binKL (1 / 2) q := max_eq_left (by linarith)
  have hS_pos : 0 < S_disjoint q r := by
    have hell_pos : 0 < ell_q q r := by
      unfold ell_q
      rw [if_neg (not_le.mpr hr_lo), if_pos hr_hi.le]
      exact mul_pos (div_pos (Real.log_pos (by norm_num)) (by linarith)) (by linarith)
    exact lt_of_lt_of_le hell_pos ((theorem7_part3_fenchel_biconj hq0 hq1).1 r)
  have hS_le_Lhalf : S_disjoint q r ≤ L (1 / 2) := by
    by_contra hgt; push_neg at hgt
    set u : ℝ := min (1 / 2) ((S_disjoint q r - L (1 / 2)) / (2 * Real.log 2))
    have hu0 : 0 < u := lt_min (by norm_num) (div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
    have hu1 : u ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hu_small : u * Real.log 2 < S_disjoint q r - L (1 / 2) := by
      have hle := min_le_right (1 / 2 : ℝ) ((S_disjoint q r - L (1 / 2)) / (2 * Real.log 2))
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hle hlog2.le
      have : (S_disjoint q r - L (1 / 2)) / (2 * Real.log 2) * Real.log 2 = (S_disjoint q r - L (1 / 2)) / 2 := by
        field_simp [hlog2.ne']
      linarith
    have hS_le_Fu := S_disjoint_le_inner (r := r) hq0 hq_lt1 ⟨hu0, hu1⟩
    have hFu_le : sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + L y} ≤ u * Real.log 2 + L (1 / 2) := by
      have hJ1 : J_fn u 1 = 0 := by simp [J_fn]
      refine csSup_le ⟨_, 1, ⟨hu1, le_rfl⟩, by rw [hJ1]; exact mul_nonneg hu0.le (Real.log_nonneg (by norm_num)), rfl⟩ ?_
      rintro _ ⟨y, hy, hJy, rfl⟩
      have hy_half : 1 / 2 ≤ y := J_fn_le_imp_half_le hu0 hy.1 hy.2 hJy
      have hJnn : 0 ≤ J_fn u y := J_fn_nonneg hu0 hy.1 hy.2
      have hLy : L y ≤ L (1 / 2) := hL_anti ⟨le_rfl, by norm_num⟩ ⟨hy_half, hy.2⟩ hy_half
      linarith
    linarith
  have hmem_ivt : S_disjoint q r ∈ Set.Icc (L 1) (L (1 / 2)) := ⟨by linarith [hL1], hS_le_Lhalf⟩
  obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hL_cont.continuousOn hmem_ivt
  have hz_lt1 : z < 1 := lt_of_le_of_ne hz_Icc.2 fun h => by rw [h, hL1] at hz_eq; linarith
  suffices hε_lb : ∀ η > 0, S_disjoint q r - η ≤ lowerExp s_disj r by
    by_contra hlt; push_neg at hlt
    have h := hε_lb ((S_disjoint q r - lowerExp s_disj r) / 2) (by linarith)
    linarith
  intro η hη
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hL_cont.continuousOn (s := Set.Icc (1 / 2 : ℝ) 1)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (η / 2) (by linarith)
  set δ : ℝ := min (min ((1 - z) / 4) (η / 4)) (δ₀ / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ_z : z + 3 * δ < 1 := by linarith [min_le_left (min ((1 - z) / 4) (η / 4)) (δ₀ / 4), min_le_left ((1 - z) / 4) (η / 4)]
  have hδ_η : δ ≤ η / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_uc : 3 * δ < δ₀ := by linarith [min_le_right (min ((1 - z) / 4) (η / 4)) (δ₀ / 4)]
  unfold lowerExp
  refine Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop hs_le_maxr) ?_
  set c_exp : ℝ := min (δ * Real.log 2) (2 * δ ^ 2)
  have hc_exp : 0 < c_exp := lt_min (mul_pos hδ_pos (Real.log_pos (by norm_num))) (by positivity)
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 1 / ((N + 1 : ℕ) : ℝ) < δ / 2 := by
    have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h0.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, Real.log (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) < min (δ ^ 2 / 2) (η / 16) :=
    tendsto_log_add_one_div_atTop.eventually (gt_mem_nhds (lt_min (by positivity) (by linarith)))
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop, (((N + 1 : ℕ) : ℝ) + 1) ^ 3 * Real.exp (-((N + 1 : ℕ) : ℝ) * c_exp) ≤ 1 / 2 :=
    (tendsto_cube_mul_exp_neg_atTop hc_exp).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hev1, hev2, hev3] with N hN1 hN2 hN3
  set N' : ℕ := N + 1
  have hN'_pos : 0 < N' := Nat.succ_pos N
  have hN'_rpos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
  -- Bulk weight `j₀ = ⌈N' * (z + δ)⌉`:
  set j₀ : ℕ := Nat.ceil ((N' : ℝ) * (z + δ))
  have hj₀_ge : (N' : ℝ) * (z + δ) ≤ (j₀ : ℝ) := Nat.le_ceil _
  have hj₀_lt : (j₀ : ℝ) < (N' : ℝ) * (z + δ) + 1 := Nat.ceil_lt_add_one (by nlinarith [hz_Icc.1])
  have hj₀_le_N' : j₀ ≤ N' := Nat.ceil_le.mpr (by nlinarith [hδ_z])
  -- Partition `k ∈ Icc 1 N'` into good (`allOnesProb N' j₀ k ≥ 2^{-k}`) and bad (`< 2^{-k}`)!
  classical
  let badK : Finset ℕ := (Finset.Icc 1 N').filter (fun k => allOnesProb N' j₀ k < (2 : ℝ)⁻¹ ^ k)
  -- Every bad `k` satisfies `(k : ℝ) / N' > δ`!
  have hbad_gt_δ : ∀ k ∈ badK, δ < (k : ℝ) / (N' : ℝ) := fun k hk => by
    have hk_Icc := (Finset.mem_filter.mp hk).1
    have hk_bad := (Finset.mem_filter.mp hk).2
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_Icc).1
    by_contra hle; push_neg at hle
    have hk_le_j₀ : k ≤ j₀ := by
      have : (k : ℝ) ≤ δ * (N' : ℝ) := (div_le_iff₀ hN'_rpos).mp hle
      have : (k : ℝ) ≤ (j₀ : ℝ) := by nlinarith [hz_Icc.1]
      exact_mod_cast this
    -- `allOnesProb N' j₀ k = ∏_{i < k} (j₀ - i)/(N' - i) ≥ ((j₀ - k)/N')^k ≥ (1/2)^k`!
    have hprod : allOnesProb N' j₀ k = ∏ i ∈ Finset.range k, ((j₀ - i : ℕ) : ℝ) / ((N' - i : ℕ) : ℝ) := by
      unfold allOnesProb
      have h1 : (j₀.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((j₀ - i : ℕ) : ℝ) := by
        exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range] :
          j₀.choose k * k.factorial = ∏ i ∈ Finset.range k, (j₀ - i))
      have h2 : (N'.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((N' - i : ℕ) : ℝ) := by
        exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range] :
          N'.choose k * k.factorial = ∏ i ∈ Finset.range k, (N' - i))
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Finset.prod_div_distrib, ← h1, ← h2, mul_div_mul_right _ _ hkf]
    have hge : (2 : ℝ)⁻¹ ^ k ≤ allOnesProb N' j₀ k := by
      rw [hprod]
      calc (2 : ℝ)⁻¹ ^ k = ∏ _i ∈ Finset.range k, (2 : ℝ)⁻¹ := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, ((j₀ - i : ℕ) : ℝ) / ((N' - i : ℕ) : ℝ) := by
            gcongr with i hi
            have hi_lt : i < k := Finset.mem_range.mp hi
            have hNi : (0 : ℝ) < ((N' - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk_Icc).2; omega)
            rw [le_div_iff₀ hNi, Nat.cast_sub (by omega : i ≤ N'), Nat.cast_sub (by omega : i ≤ j₀)]
            have hk_bd : (k : ℝ) ≤ δ * (N' : ℝ) := (div_le_iff₀ hN'_rpos).mp hle
            have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi_lt.le
            nlinarith [hz_Icc.1]
    linarith
  -- For each bad `k`, choose `y_k ∈ [k/N', 1]` with `J_fn (k/N') y_k ≤ (k/N') log 2` and
  -- `(k/N') log 2 - J_fn (k/N') y_k + L y_k ≥ S_disjoint q r - δ`!
  have hex_yk : ∀ k ∈ badK, ∃ y ∈ Set.Icc ((k : ℝ) / (N' : ℝ)) 1,
      J_fn ((k : ℝ) / (N' : ℝ)) y ≤ ((k : ℝ) / (N' : ℝ)) * Real.log 2 ∧
      S_disjoint q r - δ ≤ ((k : ℝ) / (N' : ℝ)) * Real.log 2 - J_fn ((k : ℝ) / (N' : ℝ)) y + L y := by
    intro k hk
    have hk_Icc := (Finset.mem_filter.mp hk).1
    set u : ℝ := (k : ℝ) / (N' : ℝ)
    have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk_Icc).1) hN'_rpos
    have hu1 : u ≤ 1 := (div_le_one hN'_rpos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hk_Icc).2)
    have hS_le_Fu := S_disjoint_le_inner (r := r) hq0 hq_lt1 ⟨hu0, hu1⟩
    have hlt : S_disjoint q r - δ < sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + L y} := by linarith
    have hJ1 : J_fn u 1 = 0 := by simp [J_fn]
    have hne_u : {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + L y}.Nonempty :=
      ⟨u * Real.log 2 - J_fn u 1 + L 1, 1, ⟨hu1, le_rfl⟩,
        by rw [hJ1]; exact mul_nonneg hu0.le (Real.log_nonneg (by norm_num)), rfl⟩
    obtain ⟨w, ⟨y, hy, hJy, rfl⟩, hw⟩ := exists_lt_of_lt_csSup hne_u hlt
    exact ⟨y, hy, hJy, hw.le⟩
  -- Define `y_fn k`, `j_fn k = ⌈N' * min 1 (y_k + 2δ)⌉`, `w_fn k = N' * 2^{-k} / allOnesProb N' (j_fn k) k`!
  let y_fn : ℕ → ℝ := fun k => if hk : k ∈ badK then (hex_yk k hk).choose else 1
  let j_fn : ℕ → ℕ := fun k => Nat.ceil ((N' : ℝ) * min 1 (y_fn k + 2 * δ))
  let w_fn : ℕ → ℝ := fun k => (N' : ℝ) * (2 : ℝ)⁻¹ ^ k / allOnesProb N' (j_fn k) k
  -- Prove for every `k ∈ badK`: `j₀ ≤ j_fn k ≤ N'`, `y_k ≤ j_fn k / N'`, and `w_fn k ≤ (N' + 1)^2 * exp(-N' * c_exp)`!
  have hbad_props : ∀ k ∈ badK,
      j₀ ≤ j_fn k ∧ j_fn k ≤ N' ∧ y_fn k ≤ (j_fn k : ℝ) / (N' : ℝ) ∧
      0 < allOnesProb N' (j_fn k) k ∧
      w_fn k ≤ ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp) := by
    intro k hk
    have hk_Icc := (Finset.mem_filter.mp hk).1
    have hk_bad := (Finset.mem_filter.mp hk).2
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_Icc).1
    have hk_le_N' : k ≤ N' := (Finset.mem_Icc.mp hk_Icc).2
    set u : ℝ := (k : ℝ) / (N' : ℝ)
    have hu_gt_δ : δ < u := hbad_gt_δ k hk
    have hu0 : 0 < u := lt_trans hδ_pos hu_gt_δ
    have hy_spec := (hex_yk k hk).choose_spec
    have hy_eq : y_fn k = (hex_yk k hk).choose := dif_pos hk
    rw [hy_eq]
    set yk := (hex_yk k hk).choose
    have hyk_Icc : yk ∈ Set.Icc u 1 := hy_spec.1
    have hyk_J : J_fn u yk ≤ u * Real.log 2 := hy_spec.2.1
    -- Show `z + δ / 2 ≤ yk` (otherwise `J_fn_sub_ge` contradicts `hk_bad`)!
    have hyk_ge : z + δ / 2 ≤ yk := by
      by_contra hlt; push_neg at hlt
      have hkj₀ : k ≤ j₀ := by
        have : (k : ℝ) ≤ yk * (N' : ℝ) := (div_le_iff₀ hN'_rpos).mp hyk_Icc.1
        have : (k : ℝ) ≤ (j₀ : ℝ) := by nlinarith
        exact_mod_cast this
      have hJ_j₀_gt : u * Real.log 2 - Real.log ((N' : ℝ) + 1) / (N' : ℝ) <
          J_fn u ((j₀ : ℝ) / (N' : ℝ)) := by
        have hle := lt_of_le_of_lt (exp_J_fn_le_allOnesProb hN'_pos hk_pos hkj₀ hj₀_le_N') hk_bad
        have hlog := Real.log_lt_log (by positivity) hle
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
          Real.log_pow, Real.log_inv] at hlog
        have h1 : (k : ℝ) * Real.log 2 - Real.log ((N' : ℝ) + 1) < (N' : ℝ) * J_fn u ((j₀ : ℝ) / (N' : ℝ)) := by linarith
        rw [← div_lt_iff₀' hN'_rpos, sub_div, mul_div_right_comm] at h1
        exact h1
      have hyk_le_j₀ : yk ≤ (j₀ : ℝ) / (N' : ℝ) := by
        rw [le_div_iff₀ hN'_rpos]; nlinarith
      have hgap := J_fn_sub_ge hu0 hyk_Icc.1 hyk_le_j₀ ((div_le_one hN'_rpos).mpr (by exact_mod_cast hj₀_le_N'))
      have hdiff_ge : δ / 2 ≤ (j₀ : ℝ) / (N' : ℝ) - yk := by
        have : z + δ ≤ (j₀ : ℝ) / (N' : ℝ) := (le_div_iff₀ hN'_rpos).mpr (by linarith)
        linarith
      have hlog_bd : Real.log ((N' : ℝ) + 1) / (N' : ℝ) < δ ^ 2 / 2 := lt_of_lt_of_le hN2 (min_le_left _ _)
      nlinarith
    have hj_le_N' : j_fn k ≤ N' := by
      simp only [j_fn, hy_eq]; exact Nat.ceil_le.mpr (by nlinarith [min_le_left (1 : ℝ) (yk + 2 * δ)])
    have hj₀_le_jk : j₀ ≤ j_fn k := by
      simp only [j_fn, hy_eq]
      refine Nat.ceil_mono ?_
      refine mul_le_mul_of_nonneg_left (le_min (by linarith [hδ_z]) (by linarith)) hN'_rpos.le
    have hyk_le_jk : yk ≤ (j_fn k : ℝ) / (N' : ℝ) := by
      simp only [j_fn, hy_eq]
      rw [le_div_iff₀ hN'_rpos, mul_comm yk]
      exact le_trans (mul_le_mul_of_nonneg_left (le_min hyk_Icc.2 (by linarith)) hN'_rpos.le) (Nat.le_ceil _)
    have hkj_k : k ≤ j_fn k := by
      have : (k : ℝ) ≤ (j_fn k : ℝ) := by
        have h1 := (le_div_iff₀ hN'_rpos).mp (le_trans hyk_Icc.1 hyk_le_jk)
        linarith [mul_div_cancel₀ (k : ℝ) hN'_rpos.ne']
      exact_mod_cast this
    have hAk_pos : 0 < allOnesProb N' (j_fn k) k := by
      unfold allOnesProb
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hkj_k)) (Nat.cast_pos.mpr (Nat.choose_pos hk_le_N'))
    have hwk_le : w_fn k ≤ ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp) := by
      simp only [w_fn]
      by_cases hcap : 1 ≤ yk + 2 * δ
      · have hjk_eq : j_fn k = N' := by
          simp only [j_fn, hy_eq, min_eq_left hcap, mul_one, Nat.ceil_natCast]
        have hA1 : allOnesProb N' (j_fn k) k = 1 := by
          rw [hjk_eq]; unfold allOnesProb; exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le_N').ne')
        rw [hA1, div_one]
        have hpow_le' : (2 : ℝ)⁻¹ ^ k ≤ Real.exp (-(N' : ℝ) * c_exp) := by
          have h2k : (2 : ℝ)⁻¹ ^ k = Real.exp (-((k : ℝ) * Real.log 2)) := by
            rw [inv_pow, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          rw [h2k]; apply Real.exp_le_exp.mpr
          have hc1 : c_exp ≤ δ * Real.log 2 := min_le_left _ _
          have hkd : δ * (N' : ℝ) < (k : ℝ) := by rwa [lt_div_iff₀ hN'_rpos] at hu_gt_δ
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        exact mul_le_mul (by nlinarith) hpow_le' (by positivity) (by positivity)
      · have hcap' : yk + 2 * δ < 1 := not_le.mp hcap
        have hjk_ge : yk + 2 * δ ≤ (j_fn k : ℝ) / (N' : ℝ) := by
          simp only [j_fn, hy_eq, min_eq_right hcap'.le]
          rw [le_div_iff₀ hN'_rpos, mul_comm]; exact Nat.le_ceil _
        have hJ_drop : J_fn u ((j_fn k : ℝ) / (N' : ℝ)) ≤ u * Real.log 2 - 2 * δ ^ 2 := by
          have hgap := J_fn_sub_ge hu0 hyk_Icc.1 hyk_le_jk ((div_le_one hN'_rpos).mpr (by exact_mod_cast hj_le_N'))
          nlinarith
        have hA_ge : ((N' : ℝ) + 1)⁻¹ * ((2 : ℝ)⁻¹ ^ k * Real.exp ((N' : ℝ) * (2 * δ ^ 2))) ≤
            allOnesProb N' (j_fn k) k := by
          refine le_trans ?_ (exp_J_fn_le_allOnesProb hN'_pos hk_pos hkj_k hj_le_N')
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2k : (2 : ℝ)⁻¹ ^ k = Real.exp (-(N' : ℝ) * (u * Real.log 2)) := by
            have hNu : (N' : ℝ) * u = (k : ℝ) := mul_div_cancel₀ _ hN'_rpos.ne'
            rw [inv_pow, neg_mul, ← mul_assoc, hNu, Real.exp_neg, mul_comm,
              ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          rw [h2k, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        rw [div_le_iff₀ hAk_pos]
        have hc2 : c_exp ≤ 2 * δ ^ 2 := min_le_right _ _
        calc (N' : ℝ) * (2 : ℝ)⁻¹ ^ k
            ≤ ((N' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * (2 * δ ^ 2)) *
                (((N' : ℝ) + 1)⁻¹ * ((2 : ℝ)⁻¹ ^ k * Real.exp ((N' : ℝ) * (2 * δ ^ 2)))) := by
              have hexp1 : Real.exp (-(N' : ℝ) * (2 * δ ^ 2)) * Real.exp ((N' : ℝ) * (2 * δ ^ 2)) = 1 := by
                rw [← Real.exp_add]; simp
              have hN1 : (N' : ℝ) + 1 ≠ 0 := by positivity
              calc ((N' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k
                  = ((N' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k * 1 := (mul_one _).symm
                _ = ((N' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k * (Real.exp (-(N' : ℝ) * (2 * δ ^ 2)) * Real.exp ((N' : ℝ) * (2 * δ ^ 2))) := by rw [hexp1]
                _ = ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * (2 * δ ^ 2)) *
                      (((N' : ℝ) + 1)⁻¹ * ((2 : ℝ)⁻¹ ^ k * Real.exp ((N' : ℝ) * (2 * δ ^ 2)))) := by field_simp [hN1]
          _ ≤ ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp) * allOnesProb N' (j_fn k) k := by
              refine mul_le_mul ?_ hA_ge (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    exact ⟨hj₀_le_jk, hj_le_N', hyk_le_jk, hAk_pos, hwk_le⟩
  -- Total bad weight `W := ∑ k ∈ badK, w_fn k ≤ 1 / 2 < 1`!
  set W : ℝ := ∑ k ∈ badK, w_fn k
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun k hk => by
    have := (hbad_props k hk).2.2.2.1; unfold w_fn; positivity
  have hW_le : W ≤ 1 / 2 := by
    have hcard : (badK.card : ℝ) ≤ (N' : ℝ) + 1 := by
      have h1 : badK.card ≤ (Finset.Icc 1 N').card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : badK.card ≤ N' + 1)
    calc W ≤ ∑ _k ∈ badK, ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp) :=
          Finset.sum_le_sum fun k hk => (hbad_props k hk).2.2.2.2
      _ = (badK.card : ℝ) * (((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N' : ℝ) + 1) * (((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * c_exp)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * c_exp) := by ring
      _ ≤ 1 / 2 := hN3
  -- Define the mixture `ρ_N := (1 - W) • U_{N', j₀} + ∑ k ∈ badK, w_fn k • U_{N', j_fn k}`!
  let ρ_N : (Fin N' → Bool) → ℝ := fun x =>
    (1 - W) * unifShellDist N' j₀ x + ∑ k ∈ badK, w_fn k * unifShellDist N' (j_fn k) x
  -- Prove `ρ_N ∈ DisjointNull N'`!
  have hρ_mem : ρ_N ∈ DisjointNull N' := by
    refine ⟨⟨fun x => add_nonneg (mul_nonneg (by linarith) (unifShellDist_nonneg N' j₀ x))
        (Finset.sum_nonneg fun k hk => mul_nonneg (by have := (hbad_props k hk).2.2.2.1; unfold w_fn; positivity)
          (unifShellDist_nonneg N' (j_fn k) x)), ?_⟩, ?_⟩
    · simp only [ρ_N, Finset.sum_add_distrib, ← Finset.mul_sum, (unifShellDist_mem_ClassSimplex hj₀_le_N').2, mul_one]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ badK, ∑ x : Fin N' → Bool, w_fn k * unifShellDist N' (j_fn k) x = w_fn k := fun k hk => by
        rw [← Finset.mul_sum, (unifShellDist_mem_ClassSimplex (hbad_props k hk).2.1).2, mul_one]
      rw [Finset.sum_congr rfl hinner]; linarith
    · intro D hne hpair
      let D_good := D.filter (fun S => (2 : ℝ)⁻¹ ^ S.card ≤ allOnesProb N' j₀ S.card)
      let D_bad := D.filter (fun S => ¬ ((2 : ℝ)⁻¹ ^ S.card ≤ allOnesProb N' j₀ S.card))
      have hsplit_prod : ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card) =
          (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card)) :=
        (Finset.prod_filter_mul_prod_filter_not D (fun S => (2 : ℝ)⁻¹ ^ S.card ≤ allOnesProb N' j₀ S.card) _).symm
      rw [hsplit_prod]
      -- Linearity of `probNoAllOnes`:
      have hlin : probNoAllOnes D ρ_N =
          (1 - W) * probNoAllOnes D (unifShellDist N' j₀) +
          ∑ k ∈ badK, w_fn k * probNoAllOnes D (unifShellDist N' (j_fn k)) := by
        unfold probNoAllOnes
        simp only [ρ_N, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hlin]
      -- For any `j` with `j₀ ≤ j ≤ N'`, `probNoAllOnes D (U_{N', j}) ≤ ∏_{S ∈ D_good} (1 - 2^{-|S|})`!
      have hgood_valid : IsValidDisjFam D_good :=
        ⟨fun S hS => hne S (Finset.mem_filter.mp hS).1, hpair.mono (Finset.coe_subset.mpr (Finset.filter_subset _ D))⟩
      have hcomp_good : ∀ j, j₀ ≤ j → j ≤ N' →
          probNoAllOnes D (unifShellDist N' j) ≤ ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := fun j hj0 hjN => by
        have hmonoD : probNoAllOnes D (unifShellDist N' j) ≤ probNoAllOnes D_good (unifShellDist N' j) := by
          unfold probNoAllOnes
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => unifShellDist_nonneg N' j x)
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ x, fun S hS => hx.2 S (Finset.mem_filter.mp hS).1⟩
        refine le_trans (le_trans hmonoD (unifShellDist_probNoAllOnes_le hjN D_good hgood_valid)) ?_
        gcongr with S hS
        · intro S _
          unfold allOnesProb
          have hSn : S.card ≤ N' := by simpa using Finset.card_le_univ S
          have hle : ((j.choose S.card : ℕ) : ℝ) ≤ ((N'.choose S.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose S.card hjN
          linarith [(div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hSn))).mpr hle]
        · have hA_mono : allOnesProb N' j₀ S.card ≤ allOnesProb N' j S.card := by
            unfold allOnesProb
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose S.card hj0) (by positivity)
          exact le_trans (Finset.mem_filter.mp hS).2 hA_mono
      by_cases hDbad : D_bad = ∅
      · rw [hDbad, Finset.prod_empty, mul_one]
        calc (1 - W) * probNoAllOnes D (unifShellDist N' j₀) +
              ∑ k ∈ badK, w_fn k * probNoAllOnes D (unifShellDist N' (j_fn k))
            ≤ (1 - W) * (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) +
              ∑ k ∈ badK, w_fn k * (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hcomp_good j₀ le_rfl hj₀_le_N') (by linarith))
                (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                  (hcomp_good (j_fn k) (hbad_props k hk).1 (hbad_props k hk).2.1)
                  (by have := (hbad_props k hk).2.2.2.1; unfold w_fn; positivity))
          _ = ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := by rw [← Finset.sum_mul]; ring
      · obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := D_bad.exists_min_image Finset.card (Finset.nonempty_iff_ne_empty.mpr hDbad)
        set k₀ : ℕ := S₀.card
        have hk₀_bad : k₀ ∈ badK := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hne S₀ (Finset.mem_filter.mp hS₀_mem).1),
            by simpa using Finset.card_le_univ S₀⟩, not_le.mp (Finset.mem_filter.mp hS₀_mem).2⟩
        -- For component `k₀`, include `S₀` together with `D_good`!
        have hS₀_not_good : S₀ ∉ D_good := fun h => (Finset.mem_filter.mp hS₀_mem).2 (Finset.mem_filter.mp h).2
        have hD'_valid : IsValidDisjFam (insert S₀ D_good) :=
          ⟨fun S hS => by
            rcases Finset.mem_insert.mp hS with rfl | hSg
            · exact hne S (Finset.mem_filter.mp hS₀_mem).1
            · exact hne S (Finset.mem_filter.mp hSg).1,
           hpair.mono (Finset.coe_subset.mpr (Finset.insert_subset (Finset.mem_filter.mp hS₀_mem).1 (Finset.filter_subset _ D)))⟩
        have hk₀_comp : probNoAllOnes D (unifShellDist N' (j_fn k₀)) ≤
            (1 - allOnesProb N' (j_fn k₀) k₀) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
          have hmonoD : probNoAllOnes D (unifShellDist N' (j_fn k₀)) ≤
              probNoAllOnes (insert S₀ D_good) (unifShellDist N' (j_fn k₀)) := by
            unfold probNoAllOnes
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => unifShellDist_nonneg N' (j_fn k₀) x)
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ x, fun S hS => hx.2 S ?_⟩
            rcases Finset.mem_insert.mp hS with rfl | hSg
            · exact (Finset.mem_filter.mp hS₀_mem).1
            · exact (Finset.mem_filter.mp hSg).1
          refine le_trans (le_trans hmonoD (unifShellDist_probNoAllOnes_le (hbad_props k₀ hk₀_bad).2.1 _ hD'_valid)) ?_
          rw [Finset.prod_insert hS₀_not_good]
          refine mul_le_mul_of_nonneg_left ?_ (by
            unfold allOnesProb
            have hSn : k₀ ≤ N' := by simpa using Finset.card_le_univ S₀
            have hle : (((j_fn k₀).choose k₀ : ℕ) : ℝ) ≤ ((N'.choose k₀ : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_le_choose k₀ (hbad_props k₀ hk₀_bad).2.1
            linarith [(div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hSn))).mpr hle])
          gcongr with S hS
          · intro S _
            unfold allOnesProb
            have hSn : S.card ≤ N' := by simpa using Finset.card_le_univ S
            have hle : (((j_fn k₀).choose S.card : ℕ) : ℝ) ≤ ((N'.choose S.card : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_le_choose S.card (hbad_props k₀ hk₀_bad).2.1
            linarith [(div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hSn))).mpr hle]
          · exact le_trans (Finset.mem_filter.mp hS).2 (by
              unfold allOnesProb
              exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose S.card (hbad_props k₀ hk₀_bad).1) (by positivity))
        -- Now sum over all components:
        have hP_good_nn : 0 ≤ ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) :=
          Finset.prod_nonneg fun S _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        have hsum_bd : (1 - W) * probNoAllOnes D (unifShellDist N' j₀) +
            ∑ k ∈ badK, w_fn k * probNoAllOnes D (unifShellDist N' (j_fn k)) ≤
            (1 - (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
          rw [← Finset.add_sum_erase _ _ hk₀_bad]
          have h1 := mul_le_mul_of_nonneg_left (hcomp_good j₀ le_rfl hj₀_le_N') (by linarith : 0 ≤ 1 - W)
          have h2 : w_fn k₀ * probNoAllOnes D (unifShellDist N' (j_fn k₀)) ≤
              w_fn k₀ * ((1 - allOnesProb N' (j_fn k₀) k₀) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) :=
            mul_le_mul_of_nonneg_left hk₀_comp (div_nonneg (by positivity : (0 : ℝ) ≤ (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀) (hbad_props k₀ hk₀_bad).2.2.2.1.le)
          have h3 : ∑ k ∈ badK.erase k₀, w_fn k * probNoAllOnes D (unifShellDist N' (j_fn k)) ≤
              (∑ k ∈ badK.erase k₀, w_fn k) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (hcomp_good (j_fn k) (hbad_props k (Finset.mem_of_mem_erase hk)).1 (hbad_props k (Finset.mem_of_mem_erase hk)).2.1)
              (div_nonneg (by positivity) (hbad_props k (Finset.mem_of_mem_erase hk)).2.2.2.1.le)
          have hW_split : w_fn k₀ + ∑ k ∈ badK.erase k₀, w_fn k = W := Finset.add_sum_erase _ _ hk₀_bad
          have hwA : w_fn k₀ * allOnesProb N' (j_fn k₀) k₀ = (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀ := by
            simp only [w_fn]; exact div_mul_cancel₀ _ (hbad_props k₀ hk₀_bad).2.2.2.1.ne'
          nlinarith
        -- Bernoulli on `D_bad`: `1 - N' * 2^{-k₀} ≤ ∏_{S ∈ D_bad} (1 - 2^{-|S|})`!
        have hbad_card : (D_bad.card : ℝ) ≤ (N' : ℝ) := by
          have hdisj : (D_bad : Set (Finset (Fin N'))).PairwiseDisjoint id :=
            hpair.mono (Finset.coe_subset.mpr (Finset.filter_subset _ D))
          have h1 : D_bad.card ≤ ∑ S ∈ D_bad, S.card := by
            calc D_bad.card = ∑ _S ∈ D_bad, 1 := by simp
              _ ≤ ∑ S ∈ D_bad, S.card := Finset.sum_le_sum fun S hS =>
                  Finset.card_pos.mpr (hne S (Finset.mem_filter.mp hS).1)
          have h2 : ∑ S ∈ D_bad, S.card = (D_bad.biUnion id).card := (Finset.card_biUnion hdisj).symm
          have h3 : (D_bad.biUnion id).card ≤ N' := by simpa using Finset.card_le_univ (D_bad.biUnion id)
          exact_mod_cast le_trans h1 (h2 ▸ h3)
        have hbern : 1 - (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀ ≤ ∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
          have hb := one_sub_sum_le_prod_one_sub D_bad (fun S => (2 : ℝ)⁻¹ ^ S.card)
            (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ (by norm_num) (by norm_num))
          have hsum_le : ∑ S ∈ D_bad, (2 : ℝ)⁻¹ ^ S.card ≤ (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀ := by
            calc ∑ S ∈ D_bad, (2 : ℝ)⁻¹ ^ S.card
                ≤ ∑ _S ∈ D_bad, (2 : ℝ)⁻¹ ^ k₀ := Finset.sum_le_sum fun S hS =>
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hS₀_min S hS)
              _ = (D_bad.card : ℝ) * (2 : ℝ)⁻¹ ^ k₀ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀ := mul_le_mul_of_nonneg_right hbad_card (by positivity)
          linarith
        calc (1 - W) * probNoAllOnes D (unifShellDist N' j₀) +
              ∑ k ∈ badK, w_fn k * probNoAllOnes D (unifShellDist N' (j_fn k))
            ≤ (1 - (N' : ℝ) * (2 : ℝ)⁻¹ ^ k₀) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) := hsum_bd
          _ ≤ (∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card)) * ∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card) :=
              mul_le_mul_of_nonneg_right hbern hP_good_nn
          _ = (∏ S ∈ D_good, (1 - (2 : ℝ)⁻¹ ^ S.card)) * ∏ S ∈ D_bad, (1 - (2 : ℝ)⁻¹ ^ S.card) := mul_comm _ _
  -- Now bound `optDetectProb (DisjointNullMat N) {bernProdMat N q} N' r` using `diagClassMat ρ_N`!
  have hopt_le : optDetectProb (DisjointNullMat N) {bernProdMat N q} N' r ≤
      ((N' : ℝ) + 1) ^ 4 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) := by
    refine csSup_le ?_ ?_
    · exact ⟨minAccept (DisjointNullMat N) 0, 0, ⟨Matrix.PosSemidef.zero, by simp [Matrix.le_iff, Matrix.PosSemidef.one]⟩,
        by simp [supportFunc, trReal, (Real.exp_pos _).le], rfl⟩
    · rintro _ ⟨T, hT, hsupp, rfl⟩
      have hbdd_lo : BddBelow (trReal T '' DisjointNullMat N) :=
        ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact trReal_nonneg hT.1 ((DisjointNullMat_props N).2.1 hσ).1⟩
      refine le_trans (csInf_le hbdd_lo ⟨diagClassMat ρ_N, ⟨ρ_N, hρ_mem, rfl⟩, rfl⟩) ?_
      -- Per-shell acceptance bound: for every `j ≤ N'`, `trReal T (diagClassMat U_{N', j}) ≤ (N' + 1) * exp(-N' * L(j / N'))`!
      have hshell_acc : ∀ j, j ≤ N' →
          trReal T (diagClassMat (unifShellDist N' j)) ≤
            ((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * L ((j : ℝ) / (N' : ℝ))) := fun j hj => by
        have h1 : trReal T (diagClassMat (unifShellDist N' j)) ≤ 1 := by
          have hle := trReal_nonneg (Matrix.le_iff.mp hT.2) (diagClassMat_mem_densitySet (unifShellDist_mem_ClassSimplex hj)).1
          simp only [trReal, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.one_mul,
            (diagClassMat_mem_densitySet (unifShellDist_mem_ClassSimplex hj)).2, Complex.one_re] at hle
          unfold trReal; linarith
        have h2 : trReal T (diagClassMat (unifShellDist N' j)) ≤
            ((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * (r - binKL ((j : ℝ) / (N' : ℝ)) q)) := by
          have hsupp' : ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * bernProd N' q x ≤
              Real.exp (-(N' : ℝ) * r) := by
            simpa only [supportFunc, Set.image_singleton, csSup_singleton, bernProdMat, trReal_diagClassMat] using hsupp
          have hsub : ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
              (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * bernProd N' q x ≤
              Real.exp (-(N' : ℝ) * r) :=
            le_trans (Finset.sum_le_univ_sum_of_nonneg fun x =>
              mul_nonneg (diag_entry_bounds_of_mem_effectSet hT _).1 ((bernProd_mem_ClassSimplex (n := N') hq0.le hq_lt1.le).1 x)) hsupp'
          have hconst_Q : ∀ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
              (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * bernProd N' q x =
                (q ^ j * (1 - q) ^ (N' - j)) * (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re := fun x hx => by
            rw [bernProd_eq_pow_of_hammingWt (Finset.mem_filter.mp hx).2]; ring
          rw [Finset.sum_congr rfl hconst_Q, ← Finset.mul_sum] at hsub
          have htr_U : trReal T (diagClassMat (unifShellDist N' j)) =
              ((N'.choose j : ℕ) : ℝ)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
                  (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re := by
            rw [trReal_diagClassMat]
            have hsplit : ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * unifShellDist N' j x =
                ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
                  (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * ((N'.choose j : ℕ) : ℝ)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by unfold unifShellDist; split_ifs <;> simp
            rw [hsplit, ← Finset.sum_mul, mul_comm]
          rw [htr_U]
          have hQp := bernShellProb_pos hj hq0 hq_lt1
          have hU_le : ((N'.choose j : ℕ) : ℝ)⁻¹ *
              ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
                (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re ≤
              Real.exp (-(N' : ℝ) * r) / bernShellProb N' q j := by
            rw [le_div_iff₀ hQp]
            have hch_pos : ((N'.choose j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
            unfold bernShellProb
            have hmul : ((N'.choose j : ℕ) : ℝ)⁻¹ *
                (∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
                  (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re) *
                (((N'.choose j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (N' - j)) =
                q ^ j * (1 - q) ^ (N' - j) *
                ∑ x ∈ Finset.univ.filter (fun x : Fin N' → Bool => hammingWt x = j),
                  (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re := by field_simp [hch_pos]
            linarith
          refine le_trans hU_le ?_
          have hQ_lb := exp_binKL_le_bernShellProb hN'_pos hj hq0 hq_lt1
          calc Real.exp (-(N' : ℝ) * r) / bernShellProb N' q j
              ≤ Real.exp (-(N' : ℝ) * r) / (((N' : ℝ) + 1)⁻¹ * Real.exp (-(N' : ℝ) * binKL ((j : ℝ) / (N' : ℝ)) q)) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hQ_lb
            _ = ((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * (r - binKL ((j : ℝ) / (N' : ℝ)) q)) := by
                rw [mul_sub, Real.exp_sub]; field_simp [(by positivity : (N' : ℝ) + 1 ≠ 0), (Real.exp_pos _).ne']
        -- Combine `h1` and `h2` using `L = max (r - binKL) 0`!
        unfold L
        rcases le_total 0 (r - binKL ((j : ℝ) / (N' : ℝ)) q) with hpos | hneg
        · rwa [max_eq_left hpos]
        · rw [max_eq_right hneg, mul_zero, Real.exp_zero, mul_one]
          exact le_trans h1 (by linarith [show (0 : ℝ) ≤ (N' : ℝ) by positivity])
      -- Expand `trReal T (diagClassMat ρ_N)`:
      have htr_lin : trReal T (diagClassMat ρ_N) =
          (1 - W) * trReal T (diagClassMat (unifShellDist N' j₀)) +
          ∑ k ∈ badK, w_fn k * trReal T (diagClassMat (unifShellDist N' (j_fn k))) := by
        simp only [trReal_diagClassMat, ρ_N, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun x _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
      rw [htr_lin]
      -- Bound bulk term:
      have hbulk_L : S_disjoint q r - η / 2 ≤ L ((j₀ : ℝ) / (N' : ℝ)) := by
        have hj₀_01 : (j₀ : ℝ) / (N' : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
          ⟨le_trans hz_Icc.1 (by rw [le_div_iff₀ hN'_rpos]; nlinarith), (div_le_one hN'_rpos).mpr (by exact_mod_cast hj₀_le_N')⟩
        have hdist : dist ((j₀ : ℝ) / (N' : ℝ)) z < δ₀ := by
          rw [Real.dist_eq, abs_lt]
          have hlo : z ≤ (j₀ : ℝ) / (N' : ℝ) := (le_div_iff₀ hN'_rpos).mpr (by nlinarith)
          have hhi : (j₀ : ℝ) / (N' : ℝ) < z + δ + 1 / (N' : ℝ) := by
            rw [div_lt_iff₀ hN'_rpos]; field_simp [hN'_rpos.ne']; linarith
          constructor <;> linarith
        have huc_j₀ := hδ₀ _ hj₀_01 _ hz_Icc hdist
        rw [Real.dist_eq, hz_eq] at huc_j₀
        linarith [(abs_lt.mp huc_j₀).1]
      have hbulk_bd : (1 - W) * trReal T (diagClassMat (unifShellDist N' j₀)) ≤
          ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) := by
        calc (1 - W) * trReal T (diagClassMat (unifShellDist N' j₀))
            ≤ 1 * (((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * L ((j₀ : ℝ) / (N' : ℝ)))) :=
              mul_le_mul (by linarith) (hshell_acc j₀ hj₀_le_N')
                (trReal_nonneg hT.1 (diagClassMat_mem_densitySet (unifShellDist_mem_ClassSimplex hj₀_le_N')).1) zero_le_one
          _ ≤ ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) := by
              rw [one_mul]
              have hcube : (N' : ℝ) + 1 ≤ ((N' : ℝ) + 1) ^ 3 := by
                have hge1 : (1 : ℝ) ≤ (N' : ℝ) + 1 := by linarith
                nlinarith [sq_nonneg ((N' : ℝ) + 1)]
              exact mul_le_mul hcube (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      -- Bound each bad-shell term `k ∈ badK`:
      have hbad_bd : ∀ k ∈ badK,
          w_fn k * trReal T (diagClassMat (unifShellDist N' (j_fn k))) ≤
            ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) := fun k hk => by
        have hbp := hbad_props k hk
        have hk_Icc := (Finset.mem_filter.mp hk).1
        have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_Icc).1
        have hy_spec := (hex_yk k hk).choose_spec
        have hy_eq : y_fn k = (hex_yk k hk).choose := dif_pos hk
        set yk := (hex_yk k hk).choose
        set u := (k : ℝ) / (N' : ℝ)
        have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr hk_pos) hN'_rpos
        have hyk_half : 1 / 2 ≤ yk := J_fn_le_imp_half_le hu0 hy_spec.1.1 hy_spec.1.2 hy_spec.2.1
        have hkj_k : k ≤ j_fn k := by
          have : (k : ℝ) ≤ (j_fn k : ℝ) := by
            have h1 := (le_div_iff₀ hN'_rpos).mp (le_trans hy_spec.1.1 (hy_eq ▸ hbp.2.2.1))
            linarith [mul_div_cancel₀ (k : ℝ) hN'_rpos.ne']
          exact_mod_cast this
        have hjk_01 : (j_fn k : ℝ) / (N' : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
          ⟨le_trans hyk_half (hy_eq ▸ hbp.2.2.1), (div_le_one hN'_rpos).mpr (by exact_mod_cast hbp.2.1)⟩
        have hdist : dist ((j_fn k : ℝ) / (N' : ℝ)) yk < δ₀ := by
          rw [Real.dist_eq, abs_lt]
          have hlo : yk ≤ (j_fn k : ℝ) / (N' : ℝ) := hy_eq ▸ hbp.2.2.1
          have hhi : (j_fn k : ℝ) / (N' : ℝ) < yk + 2 * δ + 1 / (N' : ℝ) := by
            have hceil : (j_fn k : ℝ) < (N' : ℝ) * min 1 (yk + 2 * δ) + 1 := by
              simp only [j_fn, hy_eq]; exact Nat.ceil_lt_add_one (by nlinarith [min_le_left (1 : ℝ) (yk + 2 * δ), le_min zero_le_one (by linarith : 0 ≤ yk + 2 * δ)])
            have hle_min : min 1 (yk + 2 * δ) ≤ yk + 2 * δ := min_le_right _ _
            rw [div_lt_iff₀ hN'_rpos]; field_simp [hN'_rpos.ne']; nlinarith
          constructor <;> linarith
        have hL_jk : L yk - η / 2 ≤ L ((j_fn k : ℝ) / (N' : ℝ)) := by
          have huc_k := hδ₀ _ hjk_01 _ ⟨hyk_half, hy_spec.1.2⟩ hdist
          rw [Real.dist_eq] at huc_k; linarith [(abs_lt.mp huc_k).1]
        have hJ_jk : J_fn u ((j_fn k : ℝ) / (N' : ℝ)) ≤ J_fn u yk :=
          J_fn_antitone hu0 (le_trans hy_spec.1.1 hy_spec.1.2) hy_spec.1
            ⟨le_trans hy_spec.1.1 (hy_eq ▸ hbp.2.2.1), hjk_01.2⟩ (hy_eq ▸ hbp.2.2.1)
        have hexp_ge : S_disjoint q r - 3 * η / 4 ≤
            u * Real.log 2 - J_fn u ((j_fn k : ℝ) / (N' : ℝ)) + L ((j_fn k : ℝ) / (N' : ℝ)) := by
          linarith [hy_spec.2.2]
        have hA_lb := exp_J_fn_le_allOnesProb hN'_pos hk_pos hkj_k hbp.2.1
        have hwk_bd : w_fn k ≤ ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * (u * Real.log 2 - J_fn u ((j_fn k : ℝ) / (N' : ℝ)))) := by
          simp only [w_fn]
          have h2k : (2 : ℝ)⁻¹ ^ k = Real.exp (-(N' : ℝ) * (u * Real.log 2)) := by
            have hNu : (N' : ℝ) * u = (k : ℝ) := mul_div_cancel₀ _ hN'_rpos.ne'
            rw [inv_pow, neg_mul, ← mul_assoc, hNu, Real.exp_neg, mul_comm,
              ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          calc (N' : ℝ) * (2 : ℝ)⁻¹ ^ k / allOnesProb N' (j_fn k) k
              ≤ ((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * (u * Real.log 2)) /
                  (((N' : ℝ) + 1)⁻¹ * Real.exp (-(N' : ℝ) * J_fn u ((j_fn k : ℝ) / (N' : ℝ)))) :=
                div_le_div₀ (by positivity) (by rw [h2k]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
                  (by positivity) hA_lb
            _ = ((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * (u * Real.log 2 - J_fn u ((j_fn k : ℝ) / (N' : ℝ)))) := by
                rw [mul_sub, Real.exp_sub]; field_simp [(by positivity : (N' : ℝ) + 1 ≠ 0), (Real.exp_pos _).ne']
        calc w_fn k * trReal T (diagClassMat (unifShellDist N' (j_fn k)))
            ≤ (((N' : ℝ) + 1) ^ 2 * Real.exp (-(N' : ℝ) * (u * Real.log 2 - J_fn u ((j_fn k : ℝ) / (N' : ℝ))))) *
                (((N' : ℝ) + 1) * Real.exp (-(N' : ℝ) * L ((j_fn k : ℝ) / (N' : ℝ)))) :=
              mul_le_mul hwk_bd (hshell_acc (j_fn k) hbp.2.1)
                (trReal_nonneg hT.1 (diagClassMat_mem_densitySet (unifShellDist_mem_ClassSimplex hbp.2.1)).1) (by positivity)
          _ = ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (u * Real.log 2 - J_fn u ((j_fn k : ℝ) / (N' : ℝ)) + L ((j_fn k : ℝ) / (N' : ℝ)))) := by
              rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, ← mul_assoc, ← pow_succ, mul_assoc, ← Real.exp_add]
              congr 2; ring
          _ ≤ ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      have hbad_card : (badK.card : ℝ) ≤ (N' : ℝ) := by
        have h1 : badK.card ≤ (Finset.Icc 1 N').card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : badK.card ≤ N')
      calc (1 - W) * trReal T (diagClassMat (unifShellDist N' j₀)) +
            ∑ k ∈ badK, w_fn k * trReal T (diagClassMat (unifShellDist N' (j_fn k)))
          ≤ ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) +
            (badK.card : ℝ) * (((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4))) := by
            refine add_le_add hbulk_bd ?_
            calc ∑ k ∈ badK, w_fn k * trReal T (diagClassMat (unifShellDist N' (j_fn k)))
                ≤ ∑ _k ∈ badK, ((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) :=
                  Finset.sum_le_sum hbad_bd
              _ = (badK.card : ℝ) * (((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ = (1 + (badK.card : ℝ)) * (((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4))) := by ring
        _ ≤ ((N' : ℝ) + 1) * (((N' : ℝ) + 1) ^ 3 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((N' : ℝ) + 1) ^ 4 * Real.exp (-(N' : ℝ) * (S_disjoint q r - 3 * η / 4)) := by ring
  -- Take `- (1/N') log(...)`:
  have hopt_pos := (optDetectProb_bern_bounds hq0 hq_lt1 r (DisjointNullMat_props N).1 (DisjointNullMat_props N).2.1).1
  have hlog := Real.log_le_log hopt_pos hopt_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hlog_bd : Real.log ((N' : ℝ) + 1) / (N' : ℝ) < η / 16 := lt_of_lt_of_le hN2 (min_le_right _ _)
  have h4log : 4 * Real.log ((N' : ℝ) + 1) < (N' : ℝ) * (η / 4) := by
    rw [div_lt_iff₀ hN'_rpos] at hlog_bd; linarith
  simp only [s_disj, finiteExp]
  rw [le_div_iff₀ hN'_rpos]; linarith

/-- **Theorem 7, Part 3(b) — Exact operational strong converse exponent limit:**
For every `q ∈ (0, 1/2)` and `r : ℝ`, BOTH `DisjointNullMat` and `SingleSetNullMat` tested against
`{Bern(q)^{⊗ (N+1)}}` have exact operational strong converse exponent
`lowerExp = upperExp = S_disjoint q r`! -/
theorem theorem7_part3_operational_limit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (r : ℝ) :
    let s_disj : ℕ → ℝ → ℝ := fun N r' => finiteExp (DisjointNullMat N) {bernProdMat N q} (N + 1) r'
    let s_sing : ℕ → ℝ → ℝ := fun N r' => finiteExp (SingleSetNullMat N) {bernProdMat N q} (N + 1) r'
    (lowerExp s_disj r = S_disjoint q r ∧ upperExp s_disj r = S_disjoint q r) ∧
    (lowerExp s_sing r = S_disjoint q r ∧ upperExp s_sing r = S_disjoint q r) := by
  intro s_disj s_sing
  have hq_lt1 : q < 1 := by linarith
  have hmono : ∀ N : ℕ, s_disj N r ≤ s_sing N r := fun N => by
    simp only [s_disj, s_sing, finiteExp]
    have hbd_s := optDetectProb_bern_bounds hq0 hq_lt1 r (SingleSetNullMat_props N).1 (SingleSetNullMat_props N).2.1
    have hbd_d := optDetectProb_bern_bounds hq0 hq_lt1 r (DisjointNullMat_props N).1 (DisjointNullMat_props N).2.1
    have hopt_le : optDetectProb (SingleSetNullMat N) {bernProdMat N q} (N + 1) r ≤
        optDetectProb (DisjointNullMat N) {bernProdMat N q} (N + 1) r := by
      refine csSup_le ?_ ?_
      · refine ⟨minAccept (SingleSetNullMat N) 0, 0, ⟨Matrix.PosSemidef.zero, by simp [Matrix.le_iff, Matrix.PosSemidef.one]⟩, ?_, rfl⟩
        simp only [supportFunc, Set.image_singleton, csSup_singleton, trReal, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
        exact (Real.exp_pos _).le
      · rintro p ⟨T, hT, hsupp, rfl⟩
        refine le_trans ?_ (le_csSup hbd_d.2.2.1 ⟨T, hT, hsupp, rfl⟩)
        refine csInf_le_csInf ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact trReal_nonneg hT.1 ((SingleSetNullMat_props N).2.1 hσ).1⟩
          ((DisjointNullMat_props N).1.image _) ?_
        exact Set.image_mono (fun _ ⟨P, hP, hx⟩ => ⟨P, DisjointNull_subset_SingleSetNull _ hP, hx⟩)
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hbd_s.1 hopt_le)) (by positivity)
  have hs_nonneg : ∀ N : ℕ, 0 ≤ s_disj N r := fun N => by
    simp only [s_disj, finiteExp]
    have hbd_d := optDetectProb_bern_bounds hq0 hq_lt1 r (DisjointNullMat_props N).1 (DisjointNullMat_props N).2.1
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hbd_d.1.le hbd_d.2.1)) (by positivity)
  have hs_le_maxr : ∀ N : ℕ, s_sing N r ≤ max r 0 := fun N =>
    (optDetectProb_bern_bounds hq0 hq_lt1 r (SingleSetNullMat_props N).1 (SingleSetNullMat_props N).2.1).2.2.2
  have hach : upperExp s_sing r ≤ S_disjoint q r := theorem7_part3_achievability hq0 hq1 r
  have hconv : S_disjoint q r ≤ lowerExp s_disj r := by
    by_cases hr_lo : r ≤ binKL (1 / 2) q
    · rw [(theorem7_part3_fenchel_biconj hq0 hq1).2.1 r hr_lo]; unfold lowerExp
      exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop fun N => le_trans (hmono N) (hs_le_maxr N))
        (Eventually.of_forall hs_nonneg)
    · have hr_lo' : binKL (1 / 2) q < r := not_le.mp hr_lo
      by_cases hr_hi : Real.log q⁻¹ ≤ r
      · rw [(theorem7_part3_fenchel_biconj hq0 hq1).2.2.1 r hr_hi]; unfold lowerExp
        refine Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop fun N => le_trans (hmono N) (hs_le_maxr N))
          (Eventually.of_forall fun N => ?_)
        set N' : ℕ := N + 1
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hopt_le : optDetectProb (DisjointNullMat N) {bernProdMat N q} N' r ≤
            Real.exp (-(N' : ℝ) * (Real.log 2 + (r - Real.log q⁻¹))) := by
          refine csSup_le ?_ ?_
          · exact ⟨minAccept (DisjointNullMat N) 0, 0, ⟨Matrix.PosSemidef.zero, by simp [Matrix.le_iff, Matrix.PosSemidef.one]⟩,
              by simp [supportFunc, trReal, (Real.exp_pos _).le], rfl⟩
          · rintro _ ⟨T, hT, hsupp, rfl⟩
            have hbdd_lo : BddBelow (trReal T '' DisjointNullMat N) :=
              ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact trReal_nonneg hT.1 ((DisjointNullMat_props N).2.1 hσ).1⟩
            refine le_trans (csInf_le hbdd_lo ⟨diagClassMat (unifDist N'), ⟨unifDist N', unifDist_mem_DisjointNull N', rfl⟩, rfl⟩) ?_
            rw [trReal_diagClassMat]
            have hsupp' : ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * bernProd N' q x ≤
                Real.exp (-(N' : ℝ) * r) := by
              simpa only [supportFunc, Set.image_singleton, csSup_singleton, bernProdMat, trReal_diagClassMat] using hsupp
            have hQ_ge : ∀ x : Fin N' → Bool, q ^ N' ≤ bernProd N' q x := fun x => by
              unfold bernProd
              calc q ^ N' = ∏ _i : Fin N', q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                _ ≤ ∏ i : Fin N', if x i then q else 1 - q := by
                    gcongr with i _; split_ifs <;> linarith
            have hsum_le : ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * unifDist N' x ≤
                ((2 : ℝ)⁻¹ ^ N' * (q ^ N')⁻¹) * Real.exp (-(N' : ℝ) * r) := by
              calc ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * unifDist N' x
                  = (2 : ℝ)⁻¹ ^ N' * (q ^ N')⁻¹ *
                      ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * q ^ N' := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
                    unfold unifDist; field_simp [(pow_pos hq0 N').ne']
                _ ≤ (2 : ℝ)⁻¹ ^ N' * (q ^ N')⁻¹ *
                      ∑ x : Fin N' → Bool, (T (finPowTwoEquiv N' x) (finPowTwoEquiv N' x)).re * bernProd N' q x := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
                      mul_le_mul_of_nonneg_left (hQ_ge x) (diag_entry_bounds_of_mem_effectSet hT _).1) (by positivity)
                _ ≤ ((2 : ℝ)⁻¹ ^ N' * (q ^ N')⁻¹) * Real.exp (-(N' : ℝ) * r) :=
                    mul_le_mul_of_nonneg_left hsupp' (by positivity)
            refine le_trans hsum_le (le_of_eq ?_)
            have h1 : (2 : ℝ)⁻¹ ^ N' = Real.exp (-(N' : ℝ) * Real.log 2) := by
              rw [inv_pow, neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
            have h2 : (q ^ N')⁻¹ = Real.exp ((N' : ℝ) * Real.log q⁻¹) := by
              rw [← inv_pow, mul_comm, ← Real.rpow_def_of_pos (inv_pos.mpr hq0), Real.rpow_natCast]
            rw [h1, h2, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hopt_pos := (optDetectProb_bern_bounds hq0 hq_lt1 r (DisjointNullMat_props N).1 (DisjointNullMat_props N).2.1).1
        have hlog := Real.log_le_log hopt_pos hopt_le
        rw [Real.log_exp] at hlog
        simp only [s_disj, finiteExp]
        rw [le_div_iff₀ hN'_pos]; linarith
      · exact theorem7_part3_converse_mid hq0 hq1 hr_lo' (not_le.mp hr_hi)
  -- Sandwich all four limits between `hconv` and `hach`!
  have hbd_disj_lo : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N => s_disj N r) :=
    isBoundedUnder_of ⟨0, hs_nonneg⟩
  have hbd_disj_hi : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N => s_disj N r) :=
    isBoundedUnder_of ⟨max r 0, fun N => le_trans (hmono N) (hs_le_maxr N)⟩
  have hbd_sing_lo : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N => s_sing N r) :=
    isBoundedUnder_of ⟨0, fun N => le_trans (hs_nonneg N) (hmono N)⟩
  have hbd_sing_hi : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N => s_sing N r) :=
    isBoundedUnder_of ⟨max r 0, hs_le_maxr⟩
  have hd_le_u : lowerExp s_disj r ≤ upperExp s_disj r :=
    Filter.liminf_le_limsup hbd_disj_hi hbd_disj_lo
  have hs_le_u : lowerExp s_sing r ≤ upperExp s_sing r :=
    Filter.liminf_le_limsup hbd_sing_hi hbd_sing_lo
  have hlo_mono : lowerExp s_disj r ≤ lowerExp s_sing r :=
    Filter.liminf_le_liminf (Eventually.of_forall hmono) hbd_disj_lo hbd_sing_hi.isCoboundedUnder_ge
  have hhi_mono : upperExp s_disj r ≤ upperExp s_sing r :=
    Filter.limsup_le_limsup (Eventually.of_forall hmono) hbd_disj_lo.isCoboundedUnder_le hbd_sing_hi
  exact ⟨⟨le_antisymm (le_trans hd_le_u (le_trans hhi_mono hach)) hconv,
          le_antisymm (le_trans hhi_mono hach) (le_trans hconv hd_le_u)⟩,
         ⟨le_antisymm (le_trans hs_le_u hach) (le_trans hconv hlo_mono),
          le_antisymm hach (le_trans hconv (le_trans hlo_mono hs_le_u))⟩⟩

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
