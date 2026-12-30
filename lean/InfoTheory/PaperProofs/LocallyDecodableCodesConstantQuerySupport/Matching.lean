import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.TraceBound
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Shift

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- The signed matching construction is adapted from
Ldc3QueryBlocklengthBoundsSupport/Degree2Cover. We use exponential tilting
to retain the coefficient 6 of the entropy deficit. -/
open scoped Matrix
theorem refinedCover {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    {g h0 : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hh0 : 0 < h0) (hh1 : h0 < 1)
    (hno_cover : ∀ i : Fin k,
      |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 →
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ g * (n : ℝ) →
        ∃ U : Finset (Fin n), 1 ≤ U.card ∧ U.card ≤ 2 ∧ Disjoint U S ∧
          h0 < |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)|) :
    (k : ℝ) < 32 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) +
              (6 * divKL A + 11) / h0 ^ 2 := by
  classical
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog4n_pos : 0 < Real.log (4 * (n : ℝ)) := by
    apply Real.log_pos; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  -- Step 1: Unbiased coordinates I = {i | |E_A[X_i]| ≤ h0}, K = |I|, k - K ≤ (2 D + 5) / h0^2
  let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
    |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0
  set K := I.card
  have hk_sub_K : ((k - K : ℕ) : ℝ) ≤ (2 * divKL A + 5) / h0 ^ 2 := by
    have hcomp : (Finset.univ \ I).card = k - K := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hkl := singletonEnergy A hA (fun _ => 1) (by simp)
    simp only [corr, mul_one] at hkl
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hsum_ge : ((Finset.univ \ I).card : ℝ) * h0 ^ 2 ≤
        ∑ i : Fin k, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 := by
      calc ((Finset.univ \ I).card : ℝ) * h0 ^ 2
          = ∑ _i ∈ Finset.univ \ I, h0 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ \ I, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro i hi
            have hnot : i ∉ I := (Finset.mem_sdiff.mp hi).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            nlinarith [sq_abs ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ))]
        _ ≤ ∑ i : Fin k, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [hcomp] at hsum_ge
    rw [le_div_iff₀ (sq_pos_of_pos hh0)]
    linarith
  have hK_le_k : K ≤ k := (Finset.card_le_univ I).trans (by simp)
  by_cases hK0 : K = 0
  · -- If K = 0, then k - 0 ≤ (2 D + 5) / h0^2, and 16 ln(4n)/(g^2 h0^2) + (4 D + 6)/h0^2 > 0!
    rw [hK0, Nat.sub_zero] at hk_sub_K
    have hD_nn : 0 ≤ divKL A := by
      unfold divKL; apply Real.log_nonneg; rw [one_le_div hcard]
      have : A.card ≤ 2 ^ k := (Finset.card_le_univ A).trans (by simp)
      exact_mod_cast this
    have hpos1 : 0 < 32 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) := by positivity
    have hpos2 : 0 < (4 * divKL A + 6) / h0 ^ 2 := by
      apply div_pos _ (sq_pos_of_pos hh0); linarith
    have hsplit : (6 * divKL A + 11) / h0 ^ 2 =
        (2 * divKL A + 5) / h0 ^ 2 + (4 * divKL A + 6) / h0 ^ 2 := by ring
    linarith
  · have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
    -- Step 2: Maximal pairwise-disjoint collection of violating sets for each i ∈ I
    set m : ℕ := Nat.ceil (g * (n : ℝ) / 2)
    have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have hle : g * (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil _
      have hpos : 0 < g * (n : ℝ) / 2 := by positivity
      rw [h0] at hle; simp at hle; linarith)
    have hm_le_n : m ≤ n := by
      apply Nat.ceil_le.mpr
      have : g * (n : ℝ) < (n : ℝ) := by nlinarith
      linarith
    have hm_ge_gn2 : g * (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil _
    -- For each i ∈ I, construct a matching of m disjoint edges on Fin (2 * n)
    -- with signed correlation > h0!
    let extF (x : Fin k → Bool) (u : Fin (2 * n)) : Bool :=
      if hu : u.val < n then F x ⟨u.val, hu⟩ else false
    have hex_matching : ∀ i ∈ I, ∃ (edges : Fin m → Fin (2 * n) × Fin (2 * n)) (sgn : Fin m → Bool),
        (∀ e : Fin m, (edges e).1 ≠ (edges e).2) ∧
        (∀ e1 e2 : Fin m, e1 ≠ e2 →
          (edges e1).1 ≠ (edges e2).1 ∧ (edges e1).1 ≠ (edges e2).2 ∧
          (edges e1).2 ≠ (edges e2).1 ∧ (edges e1).2 ≠ (edges e2).2) ∧
        (∀ e : Fin m, h0 < bitSign (sgn e) *
          ((∑ x ∈ A, bitSign (x i) * bitSign (extF x (edges e).1) * bitSign (extF x (edges e).2)) /
            (A.card : ℝ))) := by
      intro i hi
      have hi_unb : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 := (Finset.mem_filter.mp hi).2
      -- Pick a maximal pairwise-disjoint family F_i of violating sets U ⊆ Fin n (1 ≤ |U| ≤ 2)
      let Viol : Finset (Finset (Fin n)) := Finset.univ.filter fun U : Finset (Fin n) =>
        1 ≤ U.card ∧ U.card ≤ 2 ∧
        h0 < |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)|
      let GoodFam : Finset (Finset (Finset (Fin n))) := Viol.powerset.filter fun ℱ =>
        (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id
      have hGF_ne : GoodFam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
      obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image GoodFam Finset.card hGF_ne
      have hℱ_sub : ℱ ⊆ Viol := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ_mem).1
      have hℱ_disj : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id := (Finset.mem_filter.mp hℱ_mem).2
      -- S = ⋃_{U ∈ ℱ} U hits every violating set, so |S| > g n, hence |ℱ| ≥ m!
      let S : Finset (Fin n) := ℱ.biUnion id
      have hS_gt : g * (n : ℝ) < (S.card : ℝ) := by
        by_contra hle; push Not at hle
        obtain ⟨U, hU1, hU2, hUdisj, hUviol⟩ := hno_cover i hi_unb S hle
        have hU_mem : U ∈ Viol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU1, hU2, hUviol⟩
        have hU_not : U ∉ ℱ := by
          intro hmem
          have hsub : U ⊆ S := Finset.subset_biUnion_of_mem id hmem
          have hne : U.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          exact Finset.disjoint_left.mp hUdisj hj (hsub hj)
        have hℱ'_mem : insert U ℱ ∈ GoodFam := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hU_mem hℱ_sub, ?_⟩
          intro A1 hA1 A2 hA2 hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hA1 hA2
          rcases hA1 with rfl | hA1 <;> rcases hA2 with rfl | hA2
          · exact absurd rfl hne
          · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA2) hUdisj
          · exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA1) hUdisj).symm
          · exact hℱ_disj hA1 hA2 hne
        have hle_max := hℱ_max (insert U ℱ) hℱ'_mem
        rw [Finset.card_insert_of_notMem hU_not] at hle_max
        omega
      have hS_le : S.card ≤ 2 * ℱ.card := by
        calc S.card ≤ ∑ U ∈ ℱ, U.card := Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ ℱ, 2 := Finset.sum_le_sum fun U hU => (Finset.mem_filter.mp (hℱ_sub hU)).2.2.1
          _ = 2 * ℱ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hℱ_ge_m : m ≤ ℱ.card := by
        apply Nat.ceil_le.mpr
        have : (S.card : ℝ) ≤ 2 * (ℱ.card : ℝ) := by exact_mod_cast hS_le
        linarith
      -- Pick m distinct sets from ℱ as an injection U_of : Fin m → Finset (Fin n)
      obtain ⟨ℱ', hℱ'_sub, hℱ'_card⟩ := Finset.exists_subset_card_eq hℱ_ge_m
      let eℱ : Fin m ≃ ℱ' := (Fintype.equivFinOfCardEq (by simpa using hℱ'_card)).symm
      -- Pad each U = (eℱ r).1 into a pair in Fin (2 * n) using dummy n + r.val if |U| = 1
      let pairOf (r : Fin m) : Fin (2 * n) × Fin (2 * n) :=
        let U := (eℱ r).1
        if h1 : U.card = 1 then
          let j := (Finset.card_eq_one.mp h1).choose
          (⟨j.val, by omega⟩, ⟨n + r.val, by omega⟩)
        else
          let h2 : U.card = 2 := by
            have hmem := hℱ_sub (hℱ'_sub (eℱ r).2)
            have h12 := (Finset.mem_filter.mp hmem).2
            have hlo := h12.1; have hhi := h12.2.1; dsimp only [U] at h1 ⊢; omega
          let j1 := (Finset.card_eq_two.mp h2).choose
          let j2 := (Finset.card_eq_two.mp h2).choose_spec.choose
          (⟨j1.val, by omega⟩, ⟨j2.val, by omega⟩)
      -- Verify pairOf gives m disjoint edges with correlation > h0
      let corrOf (r : Fin m) : ℝ :=
        (∑ x ∈ A, bitSign (x i) * bitSign (extF x (pairOf r).1) * bitSign (extF x (pairOf r).2)) / (A.card : ℝ)
      let sgnOf (r : Fin m) : Bool := decide (corrOf r < 0)
      -- Key facts about pairOf r
      have hpair_props : ∀ r : Fin m,
          (pairOf r).1 ≠ (pairOf r).2 ∧
          (∃ h1 : (pairOf r).1.val < n, (⟨(pairOf r).1.val, h1⟩ : Fin n) ∈ (eℱ r).1) ∧
          ((∃ h2 : (pairOf r).2.val < n, (⟨(pairOf r).2.val, h2⟩ : Fin n) ∈ (eℱ r).1) ∨
            (pairOf r).2.val = n + r.val) ∧
          h0 < |corrOf r| := by
        intro r
        have hmem := hℱ_sub (hℱ'_sub (eℱ r).2)
        have hV := (Finset.mem_filter.mp hmem).2
        by_cases h1 : (eℱ r).1.card = 1
        · set j := (Finset.card_eq_one.mp h1).choose
          have hj_eq : (eℱ r).1 = {j} := (Finset.card_eq_one.mp h1).choose_spec
          have hpeq : pairOf r = (⟨j.val, by omega⟩, ⟨n + r.val, by omega⟩) := by
            simp only [pairOf, dif_pos h1]; rfl
          rw [hpeq]
          refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            ⟨j.isLt, by change j ∈ (eℱ r).1; rw [hj_eq]; simp⟩, Or.inr rfl, ?_⟩
          have hceq : corrOf r = (∑ x ∈ A, bitSign (x i) * ∏ t ∈ (eℱ r).1, bitSign (F x t)) / (A.card : ℝ) := by
            simp only [corrOf, hpeq, hj_eq, Finset.prod_singleton]
            congr 1; apply Finset.sum_congr rfl; intro x _
            simp only [extF, j.isLt, ↓reduceDIte, show ¬ (n + r.val < n) by omega, bitSign_false, mul_one, Fin.eta]
          rw [hceq]; exact hV.2.2
        · have h2 : (eℱ r).1.card = 2 := by have := hV.1; have := hV.2.1; omega
          set j1 := (Finset.card_eq_two.mp h2).choose
          set j2 := (Finset.card_eq_two.mp h2).choose_spec.choose
          have hj_ne : j1 ≠ j2 := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.1
          have hj_eq : (eℱ r).1 = {j1, j2} := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
          have hpeq : pairOf r = (⟨j1.val, by omega⟩, ⟨j2.val, by omega⟩) := by
            simp only [pairOf, dif_neg h1]; rfl
          rw [hpeq]
          refine ⟨by intro h; apply hj_ne; exact Fin.ext (by simpa using congrArg Fin.val h),
            ⟨j1.isLt, by change j1 ∈ (eℱ r).1; rw [hj_eq]; simp⟩,
            Or.inl ⟨j2.isLt, by change j2 ∈ (eℱ r).1; rw [hj_eq]; simp⟩, ?_⟩
          have hceq : corrOf r = (∑ x ∈ A, bitSign (x i) * ∏ t ∈ (eℱ r).1, bitSign (F x t)) / (A.card : ℝ) := by
            simp only [corrOf, hpeq, hj_eq, Finset.prod_pair hj_ne]
            congr 1; apply Finset.sum_congr rfl; intro x _
            simp only [extF, j1.isLt, j2.isLt, ↓reduceDIte, Fin.eta]; ring
          rw [hceq]; exact hV.2.2
      refine ⟨pairOf, sgnOf, fun r => (hpair_props r).1, ?_, ?_⟩
      · intro r1 r2 hne
        have hp1 := hpair_props r1
        have hp2 := hpair_props r2
        rcases hp1.2.1 with ⟨h11lt, h11mem⟩
        rcases hp2.2.1 with ⟨h21lt, h21mem⟩
        have hdisj : Disjoint (eℱ r1).1 (eℱ r2).1 :=
          hℱ_disj (hℱ'_sub (eℱ r1).2) (hℱ'_sub (eℱ r2).2) (fun h => hne (eℱ.injective (Subtype.ext h)))
        have hne_of_mem : ∀ (a b : Fin (2 * n)) (ha : a.val < n) (hb : b.val < n),
            (⟨a.val, ha⟩ : Fin n) ∈ (eℱ r1).1 → (⟨b.val, hb⟩ : Fin n) ∈ (eℱ r2).1 → a ≠ b := by
          intro a b ha hb hma hmb heq
          have hfeq : (⟨a.val, ha⟩ : Fin n) = ⟨b.val, hb⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.disjoint_left.mp hdisj hma (hfeq ▸ hmb)
        refine ⟨hne_of_mem _ _ h11lt h21lt h11mem h21mem, ?_, ?_, ?_⟩
        · rcases hp2.2.2.1 with ⟨h2lt, h2mem⟩ | h2dum
          · exact hne_of_mem _ _ h11lt h2lt h11mem h2mem
          · intro h; have := congrArg Fin.val h; omega
        · rcases hp1.2.2.1 with ⟨h1lt, h1mem⟩ | h1dum
          · exact hne_of_mem _ _ h1lt h21lt h1mem h21mem
          · intro h; have := congrArg Fin.val h; omega
        · rcases hp1.2.2.1 with ⟨h1lt, h1mem⟩ | h1dum <;> rcases hp2.2.2.1 with ⟨h2lt, h2mem⟩ | h2dum
          · exact hne_of_mem _ _ h1lt h2lt h1mem h2mem
          · intro h; have := congrArg Fin.val h; omega
          · intro h; have := congrArg Fin.val h; omega
          · intro h; apply hne; ext; have := congrArg Fin.val h; omega
      · intro r
        have hlt := (hpair_props r).2.2.2
        simp only [sgnOf]
        by_cases hneg : corrOf r < 0
        · simp only [decide_eq_true_eq.mpr hneg, bitSign_true]
          rw [abs_of_neg hneg] at hlt; linarith
        · simp only [decide_eq_false hneg, bitSign_false]
          rw [abs_of_nonneg (not_lt.mp hneg)] at hlt; linarith
    -- Reindex I by Fin K
    let eI : Fin K ≃ I := (Fintype.equivFinOfCardEq (by simp [K])).symm
    choose edges sgn hedges_ne hedges_disj hedges_corr using fun r : Fin K => hex_matching (eI r).1 (eI r).2
    -- Build signed adjacency matrices M_r on Fin (2 * n)
    let M (r : Fin K) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun u v =>
      ∑ e : Fin m, if (edges r e).1 = u ∧ (edges r e).2 = v ∨ (edges r e).1 = v ∧ (edges r e).2 = u
        then bitSign (sgn r e) else 0
    have hM_sym : ∀ r : Fin K, (M r).IsHermitian := by
      intro r; rw [Matrix.IsHermitian]; ext u v
      change (M r)ᴴ u v = M r u v
      simp only [Matrix.conjTranspose_apply, star_trivial]
      dsimp only [M]
      apply Finset.sum_congr rfl; intro e _
      by_cases h1 : (edges r e).1 = v ∧ (edges r e).2 = u <;>
        by_cases h2 : (edges r e).1 = u ∧ (edges r e).2 = v <;> simp [h1, h2]
    have hM_diag0 : ∀ r : Fin K, ∀ u : Fin (2 * n), M r u u = 0 := by
      intro r u; simp only [M]
      apply Finset.sum_eq_zero; intro e _
      have hne := hedges_ne r e
      rw [if_neg (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hne (h1.trans h2.symm))]
    have hM_perm : ∀ r : Fin K, IsSignedPartialPerm (M r) := by
      intro r u
      by_cases hex : ∃ e : Fin m, (edges r e).1 = u ∨ (edges r e).2 = u
      · rcases hex with ⟨e0, he0⟩
        -- Uniqueness of e0 by hedges_disj
        have huniq : ∀ e : Fin m, e ≠ e0 → (edges r e).1 ≠ u ∧ (edges r e).2 ≠ u := by
          intro e hne
          have hd := hedges_disj r e e0 hne
          rcases he0 with rfl | rfl
          · exact ⟨hd.1, hd.2.2.1⟩
          · exact ⟨hd.2.1, hd.2.2.2⟩
        let v0 : Fin (2 * n) := if (edges r e0).1 = u then (edges r e0).2 else (edges r e0).1
        right; refine ⟨v0, ?_, ?_⟩
        · simp only [M]
          rw [Finset.sum_eq_single e0]
          · have hcond : (edges r e0).1 = u ∧ (edges r e0).2 = v0 ∨ (edges r e0).1 = v0 ∧ (edges r e0).2 = u := by
              rcases he0 with h1 | h2
              · left; exact ⟨h1, by simp [v0, h1]⟩
              · right; have hne : (edges r e0).1 ≠ u := fun h => hedges_ne r e0 (h.trans h2.symm)
                exact ⟨by simp [v0, hne], h2⟩
            rw [if_pos hcond]; cases sgn r e0 <;> simp [bitSign]
          · intro e _ hne
            have hu := huniq e hne
            rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hu.1 h1; exact hu.2 h2]
          · intro h; exact absurd (Finset.mem_univ e0) h
        · intro v hne_v
          simp only [M]
          apply Finset.sum_eq_zero; intro e _
          by_cases he : e = e0
          · subst he
            rw [if_neg]
            rcases he0 with h1 | h2
            · rintro (⟨_, hv⟩ | ⟨hv, h2'⟩)
              · exact hne_v (hv.symm.trans (by simp [v0, h1]))
              · exact hedges_ne r e (h1.trans h2'.symm)
            · have hne1 : (edges r e).1 ≠ u := fun h => hedges_ne r e (h.trans h2.symm)
              rintro (⟨h1', _⟩ | ⟨hv, _⟩)
              · exact hne1 h1'
              · exact hne_v (hv.symm.trans (by simp [v0, hne1]))
          · have hu := huniq e he
            rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hu.1 h1; exact hu.2 h2]
      · left; intro v; simp only [M]
        apply Finset.sum_eq_zero; intro e _
        push Not at hex
        rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact (hex e).1 h1; exact (hex e).2 h2]
    -- Quadratic form of M r equals 2 * ∑ e, sgn(r,e) x_{u_e} x_{v_e}
    have hM_quad : ∀ (r : Fin K) (x : Fin (2 * n) → Bool),
        ∑ u : Fin (2 * n), ∑ v : Fin (2 * n), bitSign (x u) * M r u v * bitSign (x v) =
        2 * ∑ e : Fin m, bitSign (sgn r e) * bitSign (x (edges r e).1) * bitSign (x (edges r e).2) := by
      intro r x
      simp only [M, Finset.mul_sum, Finset.sum_mul]
      have hcomm : ∑ e : Fin m, ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          bitSign (x u) * (if (edges r e).1 = u ∧ (edges r e).2 = v ∨ (edges r e).1 = v ∧ (edges r e).2 = u
            then bitSign (sgn r e) else 0) * bitSign (x v) =
          ∑ e : Fin m, 2 * (bitSign (sgn r e) * bitSign (x (edges r e).1) * bitSign (x (edges r e).2)) := by
        apply Finset.sum_congr rfl; intro e _
        set u1 := (edges r e).1
        set u2 := (edges r e).2
        have hne : u1 ≠ u2 := hedges_ne r e
        rw [← Fintype.sum_prod_type']
        rw [← Finset.sum_subset (Finset.subset_univ ({(u1, u2), (u2, u1)} : Finset _))]
        · rw [Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
          simp only [true_and, true_or, or_true, ↓reduceIte]; ring
        · intro ⟨u, v⟩ _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          rw [if_neg]; · ring
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hnot.1 ⟨h1.symm, h2.symm⟩
            · exact hnot.2 ⟨h2.symm, h1.symm⟩
      -- Match the order of sums
      symm
      rw [← hcomm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    -- Define V(b) for b : Fin K → Bool
    let V : (Fin K → Bool) → ℝ := fun b =>
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin (2 * n) → Bool =>
        (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          bitSign (x u) * M r u v * bitSign (x v)
    set μV : ℝ := (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K
    -- Lower bound: E_A[V(X_I)] > h0 * m * K
    let projI (x : Fin k → Bool) : Fin K → Bool := fun r => x (eI r).1
    have hV_lo : h0 * (m : ℝ) * (K : ℝ) < (∑ x ∈ A, V (projI x)) / (A.card : ℝ) := by
      have hpt : ∀ x ∈ A,
          ∑ r : Fin K, ∑ e : Fin m,
            bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2) ≤
          V (projI x) := by
        intro x _
        have hsup := Finset.le_sup' (f := fun y : Fin (2 * n) → Bool =>
          (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (projI x r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (y u) * M r u v * bitSign (y v)) (Finset.mem_univ (extF x))
        refine le_trans ?_ hsup
        simp_rw [hM_quad, projI]
        have hrew : (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (x (eI r).1) *
            (2 * ∑ e : Fin m, bitSign (sgn r e) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) =
            ∑ r : Fin K, ∑ e : Fin m,
              bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _; ring
        rw [hrew]
      calc h0 * (m : ℝ) * (K : ℝ)
          = ∑ _r : Fin K, ∑ _e : Fin m, h0 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ r : Fin K, ∑ e : Fin m, bitSign (sgn r e) *
            ((∑ x ∈ A, bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) /
              (A.card : ℝ)) := by
            have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩
            have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_ge1⟩⟩
            apply Finset.sum_lt_sum_of_nonempty hK_ne; intro r _
            apply Finset.sum_lt_sum_of_nonempty hm_ne; intro e _
            exact hedges_corr r e
        _ = (∑ x ∈ A, ∑ r : Fin K, ∑ e : Fin m,
              bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) /
            (A.card : ℝ) := by
            symm
            simp_rw [Finset.sum_div]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring
        _ ≤ (∑ x ∈ A, V (projI x)) / (A.card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hcard.le
    -- Upper bound 1: μV ≤ n √(2 K ln(4n))
    have hμV_le : μV ≤ (n : ℝ) * Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) := by
      have h := rademacher_matching_max_le (N := 2 * n) (K := K) (by omega) hK_pos M hM_sym hM_perm hM_diag0
      have h2n : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      have h4n : 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [h2n, h4n] at h
      exact h
    -- Upper bound 2: E_A[V(X_I)] - μV ≤ m √K (√(2 D + 3))
    have hV_diff : ∀ (b : Fin K → Bool) (r0 : Fin K),
        |V b - V (Function.update b r0 (!b r0))| ≤ 2 * (m : ℝ) := by
      intro b r0
      have h1 : ∀ (b1 b2 : Fin K → Bool), (∀ r ≠ r0, b1 r = b2 r) → V b1 - V b2 ≤ 2 * (m : ℝ) := by
        intro b1 b2 hagree
        obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun x : Fin (2 * n) → Bool =>
            (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x u) * M r u v * bitSign (x v))
        have hle2 := Finset.le_sup' (f := fun x : Fin (2 * n) → Bool =>
          (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b2 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (x u) * M r u v * bitSign (x v)) (Finset.mem_univ x0)
        have hdiff_x : (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x0 u) * M r u v * bitSign (x0 v) -
            (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b2 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x0 u) * M r u v * bitSign (x0 v) =
            (bitSign (b1 r0) - bitSign (b2 r0)) *
            ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single r0]
          · rw [hM_quad r0 x0]; ring
          · intro r _ hne; rw [hagree r hne, sub_self]
          · intro h; exact absurd (Finset.mem_univ r0) h
        have habs_s : |bitSign (b1 r0) - bitSign (b2 r0)| ≤ 2 := by
          cases b1 r0 <;> cases b2 r0 <;> simp [bitSign] <;> norm_num
        have habs_e : |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| ≤
            (m : ℝ) := by
          calc |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)|
              ≤ ∑ e : Fin m, |bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = (m : ℝ) := by
              have h1 : ∀ e : Fin m,
                  |bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| = 1 :=
                fun e => by cases sgn r0 e <;> cases x0 (edges r0 e).1 <;> cases x0 (edges r0 e).2 <;>
                  simp [bitSign]
              rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hle_prod : (bitSign (b1 r0) - bitSign (b2 r0)) *
            ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2) ≤
            2 * (m : ℝ) := by
          calc _ ≤ |(bitSign (b1 r0) - bitSign (b2 r0)) *
                ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                le_abs_self _
            _ = |bitSign (b1 r0) - bitSign (b2 r0)| *
                |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                abs_mul _ _
            _ ≤ 2 * (m : ℝ) := mul_le_mul habs_s habs_e (abs_nonneg _) (by norm_num)
        have hV1 : V b1 = (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (x0 u) * M r u v * bitSign (x0 v) := hx0
        linarith
      rw [abs_le]
      constructor
      · have := h1 (Function.update b r0 (!b r0)) b (fun r hne => Function.update_of_ne hne _ _)
        linarith
      · exact h1 b (Function.update b r0 (!b r0)) (fun r hne => (Function.update_of_ne hne _ _).symm)
    set σ : ℝ := (m : ℝ) * Real.sqrt (K : ℝ)
    have hσ_pos : 0 < σ := mul_pos (Nat.cast_pos.mpr hm_ge1) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos))
    have hmgf : ∀ s : ℝ, 0 ≤ s → (∑ x : Word k, Real.exp (s * (V (projI x) - μV))) ≤
        2 ^ k * Real.exp (s ^ 2 * σ ^ 2 / 2) := by
      intro s hs
      let W := fun b => Real.exp (s * (V b - μV))
      -- Bijection (Fin k → Bool) ≃ (Fin K → Bool) × ({i : Fin k // i ∉ I} → Bool)
      let eSplit : (Fin k → Bool) ≃ ((Fin K → Bool) × ({i : Fin k // i ∉ I} → Bool)) :=
        { toFun := fun x => (projI x, fun j => x j.1)
          invFun := fun p i => if hi : i ∈ I then p.1 (eI.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
          left_inv := fun x => by
            ext i; by_cases hi : i ∈ I <;> simp [hi, projI]
          right_inv := fun ⟨b, c⟩ => by
            ext r
            · simp [projI, (eI r).2]
            · simp [r.2] }
      have hcard_c : Fintype.card ({i : Fin k // i ∉ I} → Bool) = 2 ^ (k - K) := by
        rw [Fintype.card_fun, Fintype.card_bool]
        congr 1
        have h1 : Fintype.card {i : Fin k // i ∉ I} = (Finset.univ.filter fun i : Fin k => i ∉ I).card :=
          Fintype.card_subtype _
        have h2 : (Finset.univ.filter fun i : Fin k => i ∉ I) = Finset.univ \ I := by
          ext i; simp
        rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      have he : (∑ x : Word k, W (projI x)) =
          ∑ bc : ((Fin K → Bool) × ({i : Fin k // i ∉ I} → Bool)), W bc.1 :=
        Fintype.sum_equiv eSplit _ _ (fun _ => rfl)
      rw [Fintype.sum_prod_type] at he
      simp only [sum_const, nsmul_eq_mul, card_univ, hcard_c, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_sum] at he
      have hm := mcdiarmid_mgf_le V (Nat.cast_nonneg m) hV_diff hs
      change (∑ b, W b) / 2^K ≤ Real.exp _ at hm
      have hb := (div_le_iff₀' (by positivity : 0 < (2:ℝ)^K)).mp hm
      have hpow : (2 : ℝ) ^ (k - K) * 2 ^ K = 2^k := by
        rw [← pow_add, Nat.sub_add_cancel hK_le_k]
      have heq : σ ^ 2 = (m : ℝ) ^ 2 * (K : ℝ) := by
        simp only [σ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      change (∑ x : Word k, W (projI x)) ≤ _
      rw [he, heq, ← mul_assoc (s^2)]
      have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^(k-K))
      rw [← mul_assoc,hpow] at h
      exact h
    have hshift := shiftBound hσ_pos A hA (fun x => V (projI x) - μV) hmgf
    have hshift_eq : (∑ x ∈ A, (V (projI x) - μV)) / (A.card : ℝ) =
        (∑ x ∈ A, V (projI x)) / (A.card : ℝ) - μV := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hcard.ne']
    rw [hshift_eq] at hshift
    -- Combine: h0 * m * K < E_A[V] ≤ n √(2 K ln(4n)) + m √K (√(2D) + √(π/2))
    have hK_sqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hdiv_step : h0 * Real.sqrt (K : ℝ) <
        (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
        Real.sqrt (2 * divKL A + 3) := by
      have h1 : h0 * (m : ℝ) * (K : ℝ) <
          (n : ℝ) * Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) +
          (m : ℝ) * Real.sqrt (K : ℝ) * (Real.sqrt (2 * divKL A + 3)) := by
        linarith
      have h2 : (n : ℝ) / (m : ℝ) ≤ 2 / g := by
        rw [div_le_div_iff₀ hm_pos hg0]; linarith
      have hsq_K : Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) =
          Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg K)]; congr 1; ring
      rw [hsq_K] at h1
      have h3 : h0 * Real.sqrt (K : ℝ) <
          ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
          Real.sqrt (2 * divKL A + 3) := by
        have hmK_pos : 0 < (m : ℝ) * Real.sqrt (K : ℝ) := mul_pos hm_pos hK_sqrt_pos
        have hlt := (div_lt_div_iff_of_pos_right hmK_pos).mpr h1
        have hl : h0 * (m : ℝ) * (K : ℝ) / ((m : ℝ) * Real.sqrt (K : ℝ)) = h0 * Real.sqrt (K : ℝ) := by
          rw [div_eq_iff hmK_pos.ne']
          have hKeq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)
          linear_combination -h0 * (m : ℝ) * hKeq
        have hr : ((n : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))) +
            (m : ℝ) * Real.sqrt (K : ℝ) * (Real.sqrt (2 * divKL A + 3))) /
            ((m : ℝ) * Real.sqrt (K : ℝ)) =
            ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
            Real.sqrt (2 * divKL A + 3) := by
          rw [add_div, mul_div_cancel_left₀ _ hmK_pos.ne']
          have h1 : (n : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))) /
              ((m : ℝ) * Real.sqrt (K : ℝ)) =
              ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) := by
            rw [← mul_assoc, mul_comm (n : ℝ) (Real.sqrt (K : ℝ)), mul_assoc,
                mul_comm (m : ℝ) (Real.sqrt (K : ℝ)), mul_div_mul_left _ _ hK_sqrt_pos.ne',
                mul_div_right_comm]
          rw [h1]
        linarith
      have h4 : ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) ≤
          (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      linarith
    -- Weight the low-entropy deviation separately from the two other terms.
    have hK_lt : (K : ℝ) < 32 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) +
        (4 * divKL A + 6) / h0 ^ 2 := by
      have hD_nn : 0 ≤ divKL A := by
        unfold divKL; apply Real.log_nonneg; rw [one_le_div hcard]
        have : A.card ≤ 2 ^ k := (Finset.card_le_univ A).trans (by simp)
        exact_mod_cast this
      set u := (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))
      set v := Real.sqrt (2 * divKL A + 3)
      have hsq_lt : (h0 * Real.sqrt (K : ℝ)) ^ 2 < (u + v) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have hu2 : 4 * u ^ 2 = 32 * Real.log (4 * (n : ℝ)) / g ^ 2 := by
        simp only [u, mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (4 * (n : ℝ)))]
        ring
      have huv : (u + v)^2 ≤ 4*u^2 + (4 * divKL A + 6) := by
        have hv : v^2 = 2 * divKL A + 3 := Real.sq_sqrt (by positivity)
        linarith only [sq_nonneg (u-v),sq_nonneg u,hv]
      have hlhs : (h0 * Real.sqrt (K : ℝ)) ^ 2 = h0 ^ 2 * (K : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      have hlt : h0 ^ 2 * (K : ℝ) < 32 * Real.log (4 * (n : ℝ)) / g ^ 2 + (4 * divKL A + 6) := by
        linarith
      have hdiv := (lt_div_iff₀' (sq_pos_of_pos hh0)).mpr hlt
      have hrhs_eq : (32 * Real.log (4 * (n : ℝ)) / g ^ 2 + (4 * divKL A + 6)) / h0 ^ 2 =
          32 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) + (4 * divKL A + 6) / h0 ^ 2 := by
        field_simp [hg0.ne', hh0.ne']
      linarith
    -- Add k - K ≤ (2 D + 5) / h0^2
    have hk_eq : (k : ℝ) = (K : ℝ) + ((k - K : ℕ) : ℝ) := by
      have : k = K + (k - K) := (Nat.add_sub_of_le hK_le_k).symm
      exact_mod_cast this
    have hsum_eq : (4 * divKL A + 6) / h0 ^ 2 + (2 * divKL A + 5) / h0 ^ 2 =
        (6 * divKL A + 11) / h0 ^ 2 := by ring
    linarith

open Lean in
run_cmd do
  for nm in #[``refinedCover] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
