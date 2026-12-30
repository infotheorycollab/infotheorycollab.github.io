import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Theorem 1 (Shortening–Turán Spectral Inequality & Asymptotic Converse)
# and Corollary 1 (Base-2 Entropy Chain Identity & GV-Losslessness)

Formalizes:
- `turan_edge_bound`: elementary Turán lower bound on edges via greedy independent set induction.
- `shortening_turan_finite`: Theorem 1(1), eq. (4).
- `psi_maximizer`: Theorem 1(2), eq. (6), unique maximizer `ξ_max(θ, δ, z)`.
- `shortening_turan_asymptotic`: Theorem 1(2), eq. (5) (asymptotic energy converse).
- `chain_identity_base2`: Corollary 1, eq. (7) (base-2 entropy chain identity).
- `gv_lossless_psi` and `gv_lossless_opt`: Corollary 1 (GV-losslessness optimization).
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Elementary Turán Edge Bound via Greedy Minimum-Degree Induction -/

/-- For any finite vertex set `S`, symmetric irreflexive adjacency `adj`, and upper bound `α ≥ 1`
    on the size of every independent subset of `S`,
    `∑ u ∈ S, (deg_S(u) + 1) ≥ |S|^2 / α`. -/
lemma turan_sum_deg_plus_one {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ (n : ℕ) (S : Finset V) (α : ℕ), S.card ≤ n → 1 ≤ α →
      (∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) → I.card ≤ α) →
      ((S.card : ℝ) ^ 2) / (α : ℝ) ≤
        ∑ u ∈ S, (((S.filter (fun v => adj u v)).card : ℝ) + 1) := by
  intro n
  induction n with
  | zero =>
    intro S α hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    simp
  | succ n ih =>
    intro S α hcard hα hind
    by_cases hS : S.Nonempty
    · -- Pick vertex `v ∈ S` of minimum degree in `S`
      obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S
        (fun u => (S.filter (fun w => adj u w)).card) hS
      let Nv := S.filter (fun w => adj v w)
      let A := insert v Nv
      let R := S \ A
      have hA_sub : A ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact hvS
        · exact (Finset.mem_filter.mp hxN).1
      have hv_not_Nv : v ∉ Nv := by
        intro h; exact hirr v (Finset.mem_filter.mp h).2
      have hA_card : A.card = Nv.card + 1 := Finset.card_insert_of_notMem hv_not_Nv
      have hAR_disj : Disjoint A R := Finset.disjoint_sdiff
      have hAR_union : A ∪ R = S := Finset.union_sdiff_of_subset hA_sub
      have hcard_eq : A.card + R.card = S.card := by
        rw [← Finset.card_union_of_disjoint hAR_disj, hAR_union]
      -- Sum over `A`: every `u ∈ A` has `deg_S(u) + 1 ≥ Nv.card + 1 = A.card`
      have hsum_A : ((A.card : ℝ) ^ 2) ≤
          ∑ u ∈ A, (((S.filter (fun w => adj u w)).card : ℝ) + 1) := by
        calc ((A.card : ℝ) ^ 2)
            = ∑ _u ∈ A, (A.card : ℝ) := by simp [sq]
          _ ≤ ∑ u ∈ A, (((S.filter (fun w => adj u w)).card : ℝ) + 1) := by
              apply Finset.sum_le_sum
              intro u hu
              have hle : Nv.card ≤ (S.filter (fun w => adj u w)).card := hvmin u (hA_sub hu)
              rw [hA_card]
              exact_mod_cast Nat.add_le_add_right hle 1
      by_cases hR : R.Nonempty
      · -- `R` has independence number `≤ α - 1`
        have hα2 : 2 ≤ α := by
          obtain ⟨r, hrR⟩ := hR
          have hrS : r ∈ S := (Finset.mem_sdiff.mp hrR).1
          have hr_not_A : r ∉ A := (Finset.mem_sdiff.mp hrR).2
          have hrv : r ≠ v := fun h => hr_not_A (h ▸ Finset.mem_insert_self v Nv)
          have hnotadj : ¬ adj v r := fun h =>
            hr_not_A (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrS, h⟩))
          have hind2 : ({v, r} : Finset V).card ≤ α := by
            apply hind {v, r}
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · intro x hx y hy hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hxy
              · exact hnotadj
              · exact fun h => hnotadj (hsym _ _ h)
              · exact absurd rfl hxy
          rw [Finset.card_pair hrv.symm] at hind2
          exact hind2
        have hR_card_le : R.card ≤ n := by
          have : 1 ≤ A.card := by omega
          omega
        have hR_ind : ∀ I ⊆ R, (∀ u ∈ I, ∀ w ∈ I, u ≠ w → ¬ adj u w) → I.card ≤ α - 1 := by
          intro I hIR hIind
          have hv_not_I : v ∉ I := fun h =>
            (Finset.mem_sdiff.mp (hIR h)).2 (Finset.mem_insert_self v Nv)
          have hI' : (insert v I).card ≤ α := by
            apply hind (insert v I)
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxI
              · exact hvS
              · exact (Finset.mem_sdiff.mp (hIR hxI)).1
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxI <;>
              rcases Finset.mem_insert.mp hy with rfl | hyI
              · exact absurd rfl hxy
              · intro h
                exact (Finset.mem_sdiff.mp (hIR hyI)).2
                  (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                    ⟨(Finset.mem_sdiff.mp (hIR hyI)).1, h⟩))
              · intro h
                exact (Finset.mem_sdiff.mp (hIR hxI)).2
                  (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                    ⟨(Finset.mem_sdiff.mp (hIR hxI)).1, hsym _ _ h⟩))
              · exact hIind x hxI y hyI hxy
          rw [Finset.card_insert_of_notMem hv_not_I] at hI'
          omega
        have hsum_R_ih := ih R (α - 1) hR_card_le (by omega) hR_ind
        have hsum_R : ((R.card : ℝ) ^ 2) / ((α - 1 : ℕ) : ℝ) ≤
            ∑ u ∈ R, (((S.filter (fun w => adj u w)).card : ℝ) + 1) := by
          refine le_trans hsum_R_ih (Finset.sum_le_sum fun u _ => ?_)
          have hsub : R.filter (fun w => adj u w) ⊆ S.filter (fun w => adj u w) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          exact_mod_cast Nat.add_le_add_right (Finset.card_le_card hsub) 1
        have hsplit : ∑ u ∈ S, (((S.filter (fun w => adj u w)).card : ℝ) + 1) =
            (∑ u ∈ A, (((S.filter (fun w => adj u w)).card : ℝ) + 1)) +
            (∑ u ∈ R, (((S.filter (fun w => adj u w)).card : ℝ) + 1)) := by
          rw [← hAR_union, Finset.sum_union hAR_disj]
        rw [hsplit]
        have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
        have hα1_pos : (0 : ℝ) < ((α - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < α - 1)
        have hα1_cast : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := Nat.cast_sub (by omega)
        have hScast : (S.card : ℝ) = (A.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hcard_eq.symm
        have hcs : ((S.card : ℝ) ^ 2) / (α : ℝ) ≤
            (A.card : ℝ) ^ 2 + (R.card : ℝ) ^ 2 / ((α - 1 : ℕ) : ℝ) := by
          rw [hScast, hα1_cast]
          rw [div_le_iff₀ hα_pos]
          have h1 : 0 < (α : ℝ) - 1 := by linarith [hα1_cast, hα1_pos]
          rw [← sub_nonneg]
          have halg : ((A.card : ℝ) ^ 2 + (R.card : ℝ) ^ 2 / ((α : ℝ) - 1)) * (α : ℝ) -
              ((A.card : ℝ) + (R.card : ℝ)) ^ 2 =
              ((A.card : ℝ) * ((α : ℝ) - 1) - (R.card : ℝ)) ^ 2 / ((α : ℝ) - 1) := by
            field_simp [h1.ne']
            ring
          rw [halg]
          positivity
        linarith
      · -- `R = ∅`, so `A = S` and `|S|^2 / α ≤ |S|^2 = |A|^2`
        rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hAS : A = S := by rw [← hAR_union, hR, Finset.union_empty]
        rw [← hAS]
        have hα1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
        calc ((A.card : ℝ) ^ 2) / (α : ℝ)
            ≤ (A.card : ℝ) ^ 2 := div_le_self (sq_nonneg _) hα1
          _ ≤ ∑ u ∈ A, (((A.filter (fun w => adj u w)).card : ℝ) + 1) := by
              rw [← hAS] at hsum_A; exact hsum_A
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp

/-! ### Theorem 1(1): Finite Shortening–Turán Spectral Inequality -/

/-- The ambient cube bounds the size of any code with positive minimum distance. -/
lemma A2_two_pow_upper (m d : ℕ) (hd : 1 ≤ d) :
    2 ^ m ∈ upperBounds { M : ℕ | ∃ C : Codebook m M,
      ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j) } := by
  rintro M ⟨C, hC⟩
  have hinj : Function.Injective C := by
    intro i j hij
    by_contra hne
    have hd_le := hC i j hne
    have h0 : hammingDist (C i) (C j) = 0 := by
      rw [hij]; unfold hammingDist; simp
    omega
  have hle := Fintype.card_le_of_injective C hinj
  simpa using hle

/-- The hard-distance code sizes are bounded when `d ≥ 1`. -/
lemma A2_set_bddAbove (m d : ℕ) (hd : 1 ≤ d) :
    BddAbove { M : ℕ | ∃ C : Codebook m M, ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j) } :=
  ⟨2 ^ m, A2_two_pow_upper m d hd⟩

/-- `1 ≤ A2 m d` for all `m, d` (a 1-element codebook vacuously has minimum distance `≥ d`). -/
lemma one_le_A2 (m d : ℕ) (hd : 1 ≤ d) : 1 ≤ A2 m d := by
  unfold A2
  apply le_csSup (A2_set_bddAbove m d hd)
  refine ⟨fun _ _ => false, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Number of ordered pairs `(j, l)` in `I` with `j < l` and `adj j l` equals
    `(1 / 2) * ∑ j ∈ I, deg_I(j)`. -/
lemma ordered_pairs_eq_half_deg_sum {M : ℕ} (I : Finset (Fin M))
    (adj : Fin M → Fin M → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    (2 : ℝ) * (((I ×ˢ I).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card : ℝ) =
      ∑ u ∈ I, ((I.filter (fun v => adj u v)).card : ℝ) := by
  have hnat : 2 * ((I ×ˢ I).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card =
      ∑ u ∈ I, (I.filter (fun v => adj u v)).card := by
    have h1 : ∑ u ∈ I, (I.filter (fun v => adj u v)).card =
        ((I ×ˢ I).filter (fun p => adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1; ext u
      rw [Finset.card_filter]
    rw [h1]
    have hpart : (I ×ˢ I).filter (fun p => adj p.1 p.2) =
        ((I ×ˢ I).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)) ∪
        ((I ×ˢ I).filter (fun p => p.2 < p.1 ∧ adj p.1 p.2)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨huv, hadj⟩
        have hne : u ≠ v := fun h => hirr u (h ▸ hadj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨huv, hlt, hadj⟩
        · exact Or.inr ⟨huv, hgt, hadj⟩
      · rintro (⟨huv, _, hadj⟩ | ⟨huv, _, hadj⟩) <;> exact ⟨huv, hadj⟩
    have hdisj : Disjoint
        ((I ×ˢ I).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2))
        ((I ×ˢ I).filter (fun p => p.2 < p.1 ∧ adj p.1 p.2)) := by
      rw [Finset.disjoint_filter]
      intro ⟨u, v⟩ _ h1 h2
      exact absurd (lt_trans h1.1 h2.1) (lt_irrefl u)
    have hcard_swap : ((I ×ˢ I).filter (fun p => p.2 < p.1 ∧ adj p.1 p.2)).card =
        ((I ×ˢ I).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro ⟨u, v⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.1, hsym u v h.2.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2.1, hsym u v h.2.2⟩, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_swap, two_mul]
  exact_mod_cast hnat

/-- **Theorem 1(1) (Finite Shortening–Turán Spectral Inequality, eq. (4))**:
    For any indexed binary codebook `C : Codebook n M` and `1 ≤ d ≤ m ≤ n`,
    `∑_{i < d} N_i * C(n - i, n - m) ≥ C(n, m) * (M² / (2^{n - m + 1} A₂(m, d)) - M / 2)`. -/
theorem shortening_turan_finite {n M d m : ℕ} (C : Codebook n M)
    (hd : 1 ≤ d) (hdm : d ≤ m) (hmn : m ≤ n) :
    (Nat.choose n m : ℝ) *
        ((M : ℝ) ^ 2 / ((2 : ℝ) ^ (n - m + 1) * (A2 m d : ℝ)) - (M : ℝ) / 2) ≤
      ∑ i ∈ Finset.range d, (pairCount C i : ℝ) * (Nat.choose (n - i) (n - m) : ℝ) := by
  have hA2_pos : (0 : ℝ) < (A2 m d : ℝ) := by exact_mod_cast (by have := one_le_A2 m d hd; omega : 0 < A2 m d)
  let adj : Fin M → Fin M → Prop := fun j l => j ≠ l ∧ hammingDist (C j) (C l) < d
  have hsym : ∀ j l, adj j l → adj l j := by
    intro j l ⟨hne, hlt⟩
    refine ⟨hne.symm, ?_⟩
    have heq : hammingDist (C l) (C j) = hammingDist (C j) (C l) := by
      unfold hammingDist
      congr 1; ext t; simp [ne_comm]
    rwa [heq]
  have hirr : ∀ j, ¬ adj j j := fun j h => h.1 rfl
  -- Step 1: For a fixed coordinate subset `T` of size `n - m`, prove the shortened bound
  have hT_bound : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
      (M : ℝ) ^ 2 / ((2 : ℝ) ^ (n - m + 1) * (A2 m d : ℝ)) - (M : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin M × Fin M)).filter
          (fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧
            ∀ t ∈ T, C p.1 t = C p.2 t)).card : ℝ) := by
    intro T hT
    have hTcard : T.card = n - m := (Finset.mem_powersetCard.mp hT).2
    -- Partition `Fin M` by pattern `u : T → Bool`
    let fiber : (T → Bool) → Finset (Fin M) :=
      fun u => Finset.univ.filter (fun j : Fin M => ∀ t : T, C j t.1 = u t)
    -- Every independent set in `fiber u` has size `≤ A2 m d`
    have hfiber_ind : ∀ (u : T → Bool) (I : Finset (Fin M)), I ⊆ fiber u →
        (∀ j ∈ I, ∀ l ∈ I, j ≠ l → ¬ adj j l) → I.card ≤ A2 m d := by
      intro u I hIfib hIind
      unfold A2
      apply le_csSup (A2_set_bddAbove m d hd)
      -- Bijection between `Tᶜ` and `Fin m`
      have hTc_card : Fintype.card { t : Fin n // t ∉ T } = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hTcard]
        omega
      let eTc : Fin m ≃ { t : Fin n // t ∉ T } := (Fintype.equivFinOfCardEq hTc_card).symm
      let eI : Fin I.card ≃ { j : Fin M // j ∈ I } := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
      let C' : Codebook m I.card := fun a b => C (eI a).1 (eTc b).1
      refine ⟨C', fun a b hab => ?_⟩
      have hne : (eI a).1 ≠ (eI b).1 := fun h => hab (eI.injective (Subtype.ext h))
      have hnotadj := hIind (eI a).1 (eI a).2 (eI b).1 (eI b).2 hne
      have hge_full : d ≤ hammingDist (C (eI a).1) (C (eI b).1) := by
        by_contra hlt
        push_neg at hlt
        exact hnotadj ⟨hne, hlt⟩
      -- Since `(eI a).1, (eI b).1 ∈ fiber u`, they agree on `T`, so full distance = projected distance
      have hagree : ∀ t ∈ T, C (eI a).1 t = C (eI b).1 t := by
        intro t ht
        have ha := (Finset.mem_filter.mp (hIfib (eI a).2)).2 ⟨t, ht⟩
        have hb := (Finset.mem_filter.mp (hIfib (eI b).2)).2 ⟨t, ht⟩
        rw [ha, hb]
      have hdist_eq : hammingDist (C' a) (C' b) = hammingDist (C (eI a).1) (C (eI b).1) := by
        unfold hammingDist
        apply Finset.card_bij (fun x _ => (eTc x).1)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h
          exact eTc.injective (Subtype.ext h)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have ht_not_T : t ∉ T := fun h => ht (hagree t h)
          refine ⟨eTc.symm ⟨t, ht_not_T⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, C']
            simpa using ht
          · simp
      rw [hdist_eq]
      exact hge_full
    -- Apply Turán's bound to each fiber `u`
    have hfiber_turan : ∀ u : T → Bool,
        ((fiber u).card : ℝ) ^ 2 / (2 * (A2 m d : ℝ)) - ((fiber u).card : ℝ) / 2 ≤
          ((((fiber u) ×ˢ (fiber u)).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card : ℝ) := by
      intro u
      have ht := turan_sum_deg_plus_one adj hsym hirr (fiber u).card (fiber u) (A2 m d)
        le_rfl (one_le_A2 m d hd) (hfiber_ind u)
      have hdeg := ordered_pairs_eq_half_deg_sum (fiber u) adj hsym hirr
      have hsum_split : ∑ j ∈ fiber u, ((((fiber u).filter (fun l => adj j l)).card : ℝ) + 1) =
          (∑ j ∈ fiber u, (((fiber u).filter (fun l => adj j l)).card : ℝ)) + ((fiber u).card : ℝ) := by
        rw [Finset.sum_add_distrib]; simp
      rw [hsum_split, ← hdeg] at ht
      have hdiv : ((fiber u).card : ℝ) ^ 2 / (2 * (A2 m d : ℝ)) =
          (((fiber u).card : ℝ) ^ 2 / (A2 m d : ℝ)) / 2 := by ring
      linarith
    -- Sum over `u : T → Bool`
    have hsum_turan := Finset.sum_le_sum (s := (Finset.univ : Finset (T → Bool)))
      (fun u _ => hfiber_turan u)
    -- Total fiber size = `M`
    have hsum_card : ∑ u : T → Bool, ((fiber u).card : ℝ) = (M : ℝ) := by
      have hnat : ∑ u : T → Bool, (fiber u).card = M := by
        have hpart : ∑ u : T → Bool, (fiber u).card =
            (Finset.univ.biUnion fiber).card := by
          rw [Finset.card_biUnion]
          intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          apply hne; ext t
          rw [← (Finset.mem_filter.mp hj₁).2 t, (Finset.mem_filter.mp hj₂).2 t]
        rw [hpart]
        have huniv : (Finset.univ : Finset (T → Bool)).biUnion fiber = Finset.univ := by
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter,
            iff_true]
          exact ⟨fun t => C j t.1, fun _ => rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    -- Cauchy–Schwarz: `M² ≤ 2^(n-m) * ∑_u |fiber u|²`
    have hcs : (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n - m) * ∑ u : T → Bool, ((fiber u).card : ℝ) ^ 2 := by
      have hcard_U : (Fintype.card (T → Bool) : ℝ) = (2 : ℝ) ^ (n - m) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hTcard]
        norm_cast
      rw [← hsum_card, ← hcard_U]
      have hsq_le : (∑ u : T → Bool, ((fiber u).card : ℝ)) ^ 2 ≤
          (Fintype.card (T → Bool) : ℝ) * ∑ u : T → Bool, ((fiber u).card : ℝ) ^ 2 := by
        have h0 : (0 : ℝ) ≤ ∑ u : T → Bool, ∑ v : T → Bool,
            (((fiber u).card : ℝ) - ((fiber v).card : ℝ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ u : T → Bool, ∑ v : T → Bool,
            (((fiber u).card : ℝ) - ((fiber v).card : ℝ)) ^ 2 =
            2 * ((Fintype.card (T → Bool) : ℝ) * ∑ u : T → Bool, ((fiber u).card : ℝ) ^ 2 -
              (∑ u : T → Bool, ((fiber u).card : ℝ)) ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
        linarith
      exact hsq_le
    -- Sum of fiber pair counts equals total agreeing pairs on `T`
    have hsum_pairs : ∑ u : T → Bool,
        ((((fiber u) ×ˢ (fiber u)).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card : ℝ) =
        (((Finset.univ : Finset (Fin M × Fin M)).filter
          (fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧
            ∀ t ∈ T, C p.1 t = C p.2 t)).card : ℝ) := by
      have hnat : ∑ u : T → Bool,
          (((fiber u) ×ˢ (fiber u)).filter (fun p => p.1 < p.2 ∧ adj p.1 p.2)).card =
          ((Finset.univ : Finset (Fin M × Fin M)).filter
            (fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧
              ∀ t ∈ T, C p.1 t = C p.2 t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨j, l⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_product, fiber, adj]
          constructor
          · rintro ⟨u, ⟨⟨hj, hl⟩, hlt, _, hdist⟩⟩
            exact ⟨hlt, hdist, fun t ht => by rw [hj ⟨t, ht⟩, hl ⟨t, ht⟩]⟩
          · rintro ⟨hlt, hdist, hagree⟩
            refine ⟨fun t => C j t.1, ⟨fun _ => rfl, fun t => (hagree t.1 t.2).symm⟩,
              hlt, ne_of_lt hlt, hdist⟩
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ⟨j, l⟩ h₁ h₂
          apply hne; ext t
          have hj₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).2 t
          have hj₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1).2 t
          rw [← hj₁, hj₂]
      exact_mod_cast hnat
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_card, hsum_pairs] at hsum_turan
    have hpow : (2 : ℝ) ^ (n - m + 1) = (2 : ℝ) ^ (n - m) * 2 := by rw [pow_succ]
    have hcs_div : (M : ℝ) ^ 2 / ((2 : ℝ) ^ (n - m + 1) * (A2 m d : ℝ)) ≤
        (∑ u : T → Bool, ((fiber u).card : ℝ) ^ 2) / (2 * (A2 m d : ℝ)) := by
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : (0 : ℝ) < 2 * (A2 m d : ℝ) := by positivity
      nlinarith [hcs]
    linarith
  -- Step 2: Sum over all `T ∈ powersetCard (n - m) univ` and double count
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)).powersetCard (n - m)) hT_bound
  have hcard_pow : ((Finset.univ : Finset (Fin n)).powersetCard (n - m)).card = Nat.choose n m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hmn]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_pow] at hsum_all
  -- Double counting RHS
  have hdouble : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
      (((Finset.univ : Finset (Fin M × Fin M)).filter
        (fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧
          ∀ t ∈ T, C p.1 t = C p.2 t)).card : ℝ) =
      ∑ i ∈ Finset.range d, (pairCount C i : ℝ) * (Nat.choose (n - i) (n - m) : ℝ) := by
    have hnat : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        ((Finset.univ : Finset (Fin M × Fin M)).filter
          (fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧
            ∀ t ∈ T, C p.1 t = C p.2 t)).card =
        ∑ i ∈ Finset.range d, pairCount C i * Nat.choose (n - i) (n - m) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ p : Fin M × Fin M,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            (if p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧ ∀ t ∈ T, C p.1 t = C p.2 t
              then 1 else 0) =
          if p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d then
            Nat.choose (n - hammingDist (C p.1) (C p.2)) (n - m)
          else 0 := by
        intro p
        split_ifs with hp
        · have hfilt : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
              (if p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d ∧ ∀ t ∈ T, C p.1 t = C p.2 t
                then 1 else 0) =
              (((Finset.univ : Finset (Fin n)).powersetCard (n - m)).filter
                (fun T => ∀ t ∈ T, C p.1 t = C p.2 t)).card := by
            rw [Finset.card_filter]
            congr 1; ext T; simp [hp.1, hp.2]
          rw [hfilt]
          let EqSet := (Finset.univ : Finset (Fin n)).filter (fun t => C p.1 t = C p.2 t)
          have hEqSet_card : EqSet.card = n - hammingDist (C p.1) (C p.2) := by
            unfold hammingDist
            have hdisj : Disjoint EqSet ((Finset.univ : Finset (Fin n)).filter (fun t => C p.1 t ≠ C p.2 t)) := by
              rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2 h1
            have hunion : EqSet ∪ ((Finset.univ : Finset (Fin n)).filter (fun t => C p.1 t ≠ C p.2 t)) = Finset.univ := by
              ext t; simp only [EqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact em (C p.1 t = C p.2 t)
            have hadd := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
            omega
          have hsub : ((Finset.univ : Finset (Fin n)).powersetCard (n - m)).filter
              (fun T => ∀ t ∈ T, C p.1 t = C p.2 t) = EqSet.powersetCard (n - m) := by
            ext T
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
              Finset.mem_univ, true_and, EqSet]
            exact ⟨fun ⟨⟨_, hc⟩, h⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨⟨fun _ _ => trivial, hc⟩, h⟩⟩
          rw [hsub, Finset.card_powersetCard, hEqSet_card]
        · apply Finset.sum_eq_zero
          intro T _
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          intro h; exact hp ⟨h.1, h.2.1⟩
      simp_rw [hinner]
      -- Group by `i = hammingDist (C p.1) (C p.2) ∈ Finset.range d`
      have hgroup : ∀ p : Fin M × Fin M,
          (if p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d then
            Nat.choose (n - hammingDist (C p.1) (C p.2)) (n - m) else 0) =
          ∑ i ∈ Finset.range d,
            if p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) = i then
              Nat.choose (n - i) (n - m) else 0 := by
        intro p
        by_cases hp : p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) < d
        · rw [if_pos hp, Finset.sum_eq_single (hammingDist (C p.1) (C p.2))]
          · simp [hp.1]
          · intro i _ hi; simp [hi.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hp.2) h
        · rw [if_neg hp]
          symm
          apply Finset.sum_eq_zero
          intro i hi
          rw [if_neg]
          rintro ⟨hlt, heq⟩
          exact hp ⟨hlt, heq ▸ Finset.mem_range.mp hi⟩
      simp_rw [hgroup]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      unfold pairCount
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  linarith

/-! ### Theorem 1(2): Maximizer `ξ_max(θ, δ, z)` of `φ_θ(ξ)` -/

/-- `φ_θ(ξ) = b ξ + (1 - ξ) h₂((1 - θ)/(1 - ξ))`. -/
def phiTheta (z θ ξ : ℝ) : ℝ :=
  bParam z * ξ + (1 - ξ) * h2 ((1 - θ) / (1 - ξ))

/-- Maximizer `ξ_max(θ, δ, z) = max(0, min(θ δ, (θ - z) / (1 - z)))` (eq. (6)). -/
def xiMax (θ δ z : ℝ) : ℝ :=
  max 0 (min (θ * δ) ((θ - z) / (1 - z)))

/-- Asymptotic shortening–Turán energy bound `Ψ(θ, δ)` (eq. (5)). -/
def Psi (z θ δ RUB_δ R : ℝ) : ℝ :=
  phiTheta z θ (xiMax θ δ z) - h2 θ + 1 - θ + θ * RUB_δ - R

lemma hasDerivAt_phiTheta {z θ ξ : ℝ} (hθ1 : θ < 1) (hξθ : ξ < θ) :
    HasDerivAt (phiTheta z θ) (bParam z + log2 ((θ - ξ) / (1 - ξ))) ξ := by
  have h1θ : 0 < 1 - θ := by linarith
  have h1ξ : 0 < 1 - ξ := by linarith
  have hθξ : 0 < θ - ξ := by linarith
  -- Rewrite `phiTheta z θ x = b*x - (1-θ)*log2(1-θ) - (θ-x)*log2(θ-x) + (1-x)*log2(1-x)` near `ξ`
  have heq : ∀ᶠ x in 𝓝 ξ, phiTheta z θ x =
      bParam z * x - (1 - θ) * log2 (1 - θ) - (θ - x) * log2 (θ - x) + (1 - x) * log2 (1 - x) := by
    filter_upwards [eventually_lt_nhds hξθ] with x hx
    have h1x : 0 < 1 - x := by linarith
    have hθx : 0 < θ - x := by linarith
    have h1u : 1 - (1 - θ) / (1 - x) = (θ - x) / (1 - x) := by
      field_simp [h1x.ne']; ring
    unfold phiTheta
    rw [h2_eq, h1u, log2_div h1θ.ne' h1x.ne', log2_div hθx.ne' h1x.ne']
    field_simp [h1x.ne']
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  -- Differentiate each term
  have hterm1 : HasDerivAt (fun x => bParam z * x - (1 - θ) * log2 (1 - θ)) (bParam z) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (bParam z)).sub_const ((1 - θ) * log2 (1 - θ))
  have hlog_sub : ∀ (a : ℝ) (ha : 0 < a - ξ),
      HasDerivAt (fun x => (a - x) * log2 (a - x)) (-log2 (a - ξ) - 1 / Real.log 2) ξ := by
    intro a ha
    have hlin : HasDerivAt (fun x => a - x) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub a
    have hlg : HasDerivAt (fun x => log2 (a - x)) (-1 / ((a - ξ) * Real.log 2)) ξ := by
      unfold log2
      have h1 : HasDerivAt (fun x => Real.log (a - x)) ((a - ξ)⁻¹ * -1) ξ :=
        (Real.hasDerivAt_log ha.ne').comp ξ hlin
      have h2 := h1.div_const (Real.log 2)
      convert h2 using 1
      field_simp [ha.ne', log2_pos_log2.ne']
    have hmul := hlin.mul hlg
    convert hmul using 1
    field_simp [ha.ne', log2_pos_log2.ne']
    ring
  have h2 := hlog_sub θ hθξ
  have h3 := hlog_sub 1 h1ξ
  have hcomb := (hterm1.sub h2).add h3
  convert hcomb using 1
  rw [log2_div hθξ.ne' h1ξ.ne']
  ring

/-- **Theorem 1(2), eq. (6)**: `ξ_max(θ, δ, z)` is the unique maximizer of `φ_θ(ξ)`
    on `[0, θ δ]` for all `0 < z < 1`, `0 < θ ≤ 1`, `0 < δ ≤ 1/2`. -/
theorem psi_maximizer {z θ δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    xiMax θ δ z ∈ Set.Icc 0 (θ * δ) ∧
    (∀ ξ ∈ Set.Icc 0 (θ * δ), phiTheta z θ ξ ≤ phiTheta z θ (xiMax θ δ z)) ∧
    (∀ ξ ∈ Set.Icc 0 (θ * δ), phiTheta z θ ξ = phiTheta z θ (xiMax θ δ z) → ξ = xiMax θ δ z) := by
  have hb : 0 < bParam z := bParam_pos hz0 hz1
  have hθδ_pos : 0 < θ * δ := mul_pos hθ0 hδ0
  have hθδ_lt_θ : θ * δ < θ := by nlinarith
  have hmem : xiMax θ δ z ∈ Set.Icc 0 (θ * δ) := by
    unfold xiMax
    exact ⟨le_max_left _ _, max_le hθδ_pos.le (min_le_left _ _)⟩
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · -- Case `θ = 1`: `phiTheta z 1 ξ = b * ξ`, strictly increasing, `xiMax 1 δ z = δ`
    have hxi_eq : xiMax 1 δ z = δ := by
      unfold xiMax
      have h1 : (1 - z) / (1 - z) = 1 := div_self (by linarith)
      rw [one_mul, h1, min_eq_left (by linarith), max_eq_right hδ0.le]
    have hphi_eq : ∀ ξ, phiTheta z 1 ξ = bParam z * ξ := by
      intro ξ; simp [phiTheta, h2_zero]
    refine ⟨hmem, fun ξ hξ => ?_, fun ξ hξ heq => ?_⟩
    · rw [hxi_eq, hphi_eq, hphi_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hb.le
    · rw [hxi_eq, hphi_eq, hphi_eq] at heq
      rw [hxi_eq]
      exact mul_left_cancel₀ hb.ne' heq
  · -- Case `0 < θ < 1`: `phiTheta'` is strictly positive for `ξ < ξ*` and strictly negative for `ξ > ξ*`
    set ξstar := (θ - z) / (1 - z)
    have h1z : 0 < 1 - z := by linarith
    have hderiv_sign : ∀ ξ ∈ Set.Icc 0 (θ * δ),
        (0 < bParam z + log2 ((θ - ξ) / (1 - ξ)) ↔ ξ < ξstar) ∧
        (bParam z + log2 ((θ - ξ) / (1 - ξ)) < 0 ↔ ξstar < ξ) := by
      intro ξ hξ
      have hξθ : ξ < θ := lt_of_le_of_lt hξ.2 hθδ_lt_θ
      have h1ξ : 0 < 1 - ξ := by linarith
      have hθξ : 0 < θ - ξ := by linarith
      constructor
      · constructor
        · intro hpos
          have hlog : log2 z < log2 ((θ - ξ) / (1 - ξ)) := by unfold bParam at hpos; linarith
          have hlt : z < (θ - ξ) / (1 - ξ) := by
            by_contra hge; push_neg at hge
            exact not_le.mpr hlog (log2_le_log2 (by positivity) hge)
          rw [lt_div_iff₀ h1ξ] at hlt
          rw [lt_div_iff₀ h1z]; linarith
        · intro hlt
          rw [lt_div_iff₀ h1z] at hlt
          have hdiv : z < (θ - ξ) / (1 - ξ) := by rw [lt_div_iff₀ h1ξ]; linarith
          have hlog := log2_lt_log2 hz0 hdiv
          unfold bParam; linarith
      · constructor
        · intro hneg
          have hlog : log2 ((θ - ξ) / (1 - ξ)) < log2 z := by unfold bParam at hneg; linarith
          have hlt : (θ - ξ) / (1 - ξ) < z := by
            by_contra hge; push_neg at hge
            exact not_le.mpr hlog (log2_le_log2 hz0 hge)
          rw [div_lt_iff₀ h1ξ] at hlt
          rw [div_lt_iff₀ h1z]; linarith
        · intro hlt
          rw [div_lt_iff₀ h1z] at hlt
          have hdiv : (θ - ξ) / (1 - ξ) < z := by rw [div_lt_iff₀ h1ξ]; linarith
          have hlog := log2_lt_log2 (by positivity) hdiv
          unfold bParam; linarith
    have hcont : ContinuousOn (phiTheta z θ) (Set.Icc 0 (θ * δ)) := by
      intro ξ hξ
      have hξθ : ξ < θ := lt_of_le_of_lt hξ.2 hθδ_lt_θ
      exact (hasDerivAt_phiTheta hθ_lt1 hξθ).continuousAt.continuousWithinAt
    -- Strictly increasing on `[0, xiMax]` and strictly decreasing on `[xiMax, θδ]`
    have hmono_left : StrictMonoOn (phiTheta z θ) (Set.Icc 0 (xiMax θ δ z)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (xiMax θ δ z))
      · exact hcont.mono (Set.Icc_subset_Icc_right hmem.2)
      · intro ξ hξ
        rw [interior_Icc] at hξ
        have hξ_mem : ξ ∈ Set.Icc 0 (θ * δ) := ⟨hξ.1.le, le_trans hξ.2.le hmem.2⟩
        have hξθ : ξ < θ := lt_of_le_of_lt hξ_mem.2 hθδ_lt_θ
        rw [(hasDerivAt_phiTheta hθ_lt1 hξθ).deriv]
        have hlt_star : ξ < ξstar := by
          have hpos : 0 < xiMax θ δ z := lt_trans hξ.1 hξ.2
          have hmin_pos : 0 < min (θ * δ) ξstar := by
            unfold xiMax at hpos
            rcases max_choice 0 (min (θ * δ) ξstar) with h | h <;> linarith
          have hxi_le_star : xiMax θ δ z ≤ ξstar := by
            unfold xiMax
            rw [max_eq_right hmin_pos.le]
            exact min_le_right _ _
          linarith [hξ.2]
        exact (hderiv_sign ξ hξ_mem).1.mpr hlt_star
    have hanti_right : StrictAntiOn (phiTheta z θ) (Set.Icc (xiMax θ δ z) (θ * δ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc (xiMax θ δ z) (θ * δ))
      · exact hcont.mono (Set.Icc_subset_Icc_left hmem.1)
      · intro ξ hξ
        rw [interior_Icc] at hξ
        have hξ_mem : ξ ∈ Set.Icc 0 (θ * δ) := ⟨le_trans hmem.1 hξ.1.le, hξ.2.le⟩
        have hξθ : ξ < θ := lt_of_le_of_lt hξ_mem.2 hθδ_lt_θ
        rw [(hasDerivAt_phiTheta hθ_lt1 hξθ).deriv]
        have hgt_star : ξstar < ξ := by
          rcases le_total ξstar (θ * δ) with hle | hge
          · have : ξstar ≤ xiMax θ δ z := by
              unfold xiMax; rw [min_eq_right hle]; exact le_max_right _ _
            linarith [hξ.1]
          · exfalso
            have h1 : xiMax θ δ z = θ * δ := by
              unfold xiMax; rw [min_eq_left hge, max_eq_right hθδ_pos.le]
            linarith [hξ.1, hξ.2]
        exact (hderiv_sign ξ hξ_mem).2.mpr hgt_star
    refine ⟨hmem, ?_, ?_⟩
    · intro ξ hξ
      rcases le_total ξ (xiMax θ δ z) with hle | hge
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hmono_left ⟨hξ.1, hle⟩ ⟨hmem.1, le_rfl⟩ hlt).le
      · rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact (hanti_right ⟨le_rfl, hmem.2⟩ ⟨hge, hξ.2⟩ hlt).le
    · intro ξ hξ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hmono_left ⟨hξ.1, hlt.le⟩ ⟨hmem.1, le_rfl⟩ hlt) heq
      · exact ne_of_gt (hanti_right ⟨le_rfl, hmem.2⟩ ⟨hgt.le, hξ.2⟩ hgt) heq.symm

/-! ### Corollary 1: Base-2 Entropy Chain Identity & GV-Losslessness -/

/-- **Corollary 1, eq. (7)**: Base-2 binary entropy chain identity. -/
theorem chain_identity_base2 {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    h2 θ + θ * h2 δ = h2 (θ * δ) + (1 - θ * δ) * h2 ((1 - θ) / (1 - θ * δ)) := by
  have hθδ : θ * δ < 1 := by nlinarith
  have ha : 0 < 1 - θ * δ := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hc : 1 - (1 - θ) / (1 - θ * δ) = θ * (1 - δ) / (1 - θ * δ) := by
    field_simp [ha.ne']; ring
  rw [h2_eq θ, h2_eq δ, h2_eq (θ * δ), h2_eq ((1 - θ) / (1 - θ * δ)), hc,
      log2_div h1θ.ne' ha.ne', log2_div (mul_pos hθ0 h1δ).ne' ha.ne',
      log2_mul hθ0.ne' h1δ.ne', log2_mul hθ0.ne' hδ0.ne']
  field_simp [ha.ne']
  ring

/-- **Corollary 1 (GV-losslessness formula)**: When `R_UB(δ) = 1 - h₂(δ)` and
    `θ δ ≤ (θ - z) / (1 - z)`, `Ψ(θ, δ) = G_z(θ δ) - R`. -/
theorem gv_lossless_psi {z θ δ R : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hle : θ * δ ≤ (θ - z) / (1 - z)) :
    Psi z θ δ (1 - h2 δ) R = Gz z (θ * δ) - R := by
  have hxi : xiMax θ δ z = θ * δ := by
    unfold xiMax
    rw [min_eq_left hle, max_eq_right (mul_pos hθ0 hδ0).le]
  unfold Psi phiTheta Gz
  rw [hxi]
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp [h2_zero, h2_one]; ring
  · have hc := chain_identity_base2 hθ0 hθ_lt1 hδ0 hδ1
    linarith

/-- **Corollary 1 (GV-losslessness optimization)**: Optimizing `Ψ(θ, δ)` over admissible
    `(θ, δ)` with `R_UB = 1 - h₂` recovers `G_z(max(q, δ_GV(R))) - R` arbitrarily closely
    for every `R ∈ (0, 1)`. -/
theorem gv_lossless_opt {z R dGV : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hR0 : 0 < R) (hR1 : R < 1)
    (hd0 : 0 < dGV) (hd1 : dGV < 1 / 2) (hd_spec : 1 - h2 dGV = R) :
    ∀ ε > 0, ∃ θ δ : ℝ,
      0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      1 - R < θ * h2 δ ∧
      Psi z θ δ (1 - h2 δ) R < Gz z (max (qParam z) dGV) - R + ε := by
  intro ε hε
  have hq0 : 0 < qParam z := qParam_pos hz0
  have hq_half : qParam z < 1 / 2 := qParam_lt_half hz0 hz1
  by_cases hle : qParam z ≤ dGV
  · -- Case `R ≤ R_x` (`dGV ≥ q`): take `θ = 1` and `δ ↓ dGV`
    rw [max_eq_right hle]
    have hcont : ContinuousAt (fun δ => Gz z δ) dGV :=
      ((continuous_const.mul continuous_id).add continuous_const |>.sub
        continuous_h2).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hη0, hη⟩ := hcont ε hε
    let δ := dGV + min (η / 2) ((1 / 2 - dGV) / 2)
    have hδ_gt : dGV < δ := by
      have : 0 < min (η / 2) ((1 / 2 - dGV) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hδ_le_half : δ ≤ 1 / 2 := by
      have : min (η / 2) ((1 / 2 - dGV) / 2) ≤ (1 / 2 - dGV) / 2 := min_le_right _ _
      linarith
    have hδ_dist : |δ - dGV| < η := by
      rw [abs_of_pos (by linarith)]
      have : min (η / 2) ((1 / 2 - dGV) / 2) ≤ η / 2 := min_le_left _ _
      linarith
    have hGz_close : |Gz z δ - Gz z dGV| < ε := hη hδ_dist
    have h1 : 1 - R < 1 * h2 δ := by
      rw [one_mul, ← hd_spec]
      have := h2_strictMonoOn ⟨hd0.le, hd1.le⟩ ⟨by linarith, hδ_le_half⟩ hδ_gt
      linarith
    have hxi_le : 1 * δ ≤ (1 - z) / (1 - z) := by
      rw [div_self (by linarith : 1 - z ≠ 0)]; linarith
    refine ⟨1, δ, zero_lt_one, le_rfl, by linarith, hδ_le_half, h1, ?_⟩
    rw [gv_lossless_psi hz0 hz1 zero_lt_one le_rfl (by linarith) (by linarith) hxi_le, one_mul]
    linarith [(abs_lt.mp hGz_close).2]
  · -- Case `R > R_x` (`dGV < q`): take `δ ↓ q` and `θ = q / δ ↑ 1`
    push_neg at hle
    rw [max_eq_left hle.le]
    have hq_gt : 1 - R < h2 (qParam z) := by
      rw [← hd_spec]
      have := h2_strictMonoOn ⟨hd0.le, hd1.le⟩ ⟨hq0.le, hq_half.le⟩ hle
      linarith
    -- Choose `δ ∈ (q, 1/2)` close enough to `q` so `θ = q / δ > max(2q, (1 - R) / h2(q))`
    have h2q_lt1 : 2 * qParam z < 1 := by linarith
    have hhq_pos : 0 < h2 (qParam z) := by
      have h0 := h2_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hq0.le, hq_half.le⟩ hq0
      rw [h2_zero] at h0; exact h0
    let c := max (2 * qParam z) ((1 - R) / h2 (qParam z))
    have hc_lt1 : c < 1 := max_lt h2q_lt1 ((div_lt_one hhq_pos).mpr hq_gt)
    have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    let δ := min ((qParam z + 1 / 2) / 2) ((qParam z + qParam z / c) / 2)
    have hq_lt_qc : qParam z < qParam z / c := (lt_div_iff₀ hc_pos).mpr (by nlinarith)
    have hδ_gt_q : qParam z < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_lt_qc : δ < qParam z / c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let θ := qParam z / δ
    have hθ0 : 0 < θ := div_pos hq0 (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr hδ_gt_q
    have hθ_gt_c : c < θ := by
      unfold θ
      rw [lt_div_iff₀ (by linarith)]
      rw [lt_div_iff₀ hc_pos] at hδ_lt_qc
      linarith
    have hθ_gt_2q : 2 * qParam z < θ := lt_of_le_of_lt (le_max_left _ _) hθ_gt_c
    have hθ_gt_rat : (1 - R) / h2 (qParam z) < θ := lt_of_le_of_lt (le_max_right _ _) hθ_gt_c
    have hθδ : θ * δ = qParam z := div_mul_cancel₀ _ (by linarith)
    have hadm : 1 - R < θ * h2 δ := by
      have hh2_le : h2 (qParam z) < h2 δ :=
        h2_strictMonoOn ⟨hq0.le, hq_half.le⟩ ⟨by linarith, hδ_lt_half.le⟩ hδ_gt_q
      have h1 : 1 - R < θ * h2 (qParam z) := (div_lt_iff₀ hhq_pos).mp hθ_gt_rat
      nlinarith
    have hxi_le : θ * δ ≤ (θ - z) / (1 - z) := by
      rw [hθδ, le_div_iff₀ (by linarith : 0 < 1 - z)]
      have h2qz : 2 * qParam z - z = qParam z * (1 - z) := by
        unfold qParam; field_simp [(by linarith : 1 + z ≠ 0)]; ring
      linarith
    refine ⟨θ, δ, hθ0, hθ1.le, by linarith, hδ_lt_half.le, hadm, ?_⟩
    rw [gv_lossless_psi hz0 hz1 hθ0 hθ1.le (by linarith) (by linarith) hxi_le, hθδ]
    linarith

/-- **Corollary 1, lower bound.** Every admissible shortening parameter pair has
GV-specialized value at least the unshortened conjectural exponent. -/
theorem gv_lossless_lower {z R dGV θ δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hd0 : 0 < dGV) (hd1 : dGV < 1 / 2) (hd_spec : 1 - h2 dGV = R)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hadm : 1 - R < θ * h2 δ) :
    Gz z (max (qParam z) dGV) - R ≤ Psi z θ δ (1 - h2 δ) R := by
  have hx0 : 0 < θ * δ := mul_pos hθ0 hδ0
  have hx1 : θ * δ ≤ 1 / 2 :=
    (mul_le_of_le_one_left hδ0.le hθ1).trans hδ1
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hscaled : θ * h2 δ ≤ h2 (θ * δ) := by
    have h := Real.strictConcave_binEntropy.concaveOn.2 hδ hzero hθ0.le
      (sub_nonneg.mpr hθ1) (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.binEntropy_zero] at h
    simpa [h2, mul_div_assoc] using div_le_div_of_nonneg_right h log2_pos_log2.le
  have hdx : dGV < θ * δ := by
    by_contra! hle
    have h := h2_strictMonoOn.monotoneOn ⟨hx0.le, hx1⟩ ⟨hd0.le, hd1.le⟩ hle
    linarith
  have hG : Gz z (max (qParam z) dGV) ≤ Gz z (θ * δ) := by
    rcases le_or_gt dGV (qParam z) with hle | hgt
    · rw [max_eq_left hle, Gz_at_q hz0]
      exact Gz_ge_aParam hz0 hz1 hx0.le hx1
    · rw [max_eq_right hgt.le]
      exact (Gz_strictMonoOn_right hz0 hz1).monotoneOn
        ⟨hgt.le, hd1.le⟩ ⟨hgt.le.trans hdx.le, hx1⟩ hdx.le
  have hendpoint : phiTheta z θ (θ * δ) - h2 θ + 1 - θ + θ * (1 - h2 δ) - R =
      Gz z (θ * δ) - R := by
    unfold phiTheta Gz
    rcases eq_or_lt_of_le hθ1 with rfl | hθlt
    · simp [h2_zero, h2_one] <;> ring
    · linarith [chain_identity_base2 hθ0 hθlt hδ0 (by linarith : δ < 1)]
  calc
    _ ≤ Gz z (θ * δ) - R := sub_le_sub_right hG R
    _ = _ := hendpoint.symm
    _ ≤ _ := by
      unfold Psi
      linarith only [(psi_maximizer hz0 hz1 hθ0 hθ1 hδ0 hδ1).2.1 (θ * δ) ⟨hx0.le, le_rfl⟩]

/-- **Corollary 1, exact optimization.** The admissible GV-specialized shortening values have
infimum equal to the conjectural exponent. The parameter dGV denotes the interior inverse
binary-entropy distance at rate R. -/
theorem gv_lossless_infimum {z R dGV : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hR0 : 0 < R) (hR1 : R < 1)
    (hd0 : 0 < dGV) (hd1 : dGV < 1 / 2) (hd_spec : 1 - h2 dGV = R) :
    sInf {v : ℝ | ∃ θ δ : ℝ,
      0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 - R < θ * h2 δ ∧
      v = Psi z θ δ (1 - h2 δ) R} = Gz z (max (qParam z) dGV) - R := by
  let values : Set ℝ := {v | ∃ θ δ : ℝ,
    0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 - R < θ * h2 δ ∧
    v = Psi z θ δ (1 - h2 δ) R}
  let target := Gz z (max (qParam z) dGV) - R
  change sInf values = target
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ values, v < target + ε := by
    obtain ⟨θ, δ, hθ0, hθ1, hδ0, hδ1, hadm, hlt⟩ :=
      gv_lossless_opt hz0 hz1 hR0 hR1 hd0 hd1 hd_spec ε hε
    exact ⟨_, ⟨θ, δ, hθ0, hθ1, hδ0, hδ1, hadm, rfl⟩, hlt⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · obtain ⟨v, hv, _⟩ := happrox 1 one_pos
    exact ⟨v, hv⟩
  · rintro v ⟨θ, δ, hθ0, hθ1, hδ0, hδ1, hadm, rfl⟩
    exact gv_lossless_lower hz0 hz1 hd0 hd1 hd_spec hθ0 hθ1 hδ0 hδ1 hadm
  · intro w hw
    obtain ⟨v, hv, hlt⟩ := happrox (w - target) (sub_pos.mpr hw)
    exact ⟨v, hv, by linarith⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
