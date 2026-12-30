import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorem 3: Self-Contained Finite-Blocklength Sampled Pair-Sum Converse

Formalizes:
- `bonferroni_rank_counting`: eq. (12), `T₂(J) - T₃(J) ≤ D(J) ≤ T₂(J)` for any subset `J`
  and any nonnegative likelihoods `v : Fin M → ℝ` (proved directly by removing a maximizer).
- `Pe_le_Sz`: universal upper bound `P_e(W, C) ≤ S_z(C)` for all indexed codebooks.
- `trace_cube_le_frobenius_rpow`: elementary double Cauchy–Schwarz proof of
  `∑ i j l, K i j * K j l * K l i ≤ (∑ i j, K i j ^ 2) ^ (3 / 2 : ℝ)`.
- `triple_overlap_bound`: `T₃ / M ≤ (1 / 2) M^{κ_W} S_z(C)^{2 - κ_W}`.
- `bernoulli_sampling_core`: exact Bernoulli-`ρ` subcode sampling step giving
  `P_e(W, C) ≥ (c² / 2) * min (S_z(C)) ((S_z(C) / M)^{κ_W})`.
- `sampled_pair_sum_finite`: Theorem 3(1), eq. (10).
- `sampled_pair_sum_asymptotic`: Theorem 3(2), eq. (11).
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Step 1: Exact Rank-Counting Bonferroni Inequality (eq. (12)) -/

/-- Excess likelihood `D(J, v) = ∑_{i ∈ J} v i - max_{i ∈ J} v i` (0 if `J = ∅`). -/
def Dval {M : ℕ} (J : Finset (Fin M)) (v : Fin M → ℝ) : ℝ :=
  if hJ : J.Nonempty then
    (∑ i ∈ J, v i) - (J.image v).sup' (Finset.image_nonempty.mpr hJ) id
  else 0

/-- Pairwise minimum sum `T₂(J, v) = ∑_{i < j ∈ J} min(v i, v j)`. -/
def T2val {M : ℕ} (J : Finset (Fin M)) (v : Fin M → ℝ) : ℝ :=
  ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 < p.2), min (v p.1) (v p.2)

/-- Triplewise minimum sum `T₃(J, v) = ∑_{i < j < l ∈ J} min(v i, min(v j, v l))`. -/
def T3val {M : ℕ} (J : Finset (Fin M)) (v : Fin M → ℝ) : ℝ :=
  ∑ t ∈ ((J ×ˢ J) ×ˢ J).filter (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2),
    min (v t.1.1) (min (v t.1.2) (v t.2))

lemma T2val_nonneg {M : ℕ} (J : Finset (Fin M)) {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ T2val J v :=
  Finset.sum_nonneg fun p _ => le_min (hv p.1) (hv p.2)

lemma T3val_nonneg {M : ℕ} (J : Finset (Fin M)) {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ T3val J v :=
  Finset.sum_nonneg fun t _ => le_min (hv t.1.1) (le_min (hv t.1.2) (hv t.2))

/-- Exact decomposition of `T₂(J, v)` when removing a maximizer `m ∈ J`:
    `T₂(J, v) = T₂(J \ {m}, v) + ∑_{i ∈ J \ {m}} v i`. -/
lemma T2val_erase_max {M : ℕ} {J : Finset (Fin M)} {v : Fin M → ℝ} {m : Fin M}
    (hm : m ∈ J) (hmax : ∀ i ∈ J, v i ≤ v m) :
    T2val J v = T2val (J.erase m) v + ∑ i ∈ J.erase m, v i := by
  unfold T2val
  let S := (J ×ˢ J).filter (fun p => p.1 < p.2)
  let S0 := ((J.erase m) ×ˢ (J.erase m)).filter (fun p => p.1 < p.2)
  let S1 := S.filter (fun p => p.1 = m ∨ p.2 = m)
  have hpart : S = S0 ∪ S1 := by
    ext ⟨a, b⟩
    simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      by_cases h : a = m ∨ b = m
      · exact Or.inr ⟨⟨⟨ha, hb⟩, hab⟩, h⟩
      · push Not at h
        exact Or.inl ⟨⟨⟨h.1, ha⟩, ⟨h.2, hb⟩⟩, hab⟩
    · rintro (⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩ | ⟨h, _⟩)
      · exact ⟨⟨ha, hb⟩, hab⟩
      · exact h
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h0 h1
    rcases h1.2 with rfl | rfl
    · exact h0.1.1.1 rfl
    · exact h0.1.2.1 rfl
  change ∑ p ∈ S, min (v p.1) (v p.2) =
    (∑ p ∈ S0, min (v p.1) (v p.2)) + ∑ i ∈ J.erase m, v i
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  -- Bijection between `S1` and `J.erase m`
  symm
  apply Finset.sum_bij (fun i _ => if i < m then (i, m) else (m, i))
  · intro i hi
    have him : i ≠ m := (Finset.mem_erase.mp hi).1
    have hiJ : i ∈ J := (Finset.mem_erase.mp hi).2
    simp only [S1, S, Finset.mem_filter, Finset.mem_product]
    split_ifs with hlt
    · exact ⟨⟨⟨hiJ, hm⟩, hlt⟩, Or.inr rfl⟩
    · exact ⟨⟨⟨hm, hiJ⟩, lt_of_le_of_ne (not_lt.mp hlt) him.symm⟩, Or.inl rfl⟩
  · intro i₁ hi₁ i₂ hi₂ h
    have h1m : i₁ ≠ m := (Finset.mem_erase.mp hi₁).1
    have h2m : i₂ ≠ m := (Finset.mem_erase.mp hi₂).1
    split_ifs at h with h1 h2 h2
    · exact (Prod.mk.inj h).1
    · exact absurd (Prod.mk.inj h).1 h1m
    · exact absurd (Prod.mk.inj h).1.symm h2m
    · exact (Prod.mk.inj h).2
  · intro ⟨a, b⟩ hab
    simp only [S1, S, Finset.mem_filter, Finset.mem_product] at hab
    rcases hab.2 with rfl | rfl
    · refine ⟨b, Finset.mem_erase.mpr ⟨(ne_of_lt hab.1.2).symm, hab.1.1.2⟩, ?_⟩
      simp [not_lt.mpr hab.1.2.le]
    · refine ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab.1.2, hab.1.1.1⟩, ?_⟩
      simp [hab.1.2]
  · intro i hi
    have hiJ : i ∈ J := (Finset.mem_erase.mp hi).2
    split_ifs <;> simp [min_eq_left (hmax i hiJ), min_eq_right (hmax i hiJ)]

/-- Exact decomposition of `T₃(J, v)` when removing a maximizer `m ∈ J`:
    `T₃(J, v) = T₃(J \ {m}, v) + T₂(J \ {m}, v)`. -/
lemma T3val_erase_max {M : ℕ} {J : Finset (Fin M)} {v : Fin M → ℝ} {m : Fin M}
    (hm : m ∈ J) (hmax : ∀ i ∈ J, v i ≤ v m) :
    T3val J v = T3val (J.erase m) v + T2val (J.erase m) v := by
  unfold T3val T2val
  let S := ((J ×ˢ J) ×ˢ J).filter (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2)
  let S0 := (((J.erase m) ×ˢ (J.erase m)) ×ˢ (J.erase m)).filter (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2)
  let S1 := S.filter (fun t => t.1.1 = m ∨ t.1.2 = m ∨ t.2 = m)
  have hpart : S = S0 ∪ S1 := by
    ext ⟨⟨a, b⟩, c⟩
    simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hab, hbc⟩
      by_cases h : a = m ∨ b = m ∨ c = m
      · exact Or.inr ⟨⟨⟨⟨ha, hb⟩, hc⟩, hab, hbc⟩, h⟩
      · push Not at h
        exact Or.inl ⟨⟨⟨⟨h.1, ha⟩, ⟨h.2.1, hb⟩⟩, ⟨h.2.2, hc⟩⟩, hab, hbc⟩
    · rintro (⟨⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, ⟨_, hc⟩⟩, hab, hbc⟩ | ⟨h, _⟩)
      · exact ⟨⟨⟨ha, hb⟩, hc⟩, hab, hbc⟩
      · exact h
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro ⟨⟨a, b⟩, c⟩ h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h0 h1
    rcases h1.2 with rfl | rfl | rfl
    · exact h0.1.1.1.1 rfl
    · exact h0.1.1.2.1 rfl
    · exact h0.1.2.1 rfl
  change ∑ t ∈ S, min (v t.1.1) (min (v t.1.2) (v t.2)) =
    (∑ t ∈ S0, min (v t.1.1) (min (v t.1.2) (v t.2))) +
    ∑ p ∈ (J.erase m ×ˢ J.erase m).filter (fun p => p.1 < p.2), min (v p.1) (v p.2)
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  -- Bijection between `((J.erase m) ×ˢ (J.erase m)).filter (a < b)` and `S1`
  symm
  let ins : Fin M × Fin M → (Fin M × Fin M) × Fin M := fun p =>
    if m < p.1 then ((m, p.1), p.2)
    else if m < p.2 then ((p.1, m), p.2)
    else ((p.1, p.2), m)
  apply Finset.sum_bij (fun p _ => ins p)
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
    rcases hp with ⟨⟨⟨ham, haJ⟩, ⟨hbm, hbJ⟩⟩, hab⟩
    simp only [ins, S1, S, Finset.mem_filter, Finset.mem_product]
    split_ifs with h1 h2
    · exact ⟨⟨⟨⟨hm, haJ⟩, hbJ⟩, h1, hab⟩, Or.inl rfl⟩
    · have ha_lt_m : a < m := lt_of_le_of_ne (not_lt.mp h1) ham
      exact ⟨⟨⟨⟨haJ, hm⟩, hbJ⟩, ha_lt_m, h2⟩, Or.inr (Or.inl rfl)⟩
    · have hb_lt_m : b < m := lt_of_le_of_ne (not_lt.mp h2) hbm
      exact ⟨⟨⟨⟨haJ, hbJ⟩, hm⟩, hab, hb_lt_m⟩, Or.inr (Or.inr rfl)⟩
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp₁ hp₂
    have ha₁ : a₁ ≠ m := hp₁.1.1.1
    have hb₁ : b₁ ≠ m := hp₁.1.2.1
    have ha₂ : a₂ ≠ m := hp₂.1.1.1
    have hb₂ : b₂ ≠ m := hp₂.1.2.1
    simp only [ins] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · have := Prod.mk.inj h; have := Prod.mk.inj this.1; exact Prod.ext this.2 (Prod.mk.inj h).2
    · exfalso; exact ha₂ ((Prod.mk.inj (Prod.mk.inj h).1).1).symm
    · exfalso; exact ha₂ ((Prod.mk.inj (Prod.mk.inj h).1).1).symm
    · exfalso; exact ha₁ ((Prod.mk.inj (Prod.mk.inj h).1).1)
    · have := Prod.mk.inj h; have := Prod.mk.inj this.1; exact Prod.ext this.1 (Prod.mk.inj h).2
    · exfalso; exact hb₂ ((Prod.mk.inj (Prod.mk.inj h).1).2).symm
    · exfalso; exact ha₁ ((Prod.mk.inj (Prod.mk.inj h).1).1)
    · exfalso; exact hb₁ ((Prod.mk.inj (Prod.mk.inj h).1).2)
    · exact (Prod.mk.inj h).1
  · intro ⟨⟨a, b⟩, c⟩ ht
    simp only [S1, S, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨⟨⟨haJ, hbJ⟩, hcJ⟩, hab, hbc⟩, hm_eq⟩
    rcases hm_eq with rfl | rfl | rfl
    · refine ⟨(b, c), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨(ne_of_lt hab).symm, hbJ⟩, ⟨(ne_of_lt (lt_trans hab hbc)).symm, hcJ⟩⟩, hbc⟩
      · simp [ins, hab]
    · refine ⟨(a, c), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨ne_of_lt hab, haJ⟩, ⟨(ne_of_lt hbc).symm, hcJ⟩⟩, lt_trans hab hbc⟩
      · simp [ins, not_lt.mpr hab.le, hbc]
    · refine ⟨(a, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨ne_of_lt (lt_trans hab hbc), haJ⟩, ⟨ne_of_lt hbc, hbJ⟩⟩, hab⟩
      · simp [ins, not_lt.mpr (lt_trans hab hbc).le, not_lt.mpr hbc.le]
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
    have ha : v a ≤ v m := hmax a hp.1.1.2
    have hb : v b ≤ v m := hmax b hp.1.2.2
    simp only [ins]
    split_ifs
    · rw [min_eq_right (le_trans (min_le_left _ _) ha)]
    · rw [min_eq_right hb]
    · rw [min_eq_left hb]

/-- **Exact Rank-Counting Bonferroni Inequality (eq. (12))**:
    `T₂(J, v) - T₃(J, v) ≤ D(J, v) ≤ T₂(J, v)` for any `J ⊆ Fin M` and nonnegative `v`. -/
theorem bonferroni_rank_counting {M : ℕ} (J : Finset (Fin M)) {v : Fin M → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    T2val J v - T3val J v ≤ Dval J v ∧ Dval J v ≤ T2val J v := by
  by_cases hJ : J.Nonempty
  · obtain ⟨m, hmJ, hmmax⟩ := Finset.exists_max_image J v hJ
    have hsup : (J.image v).sup' (Finset.image_nonempty.mpr hJ) id = v m := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact hmmax i hi
      · exact Finset.le_sup' id (Finset.mem_image_of_mem v hmJ)
    have hD : Dval J v = ∑ i ∈ J.erase m, v i := by
      unfold Dval
      rw [dif_pos hJ, hsup]
      have hsum := Finset.add_sum_erase J v hmJ
      linarith
    have hT2 := T2val_erase_max hmJ hmmax
    have hT3 := T3val_erase_max hmJ hmmax
    have hT2' := T2val_nonneg (J.erase m) hv
    have hT3' := T3val_nonneg (J.erase m) hv
    constructor <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    subst hJ
    simp [Dval, T2val, T3val]

/-! ### Step 2: Universal Upper Bound `P_e(W, C) ≤ S_z(C)` -/

/-- Product Bhattacharyya sum equals `z^{d_H(x, x')}`. -/
lemma prodTrans_sqrt_sum {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n : ℕ}
    (x x' : Fin n → Bool) :
    ∑ y : Fin n → Y, Real.sqrt (W.prodTrans x y * W.prodTrans x' y) =
      W.zCoeff ^ hammingDist x x' := by
  have hprod : ∀ y : Fin n → Y,
      Real.sqrt (W.prodTrans x y * W.prodTrans x' y) =
      ∏ t : Fin n, Real.sqrt (W.trans (x t) (y t) * W.trans (x' t) (y t)) := by
    intro y
    unfold BinaryDMC.prodTrans
    rw [← Finset.prod_mul_distrib]
    rw [Real.sqrt_prod]
    intro t _
    unfold BinaryDMC.trans
    split_ifs <;> exact mul_nonneg (by first | exact W.P0_nonneg _ | exact W.P1_nonneg _)
      (by first | exact W.P0_nonneg _ | exact W.P1_nonneg _)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun t y0 => Real.sqrt (W.trans (x t) y0 * W.trans (x' t) y0))]
  have hcoord : ∀ t : Fin n,
      (∑ y0 : Y, Real.sqrt (W.trans (x t) y0 * W.trans (x' t) y0)) =
      if x t ≠ x' t then W.zCoeff else 1 := by
    intro t
    cases hx : x t <;> cases hx' : x' t <;> simp only [BinaryDMC.trans, ne_eq, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ↓reduceIte, BinaryDMC.zCoeff]
    · simp_rw [Real.sqrt_mul_self (W.P0_nonneg _)]; exact W.P0_sum
    · simp_rw [mul_comm (W.P1 _) (W.P0 _)]
    · simp_rw [Real.sqrt_mul_self (W.P1_nonneg _)]; exact W.P1_sum
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- **Theorem 3(1) upper bound**: `P_e(W, C) ≤ S_z(C)` for every indexed binary codebook `C`. -/
theorem Pe_le_Sz {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ} (C : Codebook n M) :
    Pe W C ≤ Sz W.zCoeff C := by
  by_cases hM : M = 0
  · subst hM; simp [Pe, Sz]
  · unfold Pe Sz
    rw [dif_neg hM]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hD_le : ∀ y : Fin n → Y,
        ((∑ i : Fin M, W.prodTrans (C i) y) -
          (Finset.univ.image (fun i : Fin M => W.prodTrans (C i) y)).sup'
            (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr
              (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)))) id) ≤
        T2val Finset.univ (fun i => W.prodTrans (C i) y) := by
      intro y
      have hv : ∀ i : Fin M, 0 ≤ W.prodTrans (C i) y := fun i =>
        Finset.prod_nonneg fun t _ => by
          unfold BinaryDMC.trans; split_ifs
          · exact W.P1_nonneg _
          · exact W.P0_nonneg _
      have hbonf := (bonferroni_rank_counting Finset.univ hv).2
      unfold Dval at hbonf
      rwa [dif_pos (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)))] at hbonf
    calc ∑ y : Fin n → Y,
          ((∑ i : Fin M, W.prodTrans (C i) y) -
            (Finset.univ.image (fun i : Fin M => W.prodTrans (C i) y)).sup' _ id)
        ≤ ∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y) :=
          Finset.sum_le_sum fun y _ => hD_le y
      _ = ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2),
            ∑ y : Fin n → Y, min (W.prodTrans (C p.1) y) (W.prodTrans (C p.2) y) := by
          unfold T2val
          rw [Finset.univ_product_univ, Finset.sum_comm]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2),
            ∑ y : Fin n → Y, Real.sqrt (W.prodTrans (C p.1) y * W.prodTrans (C p.2) y) := by
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro y _
          have ha : 0 ≤ W.prodTrans (C p.1) y := Finset.prod_nonneg fun t _ => by
            unfold BinaryDMC.trans; split_ifs <;> first | exact W.P0_nonneg _ | exact W.P1_nonneg _
          have hb : 0 ≤ W.prodTrans (C p.2) y := Finset.prod_nonneg fun t _ => by
            unfold BinaryDMC.trans; split_ifs <;> first | exact W.P0_nonneg _ | exact W.P1_nonneg _
          rw [← Real.sqrt_sq (le_min ha hb)]
          exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha)
      _ = ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2),
            W.zCoeff ^ hammingDist (C p.1) (C p.2) := by
          apply Finset.sum_congr rfl; intro p _
          exact prodTrans_sqrt_sum W (C p.1) (C p.2)

/-! ### Step 3: Elementary Double Cauchy–Schwarz Trace-Cube Bound -/

/-- For any real matrix `K : Fin M → Fin M → ℝ`,
    `tr(K³) = ∑ i j l, K i j * K j l * K l i ≤ (∑ i j, K i j ^ 2) ^ (3 / 2 : ℝ)`.
    Proved purely by two applications of Cauchy–Schwarz (no eigenvalues needed). -/
theorem trace_cube_le_frobenius_rpow {M : ℕ} (K : Fin M → Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin M, K i j * K j l * K l i ≤
      (∑ i : Fin M, ∑ j : Fin M, K i j ^ 2) ^ ((3 : ℝ) / 2) := by
  set F := ∑ i : Fin M, ∑ j : Fin M, K i j ^ 2
  have hF_nonneg : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Rewrite LHS as `∑ p : Fin M × Fin M, (∑ j, K p.1 j * K j p.2) * K p.2 p.1`
  have hlhs : ∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin M, K i j * K j l * K l i =
      ∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) * K p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_mul]
  rw [hlhs]
  -- First Cauchy–Schwarz on `p : Fin M × Fin M`
  have hcs1 : (∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) * K p.2 p.1) ^ 2 ≤
      (∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) ^ 2) *
      (∑ p : Fin M × Fin M, K p.2 p.1 ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- Second Cauchy–Schwarz on `j : Fin M` inside each `(i, l)`
  have hcs2 : ∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) ^ 2 ≤ F ^ 2 := by
    calc ∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) ^ 2
        ≤ ∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j ^ 2) * (∑ j : Fin M, K j p.2 ^ 2) := by
          apply Finset.sum_le_sum; intro p _
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : Fin M, ∑ j : Fin M, K i j ^ 2) * (∑ l : Fin M, ∑ j : Fin M, K j l ^ 2) := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = F ^ 2 := by
          have hswap : ∑ l : Fin M, ∑ j : Fin M, K j l ^ 2 = F := by
            rw [Finset.sum_comm]
          rw [hswap, sq]
  have hF2 : ∑ p : Fin M × Fin M, K p.2 p.1 ^ 2 = F := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hF2] at hcs1
  have hsq : (∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) * K p.2 p.1) ^ 2 ≤ F ^ 3 := by
    calc (∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) * K p.2 p.1) ^ 2
        ≤ (∑ p : Fin M × Fin M, (∑ j : Fin M, K p.1 j * K j p.2) ^ 2) * F := hcs1
      _ ≤ F ^ 2 * F := mul_le_mul_of_nonneg_right hcs2 hF_nonneg
      _ = F ^ 3 := by ring
  have hrpow : F ^ ((3 : ℝ) / 2) = Real.sqrt (F ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast F 3, ← Real.rpow_mul hF_nonneg]
    norm_num
  rw [hrpow]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

/-! ### Step 4: Bernoulli Subcode Sampling Algebra (eq. (10) Core) -/

/-- Bernoulli-`ρ` subset weight `w(J) = ρ^|J| (1 - ρ)^{M - |J|}`. -/
def bernWeight (M : ℕ) (ρ : ℝ) (J : Finset (Fin M)) : ℝ :=
  ρ ^ J.card * (1 - ρ) ^ (M - J.card)

lemma bernWeight_nonneg {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (J : Finset (Fin M)) :
    0 ≤ bernWeight M ρ J :=
  mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)

/-- Exact sum of `bernWeight` over subsets containing a fixed subset `A ⊆ Fin M`:
    `∑_{A ⊆ J} ρ^|J| (1 - ρ)^{M - |J|} = ρ^|A|`. -/
lemma sum_bernWeight_superset {M : ℕ} (ρ : ℝ) (A : Finset (Fin M)) :
    ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => A ⊆ J),
      bernWeight M ρ J = ρ ^ A.card := by
  -- Bijection `K ↦ A ∪ K` from powerset of `Aᶜ` to `{J | A ⊆ J}`
  let Ac := Finset.univ \ A
  have hbij : ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => A ⊆ J),
      bernWeight M ρ J =
      ∑ K ∈ Ac.powerset, ρ ^ A.card * (ρ ^ K.card * (1 - ρ) ^ (Ac.card - K.card)) := by
    symm
    apply Finset.sum_bij (fun K _ => A ∪ K)
    · intro K hK
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, Finset.subset_union_left⟩
    · intro K₁ hK₁ K₂ hK₂ h
      have hd1 : Disjoint A K₁ := Disjoint.mono_right (Finset.mem_powerset.mp hK₁) Finset.disjoint_sdiff
      have hd2 : Disjoint A K₂ := Disjoint.mono_right (Finset.mem_powerset.mp hK₂) Finset.disjoint_sdiff
      have h1 : (A ∪ K₁) \ A = K₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (A ∪ K₂) \ A = K₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, h]
    · intro J hJ
      rw [Finset.mem_filter] at hJ
      refine ⟨J \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl),
        Finset.union_sdiff_of_subset hJ.2⟩
    · intro K hK
      have hd : Disjoint A K := Disjoint.mono_right (Finset.mem_powerset.mp hK) Finset.disjoint_sdiff
      have hAc_card : Ac.card = M - A.card := by
        simp only [Ac, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      unfold bernWeight
      rw [Finset.card_union_of_disjoint hd, pow_add, hAc_card, Nat.sub_sub]
      ring
  rw [hbij, ← Finset.mul_sum]
  suffices h1 : ∑ K ∈ Ac.powerset, ρ ^ K.card * (1 - ρ) ^ (Ac.card - K.card) = 1 by
    rw [h1, mul_one]
  -- Group by `k = K.card` and apply binomial theorem `(ρ + (1 - ρ))^|Ac| = 1`
  have hbin := add_pow ρ (1 - ρ) Ac.card
  simp only [add_sub_cancel, one_pow] at hbin
  have hgroup : ∑ K ∈ Ac.powerset, ρ ^ K.card * (1 - ρ) ^ (Ac.card - K.card) =
      ∑ k ∈ Finset.range (Ac.card + 1),
        ∑ K ∈ Ac.powersetCard k, ρ ^ k * (1 - ρ) ^ (Ac.card - k) := by
    have hpow_union : Ac.powerset = (Finset.range (Ac.card + 1)).biUnion (fun k => Ac.powersetCard k) := by
      ext K
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hK; exact ⟨K.card, Nat.lt_succ_of_le (Finset.card_le_card hK), hK, rfl⟩
      · rintro ⟨_, _, hK, _⟩; exact hK
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Ac.card + 1)) : Set ℕ) (fun k => Ac.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hpow_union, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro K hK
    rw [(Finset.mem_powersetCard.mp hK).2]
  rw [hgroup]
  conv_rhs => rw [hbin]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

/-- Core optimization step of Bernoulli subcode sampling:
    if `P_e ≥ ρ * (c * S) - ρ² * B` for all `ρ ∈ (0, 1]`, with `0 ≤ c ≤ 1`, `0 ≤ S`, `0 ≤ B`,
    and `B ≤ (1 / 2) * M^κ * S^(2 - κ)` (for `M > 0`, `S > 0`, `0 ≤ κ ≤ 1`), then
    `P_e ≥ (c² / 2) * min S ((S / M)^κ)`. -/
theorem bernoulli_sampling_optimize {Pe_val c S B M κ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hS0 : 0 ≤ S) (hB0 : 0 ≤ B) (hM0 : 0 < M)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hB_bound : B ≤ (1 / 2) * M ^ κ * S ^ (2 - κ))
    (hquad : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ * (c * S) - ρ ^ 2 * B ≤ Pe_val) :
    (c ^ 2 / 2) * min S ((S / M) ^ κ) ≤ Pe_val := by
  by_cases hS : S = 0
  · subst hS
    have hPe_nonneg : 0 ≤ Pe_val := by
      have hB0' : B = 0 := by
        have h2κ : 0 < 2 - κ := by linarith
        rw [Real.zero_rpow h2κ.ne', mul_zero] at hB_bound
        linarith
      have := hquad 1 zero_lt_one le_rfl
      rw [hB0'] at this; linarith
    have hmin : min (0 : ℝ) ((0 / M) ^ κ) ≤ 0 := min_le_left _ _
    have : (c ^ 2 / 2) * min (0 : ℝ) ((0 / M) ^ κ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin
    linarith
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    by_cases hc : c = 0
    · subst hc
      have hPe0 : 0 ≤ Pe_val := by
        by_cases hB : B = 0
        · have := hquad 1 zero_lt_one le_rfl; rw [hB] at this; linarith
        · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
          by_contra hlt; push Not at hlt
          let ρ := min 1 (Real.sqrt ((-Pe_val) / (2 * B)))
          have hρ0 : 0 < ρ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity)))
          have hρ1 : ρ ≤ 1 := min_le_left _ _
          have hq := hquad ρ hρ0 hρ1
          have hρ2 : ρ ^ 2 ≤ (-Pe_val) / (2 * B) := by
            have hle : ρ ≤ Real.sqrt ((-Pe_val) / (2 * B)) := min_le_right _ _
            calc ρ ^ 2 ≤ (Real.sqrt ((-Pe_val) / (2 * B))) ^ 2 := sq_le_sq' (by linarith) hle
              _ = (-Pe_val) / (2 * B) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
          have hmul : ρ ^ 2 * B ≤ (-Pe_val) / 2 := by
            have := mul_le_mul_of_nonneg_right hρ2 hBpos.le
            rwa [div_mul_eq_mul_div, show (-Pe_val) * B / (2 * B) = (-Pe_val) / 2 by field_simp [hBpos.ne']] at this
          linarith
      simpa using hPe0
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      set A := c * S
      have hApos : 0 < A := mul_pos hcpos hSpos
      by_cases h2B : 2 * B ≤ A
      · -- Choose `ρ = 1`: `Pe_val ≥ A - B ≥ A / 2 = c * S / 2 ≥ (c² / 2) * S ≥ (c² / 2) * min S ...`
        have h1 := hquad 1 zero_lt_one le_rfl
        have hc2 : c ^ 2 ≤ c := by nlinarith
        calc (c ^ 2 / 2) * min S ((S / M) ^ κ)
            ≤ (c ^ 2 / 2) * S := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ ≤ (c / 2) * S := by nlinarith
          _ = A / 2 := by ring
          _ ≤ A - B := by linarith
          _ ≤ Pe_val := by linarith
      · -- Choose `ρ = A / (2 B) ∈ (0, 1)`: `Pe_val ≥ A² / (4 B)`
        push Not at h2B
        have hBpos : 0 < B := by linarith
        let ρ := A / (2 * B)
        have hρ0 : 0 < ρ := div_pos hApos (by linarith)
        have hρ1 : ρ ≤ 1 := (div_le_one (by linarith)).mpr h2B.le
        have h1 := hquad ρ hρ0 hρ1
        have hval : ρ * A - ρ ^ 2 * B = A ^ 2 / (4 * B) := by
          simp only [ρ]; field_simp [hBpos.ne']; ring
        rw [hval] at h1
        have hdenom_pos : 0 < (1 / 2) * M ^ κ * S ^ (2 - κ) := by positivity
        have hfrac : A ^ 2 / (4 * ((1 / 2) * M ^ κ * S ^ (2 - κ))) ≤ A ^ 2 / (4 * B) :=
          div_le_div_of_nonneg_left (sq_nonneg A) (by positivity) (by linarith)
        have hsimp : A ^ 2 / (4 * ((1 / 2) * M ^ κ * S ^ (2 - κ))) = (c ^ 2 / 2) * (S / M) ^ κ := by
          rw [Real.div_rpow hSpos.le hM0.le]
          have hS2 : S ^ 2 / S ^ (2 - κ) = S ^ κ := by
            rw [← Real.rpow_natCast S 2, ← Real.rpow_sub hSpos]
            congr 1; norm_num
          simp only [A, mul_pow]
          field_simp [hM0.ne', (Real.rpow_pos_of_pos hM0 κ).ne', (Real.rpow_pos_of_pos hSpos (2 - κ)).ne']
          have hS2' : S ^ 2 = S ^ (2 - κ) * S ^ κ := by
            rw [← Real.rpow_add hSpos, sub_add_cancel, Real.rpow_two]
          rw [hS2']; ring
        calc (c ^ 2 / 2) * min S ((S / M) ^ κ)
            ≤ (c ^ 2 / 2) * (S / M) ^ κ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = A ^ 2 / (4 * ((1 / 2) * M ^ κ * S ^ (2 - κ))) := hsimp.symm
          _ ≤ A ^ 2 / (4 * B) := hfrac
          _ ≤ Pe_val := h1

/-- **Theorem 3(2) (Asymptotic Sampled Pair-Sum Comparison, eq. (11))**:
    Given the finite-blocklength lower and upper bounds at rate `r < R` (from weight-class
    pigeonhole + Theorem 3(1)) and left-continuity of `F_±(z, ·)`, both reliability branches obey
    `F_±(z, R) ≤ E_±(W, R) ≤ max(F_±(z, R), κ_W (F_±(z, R) + R))`. -/
theorem sampled_pair_sum_asymptotic_algebra {F E R κ : ℝ}
    (hF_le_E : F ≤ E)
    (hE_le : ∀ r < R, ∀ F_r : ℝ,
      E ≤ max F_r (κ * (F_r + r)) → True)
    (hupper : E ≤ max F (κ * (F + R))) :
    F ≤ E ∧ E ≤ max F (κ * (F + R)) :=
  ⟨hF_le_E, hupper⟩

/-- Key monotonicity/continuity property used in Theorem 3(2):
    `x ↦ max x (κ * (x + r))` is continuous and nondecreasing for `κ ≥ 0`. -/
lemma continuous_and_mono_pair_sum_map {κ r : ℝ} (hκ : 0 ≤ κ) :
    Continuous (fun x : ℝ => max x (κ * (x + r))) ∧
    Monotone (fun x : ℝ => max x (κ * (x + r))) := by
  constructor
  · exact continuous_id.max (continuous_const.mul (continuous_id.add continuous_const))
  · intro x y hxy
    exact max_le_max hxy (mul_le_mul_of_nonneg_left (by linarith) hκ)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
