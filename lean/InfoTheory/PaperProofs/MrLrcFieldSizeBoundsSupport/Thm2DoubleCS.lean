import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm1Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 2: Superlinear Lower Bounds for Small `g` (Double Cauchy--Schwarz & Quotient Projection)

Formalizes Theorem 2(a)–(b) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) Double Cauchy--Schwarz bound (Eq. (10)) and its `Ω_{a,h}` asymptotic consequence (Eq. (11)).
- (b) Quotient-projection bound for `h ≥ 4`, `3 ≤ h' ≤ h - 1` (Eq. (12)) and the
      `h' = a + 2` specialization for `h ≥ a + 3` (Eq. (13)) giving uniform `Ω_h(r^{4/3})`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section DoubleCS

/-- Elementary Finset Cauchy--Schwarz over `ℝ`: `(∑ x ∈ s, f x)^2 ≤ s.card * ∑ x ∈ s, (f x)^2`. -/
lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
    intro x _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
    calc ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y)
        = (∑ x ∈ s, 2 * f x) * (∑ y ∈ s, f y) := (Finset.sum_mul ..).symm
      _ = (2 * ∑ x ∈ s, f x) * (∑ y ∈ s, f y) := by rw [← Finset.mul_sum]
      _ = 2 * (∑ x ∈ s, f x) ^ 2 := by ring
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h2]
    ring
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2(a)** (Double Cauchy--Schwarz bound, Eq. (10)):
For `g ≥ 2, h ≥ 3, a ≥ 1, r ≥ a + h`, setting `a' = min a (h - 2)`, every `(gr, r, h, a)`
MR-LRC over a finite field of order `q` satisfies
`(q + 1) q^{h - 2} > (√g - 1) * C(r - a - 1, h - 2) * C(r - a + a', a' + 1)`. -/
theorem thm2a_double_cs {F : Type*} [Field F] [Fintype F] {g r h a : ℕ}
    (hg : 2 ≤ g) (hh : 3 ≤ h) (ha : 1 ≤ a) (hr : a + h ≤ r)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    let q := Fintype.card F
    let a' := min a (h - 2)
    ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) >
      (Real.sqrt (g : ℝ) - 1) *
        ((Nat.choose (r - a - 1) (h - 2) : ℝ) * (Nat.choose (r - a + a') (a' + 1) : ℝ)) := by
  intro q a'
  let d := h - 1
  have hd2 : 2 ≤ d := by omega
  have hd1 : d - 1 = h - 2 := by omega
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (h - 2) := pow_pos hqpos _
  -- Fix `Fset i` of size `a - a'` for each `i`
  have hf_le : a - a' ≤ r := by omega
  rcases exists_finset_card hf_le with ⟨F₀, hF₀⟩
  let Fset : Fin g → Finset (Fin r) := fun _ => F₀
  have hFcard : ∀ i, (Fset i).card = a - min a (h - 2) := fun _ => hF₀
  -- Unpack Theorem 1(b)
  have h1b := thm1b_incidence_system hg hh ha hr hMR Fset hFcard
  dsimp only at h1b
  rcases h1b with ⟨hAcard, hAdisj, hBne, hBdisj, havoid, hSi⟩
  -- Abbreviations matching the proof in Section III-C
  have hd_eq : d + 1 = h := by omega
  let mkPt : ∀ (i : Fin g) (S : Finset (Fin r)), S.card = a + 1 → PGPoint d F :=
    fun i S hS =>
      ⟨(globalImg L G i S).map (LinearEquiv.funCongrLeft F F (finCongr hd_eq)).toLinearMap,
        by
          rw [LinearEquiv.finrank_map_eq]
          exact (thm1a_subspace_multiplicity hg hh ha hr (k := 1) le_rfl (by omega) hMR i).1 S hS⟩
  let mkHyp : ∀ (i : Fin g) (T : Finset (Fin r)), T.card = a + d → PGHyperplane d F :=
    fun i T hT =>
      ⟨(globalImg L G i T).map (LinearEquiv.funCongrLeft F F (finCongr hd_eq)).toLinearMap,
        by
          rw [LinearEquiv.finrank_map_eq]
          exact (thm1a_subspace_multiplicity hg hh ha hr (k := d) (by omega) le_rfl hMR i).1 T hT⟩
  let Sfam : Fin g → Finset (Finset (Fin r)) := fun i =>
    (Finset.univ.powersetCard (a + 1)).filter (fun S => Fset i ⊆ S)
  let Tfam : Fin g → Finset (Finset (Fin r)) := fun i =>
    (Finset.univ.powersetCard (a + d)).filter (fun T => Fset i ⊆ T)
  let A' : Fin g → Finset (PGPoint d F) := fun i =>
    (Sfam i).attach.image fun S => mkPt i S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
  let B' : Fin g → Finset (PGHyperplane d F) := fun i =>
    (Tfam i).attach.image fun T => mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2
  letI : Fintype (PGHyperplane d F) := Fintype.ofFinite _
  let i0 : Fin g := ⟨0, by omega⟩
  let M : ℕ := (A' i0).card
  let b1 : ℕ := (B' i0).card
  have hM_eq : M = Nat.choose (r - a + a') (a' + 1) := hAcard i0
  have hM_pos : 0 < M := by
    rw [hM_eq]
    apply Nat.choose_pos
    have : a' ≤ h - 2 := min_le_right a (h - 2)
    omega
  have hb1_pos : 0 < b1 := (hBne i0).card_pos
  -- Step 1: Avoidance bound between `A_{-1}' = ⋃_{j ≠ 0} A'_j` and `B'_0`
  let Aneg : Finset (PGPoint d F) := (Finset.univ.erase i0).biUnion A'
  have hAneg_card : Aneg.card = (g - 1) * M := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ j ∈ Finset.univ.erase i0, (A' j).card = M := fun j _ => by
        rw [hAcard j, ← hM_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      exact hAdisj i j hij
  have hAneg_ne : Aneg.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Aneg.card = 0 := by rw [hemp]; rfl
    rw [hAneg_card] at this
    have : 0 < (g - 1) * M := Nat.mul_pos (by omega) hM_pos
    omega
  have hAneg_avoid : ∀ p ∈ Aneg, ∀ π ∈ B' i0, ¬ (p.1 ≤ π.1) := by
    intro p hp π hπ
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    exact havoid i0 j (Ne.symm (Finset.ne_of_mem_erase hj)) p hpj π hπ
  have hN_over_b1 := lem1_avoidance_div (F := F) hd2 Aneg (B' i0) hAneg_ne (hBne i0) hAneg_avoid
  rw [hd1, hAneg_card] at hN_over_b1
  -- Step 2: Incidence split on `A'_0` across `B'_0`, `⋃_{j ≠ 0} B'_j`, and `R`
  let B_all : Finset (PGHyperplane d F) := Finset.univ.biUnion B'
  let R : Finset (PGHyperplane d F) := Finset.univ \ B_all
  let d_inc : PGHyperplane d F → ℕ := fun π => ((A' i0).filter (fun p => p.1 ≤ π.1)).card
  have hd_zero_other : ∀ j : Fin g, j ≠ i0 → ∀ π ∈ B' j, d_inc π = 0 := by
    intro j hji π hπ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    exact havoid j i0 hji p hp π hπ
  have hB0_sub : B' i0 ⊆ B_all := fun π hπ =>
    Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, hπ⟩
  let S1 : ℕ := ∑ π ∈ B' i0, d_inc π
  let W1 : ℕ := ∑ π ∈ B' i0, d_inc π ^ 2
  let SR : ℕ := ∑ π ∈ R, d_inc π
  let WR : ℕ := ∑ π ∈ R, d_inc π ^ 2
  have hsum_Ball_1 : ∑ π ∈ B_all, d_inc π = S1 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => hBdisj i j hij)]
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro j _ hji
      exact Finset.sum_eq_zero (hd_zero_other j hji)
    · intro hi; exact absurd (Finset.mem_univ i0) hi
  have hsum_Ball_2 : ∑ π ∈ B_all, d_inc π ^ 2 = W1 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => hBdisj i j hij)]
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro j _ hji
      exact Finset.sum_eq_zero fun π hπ => by simp [hd_zero_other j hji π hπ]
    · intro hi; exact absurd (Finset.mem_univ i0) hi
  have hS_total : S1 + SR = pgD d q * M := by
    have hsplit := Finset.sum_sdiff (f := d_inc) (Finset.subset_univ B_all)
    rw [hsum_Ball_1] at hsplit
    rw [add_comm, hsplit]
    exact sum_incidences_all (A' i0)
  have hW_total : W1 + WR = pgLam d q * M ^ 2 + q ^ (h - 2) * M := by
    have hsplit := Finset.sum_sdiff (f := fun π => d_inc π ^ 2) (Finset.subset_univ B_all)
    rw [hsum_Ball_2] at hsplit
    rw [add_comm, hsplit, ← hd1]
    exact sum_sq_incidences_all (by omega) (A' i0)
  -- Step 3: Double Cauchy--Schwarz in `ℝ`
  have hN_card : (Finset.univ : Finset (PGHyperplane d F)).card = pgN d q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_PGHyperplane]
  have hR_le_N : (R.card : ℝ) ≤ (pgN d q : ℝ) := by
    exact_mod_cast (show R.card ≤ pgN d q by rw [← hN_card]; exact Finset.card_le_univ R)
  have hcs_R : (SR : ℝ) ^ 2 ≤ (R.card : ℝ) * (WR : ℝ) := by
    have := sq_sum_le_card_mul_sum_sq_real R (fun π => (d_inc π : ℝ))
    simpa [SR, WR] using this
  have hcs_B1 : (S1 : ℝ) ^ 2 ≤ (b1 : ℝ) * (W1 : ℝ) := by
    have := sq_sum_le_card_mul_sum_sq_real (B' i0) (fun π => (d_inc π : ℝ))
    simpa [S1, W1, b1] using this
  have hSR_eq : (SR : ℝ) = (pgD d q : ℝ) * M - S1 := by
    have : (S1 : ℝ) + SR = (pgD d q : ℝ) * M := by exact_mod_cast hS_total
    linarith
  have hWR_eq : (WR : ℝ) = (pgLam d q : ℝ) * (M : ℝ) ^ 2 + (q : ℝ) ^ (h - 2) * M - W1 := by
    have : (W1 : ℝ) + WR = (pgLam d q : ℝ) * (M : ℝ) ^ 2 + (q : ℝ) ^ (h - 2) * M := by
      exact_mod_cast hW_total
    linarith
  have hWR_nn : (0 : ℝ) ≤ WR := Nat.cast_nonneg _
  have hCS1 : ((pgD d q : ℝ) * M - S1) ^ 2 ≤
      (pgN d q : ℝ) * ((pgLam d q : ℝ) * (M : ℝ) ^ 2 + (q : ℝ) ^ (h - 2) * M - W1) := by
    rw [← hSR_eq, ← hWR_eq]
    exact hcs_R.trans (mul_le_mul_of_nonneg_right hR_le_N hWR_nn)
  have hDsq : (pgD d q : ℝ) ^ 2 = (pgN d q : ℝ) * pgLam d q + (q : ℝ) ^ (h - 2) := by
    rw [← hd1]; exact_mod_cast pgD_sq_eq (by omega) q
  have hquad1 : (q : ℝ) ^ (h - 2) * (M : ℝ) ^ 2 + (pgN d q : ℝ) * W1 + (S1 : ℝ) ^ 2 -
      2 * (pgD d q : ℝ) * M * S1 ≤ (pgN d q : ℝ) * (q : ℝ) ^ (h - 2) * M := by
    nlinarith [hCS1, hDsq]
  -- Bound `N * W1 ≥ (N / b1) * S1^2 ≥ (λ (g - 1) M / q^{h - 2}) * S1^2`
  have hb1_posR : (0 : ℝ) < b1 := Nat.cast_pos.mpr hb1_pos
  have hW1_lb : (S1 : ℝ) ^ 2 / b1 ≤ W1 := (div_le_iff₀ hb1_posR).mpr (by linarith [hcs_B1])
  have hN_pos : (0 : ℝ) < pgN d q := by
    have : 0 < pgN d q := by rw [← hN_card]; exact Finset.card_pos.mpr ⟨(hBne i0).choose, Finset.mem_univ _⟩
    exact Nat.cast_pos.mpr this
  have hNW1_lb : ((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) * M / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 ≤
      (pgN d q : ℝ) * W1 := by
    have h1 : (pgN d q : ℝ) / b1 * (S1 : ℝ) ^ 2 ≤ (pgN d q : ℝ) * W1 := by
      have : (pgN d q : ℝ) * ((S1 : ℝ) ^ 2 / b1) ≤ (pgN d q : ℝ) * W1 :=
        mul_le_mul_of_nonneg_left hW1_lb hN_pos.le
      linarith [show (pgN d q : ℝ) / b1 * (S1 : ℝ) ^ 2 = (pgN d q : ℝ) * ((S1 : ℝ) ^ 2 / b1) by ring]
    have h2 : ((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) * M / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 ≤
        (pgN d q : ℝ) / b1 * (S1 : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hcast : (((g - 1) * M : ℕ) : ℝ) = ((g - 1 : ℕ) : ℝ) * M := by push_cast; rfl
      dsimp only at hN_over_b1
      rw [hcast, ← mul_assoc] at hN_over_b1
      exact hN_over_b1.le
    exact h2.trans h1
  -- Strict inequality after dropping `q^{h - 2} M^2 + S1^2 > 0`
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hdrop : 0 < (q : ℝ) ^ (h - 2) * (M : ℝ) ^ 2 + (S1 : ℝ) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hqpow_pos (sq_pos_of_pos hM_posR)) (sq_nonneg _)
  have hstrict1 : ((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) * M / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 -
      2 * (pgD d q : ℝ) * M * S1 < (pgN d q : ℝ) * (q : ℝ) ^ (h - 2) * M := by
    linarith [hquad1, hNW1_lb, hdrop]
  -- Divide by `M > 0`
  have hstrict2 : ((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 -
      2 * (pgD d q : ℝ) * S1 < (pgN d q : ℝ) * (q : ℝ) ^ (h - 2) := by
    have : M * (((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 -
        2 * (pgD d q : ℝ) * S1) < M * ((pgN d q : ℝ) * (q : ℝ) ^ (h - 2)) := by
      linarith [show M * (((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 -
          2 * (pgD d q : ℝ) * S1) =
          ((pgLam d q : ℝ) * ((g - 1 : ℕ) : ℝ) * M / (q : ℝ) ^ (h - 2)) * (S1 : ℝ) ^ 2 -
          2 * (pgD d q : ℝ) * M * S1 by ring,
        show M * ((pgN d q : ℝ) * (q : ℝ) ^ (h - 2)) = (pgN d q : ℝ) * (q : ℝ) ^ (h - 2) * M by ring]
    exact lt_of_mul_lt_mul_left this hM_posR.le
  -- Complete the square in `S1`
  have hlam_pos : (0 : ℝ) < pgLam d q := Nat.cast_pos.mpr (pgLam_pos hd2)
  have hg1_eq : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  rw [hg1_eq] at hstrict2
  let c_shift := (pgD d q : ℝ) * (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1))
  have hsq_lt : ((S1 : ℝ) - c_shift) ^ 2 <
      ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) ^ 2 := by
    have hD_ratio : (pgD d q : ℝ) / (pgLam d q : ℝ) ≤ q + 1 := pgD_div_pgLam_le hd2 hq2
    have hN_ratio : (pgN d q : ℝ) / (pgLam d q : ℝ) < (q + 1 : ℝ) ^ 2 := pgN_div_pgLam_lt hd2 hq2
    have hD_nn : 0 ≤ (pgD d q : ℝ) / (pgLam d q : ℝ) := div_nonneg (Nat.cast_nonneg _) hlam_pos.le
    have hDsq_le : ((pgD d q : ℝ) / (pgLam d q : ℝ)) ^ 2 ≤ (q + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hD_nn hD_ratio 2
    have hscale : (0 : ℝ) < (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1)) :=
      div_pos hqpow_pos (mul_pos hlam_pos hg1_pos)
    have hmul := mul_lt_mul_of_pos_left hstrict2 hscale
    have hlhs : (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1)) *
        ((pgLam d q : ℝ) * ((g : ℝ) - 1) / (q : ℝ) ^ (h - 2) * (S1 : ℝ) ^ 2 -
          2 * (pgD d q : ℝ) * S1) + c_shift ^ 2 = ((S1 : ℝ) - c_shift) ^ 2 := by
      dsimp [c_shift]
      field_simp [hlam_pos.ne', hg1_pos.ne', hqpow_pos.ne']
      ring
    have hrhs_eq : (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1)) *
        ((pgN d q : ℝ) * (q : ℝ) ^ (h - 2)) + c_shift ^ 2 =
        (((pgD d q : ℝ) / (pgLam d q : ℝ)) ^ 2 / ((g : ℝ) - 1) ^ 2 +
          ((pgN d q : ℝ) / (pgLam d q : ℝ)) / ((g : ℝ) - 1)) * ((q : ℝ) ^ (h - 2)) ^ 2 := by
      dsimp [c_shift]
      field_simp [hlam_pos.ne', hg1_pos.ne']
      ring
    have hcomb : ((pgD d q : ℝ) / (pgLam d q : ℝ)) ^ 2 / ((g : ℝ) - 1) ^ 2 +
        ((pgN d q : ℝ) / (pgLam d q : ℝ)) / ((g : ℝ) - 1) <
        ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * (q + 1 : ℝ) ^ 2 := by
      have hterm1 : ((pgD d q : ℝ) / (pgLam d q : ℝ)) ^ 2 / ((g : ℝ) - 1) ^ 2 ≤
          (q + 1 : ℝ) ^ 2 / ((g : ℝ) - 1) ^ 2 :=
        div_le_div_of_nonneg_right hDsq_le (sq_nonneg _)
      have hterm2 : ((pgN d q : ℝ) / (pgLam d q : ℝ)) / ((g : ℝ) - 1) <
          (q + 1 : ℝ) ^ 2 / ((g : ℝ) - 1) :=
        div_lt_div_of_pos_right hN_ratio hg1_pos
      have halg : (q + 1 : ℝ) ^ 2 / ((g : ℝ) - 1) ^ 2 + (q + 1 : ℝ) ^ 2 / ((g : ℝ) - 1) =
          ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * (q + 1 : ℝ) ^ 2 := by
        field_simp [hg1_pos.ne']
        ring
      linarith
    have hqpow2_pos : 0 < ((q : ℝ) ^ (h - 2)) ^ 2 := sq_pos_of_pos hqpow_pos
    calc ((S1 : ℝ) - c_shift) ^ 2
        < (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1)) *
            ((pgN d q : ℝ) * (q : ℝ) ^ (h - 2)) + c_shift ^ 2 := by linarith [hlhs, hmul]
      _ = (((pgD d q : ℝ) / (pgLam d q : ℝ)) ^ 2 / ((g : ℝ) - 1) ^ 2 +
            ((pgN d q : ℝ) / (pgLam d q : ℝ)) / ((g : ℝ) - 1)) * ((q : ℝ) ^ (h - 2)) ^ 2 := hrhs_eq
      _ < ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * (q + 1 : ℝ) ^ 2 * ((q : ℝ) ^ (h - 2)) ^ 2 :=
          mul_lt_mul_of_pos_right hcomb hqpow2_pos
      _ = ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) ^ 2 := by ring
  -- Take square roots: `S1 - c_shift < (√g / (g - 1)) * (q + 1) * q^{h - 2}`
  have hg_nn : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hR_bound : ((g : ℝ) / ((g : ℝ) - 1) ^ 2) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) ^ 2 =
      (Real.sqrt (g : ℝ) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2))) ^ 2 := by
    symm
    rw [mul_pow, div_pow, Real.sq_sqrt hg_nn]
  rw [hR_bound] at hsq_lt
  have hdiff_lt : (S1 : ℝ) - c_shift <
      Real.sqrt (g : ℝ) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) := by
    have hpos_rhs : 0 ≤ Real.sqrt (g : ℝ) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hg1_pos.le)
        (mul_nonneg (by linarith) hqpow_pos.le)
    nlinarith [sq_nonneg ((S1 : ℝ) - c_shift +
      Real.sqrt (g : ℝ) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)))]
  have hc_le : c_shift ≤ 1 / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) := by
    dsimp [c_shift]
    have hD_ratio : (pgD d q : ℝ) / (pgLam d q : ℝ) ≤ q + 1 := pgD_div_pgLam_le hd2 hq2
    have h1 : (pgD d q : ℝ) * (q : ℝ) ^ (h - 2) / ((pgLam d q : ℝ) * ((g : ℝ) - 1)) =
        ((pgD d q : ℝ) / (pgLam d q : ℝ)) * ((q : ℝ) ^ (h - 2) / ((g : ℝ) - 1)) :=
      (div_mul_div_comm _ _ _ _).symm
    have h2 : 1 / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) =
        (q + 1 : ℝ) * ((q : ℝ) ^ (h - 2) / ((g : ℝ) - 1)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hD_ratio (div_nonneg hqpow_pos.le hg1_pos.le)
  have hS1_lt : (S1 : ℝ) < (1 + Real.sqrt (g : ℝ)) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) := by
    have : 1 / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) +
        Real.sqrt (g : ℝ) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) =
        (1 + Real.sqrt (g : ℝ)) / ((g : ℝ) - 1) * ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) := by ring
    linarith
  have hsqrt_gt1 : 0 < Real.sqrt (g : ℝ) - 1 := by
    have hg2 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
    have : 1 < Real.sqrt (g : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hg2
    linarith
  have hident : (Real.sqrt (g : ℝ) - 1) * ((1 + Real.sqrt (g : ℝ)) / ((g : ℝ) - 1)) = 1 := by
    have hsq : (Real.sqrt (g : ℝ) - 1) * (1 + Real.sqrt (g : ℝ)) = (g : ℝ) - 1 := by
      calc (Real.sqrt (g : ℝ) - 1) * (1 + Real.sqrt (g : ℝ))
          = (Real.sqrt (g : ℝ)) ^ 2 - 1 := by ring
        _ = (g : ℝ) - 1 := by rw [Real.sq_sqrt hg_nn]
    rw [mul_div_assoc', hsq, div_self hg1_pos.ne']
  have hS1_mul : (Real.sqrt (g : ℝ) - 1) * (S1 : ℝ) < (q + 1 : ℝ) * (q : ℝ) ^ (h - 2) := by
    have := mul_lt_mul_of_pos_left hS1_lt hsqrt_gt1
    calc (Real.sqrt (g : ℝ) - 1) * (S1 : ℝ)
        < (Real.sqrt (g : ℝ) - 1) * ((1 + Real.sqrt (g : ℝ)) / ((g : ℝ) - 1) *
            ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2))) := this
      _ = ((Real.sqrt (g : ℝ) - 1) * ((1 + Real.sqrt (g : ℝ)) / ((g : ℝ) - 1))) *
            ((q + 1 : ℝ) * (q : ℝ) ^ (h - 2)) := by ring
      _ = (q + 1 : ℝ) * (q : ℝ) ^ (h - 2) := by rw [hident, one_mul]
  -- Substitute Theorem 1(b)(iii): `S1 ≥ C(r - a - 1, h - 2) * C(r - a + a', a' + 1)`
  have hSi_R : ((Nat.choose (r - a - 1) (h - 2) : ℝ) * (Nat.choose (r - a + a') (a' + 1) : ℝ)) ≤ S1 := by
    exact_mod_cast hSi i0
  have hfinal := mul_le_mul_of_nonneg_left hSi_R hsqrt_gt1.le
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b)** (Quotient-projection bound for `h ≥ 4`, Eq. (12)):
For `g ≥ 2, h ≥ 4, a ≥ 1, r ≥ a + h`, and `3 ≤ h' ≤ h - 1`, setting `a'' = min a (h' - 2)`,
every `(gr, r, h, a)` MR-LRC over a finite field of order `q` satisfies
`(q + 1)^2 * q^{h' - 2} > (g - 1) * C(r - a + a'', a'' + 1) * C(r - a - h + h', h' - 1)`. -/
theorem thm2b_quotient_proj {F : Type*} [Field F] [Fintype F] {g r h h' a : ℕ}
    (hg : 2 ≤ g) (hh : 4 ≤ h) (ha : 1 ≤ a) (hr : a + h ≤ r)
    (hh'1 : 3 ≤ h') (hh'2 : h' ≤ h - 1)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    let q := Fintype.card F
    let a'' := min a (h' - 2)
    ((q + 1 : ℝ) ^ 2 * (q : ℝ) ^ (h' - 2)) >
      ((g - 1 : ℕ) : ℝ) *
        ((Nat.choose (r - a + a'') (a'' + 1) : ℝ) *
          (Nat.choose (r - a - h + h') (h' - 1) : ℝ)) := by
  intro q a''
  let d' := h' - 1
  have hd'2 : 2 ≤ d' := by omega
  have hd'_eq : d' + 1 = h' := by omega
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have ⟨hMDS_all, hJoint_all⟩ := prop1b_joint_mds hg ha (by omega) hr hMR
  let i0 : Fin g := ⟨0, by omega⟩
  -- Fix `F₀ ⊆ Fin r` of size `a + (h - h')` inside group `i0`
  rcases exists_finset_card (r := r) (k := a + (h - h')) (by omega) with ⟨F₀, hF₀card⟩
  have hWF₀_dim : Module.finrank F (globalImg L G i0 F₀) = h - h' :=
    (thm1a_subspace_multiplicity hg (by omega) ha hr (k := h - h') (by omega) (by omega) hMR i0).1
      F₀ hF₀card
  -- Construct surjective linear map `πF : (Fin h → F) →ₗ[F] (Fin (d' + 1) → F)` with `ker πF = W(F₀)`
  have hquot_dim : Module.finrank F ((Fin h → F) ⧸ globalImg L G i0 F₀) = d' + 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank (globalImg L G i0 F₀)
    rw [Module.finrank_fin_fun, hWF₀_dim] at h1
    omega
  let eQ : ((Fin h → F) ⧸ globalImg L G i0 F₀) ≃ₗ[F] (Fin (d' + 1) → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot_dim, Module.finrank_fin_fun])
  let πF : (Fin h → F) →ₗ[F] (Fin (d' + 1) → F) := eQ.toLinearMap.comp (globalImg L G i0 F₀).mkQ
  have hkerπF : LinearMap.ker πF = globalImg L G i0 F₀ := by
    ext x
    simp only [LinearMap.mem_ker, πF, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Step 1: Group-`i0` hyperplanes `Bbar1 ⊂ PG(h' - 1, F)*`
  let Tfam : Finset (Finset (Fin r)) :=
    (Finset.univ.powersetCard (a + h - 1)).filter (fun T => F₀ ⊆ T)
  have hdim_projT : ∀ T ∈ Tfam, Module.finrank F ((globalImg L G i0 T).map πF) = d' := by
    intro T hT
    have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    have hFT := (Finset.mem_filter.mp hT).2
    have hWT_dim : Module.finrank F (globalImg L G i0 T) = h - 1 :=
      (thm1a_subspace_multiplicity hg (by omega) ha hr (k := h - 1) (by omega) le_rfl hMR i0).1
        T (by omega)
    have hker_le : LinearMap.ker πF ≤ globalImg L G i0 T := by
      rw [hkerπF]; exact globalImg_mono L G i0 hFT
    let fT : globalImg L G i0 T →ₗ[F] (Fin (d' + 1) → F) := πF.comp (globalImg L G i0 T).subtype
    have hrange : LinearMap.range fT = (globalImg L G i0 T).map πF := by
      ext y; simp [fT, Submodule.mem_map]
    have hker_fT : Module.finrank F (LinearMap.ker fT) = h - h' := by
      have heq : (LinearMap.ker fT).map (globalImg L G i0 T).subtype = globalImg L G i0 F₀ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, fT, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨_, hx⟩; rw [← hkerπF]; exact hx
        · intro hx; exact ⟨globalImg_mono L G i0 hFT hx, by rwa [← LinearMap.mem_ker, hkerπF]⟩
      rw [← Submodule.finrank_map_subtype_eq, heq, hWF₀_dim]
    have hrn := LinearMap.finrank_range_add_finrank_ker fT
    rw [hrange, hker_fT, hWT_dim] at hrn
    omega
  let mkHyp : ∀ T : {T // T ∈ Tfam}, PGHyperplane d' F :=
    fun T => ⟨(globalImg L G i0 T.1).map πF, hdim_projT T.1 T.2⟩
  -- `mkHyp` is strictly injective on `Tfam` by Theorem 1(a) (`|T₁ ∩ T₂| ≤ a - 1 < |F₀|`)
  have hmkHyp_inj : Function.Injective mkHyp := by
    intro T₁ T₂ heq
    by_contra hne
    have hT1ne : T₁.1 ≠ T₂.1 := fun h => hne (Subtype.ext h)
    have hT1card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T₁.2).1).2
    have hT2card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T₂.2).1).2
    have hFT1 := (Finset.mem_filter.mp T₁.2).2
    have hFT2 := (Finset.mem_filter.mp T₂.2).2
    have hmap_eq : (globalImg L G i0 T₁.1).map πF = (globalImg L G i0 T₂.1).map πF :=
      congrArg Subtype.val heq
    have hWeq : globalImg L G i0 T₁.1 = globalImg L G i0 T₂.1 := by
      ext y
      constructor
      · intro hy
        have hy' : πF y ∈ (globalImg L G i0 T₂.1).map πF := by
          rw [← hmap_eq]; exact Submodule.mem_map_of_mem hy
        rcases Submodule.mem_map.mp hy' with ⟨z, hz, hzy⟩
        have hdiff : y - z ∈ LinearMap.ker πF := by
          rw [LinearMap.mem_ker, map_sub, hzy, sub_self]
        rw [hkerπF] at hdiff
        have hdiff2 : y - z ∈ globalImg L G i0 T₂.1 := globalImg_mono L G i0 hFT2 hdiff
        simpa using Submodule.add_mem _ hdiff2 hz
      · intro hy
        have hy' : πF y ∈ (globalImg L G i0 T₁.1).map πF := by
          rw [hmap_eq]; exact Submodule.mem_map_of_mem hy
        rcases Submodule.mem_map.mp hy' with ⟨z, hz, hzy⟩
        have hdiff : y - z ∈ LinearMap.ker πF := by
          rw [LinearMap.mem_ker, map_sub, hzy, sub_self]
        rw [hkerπF] at hdiff
        have hdiff1 : y - z ∈ globalImg L G i0 T₁.1 := globalImg_mono L G i0 hFT1 hdiff
        simpa using Submodule.add_mem _ hdiff1 hz
    have hmult := (thm1a_subspace_multiplicity hg (by omega) ha hr (k := h - 1) (by omega) le_rfl hMR i0).2
      T₁.1 T₂.1 (by omega) (by omega) hT1ne hWeq
    have hFle := Finset.card_le_card (Finset.subset_inter hFT1 hFT2)
    rw [hF₀card] at hFle
    omega
  let Bbar1 : Finset (PGHyperplane d' F) := Tfam.attach.image mkHyp
  have hBbar1_card : Bbar1.card = Nat.choose (r - a - h + h') (h' - 1) := by
    rw [Finset.card_image_of_injective _ hmkHyp_inj, Finset.card_attach]
    -- `|Tfam| = C(r - |F₀|, h' - 1)`
    have heq : Tfam = ((Finset.univ \ F₀).powersetCard (h' - 1)).image (fun R => R ∪ F₀) := by
      ext T
      simp only [Tfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hTcard, hFT⟩
        refine ⟨T \ F₀, ⟨fun c hc => by simp [(Finset.mem_sdiff.mp hc).2], ?_⟩,
          Finset.sdiff_union_of_subset hFT⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFT, hTcard, hF₀card]
        omega
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint R F₀ := by
          rw [Finset.disjoint_left]; intro c hcR hcF
          exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard, hF₀card]
        omega
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hF₀card]
      congr 1; omega
    · intro R₁ hR₁ R₂ hR₂ hU
      have hdisj1 : Disjoint R₁ F₀ := by
        rw [Finset.disjoint_left]; intro c hc1 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hc1)).2 hcF
      have hdisj2 : Disjoint R₂ F₀ := by
        rw [Finset.disjoint_left]; intro c hc2 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hc2)).2 hcF
      have : (R₁ ∪ F₀) \ F₀ = (R₂ ∪ F₀) \ F₀ := congrArg (· \ F₀) hU
      rwa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] at this
  -- Step 2: Points `Abar_j ⊂ PG(h' - 1, F)` for `j ≠ i0`
  let f' := a - a''
  rcases exists_finset_card (r := r) (k := f') (by omega) with ⟨F', hF'card⟩
  let Sfam : Finset (Finset (Fin r)) :=
    (Finset.univ.powersetCard (a + 1)).filter (fun S => F' ⊆ S)
  have hSfam_card : Sfam.card = Nat.choose (r - a + a'') (a'' + 1) := by
    have heq : Sfam = ((Finset.univ \ F').powersetCard (a'' + 1)).image (fun R => R ∪ F') := by
      ext S
      simp only [Sfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hScard, hFS⟩
        refine ⟨S \ F', ⟨fun c hc => by simp [(Finset.mem_sdiff.mp hc).2], ?_⟩,
          Finset.sdiff_union_of_subset hFS⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFS, hScard, hF'card]
        have : a'' ≤ a := min_le_left a (h' - 2)
        omega
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint R F' := by
          rw [Finset.disjoint_left]; intro c hcR hcF
          exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard, hF'card]
        have : a'' ≤ a := min_le_left a (h' - 2)
        omega
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hF'card]
      have : a'' ≤ a := min_le_left a (h' - 2)
      congr 1; omega
    · intro R₁ hR₁ R₂ hR₂ hU
      have hdisj1 : Disjoint R₁ F' := by
        rw [Finset.disjoint_left]; intro c hc1 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hc1)).2 hcF
      have hdisj2 : Disjoint R₂ F' := by
        rw [Finset.disjoint_left]; intro c hc2 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hc2)).2 hcF
      have : (R₁ ∪ F') \ F' = (R₂ ∪ F') \ F' := congrArg (· \ F') hU
      rwa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] at this
  -- Well-definedness: for `j ≠ i0` and `S ∈ Sfam`, `W(S) ⊓ W(F₀) = ⊥`, so `finrank (πF(W(S))) = 1`
  have hdim_projS : ∀ (j : Fin g), j ≠ i0 → ∀ S ∈ Sfam,
      Module.finrank F ((globalImg L G j S).map πF) = 1 := by
    intro j hji S hS
    have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hdisjW := globalImg_disjoint_cross_group (k₁ := h - h') (k₂ := 1) hr (by omega) hMR
      (Ne.symm hji) hF₀card hScard
    let fS : globalImg L G j S →ₗ[F] (Fin (d' + 1) → F) := πF.comp (globalImg L G j S).subtype
    have hinj : Function.Injective fS := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      dsimp only [fS] at hy
      rw [LinearMap.comp_apply, Submodule.coe_subtype, ← LinearMap.mem_ker, hkerπF] at hy
      have hmem : y.1 ∈ globalImg L G i0 F₀ ⊓ globalImg L G j S := ⟨hy, y.2⟩
      rw [hdisjW] at hmem
      exact Subtype.ext hmem
    have hrange : LinearMap.range fS = (globalImg L G j S).map πF := by
      ext y; simp [fS, Submodule.mem_map]
    have hrn := LinearMap.finrank_range_add_finrank_ker fS
    rw [hrange, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
    rw [hrn]
    exact (thm1a_subspace_multiplicity hg (by omega) ha hr (k := 1) le_rfl (by omega) hMR j).1 S hScard
  let mkPt : ∀ (j : Fin g), j ≠ i0 → {S // S ∈ Sfam} → PGPoint d' F :=
    fun j hji S => ⟨(globalImg L G j S.1).map πF, hdim_projS j hji S.1 S.2⟩
  -- Injectivity of `mkPt j` for `j ≠ i0`
  have hmkPt_inj : ∀ (j : Fin g) (hji : j ≠ i0), Function.Injective (mkPt j hji) := by
    intro j hji S₁ S₂ heq
    by_contra hne
    have hS1ne : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
    have hS1card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₁.2).1).2
    have hS2card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₂.2).1).2
    have hFS1 := (Finset.mem_filter.mp S₁.2).2
    have hFS2 := (Finset.mem_filter.mp S₂.2).2
    have hmap_eq : (globalImg L G j S₁.1).map πF = (globalImg L G j S₂.1).map πF :=
      congrArg Subtype.val heq
    -- Pick nonzero `w₁ ∈ localKer L j S₁`, then `πF (G j w₁) ∈ (globalImg L G j S₂).map πF`
    have hK1_dim : Module.finrank F (localKer L j S₁.1) = 1 := by
      rw [finrank_localKer_eq L j (hMDS_all j) (by omega), hS1card]; omega
    have hK1_ne : localKer L j S₁.1 ≠ ⊥ := by intro h; rw [h, finrank_bot] at hK1_dim; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hK1_ne with ⟨w₁, hw₁_mem, hw₁_ne⟩
    have hGw₁_mem : πF ((G j).mulVecLin w₁) ∈ (globalImg L G j S₂.1).map πF := by
      rw [← hmap_eq]; exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw₁_mem)
    rcases Submodule.mem_map.mp hGw₁_mem with ⟨y₂, hy₂, hπeq⟩
    rcases Submodule.mem_map.mp hy₂ with ⟨w₂, hw₂_mem, rfl⟩
    -- `w₁ - w₂ ≠ 0` because `S₁ ≠ S₂` and `w₁` has full support `S₁`!
    have hw_diff_ne : w₁ - w₂ ≠ 0 := by
      intro h0
      have hw_eq : w₁ = w₂ := sub_eq_zero.mp h0
      -- Since `w₁ ≠ 0` and `localKer L j S₁` has dim 1, `localKer L j S₁ = F ∙ w₁ ≤ localKer L j S₂`
      have hK_eq : localKer L j S₁.1 = localKer L j S₂.1 := by
        apply Submodule.eq_of_le_of_finrank_eq
        · have h1 : localKer L j S₁.1 = Submodule.span F {w₁} := by
            symm
            apply Submodule.eq_of_le_of_finrank_eq
            · rw [Submodule.span_singleton_le_iff_mem]; exact hw₁_mem
            · rw [finrank_span_singleton hw₁_ne, hK1_dim]
          rw [h1, Submodule.span_singleton_le_iff_mem, hw_eq]
          exact hw₂_mem
        · rw [hK1_dim, finrank_localKer_eq L j (hMDS_all j) (by omega), hS2card]; omega
      exact hS1ne (eq_of_localKer_eq L j (hMDS_all j) (by omega) (by omega) hK_eq)
    -- `|S₁ ∪ S₂| ≤ 2(a + 1) - f' = a + 2 + a'' ≤ a + h'`
    have hunion_le : (S₁.1 ∪ S₂.1).card ≤ a + h' := by
      have h1 := Finset.card_union_add_card_inter S₁.1 S₂.1
      have h2 : f' ≤ (S₁.1 ∩ S₂.1).card := by
        rw [← hF'card]; exact Finset.card_le_card (Finset.subset_inter hFS1 hFS2)
      have ha''1 : a'' ≤ a := min_le_left a (h' - 2)
      have ha''2 : a'' ≤ h' - 2 := min_le_right a (h' - 2)
      omega
    -- `G j (w₁ - w₂) ∈ W(F₀) ⊓ W(S₁ ∪ S₂)` is nonzero (since `[L_j; G_j]` is MDS), contradicting cross-group disjointness!
    have hdiff_ker : w₁ - w₂ ∈ localKer L j (S₁.1 ∪ S₂.1) :=
      Submodule.sub_mem _ (localKer_mono L j Finset.subset_union_left hw₁_mem)
                          (localKer_mono L j Finset.subset_union_right hw₂_mem)
    have hGdiff_ne : (G j).mulVec (w₁ - w₂) ≠ 0 := by
      intro h0
      exact hw_diff_ne (globalImg_injOn_localKer L G j hr (hJoint_all j) (by omega) _ hdiff_ker h0)
    have hGdiff_in_F0 : (G j).mulVec (w₁ - w₂) ∈ globalImg L G i0 F₀ := by
      rw [← hkerπF, LinearMap.mem_ker]
      change πF ((G j).mulVecLin (w₁ - w₂)) = 0
      rw [map_sub, map_sub, hπeq, sub_self]
    have hdisjW := globalImg_disjoint_cross_group (k₁ := h - h') (k₂ := (S₁.1 ∪ S₂.1).card - a)
      hr (by omega) hMR (Ne.symm hji) (T := F₀) (S := S₁.1 ∪ S₂.1) hF₀card (by
        have hle1 : S₁.1.card ≤ (S₁.1 ∪ S₂.1).card :=
          Finset.card_le_card (Finset.subset_union_left (s₁ := S₁.1) (s₂ := S₂.1))
        omega)
    have hmem : (G j).mulVec (w₁ - w₂) ∈ globalImg L G i0 F₀ ⊓ globalImg L G j (S₁.1 ∪ S₂.1) :=
      ⟨hGdiff_in_F0, Submodule.mem_map_of_mem hdiff_ker⟩
    rw [hdisjW] at hmem
    exact hGdiff_ne hmem
  -- Pairwise disjointness across `j ≠ k` (`j, k ≠ i0`)
  let Abar : Fin g → Finset (PGPoint d' F) := fun j =>
    if hji : j = i0 then ∅ else Sfam.attach.image (mkPt j hji)
  have hAbar_disj : ∀ j k : Fin g, j ≠ i0 → k ≠ i0 → j ≠ k → Disjoint (Abar j) (Abar k) := by
    intro j k hji hki hjk
    rw [Finset.disjoint_left]
    intro p hpj hpk
    simp only [Abar, hji, hki, ↓reduceDIte, Finset.mem_image] at hpj hpk
    rcases hpj with ⟨Sj, _, rfl⟩
    rcases hpk with ⟨Sk, _, heq⟩
    have hSjcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp Sj.2).1).2
    have hSkcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp Sk.2).1).2
    have hmap_eq : (globalImg L G j Sj.1).map πF = (globalImg L G k Sk.1).map πF :=
      congrArg Subtype.val heq.symm
    -- Pick nonzero `wj ∈ localKer L j Sj`, find `wk ∈ localKer L k Sk` with `πF(G j wj) = πF(G k wk)`,
    -- so `G j wj - G k wk ∈ W(F₀)`, giving `w0 ∈ localKer L i0 F₀` with `G i0 w0 + G j wj - G k wk = 0`.
    -- Pad `Sj` by `h' - 2` elements to get admissible partition `(h - h', h' - 1, 1)`!
    have hKj_dim : Module.finrank F (localKer L j Sj.1) = 1 := by
      rw [finrank_localKer_eq L j (hMDS_all j) (by omega), hSjcard]; omega
    have hKj_ne : localKer L j Sj.1 ≠ ⊥ := by intro h; rw [h, finrank_bot] at hKj_dim; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hKj_ne with ⟨wj, hwj_mem, hwj_ne⟩
    have hGwj_mem : πF ((G j).mulVecLin wj) ∈ (globalImg L G k Sk.1).map πF := by
      rw [← hmap_eq]; exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hwj_mem)
    rcases Submodule.mem_map.mp hGwj_mem with ⟨yk, hyk, hπeq⟩
    rcases Submodule.mem_map.mp hyk with ⟨wk, hwk_mem, rfl⟩
    have hdiff_F0 : (G j).mulVecLin wj - (G k).mulVecLin wk ∈ globalImg L G i0 F₀ := by
      rw [← hkerπF, LinearMap.mem_ker, map_sub, hπeq, sub_self]
    rcases Submodule.mem_map.mp hdiff_F0 with ⟨w0, hw0_mem, hw0_eq⟩
    -- Pad `Sj` to `Rj` of size `a + h' - 1`
    have hcompl : h' - 2 ≤ (Finset.univ \ Sj.1).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSjcard]
      omega
    rcases Finset.exists_subset_card_eq hcompl with ⟨R, hRsub, hRcard⟩
    have hdisjR : Disjoint Sj.1 R := by
      rw [Finset.disjoint_left]; intro c hcS hcR
      exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcS
    let Rj := Sj.1 ∪ R
    have hRjcard : Rj.card = a + (h' - 1) := by
      rw [Finset.card_union_of_disjoint hdisjR, hSjcard, hRcard]; omega
    rcases exists_finset_card (r := r) (k := a) (by omega) with ⟨S₀, hS₀⟩
    let sl : Fin g → Finset (Fin r) := fun m =>
      if m = i0 then F₀ else if m = j then Rj else if m = k then Sk.1 else S₀
    let E := ofSlices sl
    have hEadm : IsAdmissible g r h a E := by
      refine ⟨fun m => if m = i0 then h - h' else if m = j then h' - 1 else if m = k then 1 else 0,
        ?_, ?_, ?_⟩
      · intro m; dsimp; split_ifs <;> omega
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        have hjmem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        simp only [hji, ↓reduceIte]
        have hkmem : k ∈ (Finset.univ.erase i0).erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        rw [← Finset.add_sum_erase _ _ hkmem]
        simp only [hki, Ne.symm hjk, ↓reduceIte]
        have hrest : ∑ m ∈ ((Finset.univ.erase i0).erase j).erase k,
            (if m = i0 then h - h' else if m = j then h' - 1 else if m = k then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hmk : m ≠ k := Finset.ne_of_mem_erase hm
          have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
          have hm0 : m ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
          simp [hm0, hmj, hmk]
        rw [hrest, add_zero]
        omega
      · intro m
        rw [groupSlice_ofSlices]; dsimp [sl]
        split_ifs <;> simp [hF₀card, hRjcard, hSkcard, hS₀]
    let X : Fin g × Fin r → F := fun p =>
      if p.1 = i0 then -w0 p.2 else if p.1 = j then wj p.2 else if p.1 = k then -wk p.2 else 0
    have hX_supp : ∀ p, p ∉ E → X p = 0 := by
      rintro ⟨m, c⟩ hnot
      dsimp only [X]
      split_ifs with hm0 hmj hmk
      · subst hm0
        have hc0 : c ∉ F₀ := fun hc => hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp only [sl, ↓reduceIte]; exact hc))
        rw [hw0_mem.1 c hc0, neg_zero]
      · subst hmj
        have hcj : c ∉ Sj.1 := fun hc => hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp only [sl, hm0, ↓reduceIte]; exact Finset.mem_union_left R hc))
        exact hwj_mem.1 c hcj
      · subst hmk
        have hck : c ∉ Sk.1 := fun hc => hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp only [sl, hm0, hmj, ↓reduceIte]; exact hc))
        rw [hwk_mem.1 c hck, neg_zero]
      · rfl
    have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
      rw [parityCheckMatrix_mulVec_eq_zero_iff]
      constructor
      · intro m
        by_cases hm0 : m = i0
        · rw [hm0]
          have : (fun c => X (i0, c)) = -w0 := by ext c; simp [X]
          rw [this, Matrix.mulVec_neg, hw0_mem.2, neg_zero]
        · by_cases hmj : m = j
          · rw [hmj]
            have : (fun c => X (j, c)) = wj := by ext c; simp [X, hji]
            rw [this, hwj_mem.2]
          · by_cases hmk : m = k
            · rw [hmk]
              have : (fun c => X (k, c)) = -wk := by ext c; simp [X, hki, Ne.symm hjk]
              rw [this, Matrix.mulVec_neg, hwk_mem.2, neg_zero]
            · have : (fun c => X (m, c)) = 0 := by ext c; simp [X, hm0, hmj, hmk]
              rw [this, Matrix.mulVec_zero]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hjmem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have hkmem : k ∈ (Finset.univ.erase i0).erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        rw [← Finset.add_sum_erase _ _ hkmem]
        have hrest : ∑ m ∈ ((Finset.univ.erase i0).erase j).erase k,
            (G m).mulVec (fun c => X (m, c)) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hmk : m ≠ k := Finset.ne_of_mem_erase hm
          have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
          have hm0 : m ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
          have : (fun c => X (m, c)) = 0 := by ext c; simp [X, hm0, hmj, hmk]
          rw [this, Matrix.mulVec_zero]
        rw [hrest, add_zero]
        have h0_eq : (fun c => X (i0, c)) = -w0 := by ext c; simp [X]
        have hj_eq : (fun c => X (j, c)) = wj := by ext c; simp [X, hji]
        have hk_eq : (fun c => X (k, c)) = -wk := by ext c; simp [X, hki, Ne.symm hjk]
        rw [h0_eq, hj_eq, hk_eq, Matrix.mulVec_neg, Matrix.mulVec_neg]
        change -((G i0).mulVecLin w0) + ((G j).mulVecLin wj + -((G k).mulVecLin wk)) = 0
        rw [hw0_eq]
        abel
    have hX0 := hMR E hEadm X hX_supp hX_mul
    apply hwj_ne
    ext c
    have := congrFun hX0 (j, c)
    simpa [X, hji] using this
  -- Combine `Abar_all = ⋃_{j ≠ i0} Abar j`
  let Abar_all : Finset (PGPoint d' F) := (Finset.univ.erase i0).biUnion Abar
  have hAbar_card : Abar_all.card = (g - 1) * Nat.choose (r - a + a'') (a'' + 1) := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ j ∈ Finset.univ.erase i0, (Abar j).card = Nat.choose (r - a + a'') (a'' + 1) := by
        intro j hj
        have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
        simp only [Abar, hji, ↓reduceDIte]
        rw [Finset.card_image_of_injective _ (hmkPt_inj j hji), Finset.card_attach, hSfam_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro j hj k hk hjk
      exact hAbar_disj j k (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hk) hjk
  -- Step 3: Avoidance between `Abar_all` and `Bbar1`
  have havoid : ∀ p ∈ Abar_all, ∀ π ∈ Bbar1, ¬ (p.1 ≤ π.1) := by
    intro p hp π hπ hle
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
    simp only [Abar, hji, ↓reduceDIte, Finset.mem_image] at hpj
    rcases hpj with ⟨S, _, rfl⟩
    rcases Finset.mem_image.mp hπ with ⟨T, _, rfl⟩
    have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
    have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2
    have hFT := (Finset.mem_filter.mp T.2).2
    have hWle : globalImg L G j S.1 ≤ globalImg L G i0 T.1 := by
      intro y hy
      have hy' : πF y ∈ (globalImg L G i0 T.1).map πF := hle (Submodule.mem_map_of_mem hy)
      rcases Submodule.mem_map.mp hy' with ⟨z, hz, hzy⟩
      have hdiff : y - z ∈ LinearMap.ker πF := by
        rw [LinearMap.mem_ker, map_sub, hzy, sub_self]
      rw [hkerπF] at hdiff
      simpa using Submodule.add_mem _ (globalImg_mono L G i0 hFT hdiff) hz
    have hdisjW := globalImg_disjoint_cross_group (k₁ := h - 1) (k₂ := 1) hr (by omega) hMR
      (Ne.symm hji) (T := T.1) (S := S.1) (by omega) hScard
    have hbot : globalImg L G j S.1 = ⊥ := by rw [← inf_eq_right.mpr hWle, hdisjW]
    have hdim := (thm1a_subspace_multiplicity hg (by omega) ha hr (k := 1) le_rfl (by omega) hMR j).1 S.1 hScard
    rw [hbot, finrank_bot] at hdim
    omega
  -- Apply Lemma 1 and Eq. (6b) in `PG(d', F)`
  letI : Fintype (PGHyperplane d' F) := Fintype.ofFinite _
  have hAbar_ne : Abar_all.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : Abar_all.card = 0 := by rw [hemp]; rfl
    rw [hAbar_card] at h0
    have hpos1 : 0 < g - 1 := by omega
    have hpos2 : 0 < Nat.choose (r - a + a'') (a'' + 1) := by
      apply Nat.choose_pos
      have : a'' ≤ h' - 2 := min_le_right a (h' - 2)
      omega
    have := Nat.mul_pos hpos1 hpos2
    omega
  have hBbar1_ne : Bbar1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : Bbar1.card = 0 := by rw [hemp]; rfl
    rw [hBbar1_card] at h0
    have hpos : 0 < Nat.choose (r - a - h + h') (h' - 1) := Nat.choose_pos (by omega)
    omega
  have hlem := (lem1_avoidance (F := F) hd'2 Abar_all Bbar1 hAbar_ne hBbar1_ne havoid).2
  have hlam_pos : (0 : ℝ) < pgLam d' q := Nat.cast_pos.mpr (pgLam_pos hd'2)
  have hlemR : (pgLam d' q : ℝ) * (Abar_all.card : ℝ) * (Bbar1.card : ℝ) <
      (pgN d' q : ℝ) * ((q : ℝ) ^ (h' - 2)) := by
    have : d' - 1 = h' - 2 := by omega
    rw [← this]
    exact_mod_cast hlem
  have hdiv : (Abar_all.card : ℝ) * (Bbar1.card : ℝ) <
      ((pgN d' q : ℝ) / (pgLam d' q : ℝ)) * ((q : ℝ) ^ (h' - 2)) := by
    rw [← mul_div_right_comm, lt_div_iff₀ hlam_pos]
    linarith
  have hratio := pgN_div_pgLam_lt hd'2 hq2
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (h' - 2) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hbound : (Abar_all.card : ℝ) * (Bbar1.card : ℝ) < (q + 1 : ℝ) ^ 2 * (q : ℝ) ^ (h' - 2) :=
    lt_trans hdiv (mul_lt_mul_of_pos_right hratio hqpow_pos)
  rw [hAbar_card, hBbar1_card] at hbound
  push_cast at hbound
  linarith

/-- **Theorem 2(b) specialization** (`h ≥ a + 3`, setting `h' = a + 2`, Eq. (13)):
`(q + 1)^2 * q^a > (g - 1) * C(r, a + 1) * C(r - h + 2, a + 1)`. -/
theorem thm2b_quotient_opt {F : Type*} [Field F] [Fintype F] {g r h a : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a) (hha : a + 3 ≤ h) (hr : a + h ≤ r)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    let q := Fintype.card F
    ((q + 1 : ℝ) ^ 2 * (q : ℝ) ^ a) >
      ((g - 1 : ℕ) : ℝ) *
        ((Nat.choose r (a + 1) : ℝ) * (Nat.choose (r - h + 2) (a + 1) : ℝ)) := by
  have hres := thm2b_quotient_proj (h' := a + 2) hg (by omega) ha hr (by omega) (by omega) hMR
  have ha'' : min a (a + 2 - 2) = a := by simp
  have hr1 : r - a + a = r := by omega
  have hr2 : r - a - h + (a + 2) = r - h + 2 := by omega
  have ha2 : a + 2 - 2 = a := by omega
  have ha1 : a + 2 - 1 = a + 1 := by omega
  simpa only [ha'', min_self, hr1, hr2, ha2, ha1] using hres

/-- Elementary binomial lower bound valid for all `1 ≤ k ≤ n`:
`(n / k^2)^k ≤ C(n, k)`. -/
lemma choose_real_ge_pow (n k : ℕ) (hk : 1 ≤ k) (hnk : k ≤ n) :
    ((n : ℝ) / ((k : ℝ) ^ 2)) ^ k ≤ (Nat.choose n k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_fac : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast (show Nat.choose n k * Nat.factorial k = Nat.descFactorial n k by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
  have hfac_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hdesc_nat : ∀ m : ℕ, m ≤ k → n ^ m ≤ k ^ m * Nat.descFactorial n m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      rw [pow_succ, pow_succ, Nat.descFactorial_succ]
      have hstep : n ≤ k * (n - j) := by
        have h1 : n - k + 1 ≤ n - j := by omega
        have h2 : n + (k - 1) * (n - k) = k * (n - k + 1) := by
          zify [hk, hnk]; ring
        have h3 : n ≤ k * (n - k + 1) := by omega
        exact h3.trans (Nat.mul_le_mul_left k h1)
      have hih := ih (by omega)
      calc n ^ j * n
          ≤ (k ^ j * Nat.descFactorial n j) * (k * (n - j)) := Nat.mul_le_mul hih hstep
        _ = (k ^ j * k) * ((n - j) * Nat.descFactorial n j) := by ring
  have hdesc_ge : ((n : ℝ) / (k : ℝ)) ^ k ≤ (Nat.descFactorial n k : ℝ) := by
    have hnat : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.descFactorial n k : ℝ) := by
      exact_mod_cast hdesc_nat k le_rfl
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hdiv : ((n : ℝ) / ((k : ℝ) ^ 2)) ^ k = ((n : ℝ) / (k : ℝ)) ^ k / (k : ℝ) ^ k := by
    rw [← div_pow]; congr 1; field_simp
  rw [hdiv, div_le_iff₀ (by positivity)]
  calc ((n : ℝ) / (k : ℝ)) ^ k
      ≤ (Nat.descFactorial n k : ℝ) := hdesc_ge
    _ = (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) := hk_fac.symm
    _ ≤ (Nat.choose n k : ℝ) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)

/-- **Theorem 2(a) explicit-constant asymptotic form (Eq. (11))**:
For fixed `h ≥ 3`, there exists `c = c(h) > 0` (depending solely on `h`, hence in particular
only on `(a, h)` and solely on `h` for `h ≤ a + 2`) such that every `(gr, r, h, a)` MR-LRC
over `F_q` with `g ≥ 2, a ≥ 1, r ≥ a + h` satisfies
`q ≥ c * g^{1 / (2(h - 1))} * (r - a)^{1 + min(a, h - 2) / (h - 1)}`. -/
theorem thm2a_double_cs_asymp {h : ℕ} (hh : 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r a q : ℕ), 2 ≤ g → 1 ≤ a → a + h ≤ r →
      ExistsMRLRC q g r h a →
      c * (g : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) *
        ((r - a : ℕ) : ℝ) ^ (1 + ((min a (h - 2) : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)) ≤ (q : ℝ) := by
  have hh1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh2_pos : (0 : ℝ) < ((h - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  -- Uniform constant `K(h) > 0` (note `a' + 1 ≤ h - 1`, so `(1 / (h - 1)^2)^(h - 1) ≤ (1 / (a' + 1)^2)^(a' + 1)`)
  let K : ℝ := ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2)) *
    (1 / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) *
    (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (h - 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ ((1 : ℝ) / ((h - 1 : ℕ) : ℝ)), Real.rpow_pos_of_pos hK_pos _, ?_⟩
  intro g r a q hg ha hr hex
  have hq2 : 2 ≤ q := two_le_of_existsMRLRC hex
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hcs := thm2a_double_cs hg hh ha hr hMR
  dsimp only at hcs
  set qR : ℝ := (Fintype.card F : ℝ)
  set a' : ℕ := min a (h - 2)
  have ha'_ge1 : 1 ≤ a' := le_min ha (by omega)
  have ha'_le : a' ≤ h - 2 := min_le_right a (h - 2)
  have hq_pos : 0 < qR := Nat.cast_pos.mpr (by omega)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hra_pos : (0 : ℝ) < ((r - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Upper bound LHS: `(q + 1) * q^{h - 2} ≤ 2 * q^{h - 1}`
  have hq_ub : (qR + 1) * qR ^ (h - 2) ≤ 2 * qR ^ (h - 1) := by
    have hq1 : (1 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
    have hpow : qR ^ (h - 1) = qR * qR ^ (h - 2) := by
      rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
    rw [hpow]; nlinarith [pow_nonneg hq_pos.le (h - 2)]
  -- Lower bound `√g - 1 ≥ ((√2 - 1) / √2) * √g`
  have hsqrt_g : ((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ) ≤ Real.sqrt (g : ℝ) - 1 := by
    have hsg2 : Real.sqrt 2 ≤ Real.sqrt (g : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hg)
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
    nlinarith
  -- Lower bound `C(r - a - 1, h - 2)`
  have h1_base : ((r - a : ℕ) : ℝ) / (2 * ((h - 2 : ℕ) : ℝ) ^ 2) ≤
      ((r - a - 1 : ℕ) : ℝ) / ((h - 2 : ℕ) : ℝ) ^ 2 := by
    have hhalf : ((r - a : ℕ) : ℝ) ≤ 2 * ((r - a - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show r - a ≤ 2 * (r - a - 1) by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((h - 2 : ℕ) : ℝ)]
  have h1 : (((r - a : ℕ) : ℝ) / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) ≤
      (Nat.choose (r - a - 1) (h - 2) : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) h1_base (h - 2))
      (choose_real_ge_pow (r - a - 1) (h - 2) (by omega) (by omega))
  -- Lower bound `C(r - a + a', a' + 1)`
  have h2_base : ((r - a : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) ^ 2) ≤
      ((r - a + a' : ℕ) : ℝ) / (((a' + 1 : ℕ) : ℝ) ^ 2) := by
    have hnum : ((r - a : ℕ) : ℝ) ≤ ((r - a + a' : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right _ _)
    have hden : (((a' + 1 : ℕ) : ℝ) ^ 2) ≤ (((h - 1 : ℕ) : ℝ) ^ 2) := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show a' + 1 ≤ h - 1 by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden_pos : (0 : ℝ) < (((a' + 1 : ℕ) : ℝ) ^ 2) := by positivity
    nlinarith
  have h2 : (((r - a : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1) ≤
      (Nat.choose (r - a + a') (a' + 1) : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) h2_base (a' + 1))
      (choose_real_ge_pow (r - a + a') (a' + 1) (by omega) (by omega))
  -- Since `1 / (h - 1)^2 ≤ 1`, `(1 / (h - 1)^2)^(h - 1) ≤ (1 / (h - 1)^2)^(a' + 1)`
  have hfac_mono : (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (h - 1) ≤
      (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1) := by
    apply pow_le_pow_of_le_one (by positivity)
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h - 1 by omega)
      nlinarith
    · omega
  -- Combine into `K * √g * (r - a)^{h - 1 + a'} ≤ q^{h - 1}`
  have hcomb : K * Real.sqrt (g : ℝ) * ((r - a : ℕ) : ℝ) ^ (h - 1 + a') ≤ qR ^ (h - 1) := by
    have hpow_split : ((r - a : ℕ) : ℝ) ^ (h - 1 + a') =
        ((r - a : ℕ) : ℝ) ^ (h - 2) * ((r - a : ℕ) : ℝ) ^ (a' + 1) := by
      rw [← pow_add]; congr 1; omega
    have hprod_lb :
        (((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ)) *
          (((((r - a : ℕ) : ℝ) / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2)) *
           ((((r - a : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1))) ≤
        (Real.sqrt (g : ℝ) - 1) *
          ((Nat.choose (r - a - 1) (h - 2) : ℝ) * (Nat.choose (r - a + a') (a' + 1) : ℝ)) := by
      apply mul_le_mul hsqrt_g (mul_le_mul h1 h2 (by positivity) (by positivity))
        (by positivity) (le_trans (by positivity) hsqrt_g)
    have hlhs_le :
        2 * (K * Real.sqrt (g : ℝ) * ((r - a : ℕ) : ℝ) ^ (h - 1 + a')) ≤
        (((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ)) *
          (((((r - a : ℕ) : ℝ) / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2)) *
           ((((r - a : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1))) := by
      rw [hpow_split, div_eq_mul_one_div ((r - a : ℕ) : ℝ), div_eq_mul_one_div ((r - a : ℕ) : ℝ),
        mul_pow, mul_pow]
      dsimp only [K]
      have hfactor :
          2 * (((Real.sqrt 2 - 1) / (2 * Real.sqrt 2)) *
            (1 / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) *
            (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (h - 1) *
            Real.sqrt (g : ℝ) *
            (((r - a : ℕ) : ℝ) ^ (h - 2) * ((r - a : ℕ) : ℝ) ^ (a' + 1))) =
          (((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ) *
            (((r - a : ℕ) : ℝ) ^ (h - 2) * (1 / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2)) *
            ((r - a : ℕ) : ℝ) ^ (a' + 1)) * (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (h - 1) := by ring
      have hrhs_eq :
          (((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ)) *
            ((((r - a : ℕ) : ℝ) ^ (h - 2) * (1 / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2)) *
             (((r - a : ℕ) : ℝ) ^ (a' + 1) * (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1))) =
          (((Real.sqrt 2 - 1) / Real.sqrt 2) * Real.sqrt (g : ℝ) *
            (((r - a : ℕ) : ℝ) ^ (h - 2) * (1 / (2 * ((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2)) *
            ((r - a : ℕ) : ℝ) ^ (a' + 1)) * (1 / (((h - 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1) := by ring
      rw [hfactor, hrhs_eq]
      exact mul_le_mul_of_nonneg_left hfac_mono (by positivity)
    linarith
  -- Raise both sides of `hcomb` to the power `1 / (h - 1)`
  have hrpow := Real.rpow_le_rpow (by positivity) hcomb (by positivity : (0 : ℝ) ≤ 1 / ((h - 1 : ℕ) : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hg_pos.le, ← Real.rpow_natCast ((r - a : ℕ) : ℝ),
    ← Real.rpow_mul hra_pos.le, ← Real.rpow_natCast qR, ← Real.rpow_mul hq_pos.le] at hrpow
  have hexp_q : ((h - 1 : ℕ) : ℝ) * (1 / ((h - 1 : ℕ) : ℝ)) = 1 := mul_one_div_cancel hh1_pos.ne'
  have hexp_g : (1 / 2 : ℝ) * (1 / ((h - 1 : ℕ) : ℝ)) = 1 / (2 * ((h - 1 : ℕ) : ℝ)) := by ring
  have hexp_r : ((h - 1 + a' : ℕ) : ℝ) * (1 / ((h - 1 : ℕ) : ℝ)) =
      1 + (a' : ℝ) / ((h - 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hh1_pos.ne']
  rw [hexp_q, Real.rpow_one, hexp_g, hexp_r] at hrpow
  exact hrpow

/-- **Theorem 2(a) `qStar` form of Eq. (11)**. -/
theorem thm2a_double_cs_asymp_qStar {h : ℕ} (hh : 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r a : ℕ), 2 ≤ g → 1 ≤ a → a + h ≤ r →
      (∃ q, ExistsMRLRC q g r h a) →
      c * (g : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) *
        ((r - a : ℕ) : ℝ) ^ (1 + ((min a (h - 2) : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)) ≤
        (qStar g r h a : ℝ) := by
  rcases thm2a_double_cs_asymp hh with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun g r a hg ha hr hne => ?_⟩
  have hmem : ExistsMRLRC (qStar g r h a) g r h a := Nat.sInf_mem (s := {q | ExistsMRLRC q g r h a}) hne
  exact hbound g r a (qStar g r h a) hg ha hr hmem

/-- **Theorem 2(b) explicit-constant asymptotic form**:
For fixed `a ≥ 1, h ≥ a + 3`, there exists `c = c(a, h) > 0` such that every `(gr, r, h, a)` MR-LRC
over `F_q` with `g ≥ 2, r ≥ a + h` satisfies
`q ≥ c * (g - 1)^{1 / (a + 2)} * r^{2 - 2 / (a + 2)}`. -/
theorem thm2b_quotient_opt_asymp {a h : ℕ} (ha : 1 ≤ a) (hha : a + 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r q : ℕ), 2 ≤ g → a + h ≤ r →
      ExistsMRLRC q g r h a →
      c * ((g - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((a + 2 : ℕ) : ℝ)) *
        (r : ℝ) ^ (2 - (2 : ℝ) / ((a + 2 : ℕ) : ℝ)) ≤ (q : ℝ) := by
  have ha2_pos : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := (1 / 4) *
    (1 / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) *
    (1 / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ ((1 : ℝ) / ((a + 2 : ℕ) : ℝ)), Real.rpow_pos_of_pos hK_pos _, ?_⟩
  intro g r q hg hr hex
  have hq2 : 2 ≤ q := two_le_of_existsMRLRC hex
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hopt := thm2b_quotient_opt hg ha hha hr hMR
  dsimp only at hopt
  set qR : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < qR := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `(q + 1)^2 * q^a ≤ 4 * q^{a + 2}`
  have hq_ub : (qR + 1) ^ 2 * qR ^ a ≤ 4 * qR ^ (a + 2) := by
    have hq1 : (1 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
    have hpow : qR ^ (a + 2) = qR ^ 2 * qR ^ a := by rw [pow_add]; ring
    have hsq : (qR + 1) ^ 2 ≤ 4 * qR ^ 2 := by nlinarith
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hq_pos.le a)
  -- `r ≤ h * (r - h + 2)` since `(h - 1) * r ≥ (h - 1) * (a + h) ≥ (h - 1) * (h + 1) = h^2 - 1 > h^2 - 2h`
  have hr_div_h : (r : ℝ) ≤ (h : ℝ) * ((r - h + 2 : ℕ) : ℝ) := by
    have hnat : r ≤ h * (r - h + 2) := by
      have h1 : (h - 1) * (h + 1) ≤ (h - 1) * r := Nat.mul_le_mul_left (h - 1) (by omega)
      zify [show 1 ≤ h by omega, show h ≤ r by omega] at h1 ⊢
      nlinarith
    exact_mod_cast hnat
  have h1 : ((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) ≤ (Nat.choose r (a + 1) : ℝ) :=
    choose_real_ge_pow r (a + 1) (by omega) (by omega)
  have h2_base : (r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)) ≤
      ((r - h + 2 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((a + 1 : ℕ) : ℝ)]
  have h2 : ((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1) ≤
      (Nat.choose (r - h + 2) (a + 1) : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) h2_base (a + 1))
      (choose_real_ge_pow (r - h + 2) (a + 1) (by omega) (by omega))
  have hcomb : K * ((g - 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * a + 2) ≤ qR ^ (a + 2) := by
    have hprod_lb :
        ((g - 1 : ℕ) : ℝ) *
          ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
           (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1))) ≤
        ((g - 1 : ℕ) : ℝ) *
          ((Nat.choose r (a + 1) : ℝ) * (Nat.choose (r - h + 2) (a + 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hg1_pos.le
    have hpow_eq :
        4 * (K * ((g - 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * a + 2)) =
        ((g - 1 : ℕ) : ℝ) *
          ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
           (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1))) := by
      have hexp : (a + 1) + (a + 1) = 2 * a + 2 := by omega
      rw [← hexp, pow_add, div_eq_mul_one_div (r : ℝ), div_eq_mul_one_div (r : ℝ), mul_pow, mul_pow]
      dsimp only [K]; ring
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hcomb (by positivity : (0 : ℝ) ≤ 1 / ((a + 2 : ℕ) : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le hg1_pos.le,
    ← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul hr_pos.le,
    ← Real.rpow_natCast qR, ← Real.rpow_mul hq_pos.le] at hrpow
  have hexp_q : ((a + 2 : ℕ) : ℝ) * (1 / ((a + 2 : ℕ) : ℝ)) = 1 := mul_one_div_cancel ha2_pos.ne'
  have hexp_r : ((2 * a + 2 : ℕ) : ℝ) * (1 / ((a + 2 : ℕ) : ℝ)) =
      2 - (2 : ℝ) / ((a + 2 : ℕ) : ℝ) := by
    push_cast; field_simp [ha2_pos.ne']; ring
  rw [hexp_q, Real.rpow_one, hexp_r] at hrpow
  exact hrpow

/-- **Theorem 2(b) uniform `Ω_h(r^{4/3})` form**:
For fixed `h ≥ 4`, there exists `c = c(h) > 0` such that for all `g ≥ 2, a ≥ 1` with `h ≥ a + 3`
and `r ≥ a + h`, every `(gr, r, h, a)` MR-LRC over `F_q` satisfies `c * r^{4/3} ≤ q`. -/
theorem thm2b_quotient_opt_uniform_r43 {h : ℕ} (hh : 4 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r a q : ℕ), 2 ≤ g → 1 ≤ a → a + 3 ≤ h → a + h ≤ r →
      ExistsMRLRC q g r h a → c * (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (q : ℝ) := by
  -- Uniform lower bound over all `1 ≤ a ≤ h - 3` using `K₀(h) ≤ K(a, h)`
  have hh2_pos : (0 : ℝ) < ((h - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  let K0 : ℝ := (1 / 4) *
    (1 / (((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) *
    (1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2))) ^ (h - 2)
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  have hK0_le1 : K0 ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h - 2 by omega)
    have h2 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have hf1 : 1 / (((h - 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hf2 : 1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hp1 : (1 / (((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) ≤ 1 := pow_le_one₀ (by positivity) hf1
    have hp2 : (1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2))) ^ (h - 2) ≤ 1 := pow_le_one₀ (by positivity) hf2
    dsimp only [K0]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (((h - 2 : ℕ) : ℝ) ^ 2)) (h - 2)]
  refine ⟨K0 ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hK0_pos _, ?_⟩
  intro g r a q hg ha hha hr hex
  -- Re-apply `thm2b_quotient_opt` directly with `K0 ≤ K(a, h)`
  have hq2 : 2 ≤ q := two_le_of_existsMRLRC hex
  rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hopt := thm2b_quotient_opt hg ha hha hr hMR
  dsimp only at hopt
  set qR : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < qR := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hg1_ge1 : (1 : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ g - 1 by omega)
  have ha2_pos : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `K0 * r^{2a + 2} ≤ q^{a + 2}`
  have hK0_le_K : K0 ≤ (1 / 4) *
      (1 / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) *
      (1 / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1) := by
    have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (show a + 1 ≤ h - 2 by omega)
    have h1a : 1 / (((h - 2 : ℕ) : ℝ) ^ 2) ≤ 1 / (((a + 1 : ℕ) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ha1_le 2)
    have h2a : 1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2)) ≤ 1 / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha1_le 2) hh_pos.le)
    have hge1_h2 : (1 : ℝ) ≤ ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h - 2 by omega)
    have hge1_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have hle1_1 : 1 / (((h - 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hle1_2 : 1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hp1 : (1 / (((h - 2 : ℕ) : ℝ) ^ 2)) ^ (h - 2) ≤ (1 / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) :=
      le_trans (pow_le_pow_of_le_one (by positivity) hle1_1 (by omega : a + 1 ≤ h - 2))
        (pow_le_pow_left₀ (by positivity) h1a (a + 1))
    have hp2 : (1 / ((h : ℝ) * (((h - 2 : ℕ) : ℝ) ^ 2))) ^ (h - 2) ≤
        (1 / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1) :=
      le_trans (pow_le_pow_of_le_one (by positivity) hle1_2 (by omega : a + 1 ≤ h - 2))
        (pow_le_pow_left₀ (by positivity) h2a (a + 1))
    dsimp only [K0]
    have hmul := mul_le_mul hp1 hp2 (by positivity) (by positivity)
    linarith
  have hq_ub : (qR + 1) ^ 2 * qR ^ a ≤ 4 * qR ^ (a + 2) := by
    have hq1 : (1 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
    have hpow : qR ^ (a + 2) = qR ^ 2 * qR ^ a := by rw [pow_add]; ring
    have hsq : (qR + 1) ^ 2 ≤ 4 * qR ^ 2 := by nlinarith
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hq_pos.le a)
  have hr_div_h : (r : ℝ) ≤ (h : ℝ) * ((r - h + 2 : ℕ) : ℝ) := by
    have hnat : r ≤ h * (r - h + 2) := by
      have h1 : (h - 1) * (h + 1) ≤ (h - 1) * r := Nat.mul_le_mul_left (h - 1) (by omega)
      zify [show 1 ≤ h by omega, show h ≤ r by omega] at h1 ⊢
      nlinarith
    exact_mod_cast hnat
  have h1 : ((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) ≤ (Nat.choose r (a + 1) : ℝ) :=
    choose_real_ge_pow r (a + 1) (by omega) (by omega)
  have h2 : ((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1) ≤
      (Nat.choose (r - h + 2) (a + 1) : ℝ) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ (a + 1))
      (choose_real_ge_pow (r - h + 2) (a + 1) (by omega) (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((a + 1 : ℕ) : ℝ)]
  have hcomb : K0 * (r : ℝ) ^ (2 * a + 2) ≤ qR ^ (a + 2) := by
    have hprod_lb :
        ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
         (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1))) ≤
        ((g - 1 : ℕ) : ℝ) *
          ((Nat.choose r (a + 1) : ℝ) * (Nat.choose (r - h + 2) (a + 1) : ℝ)) := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
            (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1)))
          = 1 * ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
            (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1))) := (one_mul _).symm
        _ ≤ ((g - 1 : ℕ) : ℝ) *
            ((Nat.choose r (a + 1) : ℝ) * (Nat.choose (r - h + 2) (a + 1) : ℝ)) :=
          mul_le_mul hg1_ge1 hm (by positivity) (by positivity)
    have hpow_eq :
        4 * (((1 / 4) * (1 / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) *
          (1 / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1)) * (r : ℝ) ^ (2 * a + 2)) =
        ((((r : ℝ) / (((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1)) *
         (((r : ℝ) / ((h : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2))) ^ (a + 1))) := by
      have hexp : (a + 1) + (a + 1) = 2 * a + 2 := by omega
      rw [← hexp, pow_add, div_eq_mul_one_div (r : ℝ), div_eq_mul_one_div (r : ℝ), mul_pow, mul_pow]
      ring
    have hK_mul := mul_le_mul_of_nonneg_right hK0_le_K (pow_nonneg (by linarith : (0 : ℝ) ≤ r) (2 * a + 2))
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hcomb (by positivity : (0 : ℝ) ≤ 1 / ((a + 2 : ℕ) : ℝ))
  rw [Real.mul_rpow hK0_pos.le (by positivity),
    ← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ r),
    ← Real.rpow_natCast qR, ← Real.rpow_mul hq_pos.le] at hrpow
  have hexp_q : ((a + 2 : ℕ) : ℝ) * (1 / ((a + 2 : ℕ) : ℝ)) = 1 := mul_one_div_cancel ha2_pos.ne'
  rw [hexp_q, Real.rpow_one] at hrpow
  -- Compare `K0^(1/3) ≤ K0^(1/(a+2))` and `r^(4/3) ≤ r^((2a+2)/(a+2))`
  have hK0_mono : K0 ^ ((1 : ℝ) / 3) ≤ K0 ^ ((1 : ℝ) / ((a + 2 : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hK0_pos hK0_le1
    have : (3 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ a + 2 by omega)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hr_mono : (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * (1 / ((a + 2 : ℕ) : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hr_ge1
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) ha2_pos]
    push_cast
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith
  exact le_trans (mul_le_mul hK0_mono hr_mono (by positivity) (by positivity)) hrpow

end DoubleCS

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
