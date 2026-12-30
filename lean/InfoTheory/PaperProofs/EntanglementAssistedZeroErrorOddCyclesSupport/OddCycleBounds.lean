import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.IndefiniteRemainder
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.OddCycleSlack
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 1(a)–(c): Odd-Cycle Strong-Power Alternation Criterion and Bounds

Formalizes Theorem 1(a)–(c) and Appendix A of the paper:
- `theorem_odd_cycles_a`: Alternation criterion (equation (8)) for `C_n^{⊠ k}`.
- `theorem_odd_cycles_b`: Uniform square bound `\alpha_*(C_n^{⊠ 2}) ≤ (n^2 - 9)/4` for odd `n ≥ 7`,
  and exact evaluations `\alpha_*(C_7^{⊠ 2}) = 10` and `\alpha_*(C_9^{⊠ 2}) = 18`.
- `theorem_odd_cycles_c`: Unbounded polynomial deficit `\alpha_*(C_n^{⊠ k}) ≤ \vartheta(C_n)^k - (6/25) n^{k-2}/2^k`
  for `k ≥ 3`, odd `n ≥ 6k`, plus the `(1 - o(1)) n^{k-2}/2^k` asymptotic bound as `k / n → 0`.
-/

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

private instance (n : ℕ) [NeZero n] : DecidableRel (cycleGraph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x - y = 1 ∨ y - x = 1)))

private instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (strongPower G k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∀ s : Fin k, x s = y s ∨ G.Adj (x s) (y s)))

private def mk7 (r c : ZMod 7) : Fin 2 → ZMod 7 := fun i => if i = 0 then r else c

private def S7 : Finset (Fin 2 → ZMod 7) :=
  {mk7 0 0, mk7 0 2, mk7 1 4, mk7 2 0, mk7 2 2,
   mk7 3 4, mk7 4 1, mk7 4 6, mk7 5 3, mk7 6 5}

private lemma S7_indep : IsIndepSet (strongPower (cycleGraph 7) 2) S7 := by
  unfold IsIndepSet; decide

private lemma S7_card : S7.card = 10 := by decide

private def mk9 (r c : ZMod 9) : Fin 2 → ZMod 9 := fun i => if i = 0 then r else c

private def S9 : Finset (Fin 2 → ZMod 9) :=
  Finset.univ.biUnion (fun i : ZMod 9 => {mk9 i (2 * i), mk9 i (2 * i + 4)})

private lemma S9_indep : IsIndepSet (strongPower (cycleGraph 9) 2) S9 := by
  intro u hu v hv hadj
  simp only [S9, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hu hv
  obtain ⟨i, rfl | rfl⟩ := hu <;> obtain ⟨j, rfl | rfl⟩ := hv
  · have hcheck : ∀ i j : ZMod 9, ¬ (strongPower (cycleGraph 9) 2).Adj (mk9 i (2 * i)) (mk9 j (2 * j)) := by decide
    exact hcheck i j hadj
  · have hcheck : ∀ i j : ZMod 9, ¬ (strongPower (cycleGraph 9) 2).Adj (mk9 i (2 * i)) (mk9 j (2 * j + 4)) := by decide
    exact hcheck i j hadj
  · have hcheck : ∀ i j : ZMod 9, ¬ (strongPower (cycleGraph 9) 2).Adj (mk9 i (2 * i + 4)) (mk9 j (2 * j)) := by decide
    exact hcheck i j hadj
  · have hcheck : ∀ i j : ZMod 9, ¬ (strongPower (cycleGraph 9) 2).Adj (mk9 i (2 * i + 4)) (mk9 j (2 * j + 4)) := by decide
    exact hcheck i j hadj

private lemma S9_card : S9.card = 18 := by decide

open scoped BigOperators Matrix ComplexOrder Classical

/-- Submultiplicativity of `lovaszTheta` on strong powers: `\vartheta(G^{⊠ k}) ≤ \vartheta(G)^k`. -/
lemma lovaszTheta_strongPower_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) : lovaszTheta (strongPower G k) ≤ (lovaszTheta G) ^ k := by
  have h1 : 1 ≤ lovaszTheta G := by
    have := (prop_hierarchy_a G).1
    have h_ind : (1 : ℝ) ≤ (indepNumber G : ℝ) := by exact_mod_cast Known.one_le_indepNumber G
    linarith [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  have hlt_pos : 0 < lovaszTheta G := by linarith
  -- For any `t` feasible for `lovaszTheta G`, `t^k` is feasible for `lovaszTheta (strongPower G k)`
  have hpow_le : ∀ t ∈ { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep G d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      lovaszTheta (strongPower G k) ≤ t ^ k := by
    rintro t ⟨d, u, c, hu, hc, ht⟩
    have hfeas := Known.lovaszTheta_feasible_strongPower hu hc ht k
    obtain ⟨u', c', hu', hc', ht'⟩ := hfeas
    exact csInf_le (Known.lovaszTheta_set_bddBelow (strongPower G k)) ⟨d ^ k, u', c', hu', hc', ht'⟩
  -- Since `t ↦ t^k` is continuous and monotone on `[0, ∞)`, taking `sInf` gives `≤ (lovaszTheta G)^k`
  by_contra hgt
  push_neg at hgt
  have hroot : lovaszTheta G < (lovaszTheta (strongPower G k)) ^ ((1 : ℝ) / (k : ℝ)) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero] at hgt
      have hcard1 : Fintype.card (Fin 0 → V) = 1 := by simp
      have hle1 : lovaszTheta (strongPower G 0) ≤ 1 := by
        apply csInf_le (Known.lovaszTheta_set_bddBelow (strongPower G 0))
        refine ⟨1, fun _ _ => 1, fun _ => 1, ⟨fun _ => by simp, fun x y hxy _ =>
          absurd (Subsingleton.elim x y) hxy⟩, by simp, fun _ => by simp⟩
      linarith
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have htheta_pos : 0 < lovaszTheta (strongPower G k) := by
        have := (prop_hierarchy_a (strongPower G k)).1
        have h_ind : (1 : ℝ) ≤ (indepNumber (strongPower G k) : ℝ) := by
          exact_mod_cast Known.one_le_indepNumber (strongPower G k)
        linarith [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
      rw [← Real.rpow_lt_rpow_iff (le_of_lt hlt_pos) (Real.rpow_nonneg (le_of_lt htheta_pos) _) hk_pos,
        ← Real.rpow_mul (le_of_lt htheta_pos), one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one,
        Real.rpow_natCast]
      exact hgt
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt (Known.lovaszTheta_set_nonempty G) hroot
  have ht_pos : 0 < t := lt_of_lt_of_le hlt_pos (csInf_le (Known.lovaszTheta_set_bddBelow G) ht_mem)
  have hle_tk := hpow_le t ht_mem
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero] at hle_tk hgt; exact absurd hgt (not_lt_of_ge hle_tk)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have htheta_pos : 0 < lovaszTheta (strongPower G k) := by
      have := (prop_hierarchy_a (strongPower G k)).1
      have h_ind : (1 : ℝ) ≤ (indepNumber (strongPower G k) : ℝ) := by
        exact_mod_cast Known.one_le_indepNumber (strongPower G k)
      linarith [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
    have htk_lt : t ^ k < lovaszTheta (strongPower G k) := by
      have h := Real.rpow_lt_rpow (le_of_lt ht_pos) ht_lt hk_pos
      rwa [← Real.rpow_mul (le_of_lt htheta_pos), one_div_mul_cancel (ne_of_gt hk_pos),
        Real.rpow_one, Real.rpow_natCast] at h
    linarith

/-- Discarding extra messages from an EA zero-error code of size `m₂ ≥ m₁ > 0`. -/
lemma eaCode_restrict_m {V : Type*} [Fintype V] {G : SimpleGraph V} {m₁ m₂ d : ℕ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂) (code : EAZeroErrorCode G m₂ d) :
    Nonempty (EAZeroErrorCode G m₁ d) :=
  ⟨{ hm := hm₁
     hd := code.hd
     S := fun i x => code.S ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ x
     H := code.H
     pos := fun i x => code.pos ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ x
     sum_eq := fun i => code.sum_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
     trace_H := code.trace_H
     ortho := fun i j x y hij hxy =>
       code.ortho ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ x y
         (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) hxy }⟩

/-- If `m ≤ alphaStar G` and `0 < m`, there exists an `EAZeroErrorCode G m d`. -/
lemma exists_eaCode_of_le_alphaStar {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {m : ℕ} (hm : 0 < m) (hle : m ≤ alphaStar G) :
    ∃ d : ℕ, Nonempty (EAZeroErrorCode G m d) := by
  have hne : { k : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode G k d) }.Nonempty := by
    have h1 : 1 ≤ alphaStar G := (one_le_alphaQ G).trans (alphaQ_le_alphaStar G)
    by_contra h
    have heq : alphaStar G = 0 := by unfold alphaStar; rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
    omega
  obtain ⟨d, ⟨code⟩⟩ := Nat.sSup_mem hne (alphaStar_bddAbove G)
  exact ⟨d, eaCode_restrict_m hm hle code⟩

/-! ## Theorem 1(a): Odd-Cycle Strong-Power Alternation Criterion -/

/-- Theorem 1(a): Alternation criterion for any EA zero-error code of size `m ≤ \vartheta(C_n)^k`
    on `C_n^{⊠ k}` (`k ≥ 2`, odd `n ≥ 5`). -/
theorem theorem_odd_cycles_a {n k m d : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) (hk : 2 ≤ k)
    (code : EAZeroErrorCode (strongPower (cycleGraph n) k) m d)
    (hm_le : (m : ℝ) ≤ (oddCycleTheta n) ^ k) :
    let h := oddCycleH n
    let t := oddCycleTheta n
    let a := (2 : ℝ) ^ (k - 1) * (m : ℝ) / (n : ℝ) ^ k
    let u_max := (2 : ℝ) ^ k / (n : ℝ) ^ k * ((m : ℝ) * (1 - (m : ℝ) / t ^ k) / (2 * (1 - h)))
    a < 1 / 2 ∧
    ∃ u ∈ Set.Icc (0 : ℝ) u_max,
      1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) ≤
        (n : ℝ) * (1 - 2 * a) + (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
  haveI : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have ht_pos : 0 < oddCycleTheta n := oddCycleTheta_pos hn3
  intro h t a u_max
  -- First show `2 * a < 1`, hence `a < 1/2`
  have h2a_lt_one : 2 * a < 1 := by
    have h2a_eq : 2 * a = (2 : ℝ) ^ k * (m : ℝ) / (n : ℝ) ^ k := by
      simp only [a]
      have hk1 : k = (k - 1) + 1 := by omega
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by conv_lhs => rw [hk1, pow_succ]
      rw [h2k]; ring
    rw [h2a_eq]
    have hstep : (2 : ℝ) ^ k * (m : ℝ) / (n : ℝ) ^ k ≤ (2 * t / (n : ℝ)) ^ k := by
      rw [div_pow, mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by positivity)) (le_of_lt hnk_pos)
    have hlt1 : (2 * t / (n : ℝ)) ^ k < 1 :=
      pow_lt_one₀ (by positivity) (two_mul_oddCycleTheta_div_n_lt_one hn3) (by omega)
    linarith
  refine ⟨by linarith, ?_⟩
  -- Symmetrize and normalize the code
  obtain ⟨D, ⟨scode⟩⟩ := exists_symNormalizedCode code
  have hH_pos : scode.H.PosSemidef := by
    have i0 : Fin m := ⟨0, scode.hm⟩
    rw [← scode.sum_eq i0]
    exact posSemidef_sum Finset.univ _ (fun x _ => scode.pos i0 x)
  let W : (Fin k → ZMod n) → Matrix (Fin D) (Fin D) ℂ := fun x => ∑ i : Fin m, scode.S i x
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let slice : ZMod n → Finset (Fin k → ZMod n) := fun j =>
    Finset.univ.filter (fun x => (∀ s : Fin k, s ≠ lastIdx → x s = 0 ∨ x s = 1) ∧ x lastIdx = j)
  let pairClique : ZMod n → Finset (Fin k → ZMod n) := fun j =>
    Finset.univ.filter (fun x => (∀ s : Fin k, s ≠ lastIdx → x s = 0 ∨ x s = 1) ∧
      (x lastIdx = j ∨ x lastIdx = j + 1))
  let B : ZMod n → Matrix (Fin D) (Fin D) ℂ := fun j => ∑ x ∈ slice j, W x
  let BK : ZMod n → Matrix (Fin D) (Fin D) ℂ := fun j => ∑ x ∈ pairClique j, W x
  have h01_ne : (0 : ZMod n) ≠ 1 := by
    intro h0; have hval := congrArg ZMod.val h0; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hval; omega
  -- `pairClique j` is the disjoint union of `slice j` and `slice (j + 1)`, so `BK j = B j + B (j + 1)`
  have hBK_eq : ∀ j : ZMod n, BK j = B j + B (j + 1) := by
    intro j
    have hdisj : Disjoint (slice j) (slice (j + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact h01_ne (by linear_combination hx2.2 - hx1.2)
    have hunion : pairClique j = slice j ∪ slice (j + 1) := by
      ext x; simp only [pairClique, slice, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    simp only [BK, B, hunion, Finset.sum_union hdisj]
  -- Apply Lemma 2(a) to `K = pairClique 0` and `K0 = slice 0`
  have hslack := lemma_slack_sym hn_odd hn5 hk scode hm_le
  have hK_eq : pairClique 0 = Finset.univ.filter (fun x : Fin k → ZMod n => ∀ s : Fin k, x s = 0 ∨ x s = 1) := by
    ext x
    simp only [pairClique, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    exact ⟨fun ⟨h1, h2⟩ s => if hs : s = lastIdx then hs ▸ h2 else h1 s hs,
           fun h1 => ⟨fun s _ => h1 s, h1 lastIdx⟩⟩
  have hK0_eq : slice 0 = Finset.univ.filter (fun x : Fin k → ZMod n =>
      (∀ s : Fin k, x s = 0 ∨ x s = 1) ∧ x lastIdx = 0) := by
    ext x
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun s => if hs : s = lastIdx then Or.inl (hs ▸ h2) else h1 s hs, h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun s _ => h1 s, h2⟩⟩
  rw [← hK_eq, ← hK0_eq] at hslack
  -- Helper: any clique `C` of `C_n^{⊠ k}` satisfies Lemma 1 hypotheses with `A_i = ∑_{x ∈ C} S_{i,x}`
  have hclique_A : ∀ (C : Finset (Fin k → ZMod n)),
      (∀ x ∈ C, ∀ y ∈ C, adjOrEq (strongPower (cycleGraph n) k) x y) →
      let A : Fin m → Matrix (Fin D) (Fin D) ℂ := fun i => ∑ x ∈ C, scode.S i x
      (∀ i, (A i).PosSemidef) ∧ (∀ i, (scode.H - A i).PosSemidef) ∧
      (∀ i j, i ≠ j → A i * A j = 0) ∧ (∑ i : Fin m, A i = ∑ x ∈ C, W x) := by
    intro C hC A
    refine ⟨fun i => posSemidef_sum C _ (fun x _ => scode.pos i x),
            fun i => ?_, fun i j hij => ?_, ?_⟩
    · have hdiff : scode.H - A i = ∑ x ∈ Finset.univ.filter (fun x => x ∉ C), scode.S i x := by
        rw [← scode.sum_eq i]
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → ZMod n))
          (fun x => x ∈ C) (fun x => scode.S i x)).symm
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsp
        rw [hsp]; simp only [A]; abel
      rw [hdiff]
      exact posSemidef_sum _ _ (fun x _ => scode.pos i x)
    · simp only [A]
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero; intro y hy
      exact scode.ortho i j x y hij (hC x hx y hy)
    · simp only [A, W]; exact Finset.sum_comm
  have hpair_clique : ∀ j : ZMod n, ∀ x ∈ pairClique j, ∀ y ∈ pairClique j,
      adjOrEq (strongPower (cycleGraph n) k) x y := by
    intro j x hx y hy
    simp only [pairClique, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨hxy, fun s => ?_⟩
      by_cases hs : s = lastIdx
      · subst hs
        rcases hx.2 with hx0 | hx1 <;> rcases hy.2 with hy0 | hy1
        · exact Or.inl (hx0.trans hy0.symm)
        · exact Or.inr ⟨by rw [hx0, hy1]; intro h0; exact h01_ne (by linear_combination h0),
                        Or.inr (by rw [hx0, hy1]; ring)⟩
        · exact Or.inr ⟨by rw [hx1, hy0]; intro h0; exact h01_ne (by linear_combination -h0),
                        Or.inl (by rw [hx1, hy0]; ring)⟩
        · exact Or.inl (hx1.trans hy1.symm)
      · rcases hx.1 s hs with hx0 | hx1 <;> rcases hy.1 s hs with hy0 | hy1
        · exact Or.inl (hx0.trans hy0.symm)
        · exact Or.inr ⟨by rw [hx0, hy1]; exact h01_ne, Or.inr (by rw [hx0, hy1]; ring)⟩
        · exact Or.inr ⟨by rw [hx1, hy0]; exact h01_ne.symm, Or.inl (by rw [hx1, hy0]; ring)⟩
        · exact Or.inl (hx1.trans hy1.symm)
  have hslice_clique : ∀ j : ZMod n, ∀ x ∈ slice j, ∀ y ∈ slice j,
      adjOrEq (strongPower (cycleGraph n) k) x y := by
    intro j x hx y hy
    apply hpair_clique j
    · simp only [pairClique, slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, Or.inl hx.2⟩
    · simp only [pairClique, slice, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy.1, Or.inl hy.2⟩
  -- Translation invariance of `Tr(H * BK j)` and `d_{BK j}`
  let shiftJ : ZMod n → (Fin k → ZMod n) := fun j s => if s = lastIdx then j else 0
  have hpair_shift : ∀ j : ZMod n, pairClique j = (pairClique 0).image (fun x => x + shiftJ j) := by
    intro j; ext y
    simp only [pairClique, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, zero_add]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨y - shiftJ j, ⟨fun s hs => by simp [shiftJ, hs]; exact h1 s hs, ?_⟩, sub_add_cancel y _⟩
      simp only [Pi.sub_apply, shiftJ, ↓reduceIte]
      rcases h2 with h2 | h2
      · exact Or.inl (by rw [h2]; ring)
      · exact Or.inr (by rw [h2]; ring)
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun s hs => by simp [shiftJ, hs]; exact h1 s hs, ?_⟩
      simp only [Pi.add_apply, shiftJ, ↓reduceIte]
      rcases h2 with h2 | h2
      · exact Or.inl (by rw [h2]; ring)
      · exact Or.inr (by rw [h2]; ring)
  have hHBK_j : ∀ j : ZMod n, (scode.H * BK j).trace.re = 2 * a := by
    intro j
    have h1 : (scode.H * BK j).trace.re = (scode.H * BK 0).trace.re := by
      simp only [BK, hpair_shift j, Finset.sum_image (fun x _ y _ h => add_right_cancel h),
        Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _
      exact scode.trans_H_W x (shiftJ j)
    rw [h1, hslack.1]
    simp only [a]
    have hk1 : k = (k - 1) + 1 := by omega
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by conv_lhs => rw [hk1, pow_succ]
    rw [h2k]; ring
  have hdBK_j : ∀ j : ZMod n, ((scode.H - BK j) * BK j).trace.re = ((scode.H - BK 0) * BK 0).trace.re := by
    intro j
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1 : (scode.H * BK j).trace.re = (scode.H * BK 0).trace.re := by
      rw [hHBK_j j, hHBK_j 0]
    have h2 : (BK j * BK j).trace.re = (BK 0 * BK 0).trace.re := by
      simp only [BK, hpair_shift j, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      exact scode.trans_W_W x y (shiftJ j)
    linarith
  -- Set `u := d_{BK 0}` and `b0 := d_{B 0}`
  let u : ℝ := ((scode.H - BK 0) * BK 0).trace.re
  let b0 : ℝ := ((scode.H - B 0) * B 0).trace.re
  have hu_nn : 0 ≤ u := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (pairClique 0) (hpair_clique 0)
    have h := dB_nonneg hAp hAle hAo
    rwa [hAsum] at h
  have hb0_nn : 0 ≤ b0 := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (slice 0) (hslice_clique 0)
    have h := dB_nonneg hAp hAle hAo
    rwa [hAsum] at h
  have hu_le : u ≤ u_max := (le_max_left u b0).trans hslack.2.2
  have hb0_le : b0 ≤ u_max := (le_max_right u b0).trans hslack.2.2
  refine ⟨u, ⟨hu_nn, hu_le⟩, ?_⟩
  -- Define `Y j := H^2 - H * B j - B j * H`
  let Y : ZMod n → Matrix (Fin D) (Fin D) ℂ := fun j =>
    scode.H * scode.H - scode.H * B j - B j * scode.H
  -- Odd-cycle telescoping: `Y 0 = ∑_{r=0}^{n-1} (-1)^r • ((1/2) • (Y r + Y (r+1)))`
  have htelescope : Y 0 = ∑ r : Fin n,
      ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Y (r.1 : ZMod n) + Y ((r.1 + 1 : ℕ) : ZMod n)))) := by
    have hsum2 : ∑ r : Fin n, ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (Y (r.1 : ZMod n) + Y ((r.1 + 1 : ℕ) : ZMod n))) =
        ((2 : ℝ) : ℂ) • Y 0 := by
      have hsplit : ∀ r : Fin n,
          ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (Y (r.1 : ZMod n) + Y ((r.1 + 1 : ℕ) : ZMod n))) =
          ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • Y (r.1 : ZMod n)) -
          ((((-1 : ℝ) ^ (r.1 + 1) : ℝ) : ℂ) • Y ((r.1 + 1 : ℕ) : ZMod n)) := by
        intro r
        rw [smul_add, pow_succ, mul_neg_one, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
      simp_rw [hsplit]
      rw [Fin.sum_univ_eq_sum_range (fun r => ((((-1 : ℝ) ^ r : ℝ) : ℂ) • Y (r : ZMod n)) -
          ((((-1 : ℝ) ^ (r + 1) : ℝ) : ℂ) • Y ((r + 1 : ℕ) : ZMod n)))]
      rw [Finset.sum_range_sub' (fun r => ((((-1 : ℝ) ^ r : ℝ) : ℂ) • Y (r : ZMod n))) n]
      have hneg1 : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow hn_odd
      simp only [pow_zero, Nat.cast_zero, Complex.ofReal_one, one_smul, hneg1,
        Complex.ofReal_neg, neg_smul, ZMod.natCast_self, sub_neg_eq_add]
      rw [← two_smul ℂ (Y 0)]
      simp
    simp_rw [smul_smul, mul_comm _ ((1 / 2 : ℝ) : ℂ), ← smul_smul, ← Finset.smul_sum, hsum2,
      smul_smul]
    norm_num
  -- Triangle inequality on `traceNorm (Y 0)`
  have htri : traceNorm (Y 0) ≤
      ∑ r : Fin n, traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
        (scode.H * BK (r.1 : ZMod n) + BK (r.1 : ZMod n) * scode.H)) := by
    rw [htelescope]
    refine (traceNorm_sum_le Finset.univ _).trans ?_
    apply Finset.sum_le_sum; intro r _
    rw [traceNorm_smul_real, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have havg_eq : ((1 / 2 : ℝ) : ℂ) • (Y (r.1 : ZMod n) + Y ((r.1 + 1 : ℕ) : ZMod n)) =
        scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
          (scode.H * BK (r.1 : ZMod n) + BK (r.1 : ZMod n) * scode.H) := by
      have hbk : BK (r.1 : ZMod n) = B (r.1 : ZMod n) + B ((r.1 + 1 : ℕ) : ZMod n) := by
        simpa [Nat.cast_add] using hBK_eq (r.1 : ZMod n)
      simp only [Y, hbk, Matrix.mul_add, Matrix.add_mul]
      ext p q
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast; ring
    rw [havg_eq]
  -- Lower bound `traceNorm (Y 0)` via Lemma 1(1)-(2)
  have hY0_lower : 1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) ≤ traceNorm (Y 0) := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (slice 0) (hslice_clique 0)
    have hrb := lemma_indef_rb_norm hH_pos scode.trace_H2 hAp hAle hAo
    have hyl := lemma_indef_y_lower hH_pos scode.trace_H2 hAp
    rw [hAsum] at hrb hyl
    have hB0_hs : hsNorm (B 0) ≤ Real.sqrt a := by
      have hB0_pos : (B 0).PosSemidef := posSemidef_sum (slice 0) W (fun x _ =>
        posSemidef_sum Finset.univ _ (fun i _ => scode.pos i x))
      have hB0_sq : hsNorm (B 0) ^ 2 = a - b0 := by
        rw [hsNorm_sq_of_isHermitian hB0_pos.isHermitian]
        have h1 : b0 = (scode.H * B 0).trace.re - (B 0 * B 0).trace.re := by
          simp only [b0, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        linarith [hslack.2.1, h1]
      exact Real.le_sqrt_of_sq_le (by linarith [hB0_sq, hb0_nn])
    have hrb_le : traceNorm ((scode.H - B 0) * B 0) ≤ Real.sqrt (u_max * Real.sqrt a) := by
      calc traceNorm ((scode.H - B 0) * B 0)
          ≤ Real.sqrt (b0 * hsNorm (B 0)) := hrb
        _ ≤ Real.sqrt (u_max * Real.sqrt a) :=
            Real.sqrt_le_sqrt (mul_le_mul hb0_le hB0_hs (hsNorm_nonneg _) (hb0_nn.trans hb0_le))
    linarith [hyl, hrb_le, hb0_le]
  -- Upper bound each summand via Lemma 1(1),(3)
  have hterm_upper : ∀ j : ZMod n,
      traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) • (scode.H * BK j + BK j * scode.H)) ≤
      (1 - 2 * a) + (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
    intro j
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (pairClique j) (hpair_clique j)
    have hrb := lemma_indef_rb_norm hH_pos scode.trace_H2 hAp hAle hAo
    have havg := lemma_indef_avg_upper hH_pos scode.trace_H2 hAp
    rw [hAsum] at hrb havg
    have hBK_hs : hsNorm (BK j) ≤ Real.sqrt (2 * a) := by
      have hBK_pos : (BK j).PosSemidef := posSemidef_sum (pairClique j) W (fun x _ =>
        posSemidef_sum Finset.univ _ (fun i _ => scode.pos i x))
      have hBK_sq : hsNorm (BK j) ^ 2 = 2 * a - u := by
        rw [hsNorm_sq_of_isHermitian hBK_pos.isHermitian]
        have h1 : ((scode.H - BK j) * BK j).trace.re = (scode.H * BK j).trace.re - (BK j * BK j).trace.re := by
          simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        linarith [hHBK_j j, hdBK_j j, h1]
      exact Real.le_sqrt_of_sq_le (by linarith [hBK_sq, hu_nn])
    have hrb_le : traceNorm ((scode.H - BK j) * BK j) ≤ Real.sqrt (u * Real.sqrt (2 * a)) := by
      dsimp only at hrb
      rw [hdBK_j j] at hrb
      exact hrb.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBK_hs hu_nn))
    dsimp only at havg
    rw [hHBK_j j, hdBK_j j] at havg
    linarith
  have hsum_upper : ∑ r : Fin n,
      traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
        (scode.H * BK (r.1 : ZMod n) + BK (r.1 : ZMod n) * scode.H)) ≤
      (n : ℝ) * (1 - 2 * a) + (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
    calc ∑ r : Fin n, traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
            (scode.H * BK (r.1 : ZMod n) + BK (r.1 : ZMod n) * scode.H))
        ≤ ∑ _r : Fin n, ((1 - 2 * a) + (Real.sqrt (u * Real.sqrt (2 * a)) - u)) :=
          Finset.sum_le_sum (fun r _ => hterm_upper (r.1 : ZMod n))
      _ = (n : ℝ) * (1 - 2 * a) + (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
          simp [mul_add]
  linarith

/-! ## Theorem 1(b): Uniform Square Bound and Exact Evaluations for `C_7^{⊠ 2}` and `C_9^{⊠ 2}` -/

/-- Exact cubic for `h(7) = (2 cos(π/7))^{-1}`: `h^3 - 2 h^2 - h + 1 = 0`, certifying `0.554958 < h(7) < 0.555`. -/
lemma oddCycleH_seven_bounds : (0.554958 : ℝ) < oddCycleH 7 ∧ oddCycleH 7 < 0.555 := by
  set x := Real.pi / 7
  set c := Real.cos x
  have hc_pos : 0 < c := cos_pi_div_odd_pos (by norm_num)
  have h34 : Real.cos (3 * x) + Real.cos (4 * x) = 0 := by
    have h4 : 4 * x = Real.pi - 3 * x := by simp only [x]; ring
    rw [h4, Real.cos_pi_sub]; ring
  have hcos3 : Real.cos (3 * x) = 4 * c ^ 3 - 3 * c := by
    have h1 : 3 * x = 2 * x + x := by ring
    rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hsin2 : Real.sin x ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    nlinarith [hsin2]
  have hcos4 : Real.cos (4 * x) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have h1 : 4 * x = 2 * (2 * x) := by ring
    rw [h1, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hpoly_c : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    nlinarith [h34, hcos3, hcos4]
  have hcubic_c : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.mp hpoly_c).resolve_left (by linarith)
  set h := oddCycleH 7
  have h2ch : 2 * c * h = 1 := by
    simp only [h, oddCycleH, c, x, Nat.cast_ofNat]
    have hcp : Real.cos (Real.pi / 7) ≠ 0 := ne_of_gt hc_pos
    field_simp [hcp]
  have hcubic_h : h ^ 3 - 2 * h ^ 2 - h + 1 = 0 := by
    have h1 : (2 * c) ^ 3 * (h ^ 3 - 2 * h ^ 2 - h + 1) =
        (2 * c * h) ^ 3 - 2 * (2 * c) * (2 * c * h) ^ 2 - (2 * c) ^ 2 * (2 * c * h) + (2 * c) ^ 3 := by ring
    rw [h2ch] at h1
    have h2 : (2 * c) ^ 3 * (h ^ 3 - 2 * h ^ 2 - h + 1) = 0 := by linarith [h1, hcubic_c]
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  have hh_lo : (1 / 2 : ℝ) < h := oddCycleH_gt_half (by norm_num)
  have hh_hi : h < 1 := oddCycleH_lt_one (by norm_num)
  -- `p(u) = u^3 - 2 u^2 - u + 1` is strictly decreasing on `[1/2, 1]` because
  -- `p(b) - p(a) = (b - a) * ((b^2 + a b + a^2) - 2(b + a) - 1)` and on `[1/2, 1]` the second factor is `< 0`.
  have hdec : ∀ a b : ℝ, 1 / 2 ≤ a → b ≤ 1 → a < b →
      b ^ 3 - 2 * b ^ 2 - b + 1 < a ^ 3 - 2 * a ^ 2 - a + 1 := by
    intro a b ha hb hab
    have hfac : (b ^ 3 - 2 * b ^ 2 - b + 1) - (a ^ 3 - 2 * a ^ 2 - a + 1) =
        (b - a) * (b ^ 2 + a * b + a ^ 2 - 2 * b - 2 * a - 1) := by ring
    have hneg : b ^ 2 + a * b + a ^ 2 - 2 * b - 2 * a - 1 < 0 := by nlinarith
    nlinarith
  constructor
  · by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hcubic_h; norm_num at hcubic_h
    · have := hdec h 0.554958 (le_of_lt hh_lo) (by norm_num) hlt
      norm_num [hcubic_h] at this
  · by_contra hge; push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hcubic_h; norm_num at hcubic_h
    · have := hdec 0.555 h (by norm_num) (le_of_lt hh_hi) hlt
      norm_num [hcubic_h] at this

/-- Elementary trigonometric inequality on `[0, 0.18]`: `tan^2 x - (1/2) tan^4 x ≥ x^2`. -/
lemma tan_sq_sub_half_tan_four_ge_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.18) :
    x ^ 2 ≤ Real.tan x ^ 2 - (1 / 2 : ℝ) * Real.tan x ^ 4 := by
  -- First, `x ≤ tan x` and `cos x ≥ 1 - x^2 / 2` on `[0, 0.18]`
  have hcos_pos : ∀ y ∈ Set.Icc (0 : ℝ) 0.18, 0 < Real.cos y := by
    intro y hy
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hy.1, hy.2, Real.pi_gt_three]
  -- `tan y ≥ y + y^3 / 3` on `[0, 0.18]` via derivative `(tan y - y - y^3/3)' = tan^2 y - y^2 ≥ 0`
  have htan_ge_cubic : ∀ y ∈ Set.Icc (0 : ℝ) 0.18, y + y ^ 3 / 3 ≤ Real.tan y := by
    intro y hy
    let f : ℝ → ℝ := fun z => Real.tan z - z - z ^ 3 / 3
    have hf_mono : MonotoneOn f (Set.Icc 0 0.18) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 0.18)
      · intro z hz
        have hcz := ne_of_gt (hcos_pos z hz)
        exact (((Real.continuousAt_tan.mpr hcz).sub continuousAt_id).sub
          ((continuousAt_id.pow 3).div_const 3)).continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hcz : Real.cos z ≠ 0 := ne_of_gt (hcos_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
        exact (((Real.hasDerivAt_tan hcz).sub (hasDerivAt_id z)).sub
          ((hasDerivAt_pow 3 z).div_const 3)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hcz : Real.cos z ≠ 0 := ne_of_gt (hcos_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
        have hd : HasDerivAt f (1 / Real.cos z ^ 2 - 1 - z ^ 2) z := by
          have h1 := ((Real.hasDerivAt_tan hcz).sub (hasDerivAt_id z)).sub ((hasDerivAt_pow 3 z).div_const 3)
          convert h1 using 1
          · rfl
          · simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
        rw [hd.deriv]
        have hsec : 1 / Real.cos z ^ 2 - 1 = Real.tan z ^ 2 := by
          rw [Real.tan_eq_sin_div_cos, div_pow]
          have hsc := Real.sin_sq_add_cos_sq z
          field_simp [hcz]; linarith
        rw [hsec]
        have htan_ge_z : z ≤ Real.tan z := by
          have h0 : (0 : ℝ) ≤ Real.tan z - z := by
            let f0 : ℝ → ℝ := fun w => Real.tan w - w
            have h0m : MonotoneOn f0 (Set.Icc 0 0.18) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc 0 0.18)
              · intro w hw
                exact ((Real.continuousAt_tan.mpr (ne_of_gt (hcos_pos w hw))).sub
                  continuousAt_id).continuousWithinAt
              · intro w hw
                rw [interior_Icc] at hw
                exact ((Real.hasDerivAt_tan (ne_of_gt (hcos_pos w ⟨le_of_lt hw.1, le_of_lt hw.2⟩))).sub
                  (hasDerivAt_id w)).differentiableAt.differentiableWithinAt
              · intro w hw
                rw [interior_Icc] at hw
                have hcw := ne_of_gt (hcos_pos w ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
                have hd0 : HasDerivAt f0 (1 / Real.cos w ^ 2 - 1) w :=
                  (Real.hasDerivAt_tan hcw).sub (hasDerivAt_id w)
                rw [hd0.deriv]
                have hsec' : 1 / Real.cos w ^ 2 - 1 = Real.tan w ^ 2 := by
                  rw [Real.tan_eq_sin_div_cos, div_pow]
                  field_simp [hcw]; linarith [Real.sin_sq_add_cos_sq w]
                rw [hsec']; exact sq_nonneg _
            have hle := h0m ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hz.1, le_of_lt hz.2⟩ (le_of_lt hz.1)
            simpa [f0] using hle
          linarith
        nlinarith [hz.1]
    have hle := hf_mono ⟨le_refl 0, by norm_num⟩ hy hy.1
    have hf0 : f 0 = 0 := by simp [f]
    simp only [f] at hle hf0
    linarith
  -- `tan y ≤ 1.1 * y` on `[0, 0.18]` since `sin y ≤ y` and `cos y ≥ 1 - y^2 / 2 ≥ 0.9838 > 1/1.1`
  have htan_le_lin : ∀ y ∈ Set.Icc (0 : ℝ) 0.18, Real.tan y ≤ 1.1 * y := by
    intro y hy
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (hcos_pos y hy)]
    have hcos_ge : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
    have hsin_le : Real.sin y ≤ y := Real.sin_le hy.1
    nlinarith [hy.1, hy.2]
  -- Now `g(z) = tan^2 z - (1/2) tan^4 z - z^2` has `g'(z) = 2(tan z (1 - tan^4 z) - z) ≥ 0` on `[0, 0.18]`
  let g : ℝ → ℝ := fun z => Real.tan z ^ 2 - (1 / 2 : ℝ) * Real.tan z ^ 4 - z ^ 2
  have hg_mono : MonotoneOn g (Set.Icc 0 0.18) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 0.18)
    · intro z hz
      have hct : ContinuousAt Real.tan z := Real.continuousAt_tan.mpr (ne_of_gt (hcos_pos z hz))
      have hpow4 : ContinuousAt (fun t : ℝ => (1 / 2 : ℝ) * Real.tan t ^ 4) z :=
        continuousAt_const.mul (hct.pow 4)
      exact (((hct.pow 2).sub hpow4).sub (continuousAt_id.pow 2)).continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hcz := ne_of_gt (hcos_pos z ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
      have hdt := Real.hasDerivAt_tan hcz
      exact ((((hdt.pow 2).sub ((hdt.pow 4).const_mul (1 / 2 : ℝ))).sub
        (hasDerivAt_pow 2 z))).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 0.18 := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      have hcz := ne_of_gt (hcos_pos z hzIcc)
      have hdt := Real.hasDerivAt_tan hcz
      have hdg : HasDerivAt g (2 * (Real.tan z * (1 - Real.tan z ^ 4) - z)) z := by
        have h1 := ((hdt.pow 2).sub ((hdt.pow 4).const_mul (1 / 2 : ℝ))).sub (hasDerivAt_pow 2 z)
        have hsec : 1 / Real.cos z ^ 2 = 1 + Real.tan z ^ 2 := by
          rw [Real.tan_eq_sin_div_cos, div_pow]
          field_simp [hcz]; linarith [Real.sin_sq_add_cos_sq z]
        convert h1 using 1
        push_cast; rw [hsec]; ring
      rw [hdg.deriv]
      have h1 := htan_ge_cubic z hzIcc
      have h2 := htan_le_lin z hzIcc
      have htan_nn : 0 ≤ Real.tan z := by linarith [hzIcc.1, pow_nonneg hzIcc.1 3]
      have htan4_le : Real.tan z ^ 4 ≤ (1.1 * z) ^ 4 :=
        pow_le_pow_left₀ htan_nn h2 4
      have h3 : (z + z ^ 3 / 3) * (1 - (1.1 * z) ^ 4) ≤ Real.tan z * (1 - Real.tan z ^ 4) := by
        have hz2 : z ^ 2 ≤ 0.18 ^ 2 := by nlinarith [hzIcc.1, hzIcc.2]
        have h2_nn : 0 ≤ 1 - (1.1 * z) ^ 4 := by
          have : (1.1 * z) ^ 4 = (1.1 : ℝ) ^ 4 * (z ^ 2) ^ 2 := by ring
          nlinarith [sq_nonneg z, hz2]
        exact mul_le_mul h1 (by linarith [htan4_le]) h2_nn htan_nn
      have h4 : z ≤ (z + z ^ 3 / 3) * (1 - (1.1 * z) ^ 4) := by
        have hz2 : z ^ 2 ≤ 0.18 ^ 2 := by nlinarith [hzIcc.1, hzIcc.2]
        have hsmall : (1.1 : ℝ) ^ 4 * z ^ 2 * (1 + z ^ 2 / 3) ≤ 1 / 3 := by
          nlinarith [sq_nonneg z, hz2]
        have hfac : (z + z ^ 3 / 3) * (1 - (1.1 * z) ^ 4) - z =
            z ^ 3 * (1 / 3 - (1.1 : ℝ) ^ 4 * z ^ 2 * (1 + z ^ 2 / 3)) := by ring
        have hpow3 : 0 ≤ z ^ 3 := pow_nonneg hzIcc.1 3
        nlinarith [hfac, hsmall, hpow3]
      linarith
  have hle := hg_mono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simpa [g, sub_nonneg] using hle

set_option maxHeartbeats 400000 in
/-- Theorem 1(b), uniform square bound: for every odd `n ≥ 7`,
    `\alpha_*(C_n^{⊠ 2}) ≤ (n^2 - 9) / 4`. -/
theorem theorem_odd_cycles_b_uniform {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) :
    alphaStar (strongPower (cycleGraph n) 2) ≤ (n ^ 2 - 9) / 4 := by
  haveI : NeZero n := ⟨by omega⟩
  have hn5 : 5 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  -- Since `n` is odd, `n^2 ≡ 1 (mod 4)`, so `(n^2 - 9)/4 + 1 = (n^2 - 5)/4`
  have hmod4 : 4 ∣ (n ^ 2 - 5) := by
    obtain ⟨r, rfl⟩ := hn_odd
    refine ⟨r ^ 2 + r - 1, ?_⟩
    have : 3 ≤ r := by omega
    zify [show 5 ≤ (2 * r + 1) ^ 2 by nlinarith, show 1 ≤ r ^ 2 + r by nlinarith]
    ring
  by_contra hgt
  push_neg at hgt
  set m := (n ^ 2 - 5) / 4
  have hm_eq : 4 * m = n ^ 2 - 5 := Nat.mul_div_cancel' hmod4
  have hm_le_alpha : m ≤ alphaStar (strongPower (cycleGraph n) 2) := by omega
  have hm_pos : 0 < m := by
    have : 49 ≤ n ^ 2 := by nlinarith [hn7]
    omega
  obtain ⟨d, ⟨code⟩⟩ := exists_eaCode_of_le_alphaStar hm_pos hm_le_alpha
  -- `m ≤ \alpha_*(C_n^{⊠ 2}) ≤ \vartheta(C_n^{⊠ 2}) ≤ \vartheta(C_n)^2 = oddCycleTheta n ^ 2`
  have hm_le_t2 : (m : ℝ) ≤ (oddCycleTheta n) ^ 2 := by
    have h1 := (prop_hierarchy_a (strongPower (cycleGraph n) 2)).2
    have h2 := lovaszTheta_strongPower_le (cycleGraph n) 2
    rw [lovaszTheta_cycleGraph hn_odd hn3] at h2
    have h3 : (m : ℝ) ≤ (alphaStar (strongPower (cycleGraph n) 2) : ℝ) := by exact_mod_cast hm_le_alpha
    linarith [h1.2.1, h1.2.2, h2]
  have halt := theorem_odd_cycles_a hn_odd hn5 (by norm_num : 2 ≤ 2) code hm_le_t2
  obtain ⟨ha_lt, u, ⟨hu_nn, hu_le⟩, hineq⟩ := halt
  have hm_r : (m : ℝ) = ((n : ℝ) ^ 2 - 5) / 4 := by
    have : (4 * m : ℝ) = (n : ℝ) ^ 2 - 5 := by
      have h1 : (4 * m : ℕ) + 5 = n ^ 2 := by omega
      have h2 : ((4 * m : ℕ) : ℝ) + 5 = ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1m2a : (n : ℝ) * (1 - 2 * ((2 : ℝ) ^ (2 - 1) * (m : ℝ) / (n : ℝ) ^ 2)) = 5 / (n : ℝ) := by
    rw [hm_r]; field_simp [ne_of_gt hn_pos]; ring
  by_cases hn7_eq : n = 7
  · -- Case `n = 7`, `m = 11`
    subst hn7_eq
    have hm11 : m = 11 := by omega
    obtain ⟨hh_lo, hh_hi⟩ := oddCycleH_seven_bounds
    set h := oddCycleH 7
    set t := oddCycleTheta 7
    have ht_eq : t = 7 / (1 + 2 * h) := oddCycleTheta_eq_div_h (by norm_num)
    have hu_max_lt : (2 : ℝ) ^ 2 / (7 : ℝ) ^ 2 *
        ((11 : ℝ) * (1 - (11 : ℝ) / t ^ 2) / (2 * (1 - h))) < 0.000635 := by
      have hinv_t2 : (1 + 2 * 0.554958 : ℝ) ^ 2 / 49 < 1 / t ^ 2 := by
        rw [ht_eq, div_pow, one_div_div]
        have h1 : (1 + 2 * 0.554958 : ℝ) ^ 2 < (1 + 2 * h) ^ 2 := by nlinarith
        norm_num; linarith
      have h1mh : (0.445 : ℝ) < 1 - h := by linarith
      have hnum_lt : 1 - (11 : ℝ) / t ^ 2 < 1 - 11 * ((1 + 2 * 0.554958 : ℝ) ^ 2 / 49) := by
        have : 11 * ((1 + 2 * 0.554958 : ℝ) ^ 2 / 49) < 11 * (1 / t ^ 2) := by nlinarith
        linarith [show (11 : ℝ) / t ^ 2 = 11 * (1 / t ^ 2) by ring]
      have hnum_nn : 0 ≤ 1 - (11 : ℝ) / t ^ 2 := by
        have ht2_pos : 0 < t ^ 2 := pow_pos (oddCycleTheta_pos (by norm_num)) 2
        rw [sub_nonneg, div_le_one ht2_pos]
        simpa [hm11] using hm_le_t2
      have hfrac_lt : (1 - (11 : ℝ) / t ^ 2) / (1 - h) <
          (1 - 11 * ((1 + 2 * 0.554958 : ℝ) ^ 2 / 49)) / 0.445 := by
        calc (1 - (11 : ℝ) / t ^ 2) / (1 - h)
            < (1 - 11 * ((1 + 2 * 0.554958 : ℝ) ^ 2 / 49)) / (1 - h) :=
              div_lt_div_of_pos_right hnum_lt (by linarith)
          _ ≤ (1 - 11 * ((1 + 2 * 0.554958 : ℝ) ^ 2 / 49)) / 0.445 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h1mh)
      have hrew : (2 : ℝ) ^ 2 / (7 : ℝ) ^ 2 * ((11 : ℝ) * (1 - (11 : ℝ) / t ^ 2) / (2 * (1 - h))) =
          (22 / 49 : ℝ) * ((1 - (11 : ℝ) / t ^ 2) / (1 - h)) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 - h)]; ring
      rw [hrew]
      nlinarith
    have ha_val : (2 : ℝ) ^ (2 - 1) * (11 : ℝ) / (7 : ℝ) ^ 2 = 22 / 49 := by norm_num
    have hsqrta : Real.sqrt (22 / 49 : ℝ) < 0.671 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt2a : Real.sqrt (2 * (22 / 49 : ℝ)) < 0.948 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [hm11, Nat.cast_ofNat, ha_val] at hineq hu_le
    set u_max := (2 : ℝ) ^ 2 / (7 : ℝ) ^ 2 * ((11 : ℝ) * (1 - (11 : ℝ) / t ^ 2) / (2 * (1 - h)))
    have hlhs : (0.957 : ℝ) < 1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt (22 / 49 : ℝ)) := by
      have hprod : u_max * Real.sqrt (22 / 49 : ℝ) < 0.0207 ^ 2 := by
        have : u_max * Real.sqrt (22 / 49 : ℝ) < 0.000635 * 0.671 := by
          nlinarith [hu_nn.trans hu_le, Real.sqrt_nonneg (22 / 49 : ℝ)]
        linarith [show (0.000635 * 0.671 : ℝ) < 0.0207 ^ 2 by norm_num]
      have hsq : Real.sqrt (u_max * Real.sqrt (22 / 49 : ℝ)) < 0.0207 :=
        (Real.sqrt_lt' (by norm_num)).mpr hprod
      linarith
    have hrhs : (7 : ℝ) * (1 - 2 * (22 / 49 : ℝ)) +
        (7 : ℝ) * (Real.sqrt (u * Real.sqrt (2 * (22 / 49 : ℝ))) - u) < 0.883 := by
      have hu_lt : u < 0.000635 := lt_of_le_of_lt hu_le hu_max_lt
      have hprod : u * Real.sqrt (2 * (22 / 49 : ℝ)) < 0.0246 ^ 2 := by
        have : u * Real.sqrt (2 * (22 / 49 : ℝ)) < 0.000635 * 0.948 := by
          nlinarith [hu_nn, Real.sqrt_nonneg (2 * (22 / 49 : ℝ))]
        linarith [show (0.000635 * 0.948 : ℝ) < 0.0246 ^ 2 by norm_num]
      have hsq : Real.sqrt (u * Real.sqrt (2 * (22 / 49 : ℝ))) < 0.0246 :=
        (Real.sqrt_lt' (by norm_num)).mpr hprod
      -- Even dropping `- u` gives `5/7 + 7 * 0.0246 = 0.8865 < 0.957`!
      nlinarith [hu_nn]
    linarith
  · -- Case `n ≥ 9`
    have hn9 : 9 ≤ n := by
      obtain ⟨r, rfl⟩ := hn_odd; omega
    have hn9_r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    set x := Real.pi / (2 * (n : ℝ))
    have hx_pos : 0 ≤ x := by positivity
    have hx_le : x ≤ 0.18 := by
      simp only [x]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d4]
    have htan_ineq := tan_sq_sub_half_tan_four_ge_sq hx_pos hx_le
    -- `t^2 ≤ n^2/4 - π^2/8`
    have ht2_le : (oddCycleTheta n) ^ 2 ≤ (n : ℝ) ^ 2 / 4 - Real.pi ^ 2 / 8 := by
      have hhalf := two_mul_oddCycleTheta_div_n_eq_one_sub_tan_sq hn3
      have ht_eq : oddCycleTheta n = (n : ℝ) / 2 * (1 - Real.tan x ^ 2) := by
        have h1 : 2 * oddCycleTheta n = (1 - Real.tan x ^ 2) * (n : ℝ) :=
          (div_eq_iff (ne_of_gt hn_pos)).mp hhalf
        linarith
      have hsq : (oddCycleTheta n) ^ 2 = (n : ℝ) ^ 2 / 4 * (1 - 2 * (Real.tan x ^ 2 - (1 / 2 : ℝ) * Real.tan x ^ 4)) := by
        rw [ht_eq]; ring
      rw [hsq]
      have hstep : (n : ℝ) ^ 2 / 4 * (1 - 2 * (Real.tan x ^ 2 - (1 / 2 : ℝ) * Real.tan x ^ 4)) ≤
          (n : ℝ) ^ 2 / 4 * (1 - 2 * x ^ 2) := by
        nlinarith [htan_ineq, sq_nonneg (n : ℝ)]
      have hx2 : (n : ℝ) ^ 2 / 4 * (1 - 2 * x ^ 2) = (n : ℝ) ^ 2 / 4 - Real.pi ^ 2 / 8 := by
        simp only [x]; field_simp [ne_of_gt hn_pos]; ring
      linarith
    -- `1 - oddCycleH n > 0.445` (since `oddCycleH n < oddCycleH 7 < 0.555`)
    have h1mh : (0.445 : ℝ) < 1 - oddCycleH n := by
      have hcos_gt : Real.cos (Real.pi / 7) < Real.cos (Real.pi / (n : ℝ)) := by
        have hpi_n_le : Real.pi / (n : ℝ) ≤ Real.pi := div_le_self (le_of_lt Real.pi_pos) (by linarith only [hn9_r])
        have hpi_7_le : Real.pi / 7 ≤ Real.pi := div_le_self (le_of_lt Real.pi_pos) (by norm_num)
        have hlt_arg : Real.pi / (n : ℝ) < Real.pi / 7 :=
          div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith only [hn9_r])
        exact Real.strictAntiOn_cos
          ⟨div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hn_pos), hpi_n_le⟩
          ⟨div_nonneg (le_of_lt Real.pi_pos) (by norm_num), hpi_7_le⟩ hlt_arg
      have hh_lt : oddCycleH n < oddCycleH 7 := by
        unfold oddCycleH
        have hc7 : 0 < Real.cos (Real.pi / 7) := by
          simpa using cos_pi_div_odd_pos (by norm_num : 3 ≤ 7)
        exact div_lt_div_of_pos_left one_pos (by linarith only [hc7]) (by linarith only [hcos_gt])
      linarith only [hh_lt, oddCycleH_seven_bounds.2]
    -- `Sslack ≤ t^2 - m ≤ 5/4 - π^2/8`, hence `u_max < 0.074 / n^2`
    set u_max := (2 : ℝ) ^ 2 / (n : ℝ) ^ 2 *
      ((m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) / (2 * (1 - oddCycleH n)))
    have hu_max_lt : u_max < 0.074 / (n : ℝ) ^ 2 := by
      have hS_le : (m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) ≤ (5 / 4 : ℝ) - Real.pi ^ 2 / 8 := by
        have ht2_pos : 0 < (oddCycleTheta n) ^ 2 := pow_pos (oddCycleTheta_pos hn3) 2
        have hratio : (m : ℝ) / (oddCycleTheta n) ^ 2 ≤ 1 := (div_le_one ht2_pos).mpr hm_le_t2
        have h1 : (m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) =
            ((m : ℝ) / (oddCycleTheta n) ^ 2) * ((oddCycleTheta n) ^ 2 - (m : ℝ)) := by
          have hgen : ∀ a b : ℝ, b ≠ 0 → a * (1 - a / b) = (a / b) * (b - a) :=
            fun a b hb => by field_simp [hb]
          exact hgen _ _ (ne_of_gt ht2_pos)
        rw [h1]
        have hdiff_nn : 0 ≤ (oddCycleTheta n) ^ 2 - (m : ℝ) := by linarith only [hm_le_t2]
        have hdiff_le : (oddCycleTheta n) ^ 2 - (m : ℝ) ≤ (5 / 4 : ℝ) - Real.pi ^ 2 / 8 := by
          linarith only [ht2_le, hm_r]
        have hratio_nn : 0 ≤ (m : ℝ) / (oddCycleTheta n) ^ 2 := div_nonneg (Nat.cast_nonneg m) (le_of_lt ht2_pos)
        nlinarith only [hratio, hratio_nn, hdiff_nn, hdiff_le]
      have hpi2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
        nlinarith [Real.pi_gt_d4]
      have hS_lt : (m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) < 0.016375 := by
        linarith [hS_le, hpi2, show (5 / 4 : ℝ) - 3.1415 ^ 2 / 8 < 0.016375 by norm_num]
      have hdiv_lt : (m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) / (1 - oddCycleH n) < 0.037 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [hS_lt, h1mh]
      have hrew : u_max = (2 / (n : ℝ) ^ 2) *
          ((m : ℝ) * (1 - (m : ℝ) / (oddCycleTheta n) ^ 2) / (1 - oddCycleH n)) := by
        simp only [u_max]
        have h1mh_ne : 1 - oddCycleH n ≠ 0 := ne_of_gt (by linarith only [h1mh])
        field_simp [ne_of_gt hn_pos, h1mh_ne]
      rw [hrew]
      have hpos2 : (0 : ℝ) < 2 / (n : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left hdiv_lt hpos2
      linarith only [this, show (2 / (n : ℝ) ^ 2) * 0.037 = 0.074 / (n : ℝ) ^ 2 by ring]
    set a := (2 : ℝ) ^ (2 - 1) * (m : ℝ) / (n : ℝ) ^ 2
    have hlhs : (0.947 : ℝ) < 1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) := by
      have hu2 : 2 * u_max < 0.148 / 81 := by
        have h1 : 0.074 / (n : ℝ) ^ 2 ≤ 0.074 / 81 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hn9_r])
        linarith only [hu_max_lt, h1]
      have hsqrta : Real.sqrt a < 0.71 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith only [ha_lt]
      have hprod : u_max * Real.sqrt a < (0.23 / (n : ℝ)) ^ 2 := by
        have h1 : u_max * Real.sqrt a < (0.074 / (n : ℝ) ^ 2) * 0.71 := by
          have humax_nn : 0 ≤ u_max := hu_nn.trans hu_le
          have hsq_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
          nlinarith only [hu_max_lt, hsqrta, humax_nn, hsq_nn]
        have h2 : (0.074 / (n : ℝ) ^ 2) * 0.71 < (0.23 / (n : ℝ)) ^ 2 := by
          rw [div_pow]
          have hnum : (0.074 * 0.71 : ℝ) < 0.23 ^ 2 := by norm_num
          have hpos : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
          have heq1 : (0.074 / (n : ℝ) ^ 2) * 0.71 = (0.074 * 0.71) * (1 / (n : ℝ) ^ 2) := by ring
          have heq2 : (0.23 : ℝ) ^ 2 / (n : ℝ) ^ 2 = 0.23 ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
          nlinarith only [hnum, hpos, heq1, heq2]
        linarith only [h1, h2]
      have hsq : Real.sqrt (u_max * Real.sqrt a) < 0.23 / 9 := by
        have h1 : Real.sqrt (u_max * Real.sqrt a) < 0.23 / (n : ℝ) :=
          (Real.sqrt_lt' (by positivity)).mpr hprod
        have h2 : 0.23 / (n : ℝ) ≤ 0.23 / 9 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn9_r
        linarith only [h1, h2]
      linarith only [hu2, hsq]
    have hrhs : (n : ℝ) * (1 - 2 * a) + (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) < 0.829 := by
      have h5n : (n : ℝ) * (1 - 2 * a) ≤ 5 / 9 := by
        rw [hn1m2a]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn9_r
      have hsqrt2a : Real.sqrt (2 * a) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [ha_lt])
      have hnsqrtu : (n : ℝ) * Real.sqrt (u * Real.sqrt (2 * a)) < 0.273 := by
        have h1 : u * Real.sqrt (2 * a) ≤ u_max := by
          nlinarith only [hu_nn, hu_le, hsqrt2a]
        have h2 : Real.sqrt (u * Real.sqrt (2 * a)) < 0.273 / (n : ℝ) := by
          rw [Real.sqrt_lt' (by positivity), div_pow]
          have h3 : 0.074 / (n : ℝ) ^ 2 < 0.273 ^ 2 / (n : ℝ) ^ 2 :=
            div_lt_div_of_pos_right (by norm_num) (pow_pos hn_pos 2)
          linarith only [h1, hu_max_lt, h3]
        have := mul_lt_mul_of_pos_left h2 hn_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
      have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (le_of_lt hn_pos) hu_nn
      have hsub : (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) =
          (n : ℝ) * Real.sqrt (u * Real.sqrt (2 * a)) - (n : ℝ) * u := by ring
      linarith only [h5n, hnsqrtu, hnu, hsub]
    linarith only [hineq, hlhs, hrhs]

/-- Theorem 1(b), exact evaluations: `\alpha_*(C_7^{⊠ 2}) = 10 = \alpha(C_7^{⊠ 2})`
    and `\alpha_*(C_9^{⊠ 2}) = 18 = \alpha(C_9^{⊠ 2})`. -/
theorem theorem_odd_cycles_b_exact :
    (alphaStar (strongPower (cycleGraph 7) 2) = 10 ∧
     indepNumber (strongPower (cycleGraph 7) 2) = 10) ∧
    (alphaStar (strongPower (cycleGraph 9) 2) = 18 ∧
     indepNumber (strongPower (cycleGraph 9) 2) = 18) := by
  have h7_lo : 10 ≤ indepNumber (strongPower (cycleGraph 7) 2) :=
    Known.le_indepNumber_iff.mpr ⟨S7, S7_indep, by rw [S7_card]⟩
  have h7_hi : alphaStar (strongPower (cycleGraph 7) 2) ≤ 10 := by
    have h := theorem_odd_cycles_b_uniform (n := 7) ⟨3, rfl⟩ (by norm_num)
    norm_num at h; exact h
  have h7_chain : indepNumber (strongPower (cycleGraph 7) 2) ≤ alphaStar (strongPower (cycleGraph 7) 2) :=
    (indepNumber_le_alphaQ _).trans (alphaQ_le_alphaStar _)
  -- Explicit 18-vertex independent set in `C_9^{⊠ 2}` from Appendix A.3:
  have h9_lo : 18 ≤ indepNumber (strongPower (cycleGraph 9) 2) :=
    Known.le_indepNumber_iff.mpr ⟨S9, S9_indep, by rw [S9_card]⟩
  have h9_hi : alphaStar (strongPower (cycleGraph 9) 2) ≤ 18 := by
    have h := theorem_odd_cycles_b_uniform (n := 9) ⟨4, rfl⟩ (by norm_num)
    norm_num at h; exact h
  have h9_chain : indepNumber (strongPower (cycleGraph 9) 2) ≤ alphaStar (strongPower (cycleGraph 9) 2) :=
    (indepNumber_le_alphaQ _).trans (alphaQ_le_alphaStar _)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ## Theorem 1(c): Unbounded Polynomial Deficit and Asymptotics for Higher Powers -/

/-- Master contradiction inequality (9) from Theorem 1(c) proof:
    for any EA code of size `m ≤ t^k` on `C_n^{⊠ k}` (`k ≥ 2`, odd `n ≥ 5`),
    setting `Δ := t^k - m ≥ 0` and `γ := √(2^k Δ / (2 (1 - h) n^{k-2}))`,
    `1 ≤ γ (1 + 2/n) + γ^2 (1/n + 2/n^2) + n k tan^2(π / (2n))`. -/
lemma odd_cycles_gamma_ineq {n k m d : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) (hk : 2 ≤ k)
    (code : EAZeroErrorCode (strongPower (cycleGraph n) k) m d)
    (hm_le : (m : ℝ) ≤ (oddCycleTheta n) ^ k) :
    let h := oddCycleH n
    let t := oddCycleTheta n
    let Δ := t ^ k - (m : ℝ)
    let γ := Real.sqrt ((2 : ℝ) ^ k * Δ / (2 * (1 - h) * (n : ℝ) ^ (k - 2)))
    1 ≤ γ * (1 + 2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) +
      (n : ℝ) * (k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh_gt : (1 / 2 : ℝ) < oddCycleH n := oddCycleH_gt_half hn3
  have hh_lt : oddCycleH n < 1 := oddCycleH_lt_one hn5
  have h1mh_pos : 0 < 1 - oddCycleH n := by linarith
  have ht_pos : 0 < oddCycleTheta n := oddCycleTheta_pos hn3
  intro h t Δ γ
  have hΔ_nn : 0 ≤ Δ := by linarith
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_sq : γ ^ 2 = (2 : ℝ) ^ k * Δ / (2 * (1 - h) * (n : ℝ) ^ (k - 2)) :=
    Real.sq_sqrt (by positivity)
  have halt := theorem_odd_cycles_a hn_odd hn5 hk code hm_le
  obtain ⟨ha_lt, u, ⟨hu_nn, hu_le⟩, hineq⟩ := halt
  set a := (2 : ℝ) ^ (k - 1) * (m : ℝ) / (n : ℝ) ^ k
  set u_max := (2 : ℝ) ^ k / (n : ℝ) ^ k * ((m : ℝ) * (1 - (m : ℝ) / t ^ k) / (2 * (1 - h)))
  have hu_max_le : u_max ≤ γ ^ 2 / (n : ℝ) ^ 2 := by
    have hS_le : (m : ℝ) * (1 - (m : ℝ) / t ^ k) ≤ Δ := by
      have ht_k_pos : 0 < t ^ k := pow_pos ht_pos k
      have h1 : (m : ℝ) * (1 - (m : ℝ) / t ^ k) = ((m : ℝ) / t ^ k) * Δ := by
        simp only [Δ]; field_simp [ne_of_gt ht_k_pos]
      rw [h1]
      have hratio : (m : ℝ) / t ^ k ≤ 1 := (div_le_one ht_k_pos).mpr hm_le
      nlinarith
    have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    calc u_max = (2 : ℝ) ^ k / (n : ℝ) ^ k * ((m : ℝ) * (1 - (m : ℝ) / t ^ k) / (2 * (1 - h))) := rfl
      _ ≤ (2 : ℝ) ^ k / (n : ℝ) ^ k * (Δ / (2 * (1 - h))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_le (by positivity)) (by positivity)
      _ = γ ^ 2 / (n : ℝ) ^ 2 := by
          rw [hγ_sq, hpow_n]; field_simp [ne_of_gt hn_pos, ne_of_gt h1mh_pos]
  have ha_nn : 0 ≤ a := by positivity
  have hsqrta_le1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt2a_le1 : Real.sqrt (2 * a) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_umax : Real.sqrt u_max ≤ γ / (n : ℝ) := by
    calc Real.sqrt u_max ≤ Real.sqrt (γ ^ 2 / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hu_max_le
      _ = γ / (n : ℝ) := by
          rw [← div_pow, Real.sqrt_sq (div_nonneg hγ_nn (le_of_lt hn_pos))]
  have hterm1 : Real.sqrt (u_max * Real.sqrt a) ≤ γ / (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith [hu_nn.trans hu_le, Real.sqrt_nonneg a])).trans hsqrt_umax
  have hterm2 : Real.sqrt (u * Real.sqrt (2 * a)) - u ≤ γ / (n : ℝ) := by
    have h1 : Real.sqrt (u * Real.sqrt (2 * a)) ≤ Real.sqrt u_max :=
      Real.sqrt_le_sqrt (by nlinarith [hu_nn, hu_le, Real.sqrt_nonneg (2 * a)])
    linarith [h1, hsqrt_umax, hu_nn]
  -- Bound `1 - 2a` via half-angle identity and Bernoulli's inequality
  have h1m2a_le : 1 - 2 * a ≤ (k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 +
      2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2 := by
    have h2a_eq : 2 * a = (2 * t / (n : ℝ)) ^ k - (2 : ℝ) ^ k * Δ / (n : ℝ) ^ k := by
      simp only [a, Δ]
      have hk1 : k = (k - 1) + 1 := by omega
      rw [div_pow, mul_pow]
      conv_lhs => rw [show 2 * ((2 : ℝ) ^ (k - 1) * (m : ℝ) / (n : ℝ) ^ k) =
        ((2 : ℝ) ^ (k - 1) * 2) * (m : ℝ) / (n : ℝ) ^ k by ring, ← pow_succ, ← hk1]
      ring
    have hhalf := two_mul_oddCycleTheta_div_n_eq_one_sub_tan_sq hn3
    have hbern : 1 - (k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 ≤
        (1 - (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2) ^ k := by
      -- Bernoulli's inequality: `(1 - ε)^k ≥ 1 - k ε` for `ε ∈ [0, 1]`
      have hε_le : (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 ≤ 1 := by
        have hpos : 0 < 2 * t / (n : ℝ) := by positivity
        linarith [hhalf]
      have hε_nn : 0 ≤ (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 := sq_nonneg _
      have h := one_add_mul_le_pow (a := -((Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2)) (by linarith) k
      have h1 : 1 + (k : ℝ) * -((Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2) =
          1 - (k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 := by ring
      have h2 : 1 + -((Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2) =
          1 - (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 := by ring
      rw [h1, h2] at h; exact h
    have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hΔ_term : (2 : ℝ) ^ k * Δ / (n : ℝ) ^ k = 2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2 := by
      have hpow_ne : (n : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hn_pos)
      have h1mh_ne : 1 - h ≠ 0 := ne_of_gt h1mh_pos
      rw [hγ_sq, hpow_n]; field_simp [ne_of_gt hn_pos, h1mh_ne, hpow_ne]
    rw [h2a_eq, hhalf, hΔ_term]
    linarith [hbern]
  have h2_1mh_lt1 : 2 * (1 - h) < 1 := by linarith
  have hstep1 : 1 - 2 * (γ ^ 2 / (n : ℝ) ^ 2) - 2 * (γ / (n : ℝ)) ≤
      (n : ℝ) * ((k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 +
        2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) + (n : ℝ) * (γ / (n : ℝ)) := by
    have h_l : 1 - 2 * (γ ^ 2 / (n : ℝ) ^ 2) - 2 * (γ / (n : ℝ)) ≤
        1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) := by linarith [hu_max_le, hterm1]
    have h_r : (n : ℝ) * (1 - 2 * a) + (n : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) ≤
        (n : ℝ) * ((k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 +
          2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) + (n : ℝ) * (γ / (n : ℝ)) := by
      nlinarith [h1m2a_le, hterm2, hn_pos]
    linarith [h_l, hineq, h_r]
  have h2_1mh_drop : (n : ℝ) * (2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) ≤ γ ^ 2 / (n : ℝ) := by
    have h1 : (n : ℝ) * (2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) = 2 * (1 - h) * (γ ^ 2 / (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos]
    rw [h1]
    nlinarith [div_nonneg (sq_nonneg γ) (le_of_lt hn_pos), h2_1mh_lt1]
  have hcancel : (n : ℝ) * (γ / (n : ℝ)) = γ := mul_div_cancel₀ γ (ne_of_gt hn_pos)
  have hexp : (n : ℝ) * ((k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 +
      2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) =
      (n : ℝ) * (k : ℝ) * (Real.tan (Real.pi / (2 * (n : ℝ)))) ^ 2 +
      (n : ℝ) * (2 * (1 - h) * γ ^ 2 / (n : ℝ) ^ 2) := by ring
  have hcomb : γ * (1 + 2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) =
      γ + 2 * (γ / (n : ℝ)) + γ ^ 2 / (n : ℝ) + 2 * (γ ^ 2 / (n : ℝ) ^ 2) := by ring
  linarith [hstep1, h2_1mh_drop, hcancel, hexp, hcomb]

/-- Theorem 1(c), uniform polynomial deficit: for all `k ≥ 3` and odd `n ≥ 6k`,
    `\alpha_*(C_n^{⊠ k}) ≤ \vartheta(C_n)^k - (6/25) * n^{k-2} / 2^k`. -/
theorem theorem_odd_cycles_c_uniform {n k : ℕ} [NeZero n] (hn_odd : Odd n) (hk : 3 ≤ k) (hn_ge : 6 * k ≤ n) :
    (alphaStar (strongPower (cycleGraph n) k) : ℝ) ≤
      (lovaszTheta (cycleGraph n)) ^ k - (6 / 25 : ℝ) * (n : ℝ) ^ (k - 2) / (2 : ℝ) ^ k := by
  have hn19 : 19 ≤ n := by
    obtain ⟨r, rfl⟩ := hn_odd; omega
  have hn5 : 5 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  rw [lovaszTheta_cycleGraph hn_odd hn3]
  by_contra hgt
  push_neg at hgt
  set m := alphaStar (strongPower (cycleGraph n) k)
  have hm_pos : 0 < m := by
    have h1 : 1 ≤ alphaStar (strongPower (cycleGraph n) k) :=
      (one_le_alphaQ _).trans (alphaQ_le_alphaStar _)
    omega
  obtain ⟨d, ⟨code⟩⟩ := exists_eaCode_of_le_alphaStar hm_pos (le_refl m)
  have hm_le_tk : (m : ℝ) ≤ (oddCycleTheta n) ^ k := by
    have h1 := (prop_hierarchy_a (strongPower (cycleGraph n) k)).2
    have h2 := lovaszTheta_strongPower_le (cycleGraph n) k
    rw [lovaszTheta_cycleGraph hn_odd hn3] at h2
    linarith [h1.2.1, h1.2.2, h2]
  have hcontra := odd_cycles_gamma_ineq hn_odd hn5 (by omega) code hm_le_tk
  set h := oddCycleH n
  set t := oddCycleTheta n
  set Δ := t ^ k - (m : ℝ)
  set γ := Real.sqrt ((2 : ℝ) ^ k * Δ / (2 * (1 - h) * (n : ℝ) ^ (k - 2)))
  have hn_r : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn19
  have hn_pos : (0 : ℝ) < n := by linarith
  set x := Real.pi / (2 * (n : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < 0.083 := by
    simp only [x]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  -- `cos(π/n) = cos(2x) ≥ 1 - 2 x^2 > 0.986222`
  have hcos_gt : (0.986222 : ℝ) < Real.cos (Real.pi / (n : ℝ)) := by
    have h2x : Real.pi / (n : ℝ) = 2 * x := by simp only [x]; field_simp [ne_of_gt hn_pos]
    rw [h2x]
    have h1 : 1 - (2 * x) ^ 2 / 2 ≤ Real.cos (2 * x) := Real.one_sub_sq_div_two_le_cos
    nlinarith [hx_pos, hx_lt]
  have h2_1mh_gt : (0.986 : ℝ) < 2 * (1 - h) := by
    have hh_lt : h < 1 / (2 * 0.986222) := by
      simp only [h, oddCycleH]
      exact div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    linarith [show (2 : ℝ) * (1 - 1 / (2 * 0.986222)) > 0.986 by norm_num]
  have hγ_lt : γ < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hΔ_lt : Δ < (6 / 25 : ℝ) * (n : ℝ) ^ (k - 2) / (2 : ℝ) ^ k := by linarith
    have hnum_lt : (2 : ℝ) ^ k * Δ < (6 / 25 : ℝ) * (n : ℝ) ^ (k - 2) := by
      have := mul_lt_mul_of_pos_left hΔ_lt (pow_pos (by norm_num : (0 : ℝ) < 2) k)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hden_gt : 0.986 * (n : ℝ) ^ (k - 2) < 2 * (1 - h) * (n : ℝ) ^ (k - 2) :=
      mul_lt_mul_of_pos_right h2_1mh_gt (pow_pos hn_pos (k - 2))
    rw [div_lt_iff₀ (by positivity)]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hn_pos (k - 2)
    nlinarith [hnum_lt, hden_gt, show (6 / 25 : ℝ) < (1 / 2 : ℝ) ^ 2 * 0.986 by norm_num]
  -- `n * k * tan^2(x) < 5/12`
  have htan_term : (n : ℝ) * (k : ℝ) * (Real.tan x) ^ 2 < 5 / 12 := by
    have hcos_x_gt : (0.996 : ℝ) < Real.cos x := by
      have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      nlinarith [hx_pos, hx_lt]
    have htan_lt : Real.tan x < 3.1416 / (1.992 * (n : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
      have hsin_le : Real.sin x ≤ x := Real.sin_le (le_of_lt hx_pos)
      have hpi : x < 3.1416 / (2 * (n : ℝ)) :=
        div_lt_div_of_pos_right Real.pi_lt_d4 (by positivity)
      have hstep : 3.1416 / (2 * (n : ℝ)) = 3.1416 / (1.992 * (n : ℝ)) * 0.996 := by
        field_simp [ne_of_gt hn_pos]; ring
      nlinarith [hsin_le, hpi, hcos_x_gt, hstep, show (0 : ℝ) < 3.1416 / (1.992 * (n : ℝ)) by positivity]
    have htan_nn : 0 ≤ Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx_pos) (by linarith [Real.pi_gt_three]))
        (by linarith [hcos_x_gt])
    have htan2_lt : (Real.tan x) ^ 2 < (3.1416 / 1.992) ^ 2 / (n : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ htan_lt htan_nn (by norm_num : 2 ≠ 0)
      convert h1 using 1; ring
    have hkn : (k : ℝ) / (n : ℝ) ≤ 1 / 6 := by
      rw [div_le_iff₀ hn_pos]
      have : (6 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hstep1 : (n : ℝ) * (k : ℝ) * (Real.tan x) ^ 2 <
        (3.1416 / 1.992) ^ 2 * ((k : ℝ) / (n : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left htan2_lt (mul_pos hn_pos hk_pos)
      convert h1 using 1; field_simp [ne_of_gt hn_pos]
    have hconst : (3.1416 / 1.992 : ℝ) ^ 2 < 5 / 2 := by norm_num
    nlinarith [hstep1, hconst, hkn, div_pos hk_pos hn_pos]
  -- Substitute `γ < 1/2`, `n ≥ 19`, and `n k tan^2 x < 5/12` into `hcontra`
  have hinv_n : 1 / (n : ℝ) ≤ 1 / 19 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_r
  have hinv_n2 : 1 / (n : ℝ) ^ 2 ≤ 1 / 361 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have h1 : γ * (1 + 2 / (n : ℝ)) < (1 / 2) * (1 + 2 / 19) := by
    have : 2 / (n : ℝ) ≤ 2 / 19 := by linarith [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring, hinv_n]
    nlinarith
  have h2 : γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) < (1 / 4) * (1 / 19 + 2 / 361) := by
    have hγ2 : γ ^ 2 < 1 / 4 := by nlinarith
    have : 1 / (n : ℝ) + 2 / (n : ℝ) ^ 2 ≤ 1 / 19 + 2 / 361 := by
      linarith [show 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) by ring, hinv_n, hinv_n2]
    nlinarith [sq_nonneg γ, show (0 : ℝ) < 1 / (n : ℝ) + 2 / (n : ℝ) ^ 2 by positivity]
  linarith [hcontra, h1, h2, htan_term]

/-- Theorem 1(c), asymptotic strengthening: for every `ε ∈ (0, 1)`, there exists `δ > 0`
    such that for all `k ≥ 3` and odd `n ≥ 5` with `k / n < δ`,
    `\vartheta(C_n)^k - \alpha_*(C_n^{⊠ k}) ≥ (1 - ε) * n^{k-2} / 2^k`. -/
theorem theorem_odd_cycles_c_asymp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n k : ℕ} [NeZero n], Odd n → 5 ≤ n → 3 ≤ k → (k : ℝ) / (n : ℝ) < δ →
      (1 - ε) * (n : ℝ) ^ (k - 2) / (2 : ℝ) ^ k ≤
        (lovaszTheta (cycleGraph n)) ^ k - (alphaStar (strongPower (cycleGraph n) k) : ℝ) := by
  -- Choose `η = 1 - √(1 - ε/2) > 0`, and pick `δ > 0` small enough that for `k / n < δ` (hence `n > 3 / δ`):
  -- (i) `2 (1 - h) > (1 - ε) / (1 - ε/2)`, so `γ < √(1 - ε/2)`,
  -- (ii) `2/n + 1/n + 2/n^2 < η/2`,
  -- (iii) `n k tan^2(π/(2n)) < η/2`.
  set s := Real.sqrt (1 - ε / 2)
  have hs_lt1 : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set η := 1 - s
  have hη_pos : 0 < η := by linarith
  -- Choose `N0` large enough: `N0 ≥ 19`, `5 / N0 < η / 2`, `2 * (π / (2 N0))^2 < ε / 4`
  let δ : ℝ := min (1 / 6) (min (η / 6) (min (η / 20) (ε / 100)))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro n k _ hn_odd hn5 hk hkn
  haveI : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  rw [lovaszTheta_cycleGraph hn_odd hn3]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_le_16 : (k : ℝ) / (n : ℝ) < 1 / 6 := lt_of_lt_of_le hkn (min_le_left _ _)
  have hkn_le_η6 : (k : ℝ) / (n : ℝ) < η / 6 :=
    lt_of_lt_of_le hkn ((min_le_right _ _).trans (min_le_left _ _))
  have hkn_le_η20 : (k : ℝ) / (n : ℝ) < η / 20 :=
    lt_of_lt_of_le hkn ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hkn_le_ε100 : (k : ℝ) / (n : ℝ) < ε / 100 :=
    lt_of_lt_of_le hkn ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hn_gt_18 : (18 : ℝ) < (n : ℝ) := by
    rw [div_lt_iff₀ hn_pos] at hkn_le_16; linarith
  have h1n_lt_η20 : 1 / (n : ℝ) < η / 60 := by
    rw [div_lt_iff₀ hn_pos] at hkn_le_η20
    rw [div_lt_iff₀ hn_pos]; linarith
  have h1n_lt_ε100 : 1 / (n : ℝ) < ε / 300 := by
    rw [div_lt_iff₀ hn_pos] at hkn_le_ε100
    rw [div_lt_iff₀ hn_pos]; linarith
  by_contra hlt
  push_neg at hlt
  set m := alphaStar (strongPower (cycleGraph n) k)
  have hm_pos : 0 < m := by
    have h1 : 1 ≤ alphaStar (strongPower (cycleGraph n) k) :=
      (one_le_alphaQ _).trans (alphaQ_le_alphaStar _)
    omega
  obtain ⟨d, ⟨code⟩⟩ := exists_eaCode_of_le_alphaStar hm_pos (le_refl m)
  have hm_le_tk : (m : ℝ) ≤ (oddCycleTheta n) ^ k := by
    have h1 := (prop_hierarchy_a (strongPower (cycleGraph n) k)).2
    have h2 := lovaszTheta_strongPower_le (cycleGraph n) k
    rw [lovaszTheta_cycleGraph hn_odd hn3] at h2
    linarith [h1.2.1, h1.2.2, h2]
  have hcontra := odd_cycles_gamma_ineq hn_odd hn5 (by omega) code hm_le_tk
  set h := oddCycleH n
  set t := oddCycleTheta n
  set Δ := t ^ k - (m : ℝ)
  set γ := Real.sqrt ((2 : ℝ) ^ k * Δ / (2 * (1 - h) * (n : ℝ) ^ (k - 2)))
  set x := Real.pi / (2 * (n : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < 0.09 := by
    simp only [x]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  -- `cos(π/n) ≥ 1 - (π/n)^2 / 2 > 1 - 5 / n^2`
  have hcos_gt : 1 - 5 / (n : ℝ) ^ 2 < Real.cos (Real.pi / (n : ℝ)) := by
    have h1 : 1 - (Real.pi / (n : ℝ)) ^ 2 / 2 ≤ Real.cos (Real.pi / (n : ℝ)) :=
      Real.one_sub_sq_div_two_le_cos
    have hpi2 : Real.pi ^ 2 / 2 < 5 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have h2 : (Real.pi / (n : ℝ)) ^ 2 / 2 < 5 / (n : ℝ) ^ 2 := by
      rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 2) 2, ← div_div]
      exact div_lt_div_of_pos_right hpi2 (pow_pos hn_pos 2)
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := cos_pi_div_odd_pos hn3
  -- `2(1 - h) = 2 - 1/cos(π/n) > (1 - ε) / (1 - ε/2)`
  have h2_1mh_gt : (1 - ε) / (1 - ε / 2) < 2 * (1 - h) := by
    have h5n2 : 5 / (n : ℝ) ^ 2 < ε / 6 := by
      have h1 : 1 / (n : ℝ) < 1 / 18 := div_lt_div_of_pos_left zero_lt_one (by norm_num) hn_gt_18
      have h2 : 5 / (n : ℝ) ^ 2 = 5 * (1 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
      rw [h2]
      nlinarith [h1, h1n_lt_ε100, div_pos zero_lt_one hn_pos]
    have hc_gt : 1 - ε / 6 < Real.cos (Real.pi / (n : ℝ)) := by linarith
    have hc_lo : (0 : ℝ) < 1 - ε / 6 := by linarith
    have hh_lt : h < 1 / (2 * (1 - ε / 6)) := by
      simp only [h, oddCycleH]
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
    have h2_gt : 2 - 1 / (1 - ε / 6) < 2 * (1 - h) := by
      have : 2 * h < 1 / (1 - ε / 6) := by
        have := mul_lt_mul_of_pos_left hh_lt (by norm_num : (0 : ℝ) < 2)
        convert this using 1; field_simp [ne_of_gt hc_lo]
      linarith
    have halg : (1 - ε) / (1 - ε / 2) < 2 - 1 / (1 - ε / 6) := by
      rw [div_lt_iff₀ (by linarith)]
      have h6 : (0 : ℝ) < 6 - ε := by linarith
      have hdiff : (2 - 1 / (1 - ε / 6)) * (1 - ε / 2) - (1 - ε) = 2 * ε / (6 - ε) := by
        have h1 : 1 - ε / 6 = (6 - ε) / 6 := by ring
        rw [h1]; field_simp [ne_of_gt h6]; ring
      have hpos : 0 < 2 * ε / (6 - ε) := div_pos (by linarith) h6
      linarith only [hdiff, hpos]
    linarith only [h2_gt, halg]
  have hγ_lt : γ < s := by
    rw [Real.sqrt_lt' hs_pos]
    have hs2 : s ^ 2 = 1 - ε / 2 := Real.sq_sqrt (by linarith)
    rw [hs2]
    have hnum_lt : (2 : ℝ) ^ k * Δ < (1 - ε) * (n : ℝ) ^ (k - 2) := by
      have := mul_lt_mul_of_pos_left hlt (pow_pos (by norm_num : (0 : ℝ) < 2) k)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    rw [div_lt_iff₀ (by have := oddCycleH_lt_one hn5; positivity)]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hn_pos (k - 2)
    have hprod_gt : (1 - ε) * (n : ℝ) ^ (k - 2) < (1 - ε / 2) * (2 * (1 - h) * (n : ℝ) ^ (k - 2)) := by
      have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - ε / 2)).mp h2_1mh_gt
      nlinarith [h1, hpow_pos]
    linarith only [hnum_lt, hprod_gt]
  -- `n * k * tan^2(x) < 3 * (k / n) < η / 2`
  have htan_term : (n : ℝ) * (k : ℝ) * (Real.tan x) ^ 2 < η / 2 := by
    have hcos_x_gt : (0.99 : ℝ) < Real.cos x := by
      have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      have h2 : x ^ 2 < 0.0081 := by
        calc x ^ 2 < (0.09 : ℝ) ^ 2 := pow_lt_pow_left₀ hx_lt (le_of_lt hx_pos) (by norm_num)
          _ = 0.0081 := by norm_num
      linarith only [h1, h2]
    have htan_lt : Real.tan x < 3.1416 / (1.98 * (n : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith only [hcos_x_gt])]
      have hsin_le : Real.sin x ≤ x := Real.sin_le (le_of_lt hx_pos)
      have hpi : x < 3.1416 / (2 * (n : ℝ)) :=
        div_lt_div_of_pos_right Real.pi_lt_d4 (by positivity)
      have hstep : 3.1416 / (2 * (n : ℝ)) = 3.1416 / (1.98 * (n : ℝ)) * 0.99 := by
        field_simp [ne_of_gt hn_pos]; ring
      have hmul : 3.1416 / (1.98 * (n : ℝ)) * 0.99 < 3.1416 / (1.98 * (n : ℝ)) * Real.cos x :=
        mul_lt_mul_of_pos_left hcos_x_gt (by positivity)
      linarith only [hsin_le, hpi, hstep, hmul]
    have htan_nn : 0 ≤ Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx_pos) (by linarith only [hx_lt, Real.pi_gt_three]))
        (by linarith only [hcos_x_gt])
    have htan2_lt : (Real.tan x) ^ 2 < 3 / (n : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ htan_lt htan_nn (by norm_num : 2 ≠ 0)
      have h2 : (3.1416 / (1.98 * (n : ℝ))) ^ 2 = (3.1416 / 1.98) ^ 2 / (n : ℝ) ^ 2 := by ring
      rw [h2] at h1
      have h3 : (3.1416 / 1.98 : ℝ) ^ 2 / (n : ℝ) ^ 2 < 3 / (n : ℝ) ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) (pow_pos hn_pos 2)
      linarith
    have hstep1 : (n : ℝ) * (k : ℝ) * (Real.tan x) ^ 2 < 3 * ((k : ℝ) / (n : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left htan2_lt (mul_pos hn_pos (by linarith only [hk_r] : (0 : ℝ) < k))
      convert h1 using 1; field_simp [ne_of_gt hn_pos]
    linarith only [hstep1, hkn_le_η6]
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_le1 : γ < 1 := lt_trans hγ_lt hs_lt1
  have hsmall : γ * (2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) < η / 2 := by
    have h1n2 : 1 / (n : ℝ) ^ 2 < 1 / (n : ℝ) :=
      div_lt_div_of_pos_left zero_lt_one hn_pos (by nlinarith only [hn_gt_18])
    have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
    have h1 : γ * (2 / (n : ℝ)) ≤ 2 * (1 / (n : ℝ)) := by
      have : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
      rw [this]; nlinarith only [hγ_le1, h1n_pos]
    have h2 : γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) ≤ 3 * (1 / (n : ℝ)) := by
      have hγ2 : γ ^ 2 ≤ 1 := by nlinarith only [hγ_nn, hγ_le1]
      have hsum : 1 / (n : ℝ) + 2 / (n : ℝ) ^ 2 ≤ 3 * (1 / (n : ℝ)) := by
        have : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
        linarith only [this, h1n2]
      have hsum_nn : 0 ≤ 1 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by positivity
      nlinarith only [hγ2, sq_nonneg γ, hsum, hsum_nn]
    linarith only [h1, h2, h1n_lt_η20, hη_pos]
  have hcontra' : 1 ≤ γ + (γ * (2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2)) +
      (n : ℝ) * (k : ℝ) * (Real.tan x) ^ 2 := by
    have heq : γ * (1 + 2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2) =
        γ + (γ * (2 / (n : ℝ)) + γ ^ 2 * (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2)) := by ring
    linarith only [hcontra, heq]
  linarith only [hcontra', hγ_lt, hsmall, htan_term]

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
