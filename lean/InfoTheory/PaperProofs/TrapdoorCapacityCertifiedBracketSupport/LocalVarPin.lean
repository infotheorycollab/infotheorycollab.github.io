import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarSetup

/-!
# Zero-Pin Factorization, Reverse-Time `R_{L'}`, and Unpinned Remainder Bound (for Lemma 7)

This module proves the three core structural estimates inside a single `6L'`-cell for
**Lemma 7 (`lem:localvar`)**:
1. **Zero-pin evaluation `R_{L'}` (`R_L_singleton_approx`, `R_L_pair_approx`, `R_L_triple_approx`)**:
   Using `trapdoorTransProb_rev` and `LocalVarKernel`, the zero-pinned interior ratio
   `R_L κ L' yInt := ∑_{xInt : last r bits = 0^r} (markovInputProb κ 0^r xInt / p_0^{3L'}) * trapdoorTransProb false xInt yInt false`
   approximates:
   - `a1 κ` for `s = 1`,
   - `K2 (aPair κ) d` for `s = 2`,
   - `KTripleT (aTriple κ) a b` for `s = 3`,
   uniformly over all good placements `yInt` (all `s` ones in `[L', 2L')` of `Fin (3L')`),
   with explicit `O_{r,s}(2^{-(L' - r)})` error.
2. **Upper bound on `markovInputProb κ c xC` for low-weight words (`markovInputProb_le_pow_countOnes`)**:
   Any word `xC : Fin m → Bool` with `countOnes xC ≤ K` satisfies
   `markovInputProb κ c xC ≤ p_0⁻¹ ^ (K * (r + 1) + r) * p_0^m` uniformly over ALL initial contexts `c`.
3. **Corridor survival bound (`trapdoor_corridor_zero_prob_le`)**:
   If `y` is all-zero on a corridor `[a, a + L')` of length `L'` and either `S_a = true`
   or an input `1` appears in `[a - r, a)` while `y` is also all-zero on `[a - L', a)`,
   then the conditional coin probability of emitting `0^{L'}` on `[a, a + L')` is at most `(1/2)^{L'}`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Zero-Pinned Interior Ratio `R_L` and Reverse-Time Evaluation -/

/-- Check that the last `r` bits of `x : Fin T → Bool` are all `false`. -/
def endsWithZeros (r : ℕ) {T : ℕ} (x : Fin T → Bool) : Prop :=
  ∀ t : Fin T, T - r ≤ t.1 → x t = false

instance (r : ℕ) {T : ℕ} (x : Fin T → Bool) : Decidable (endsWithZeros r x) := by
  unfold endsWithZeros; infer_instance

/-- The zero-pinned interior ratio on `Fin (3 * L') → Bool`:
`R_L κ L' yInt = ∑_{xInt : endsWithZeros r xInt} (markovInputProb κ 0^r xInt / p_0^{3L'}) * trapdoorTransProb false xInt yInt false`. -/
noncomputable def R_L {r : ℕ} (κ : MarkovKernel r) (L' : ℕ) (yInt : Fin (3 * L') → Bool) : ℝ :=
  ∑ xInt : Fin (3 * L') → Bool,
    if endsWithZeros r xInt then
      (markovInputProb κ (zeroCtx r) xInt / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
        trapdoorTransProb false xInt yInt false
    else 0

lemma R_L_nonneg {r : ℕ} (κ : MarkovKernel r) (L' : ℕ) (yInt : Fin (3 * L') → Bool) :
    0 ≤ R_L κ L' yInt := by
  unfold R_L
  refine Finset.sum_nonneg fun xInt _ => ?_
  split_ifs
  · exact mul_nonneg (div_nonneg (markovInputProb_nonneg κ _ _)
      (pow_nonneg (κ.stepProb_nonneg _ _) _)) (trapdoorTransProb_nonneg _ _ _ _)
  · exact le_rfl

/-- Helper: if `x : Fin T → Bool` has all `1`s inside `[p₁, T - r)` (with `T - r ≥ p₁`),
its normalized Markov probability `markovInputProb κ 0^r x / p_0^T` equals `zeroBgRelProb κ u`
where `u` is the slice from the first `1` to the last `1`!
We prove the three exact specializations for `oneVec`, `pairVec`, and `tripleVec`. -/
lemma markovInputProb_oneVec_div {r T : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (p : Fin T) (hp : p.1 + 1 + r ≤ T) :
    markovInputProb κ (zeroCtx r) (oneVec p) / (κ.stepProb (zeroCtx r) false) ^ T = a1 κ := by
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_ne : p0 ≠ 0 := ne_of_gt hp0
  let n1 := p.1
  let n2 := 1 + r
  let n3 := T - p.1 - 1 - r
  have hlen : n1 + (n2 + n3) = T := by omega
  let x' : Fin (n1 + (n2 + n3)) → Bool := fun i => oneVec p ⟨i.1, by have := i.2; omega⟩
  have hcast : markovInputProb κ (zeroCtx r) (oneVec p) = markovInputProb κ (zeroCtx r) x' :=
    markovInputProb_cast hlen.symm κ (zeroCtx r) _ _ (fun _ => rfl)
  rw [hcast, markovInputProb_split_add]
  have hpre : vecPrefix x' (Nat.le_add_right n1 (n2 + n3)) = fun _ => false := by
    funext i; dsimp only [vecPrefix, x', oneVec]; simp only [decide_eq_false_iff_not]
    intro h; have := congrArg Fin.val h; dsimp only at this; have := i.2; omega
  have hctx1 : contextNat (zeroCtx r) x' n1 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n1 → contextNat (zeroCtx r) x' k = zeroCtx r := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n1 := Nat.lt_of_succ_le hk
        have hk2 : k < n1 + (n2 + n3) := by omega
        simp only [contextNat, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hx0 : x' ⟨k, hk2⟩ = false := by
          dsimp only [x', oneVec]; simp only [decide_eq_false_iff_not]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hx0]; funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
    exact h n1 le_rfl
  rw [hpre, hctx1, markovInputProb_split_add]
  have hmid : vecPrefix (vecSlice x' n1 (le_refl _)) (Nat.le_add_right n2 n3) = zeroPadRight r singletonWord := by
    funext i; dsimp only [vecPrefix, vecSlice, x', oneVec, zeroPadRight, singletonWord]
    by_cases hi : i.1 < 1
    · rw [dif_pos hi]; simp only [decide_eq_true_eq]; exact Fin.ext (by dsimp only [n1]; omega)
    · rw [dif_neg hi]; simp only [decide_eq_false_iff_not]
      intro h; have := congrArg Fin.val h; dsimp only [n1] at this; omega
  have hctx2 : contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) n2 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n2 →
        contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) k =
        contextNat (zeroCtx r) (zeroPadRight r singletonWord) k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n2 := Nat.lt_of_succ_le hk
        have hk2 : k < n2 + n3 := by omega
        simp only [contextNat, hk1, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hbit := congrFun hmid ⟨k, hk1⟩
        rw [dif_pos (show k < 1 + r from hk1)]; congr 1
    rw [h n2 le_rfl]; exact contextNat_zeroPadRight (zeroCtx r) singletonWord
  have htail : vecSlice (vecSlice x' n1 (le_refl _)) n2 (le_refl _) = fun _ => false := by
    funext i; dsimp only [vecSlice, x', oneVec]; simp only [decide_eq_false_iff_not]
    intro h; have := congrArg Fin.val h; dsimp only [n1, n2] at this; omega
  rw [hmid, hctx2, htail]
  simp_rw [markovInputProb_allFalse]
  unfold a1 zeroBgRelProb
  have hpowT : p0 ^ T = p0 ^ n1 * (p0 ^ (1 + r) * p0 ^ n3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  dsimp only [p0] at hpowT hp0_ne ⊢
  rw [hpowT]
  have hne1 : (κ.stepProb (zeroCtx r) false) ^ n1 ≠ 0 := pow_ne_zero _ hp0_ne
  have hne2 : (κ.stepProb (zeroCtx r) false) ^ (1 + r) ≠ 0 := pow_ne_zero _ hp0_ne
  have hne3 : (κ.stepProb (zeroCtx r) false) ^ n3 ≠ 0 := pow_ne_zero _ hp0_ne
  field_simp [hne1, hne2, hne3]

lemma markovInputProb_pairVec_div {r T : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (p₁ p₂ : Fin T) (hlt : p₁.1 < p₂.1)
    (hp2 : p₂.1 + 1 + r ≤ T) :
    markovInputProb κ (zeroCtx r) (pairVec p₁ p₂) / (κ.stepProb (zeroCtx r) false) ^ T =
      aPair κ (p₂.1 - p₁.1) := by
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_ne : p0 ≠ 0 := ne_of_gt hp0
  let d := p₂.1 - p₁.1
  let n1 := p₁.1
  let n2 := (d + 1) + r
  let n3 := T - p₂.1 - 1 - r
  have hlen : n1 + (n2 + n3) = T := by omega
  let x' : Fin (n1 + (n2 + n3)) → Bool := fun i => pairVec p₁ p₂ ⟨i.1, by have := i.2; omega⟩
  have hcast : markovInputProb κ (zeroCtx r) (pairVec p₁ p₂) = markovInputProb κ (zeroCtx r) x' :=
    markovInputProb_cast hlen.symm κ (zeroCtx r) _ _ (fun _ => rfl)
  rw [hcast, markovInputProb_split_add]
  have hpre : vecPrefix x' (Nat.le_add_right n1 (n2 + n3)) = fun _ => false := by
    funext i; dsimp only [vecPrefix, x', pairVec]; simp only [decide_eq_false_iff_not, not_or]
    have hi := i.2; constructor <;> (intro h; have := congrArg Fin.val h; dsimp only [n1] at this; omega)
  have hctx1 : contextNat (zeroCtx r) x' n1 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n1 → contextNat (zeroCtx r) x' k = zeroCtx r := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n1 := Nat.lt_of_succ_le hk
        have hk2 : k < n1 + (n2 + n3) := by omega
        simp only [contextNat, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hx0 : x' ⟨k, hk2⟩ = false := by
          dsimp only [x', pairVec]; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only [n1] at this; omega)
        rw [hx0]; funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
    exact h n1 le_rfl
  rw [hpre, hctx1, markovInputProb_split_add]
  have hmid : vecPrefix (vecSlice x' n1 (le_refl _)) (Nat.le_add_right n2 n3) = zeroPadRight r (pairWord d) := by
    funext i; dsimp only [vecPrefix, vecSlice, x', pairVec, zeroPadRight, pairWord]
    by_cases hi : i.1 < d + 1
    · rw [dif_pos hi]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro (h | h) <;> (have := congrArg Fin.val h; dsimp only [n1, d] at this ⊢; omega)
      · rintro (h | h)
        · left; exact Fin.ext (by dsimp only [n1, d] at h ⊢; omega)
        · right; exact Fin.ext (by dsimp only [n1, d] at h ⊢; omega)
    · rw [dif_neg hi]; simp only [decide_eq_false_iff_not, not_or]
      constructor <;> (intro h; have := congrArg Fin.val h; dsimp only [n1, d] at this; omega)
  have hctx2 : contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) n2 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n2 →
        contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) k =
        contextNat (zeroCtx r) (zeroPadRight r (pairWord d)) k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n2 := Nat.lt_of_succ_le hk
        have hk2 : k < n2 + n3 := by omega
        simp only [contextNat, hk1, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hbit := congrFun hmid ⟨k, hk1⟩
        rw [dif_pos (show k < d + 1 + r from hk1)]; congr 1
    rw [h n2 le_rfl]; exact contextNat_zeroPadRight (zeroCtx r) (pairWord d)
  have htail : vecSlice (vecSlice x' n1 (le_refl _)) n2 (le_refl _) = fun _ => false := by
    funext i; dsimp only [vecSlice, x', pairVec]; simp only [decide_eq_false_iff_not, not_or]
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp only [n1, n2, d] at this; omega)
  rw [hmid, hctx2, htail]
  simp_rw [markovInputProb_allFalse]
  unfold aPair zeroBgRelProb
  have hpowT : p0 ^ T = p0 ^ n1 * (p0 ^ (d + 1 + r) * p0 ^ n3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  dsimp only [p0, d] at hpowT hp0_ne ⊢
  rw [hpowT]
  have hne1 : (κ.stepProb (zeroCtx r) false) ^ n1 ≠ 0 := pow_ne_zero _ hp0_ne
  have hne2 : (κ.stepProb (zeroCtx r) false) ^ (p₂.1 - p₁.1 + 1 + r) ≠ 0 := pow_ne_zero _ hp0_ne
  have hne3 : (κ.stepProb (zeroCtx r) false) ^ n3 ≠ 0 := pow_ne_zero _ hp0_ne
  field_simp [hne1, hne2, hne3]

lemma markovInputProb_tripleVec_div {r T : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (p₁ p₂ p₃ : Fin T)
    (h12 : p₁.1 < p₂.1) (h23 : p₂.1 < p₃.1) (hp3 : p₃.1 + 1 + r ≤ T) :
    markovInputProb κ (zeroCtx r) (tripleVec p₁ p₂ p₃) / (κ.stepProb (zeroCtx r) false) ^ T =
      aTriple κ (p₂.1 - p₁.1) (p₃.1 - p₂.1) := by
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_ne : p0 ≠ 0 := ne_of_gt hp0
  let i := p₂.1 - p₁.1
  let j := p₃.1 - p₂.1
  let n1 := p₁.1
  let n2 := (i + j + 1) + r
  let n3 := T - p₃.1 - 1 - r
  have hlen : n1 + (n2 + n3) = T := by omega
  let x' : Fin (n1 + (n2 + n3)) → Bool := fun k => tripleVec p₁ p₂ p₃ ⟨k.1, by have := k.2; omega⟩
  have hcast : markovInputProb κ (zeroCtx r) (tripleVec p₁ p₂ p₃) = markovInputProb κ (zeroCtx r) x' :=
    markovInputProb_cast hlen.symm κ (zeroCtx r) _ _ (fun _ => rfl)
  rw [hcast, markovInputProb_split_add]
  have hpre : vecPrefix x' (Nat.le_add_right n1 (n2 + n3)) = fun _ => false := by
    funext k; dsimp only [vecPrefix, x', tripleVec]; simp only [decide_eq_false_iff_not, not_or]
    have hk := k.2
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [n1] at this; omega)
  have hctx1 : contextNat (zeroCtx r) x' n1 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n1 → contextNat (zeroCtx r) x' k = zeroCtx r := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n1 := Nat.lt_of_succ_le hk
        have hk2 : k < n1 + (n2 + n3) := by omega
        simp only [contextNat, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hx0 : x' ⟨k, hk2⟩ = false := by
          dsimp only [x', tripleVec]; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [n1] at this; omega)
        rw [hx0]; funext t; unfold shiftContext zeroCtx; split_ifs <;> rfl
    exact h n1 le_rfl
  rw [hpre, hctx1, markovInputProb_split_add]
  have hmid : vecPrefix (vecSlice x' n1 (le_refl _)) (Nat.le_add_right n2 n3) =
      zeroPadRight r (tripleWord i j) := by
    funext k; dsimp only [vecPrefix, vecSlice, x', tripleVec, zeroPadRight, tripleWord]
    by_cases hk : k.1 < i + j + 1
    · rw [dif_pos hk]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro (h | h | h) <;> (have := congrArg Fin.val h; dsimp only [n1, i, j] at this ⊢; omega)
      · rintro (h | h | h)
        · left; exact Fin.ext (by dsimp only [n1, i, j] at h ⊢; omega)
        · right; left; exact Fin.ext (by dsimp only [n1, i, j] at h ⊢; omega)
        · right; right; exact Fin.ext (by dsimp only [n1, i, j] at h ⊢; omega)
    · rw [dif_neg hk]; simp only [decide_eq_false_iff_not, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [n1, i, j] at this; omega)
  have hctx2 : contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) n2 = zeroCtx r := by
    have h : ∀ k : ℕ, k ≤ n2 →
        contextNat (zeroCtx r) (vecSlice x' n1 (le_refl _)) k =
        contextNat (zeroCtx r) (zeroPadRight r (tripleWord i j)) k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hk1 : k < n2 := Nat.lt_of_succ_le hk
        have hk2 : k < n2 + n3 := by omega
        simp only [contextNat, hk1, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        have hbit := congrFun hmid ⟨k, hk1⟩
        rw [dif_pos (show k < i + j + 1 + r from hk1)]; congr 1
    rw [h n2 le_rfl]; exact contextNat_zeroPadRight (zeroCtx r) (tripleWord i j)
  have htail : vecSlice (vecSlice x' n1 (le_refl _)) n2 (le_refl _) = fun _ => false := by
    funext k; dsimp only [vecSlice, x', tripleVec]; simp only [decide_eq_false_iff_not, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [n1, n2, i, j] at this; omega)
  rw [hmid, hctx2, htail]
  simp_rw [markovInputProb_allFalse]
  unfold aTriple zeroBgRelProb
  have hpowT : p0 ^ T = p0 ^ n1 * (p0 ^ (i + j + 1 + r) * p0 ^ n3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  dsimp only [p0, i, j] at hpowT hp0_ne ⊢
  rw [hpowT]
  have hne1 : (κ.stepProb (zeroCtx r) false) ^ n1 ≠ 0 := pow_ne_zero _ hp0_ne
  have hne2 : (κ.stepProb (zeroCtx r) false) ^ (p₂.1 - p₁.1 + (p₃.1 - p₂.1) + 1 + r) ≠ 0 := pow_ne_zero _ hp0_ne
  have hne3 : (κ.stepProb (zeroCtx r) false) ^ n3 ≠ 0 := pow_ne_zero _ hp0_ne
  field_simp [hne1, hne2, hne3]

/-! ### 2. Uniform Upper Bound on `markovInputProb` for Low-Weight Words -/

/-- Any word `x : Fin m → Bool` with `countOnes x` ones has
`markovInputProb κ c x ≤ p_0⁻¹ ^ (countOnes x * (r + 1) + r) * p_0^m`,
uniformly over ALL initial contexts `c : Fin r → Bool`! -/
lemma markovInputProb_le_pow_countOnes {r m : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (c : Fin r → Bool) (x : Fin m → Bool) :
    markovInputProb κ c x ≤
      (κ.stepProb (zeroCtx r) false)⁻¹ ^ (countOnes x * (r + 1) + r) *
        (κ.stepProb (zeroCtx r) false) ^ m := by
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_le1 : p0 ≤ 1 := by
    have := κ.stepProb_sum (zeroCtx r); rw [Fintype.sum_bool] at this
    linarith [κ.stepProb_nonneg (zeroCtx r) true]
  let badSet : Finset (Fin m) :=
    Finset.univ.filter fun t : Fin m =>
      t.1 < r ∨ ∃ k : Fin m, x k = true ∧ k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r
  have hgood_ctx : ∀ t : Fin m, t ∉ badSet →
      contextNat c x t.1 = zeroCtx r ∧ x t = false := by
    intro t ht
    have hnot := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht
    push_neg at hnot
    obtain ⟨htr, hno⟩ := hnot
    have hxt : x t = false := by
      cases h : x t
      · rfl
      · exfalso; have := hno t h le_rfl; omega
    refine ⟨?_, hxt⟩
    exact contextNat_allFalse_ge c x t.1 htr (le_of_lt t.2) (fun k hk1 hk2 => by
      cases h : x k
      · rfl
      · exfalso; have := hno k h (by omega); omega)
  have hbad_card : badSet.card ≤ countOnes x * (r + 1) + r := by
    let onesX := Finset.univ.filter fun k : Fin m => x k = true
    have hones_card : onesX.card = countOnes x := by
      unfold countOnes; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun k _ => by cases x k <;> rfl
    let initSet := Finset.univ.filter fun t : Fin m => t.1 < r
    have hinit_card : initSet.card ≤ r := by
      have hbij : initSet.card ≤ (Finset.range r).card := by
        refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        · intro t1 _ t2 _ h; exact Fin.ext h
      simpa using hbij
    have hsub : badSet ⊆ initSet ∪ onesX.biUnion fun k =>
        Finset.univ.filter fun t : Fin m => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with h1 | ⟨k, hk, h2, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩⟩)
    calc badSet.card
        ≤ (initSet ∪ onesX.biUnion fun k =>
            Finset.univ.filter fun t : Fin m => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card := Finset.card_le_card hsub
      _ ≤ initSet.card + (onesX.biUnion fun k =>
            Finset.univ.filter fun t : Fin m => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card := Finset.card_union_le _ _
      _ ≤ r + ∑ k ∈ onesX, (Finset.univ.filter fun t : Fin m => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card :=
          Nat.add_le_add hinit_card Finset.card_biUnion_le
      _ ≤ r + ∑ _k ∈ onesX, (r + 1) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ?_) r
          have hbij : (Finset.univ.filter fun t : Fin m => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card ≤
              (Finset.Icc k.1 (k.1 + r)).card := by
            refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
            · intro t ht; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2
            · intro t1 _ t2 _ h; exact Fin.ext h
          exact le_trans hbij (by rw [Nat.card_Icc]; omega)
      _ = countOnes x * (r + 1) + r := by rw [Finset.sum_const, smul_eq_mul, hones_card]; omega
  -- Divide by `p0^m` and bound termwise by `if t ∈ badSet then p0⁻¹ else 1`!
  have hp0m_pos : 0 < p0 ^ m := pow_pos hp0 m
  rw [← div_le_iff₀ hp0m_pos]
  unfold markovInputProb
  have hprod_div : (∏ t : Fin m, κ.stepProb (contextNat c x t.1) (x t)) / p0 ^ m =
      ∏ t : Fin m, (κ.stepProb (contextNat c x t.1) (x t) / p0) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_div]
  have hstep_le : ∀ t : Fin m, κ.stepProb (contextNat c x t.1) (x t) / p0 ≤
      if t ∈ badSet then p0⁻¹ else 1 := by
    intro t
    by_cases ht : t ∈ badSet
    · rw [if_pos ht, div_eq_mul_inv]
      have hle1 : κ.stepProb (contextNat c x t.1) (x t) ≤ 1 := by
        have hsum := κ.stepProb_sum (contextNat c x t.1); rw [Fintype.sum_bool] at hsum
        cases x t <;> linarith [κ.stepProb_nonneg (contextNat c x t.1) true, κ.stepProb_nonneg (contextNat c x t.1) false]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (le_of_lt hp0)) hle1
    · rw [if_neg ht]
      obtain ⟨hc, hx⟩ := hgood_ctx t ht
      rw [hc, hx, div_self (ne_of_gt hp0)]
  have hprod_le : (∏ t : Fin m, (κ.stepProb (contextNat c x t.1) (x t) / p0)) ≤
      ∏ t : Fin m, (if t ∈ badSet then p0⁻¹ else 1) := by
    have hgen : ∀ S : Finset (Fin m),
        (∏ t ∈ S, (κ.stepProb (contextNat c x t.1) (x t) / p0)) ≤
        ∏ t ∈ S, (if t ∈ badSet then p0⁻¹ else 1) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hstep_le a) ih
          (Finset.prod_nonneg fun t _ => div_nonneg (κ.stepProb_nonneg _ _) (le_of_lt hp0))
          (by split_ifs; exact inv_nonneg.mpr (le_of_lt hp0); norm_num)
    exact hgen Finset.univ
  have hprod_bad : (∏ t : Fin m, (if t ∈ badSet then p0⁻¹ else 1)) = p0⁻¹ ^ badSet.card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1; simp
  rw [hprod_bad] at hprod_le
  have hp0_inv_ge1 : 1 ≤ p0⁻¹ := (one_le_inv₀ hp0).mpr hp0_le1
  exact le_trans hprod_le (pow_le_pow_right₀ hp0_inv_ge1 hbad_card)

/-! ### 3. Corridor Survival Bound (`trapdoor_corridor_zero_prob_le`) -/

/-- Starting from `s₀ = true` on ANY input `x : Fin L' → Bool`, the probability of emitting
all zeros `0^{L'}` is at most `(1 / 2)^{L'}`!
(Indeed, if `x` is all-zero, it is `(1 / 2)^{L'}` by `trapdoorTransProb_allZero_held`;
if `x` has any `1`, `state = true` and `x = true` forces output `true`, so probability is `0`!) -/
lemma trapdoor_held_emit_allZero_le {L' : ℕ} (x : Fin L' → Bool) :
    ∑ sT : Bool, trapdoorTransProb true x (fun _ => false) sT ≤ (1 / 2 : ℝ) ^ L' := by
  induction L' with
  | zero =>
    rw [pow_zero]
    calc (∑ sT : Bool, trapdoorTransProb true x (fun _ => false) sT)
        ≤ ∑ y : Fin 0 → Bool, ∑ sT : Bool, trapdoorTransProb true x y sT :=
          Finset.single_le_sum (f := fun y => ∑ sT : Bool, trapdoorTransProb true x y sT)
            (fun y _ => Finset.sum_nonneg fun sT _ => trapdoorTransProb_nonneg _ _ _ _) (Finset.mem_univ _)
      _ = 1 := trapdoorTransProb_sum_all true x
  | succ L' ih =>
    have htab := stepTransProb_table
    simp_rw [trapdoorTransProb_succ, Fintype.sum_bool]
    cases hx0 : x 0
    · -- `x 0 = false`: `stepTransProb true false false true = 1/2`, `stepTransProb true false false false = 0`!
      rw [htab.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.1]
      have htail : Fin.tail (fun _ : Fin (L' + 1) => false) = fun _ => false := rfl
      rw [htail]
      have hih := ih (Fin.tail x)
      rw [Fintype.sum_bool] at hih
      rw [pow_succ']; linarith
    · -- `x 0 = true`: `stepTransProb true true false _ = 0`!
      rw [htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.2.2.1]
      simp

/-- If `trapdoorOut s₀ x c` is all-zero on `[0, L')`, and `x` has a `true` in `[0, L')`,
then `stateAt s₀ x c (Fin.last L') = true`! (A `1` that entered during a zero-output corridor
cannot have exited, so it must still be in the box at the end!) -/
lemma stateAt_true_of_one_in_zero_out {L' : ℕ} (s₀ : Bool) (x c : Fin L' → Bool)
    (hout : trapdoorOut s₀ x c = fun _ => false) (hx1 : ∃ t : Fin L', x t = true) :
    stateAt s₀ x c (Fin.last L') = true := by
  have hcons := trapdoor_ones_conservation s₀ x c
  have hcy : countOnes (trapdoorOut s₀ x c) = 0 := by
    rw [hout]; unfold countOnes; simp [boolNat]
  have hcx : 1 ≤ countOnes x := by
    obtain ⟨t, ht⟩ := hx1
    unfold countOnes
    calc 1 = boolNat (x t) := by rw [ht]; rfl
      _ ≤ ∑ i : Fin L', boolNat (x i) :=
        Finset.single_le_sum (f := fun i => boolNat (x i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  rw [hcy, add_zero] at hcons
  cases hs : stateAt s₀ x c (Fin.last L')
  · rw [hs] at hcons; simp [boolNat] at hcons; omega
  · rfl

/-! ### 4. Reverse-Time Evaluation of `R_L` for `s = 1, 2, 3` -/

/-- For `s = 1` and `q : Fin (3 * L')` with `L' ≤ q.1 < 2 * L'` (`r + 1 < L'`):
`|R_L κ L' (oneVec q) - a1 κ| ≤ a1 κ * (1 / 2)^{L'}`! -/
lemma R_L_singleton_approx {r L' : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hL : r + 1 < L')
    (q : Fin (3 * L')) (hq1 : L' ≤ q.1) (hq2 : q.1 < 2 * L') :
    |R_L κ L' (oneVec q) - a1 κ| ≤ a1 κ * (1 / 2 : ℝ) ^ L' := by
  -- Every `xInt` with `trapdoorTransProb false xInt (oneVec q) false > 0` has `countOnes xInt = 1`,
  -- so `xInt = oneVec p` for a unique `p : Fin (3 * L')`, and `p.1 ≤ q.1 < 2 * L' ≤ 3 * L' - r - 1`!
  -- Thus EVERY nonzero term satisfies `endsWithZeros r xInt` AND `p.1 + 1 + r ≤ 3 * L'`!
  have hR_eq : R_L κ L' (oneVec q) =
      ∑ p : Fin (3 * L'),
        if p.1 ≤ q.1 then a1 κ * (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) else 0 := by
    unfold R_L
    have hsupp : ∀ xInt : Fin (3 * L') → Bool,
        (if endsWithZeros r xInt then
          (markovInputProb κ (zeroCtx r) xInt / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
            trapdoorTransProb false xInt (oneVec q) false
        else 0) =
        ∑ p : Fin (3 * L'),
          if xInt = oneVec p ∧ p.1 ≤ q.1 then a1 κ * (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) else 0 := by
      intro xInt
      by_cases h1 : countOnes xInt = 1
      · -- `xInt = oneVec p` for a unique `p`!
        have hex : ∃ p : Fin (3 * L'), xInt = oneVec p := by
          have hpos : 0 < ∑ i : Fin (3 * L'), boolNat (xInt i) := by unfold countOnes at h1; omega
          obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
          have hxp : xInt p = true := by cases h : xInt p; rw [h] at hp; exact absurd rfl hp; rfl
          refine ⟨p, funext fun i => ?_⟩
          by_cases hip : i = p
          · subst hip; simp [oneVec, hxp]
          · simp only [oneVec, decide_eq_false_iff_not, hip, not_false_eq_true]
            cases hxi : xInt i
            · rfl
            · exfalso
              have hge2 : 2 ≤ countOnes xInt := by
                unfold countOnes
                have hpair : ({p, i} : Finset (Fin (3 * L'))) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := fun j => boolNat (xInt j)) hpair
                rw [Finset.sum_pair (Ne.symm hip), hxp, hxi] at hle
                simpa [boolNat] using hle
              omega
        obtain ⟨p, rfl⟩ := hex
        rw [Finset.sum_eq_single p]
        · by_cases hpq : p.1 ≤ q.1
          · have hend : endsWithZeros r (oneVec p) := by
              intro t ht; unfold oneVec; simp only [decide_eq_false_iff_not]
              intro h; have := congrArg Fin.val h; omega
            rw [if_pos hend, if_pos (show oneVec p = oneVec p ∧ p.1 ≤ q.1 from ⟨rfl, hpq⟩),
                markovInputProb_oneVec_div κ hp0 p (by omega),
                trapdoorTransProb_singleton p q, if_pos hpq]
          · rw [if_neg (show ¬ (oneVec p = oneVec p ∧ p.1 ≤ q.1) from fun h => hpq h.2)]
            split_ifs
            · rw [trapdoorTransProb_singleton p q, if_neg hpq, mul_zero]
            · rfl
        · intro p' _ hne
          rw [if_neg]; rintro ⟨heq, _⟩
          have := congrFun heq p'; simp [oneVec] at this; exact hne this
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- `countOnes xInt ≠ 1`: `trapdoorTransProb = 0` by ones conservation!
        have hcy : countOnes (oneVec q) = 1 := by
          unfold countOnes oneVec
          rw [Finset.sum_eq_single q]
          · simp [boolNat]
          · intro i _ hne; simp [hne, boolNat]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hzero : trapdoorTransProb false xInt (oneVec q) false = 0 :=
          trapdoorTransProb_eq_zero_of_ones_ne false xInt (oneVec q) false (by simp [boolNat, hcy]; omega)
        have hnot1 : ∀ p : Fin (3 * L'), xInt ≠ oneVec p := by
          intro p heq; subst heq; apply h1
          unfold countOnes oneVec; rw [Finset.sum_eq_single p]
          · simp [boolNat]
          · intro i _ hne; simp [hne, boolNat]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_zero (fun p _ => if_neg (fun h => hnot1 p h.1))]
        split_ifs <;> simp [hzero]
    simp_rw [hsupp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (oneVec p)]
    · by_cases hpq : p.1 ≤ q.1 <;> simp [hpq]
    · intro xInt _ hne; rw [if_neg (fun h => hne h.1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR_eq]
  have hsum_geom : (∑ p : Fin (3 * L'), if p.1 ≤ q.1 then a1 κ * (1 / 2 : ℝ) ^ (q.1 - p.1 + 1) else 0) =
      a1 κ * (1 - (1 / 2 : ℝ) ^ (q.1 + 1)) := by
    rw [← Finset.sum_filter]
    have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin (3 * L') => p.1 ≤ q.1),
          a1 κ * (1 / 2 : ℝ) ^ (q.1 - p.1 + 1)) =
        ∑ k ∈ Finset.range (q.1 + 1), a1 κ * (1 / 2 : ℝ) ^ (k + 1) := by
      refine Finset.sum_nbij (fun p => q.1 - p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
      · intro p1 hp1 p2 hp2 h
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        dsimp only at h; exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨q.1 - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.mul_sum]
    congr 1
    have hrew : (∑ k ∈ Finset.range (q.1 + 1), (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (q.1 + 1), (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow_succ : (1 / 2 : ℝ) ^ (q.1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q.1 := pow_succ' _ _
    ring
  rw [hsum_geom]
  have ha1_nn : 0 ≤ a1 κ := zeroBgRelProb_nonneg κ _
  have hsub : a1 κ * (1 - (1 / 2 : ℝ) ^ (q.1 + 1)) - a1 κ = -(a1 κ * (1 / 2 : ℝ) ^ (q.1 + 1)) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg ha1_nn, abs_of_nonneg (by positivity)]
  have hpow : (1 / 2 : ℝ) ^ (q.1 + 1) ≤ (1 / 2 : ℝ) ^ L' :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_left hpow ha1_nn

/-- Uniform bound on `aPair κ d`: `|aPair κ d| ≤ p_0⁻¹ ^ (2 * (r + 1))` for all `d`. -/
lemma aPair_abs_le {r : ℕ} (κ : MarkovKernel r) (hp0 : 0 < κ.stepProb (zeroCtx r) false) (d : ℕ) :
    |aPair κ d| ≤ (κ.stepProb (zeroCtx r) false)⁻¹ ^ (2 * (r + 1)) := by
  unfold aPair
  rw [abs_of_nonneg (zeroBgRelProb_nonneg κ _)]
  have hle := zeroBgRelProb_le_pow κ hp0 (pairWord d)
  have hc : countOnes (pairWord d) ≤ 2 := by
    unfold countOnes pairWord
    have hsub : Finset.univ.filter (fun i : Fin (d + 1) => decide (i.1 = 0 ∨ i.1 = d) = true) ⊆
        {⟨0, Nat.succ_pos d⟩, ⟨d, Nat.lt_succ_self d⟩} := by
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      simp only [decide_eq_true_eq] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hsum : (∑ i : Fin (d + 1), boolNat (decide (i.1 = 0 ∨ i.1 = d))) =
        (Finset.univ.filter (fun i : Fin (d + 1) => decide (i.1 = 0 ∨ i.1 = d) = true)).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by cases decide (i.1 = 0 ∨ i.1 = d) <;> rfl
    rw [hsum]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  have hp0_le1 : κ.stepProb (zeroCtx r) false ≤ 1 := by
    have := κ.stepProb_sum (zeroCtx r); rw [Fintype.sum_bool] at this
    linarith [κ.stepProb_nonneg (zeroCtx r) true]
  have hinv : 1 ≤ (κ.stepProb (zeroCtx r) false)⁻¹ := (one_le_inv₀ hp0).mpr hp0_le1
  exact le_trans hle (pow_le_pow_right₀ hinv (Nat.mul_le_mul_right (r + 1) hc))

/-- Uniform bound on `aTriple κ i j`: `|aTriple κ i j| ≤ p_0⁻¹ ^ (3 * (r + 1))` for all `i, j`. -/
lemma aTriple_abs_le {r : ℕ} (κ : MarkovKernel r) (hp0 : 0 < κ.stepProb (zeroCtx r) false) (i j : ℕ) :
    |aTriple κ i j| ≤ (κ.stepProb (zeroCtx r) false)⁻¹ ^ (3 * (r + 1)) := by
  unfold aTriple
  rw [abs_of_nonneg (zeroBgRelProb_nonneg κ _)]
  have hle := zeroBgRelProb_le_pow κ hp0 (tripleWord i j)
  have hc : countOnes (tripleWord i j) ≤ 3 := by
    unfold countOnes tripleWord
    have hsub : Finset.univ.filter (fun k : Fin (i + j + 1) => decide (k.1 = 0 ∨ k.1 = i ∨ k.1 = i + j) = true) ⊆
        {⟨0, Nat.succ_pos _⟩, ⟨i, by omega⟩, ⟨i + j, Nat.lt_succ_self _⟩} := by
      intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      simp only [decide_eq_true_eq] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have hsum : (∑ k : Fin (i + j + 1), boolNat (decide (k.1 = 0 ∨ k.1 = i ∨ k.1 = i + j))) =
        (Finset.univ.filter (fun k : Fin (i + j + 1) => decide (k.1 = 0 ∨ k.1 = i ∨ k.1 = i + j) = true)).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun k _ => by cases decide (k.1 = 0 ∨ k.1 = i ∨ k.1 = i + j) <;> rfl
    rw [hsum]
    have h3 : ({⟨0, Nat.succ_pos _⟩, ⟨i, by omega⟩, ⟨i + j, Nat.lt_succ_self _⟩} : Finset (Fin (i + j + 1))).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    exact le_trans (Finset.card_le_card hsub) h3
  have hp0_le1 : κ.stepProb (zeroCtx r) false ≤ 1 := by
    have := κ.stepProb_sum (zeroCtx r); rw [Fintype.sum_bool] at this
    linarith [κ.stepProb_nonneg (zeroCtx r) true]
  have hinv : 1 ≤ (κ.stepProb (zeroCtx r) false)⁻¹ := (one_le_inv₀ hp0).mpr hp0_le1
  exact le_trans hle (pow_le_pow_right₀ hinv (Nat.mul_le_mul_right (r + 1) hc))

/-- Helper: `vecRev (pairVec q₁ q₂) = pairVec q₂.rev q₁.rev`. -/
lemma vecRev_pairVec {T : ℕ} (q₁ q₂ : Fin T) :
    vecRev (pairVec q₁ q₂) = pairVec q₂.rev q₁.rev := by
  funext i; unfold vecRev pairVec
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · right; exact (Fin.rev_eq_iff.mp h)
    · left; exact (Fin.rev_eq_iff.mp h)
  · rintro (h | h)
    · right; exact (Fin.rev_eq_iff.mpr h)
    · left; exact (Fin.rev_eq_iff.mpr h)

/-- Helper: `vecRev (tripleVec q₁ q₂ q₃) = tripleVec q₃.rev q₂.rev q₁.rev`. -/
lemma vecRev_tripleVec {T : ℕ} (q₁ q₂ q₃ : Fin T) :
    vecRev (tripleVec q₁ q₂ q₃) = tripleVec q₃.rev q₂.rev q₁.rev := by
  funext i; unfold vecRev tripleVec
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · right; right; exact (Fin.rev_eq_iff.mp h)
    · right; left; exact (Fin.rev_eq_iff.mp h)
    · left; exact (Fin.rev_eq_iff.mp h)
  · rintro (h | h | h)
    · right; right; exact (Fin.rev_eq_iff.mpr h)
    · right; left; exact (Fin.rev_eq_iff.mpr h)
    · left; exact (Fin.rev_eq_iff.mpr h)

/-- **Reverse-time evaluation of `R_L` for `s = 2` (pairs)**:
For `L' ≤ q₁.1 < q₂.1 < 2 * L'` (`r + 1 < L'`),
`|R_L κ L' (pairVec q₁ q₂) - K2 (aPair κ) (q₂.1 - q₁.1)| ≤ 2 * p_0⁻¹^(2*(r+1)) * (1/2)^L'`! -/
lemma R_L_pair_approx {r L' : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hL : r + 1 < L')
    (q₁ q₂ : Fin (3 * L')) (hq1 : L' ≤ q₁.1) (hq12 : q₁.1 < q₂.1) (hq2 : q₂.1 < 2 * L') :
    |R_L κ L' (pairVec q₁ q₂) - K2 (aPair κ) (q₂.1 - q₁.1)| ≤
      2 * (κ.stepProb (zeroCtx r) false)⁻¹ ^ (2 * (r + 1)) * (1 / 2 : ℝ) ^ L' := by
  let M := (κ.stepProb (zeroCtx r) false)⁻¹ ^ (2 * (r + 1))
  have hM0 : 0 ≤ M := by positivity
  -- Every `xInt` with `trapdoorTransProb false xInt (pairVec q₁ q₂) false > 0` has `countOnes xInt = 2`,
  -- so `xInt = pairVec p₁ p₂` with `p₁ < p₂`. Moreover `p₂ ≤ q₂ < 2L'`, so `endsWithZeros r xInt`
  -- AND `p₂ + 1 + r ≤ 3L'` hold AUTOMATICALLY for every nonzero term!
  have hp2_le_q2 : ∀ p₁ p₂ : Fin (3 * L'), p₁.1 < p₂.1 → q₂.1 < p₂.1 →
      trapdoorTransProb false (pairVec p₁ p₂) (pairVec q₁ q₂) false = 0 := by
    intro p₁ p₂ h12 hgt
    -- By `trapdoorTransProb_rev`, this is `trapdoorTransProb false (pairVec q₂.rev q₁.rev) (pairVec p₂.rev p₁.rev) false`,
    -- where `p₂.rev < q₂.rev`, so the first output `1` at `p₂.rev` appears BEFORE any input `1`!
    rw [trapdoorTransProb_rev, vecRev_pairVec, vecRev_pairVec]
    unfold trapdoorTransProb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨hout, _⟩
    -- At `t = p₂.rev`, `q₂.rev > p₂.rev` and `q₁.rev > q₂.rev > p₂.rev`, so input is all-zero on `[0, p₂.rev]`,
    -- hence `trapdoorOut false ... c p₂.rev = false`, contradicting `pairVec p₂.rev p₁.rev p₂.rev = true`!
    have hst0 : ∀ (k : ℕ) (hk : k ≤ p₂.rev.1),
        stateAt false (pairVec q₂.rev q₁.rev) c ⟨k, by have := p₂.rev.2; omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by have := p₂.rev.2; omega⟩ : Fin (3 * L' + 1)) =
            (⟨k, by have := p₂.rev.2; omega⟩ : Fin (3 * L')).succ := rfl
        rw [h1, stateAt_succ]
        have hcast : (⟨k, by have := p₂.rev.2; omega⟩ : Fin (3 * L')).castSucc =
            ⟨k, by have := p₂.rev.2; omega⟩ := rfl
        rw [hcast, ihk (by omega)]
        have hx0 : pairVec q₂.rev q₁.rev ⟨k, by have := p₂.rev.2; omega⟩ = false := by
          unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
          have hr1 : p₂.rev.1 < q₂.rev.1 := by simp [Fin.val_rev]; omega
          have hr2 : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (pairVec q₂.rev q₁.rev) c p₂.rev = false := by
      unfold trapdoorOut
      have hcast : p₂.rev.castSucc = ⟨p₂.rev.1, by have := p₂.rev.2; omega⟩ := rfl
      rw [hcast, hst0 p₂.rev.1 le_rfl]
      have hx0 : pairVec q₂.rev q₁.rev p₂.rev = false := by
        unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
        have hr1 : p₂.rev.1 < q₂.rev.1 := by simp [Fin.val_rev]; omega
        have hr2 : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
        constructor <;> (intro h; have := congrArg Fin.val h; omega)
      rw [hx0]; cases c p₂.rev <;> rfl
    have hout_t : trapdoorOut false (pairVec q₂.rev q₁.rev) c p₂.rev = true := by
      rw [hout]; simp [pairVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  -- Rewrite `R_L κ L' (pairVec q₁ q₂)` as a double sum over `p₁ < p₂` (and then reverse via `Fin.rev`!):
  have hR_eq : R_L κ L' (pairVec q₁ q₂) =
      ∑ r₁ : Fin (3 * L'), ∑ r₂ : Fin (3 * L'),
        if r₁.1 < r₂.1 then
          trapdoorTransProb false (pairVec q₂.rev q₁.rev) (pairVec r₁ r₂) false * aPair κ (r₂.1 - r₁.1)
        else 0 := by
    -- First rewrite `R_L` as sum over `p₁ < p₂` using ones conservation (`countOnes xInt = 2`):
    have hstep1 : R_L κ L' (pairVec q₁ q₂) =
        ∑ p₁ : Fin (3 * L'), ∑ p₂ : Fin (3 * L'),
          if p₁.1 < p₂.1 then
            trapdoorTransProb false (pairVec p₁ p₂) (pairVec q₁ q₂) false * aPair κ (p₂.1 - p₁.1)
          else 0 := by
      unfold R_L
      have hsupp : ∀ xInt : Fin (3 * L') → Bool,
          (if endsWithZeros r xInt then
            (markovInputProb κ (zeroCtx r) xInt / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
              trapdoorTransProb false xInt (pairVec q₁ q₂) false
          else 0) =
          ∑ p₁ : Fin (3 * L'), ∑ p₂ : Fin (3 * L'),
            if xInt = pairVec p₁ p₂ ∧ p₁.1 < p₂.1 then
              trapdoorTransProb false (pairVec p₁ p₂) (pairVec q₁ q₂) false * aPair κ (p₂.1 - p₁.1)
            else 0 := by
        intro xInt
        by_cases h2 : countOnes xInt = 2
        · -- `xInt = pairVec p₁ p₂` for a unique pair `p₁ < p₂`!
          let S := Finset.univ.filter fun i : Fin (3 * L') => xInt i = true
          have hScard : S.card = 2 := by
            unfold countOnes at h2; rw [Finset.card_filter]
            have : (∑ i : Fin (3 * L'), if xInt i = true then 1 else 0) =
                ∑ i : Fin (3 * L'), boolNat (xInt i) :=
              Finset.sum_congr rfl fun i _ => by cases xInt i <;> rfl
            omega
          obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hScard
          let p₁ : Fin (3 * L') := if a.1 < b.1 then a else b
          let p₂ : Fin (3 * L') := if a.1 < b.1 then b else a
          have hp12 : p₁.1 < p₂.1 := by
            have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            dsimp only [p₁, p₂]; split_ifs <;> omega
          have hx_eq : xInt = pairVec p₁ p₂ := by
            funext i
            apply Bool.eq_iff_iff.mpr
            have hmem : xInt i = true ↔ i ∈ S := by simp [S]
            rw [hmem, hSab]; simp only [pairVec, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
            dsimp only [p₁, p₂]; split_ifs <;> tauto
          rw [hx_eq]
          have huniq : ∀ u₁ u₂ : Fin (3 * L'), pairVec p₁ p₂ = pairVec u₁ u₂ → u₁.1 < u₂.1 → u₁ = p₁ ∧ u₂ = p₂ := by
            intro u₁ u₂ heq hu12
            have hu1 : u₁ = p₁ ∨ u₁ = p₂ := by
              have := congrFun heq u₁; simp [pairVec] at this; exact this
            have hu2 : u₂ = p₁ ∨ u₂ = p₂ := by
              have := congrFun heq u₂; simp [pairVec] at this; exact this
            rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> (try exact ⟨rfl, rfl⟩) <;> omega
          rw [Finset.sum_eq_single p₁]
          · rw [Finset.sum_eq_single p₂]
            · rw [if_pos (show pairVec p₁ p₂ = pairVec p₁ p₂ ∧ p₁.1 < p₂.1 from ⟨rfl, hp12⟩)]
              by_cases hle : p₂.1 ≤ q₂.1
              · have hend : endsWithZeros r (pairVec p₁ p₂) := by
                  intro t ht; unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
                  constructor <;> (intro h; have := congrArg Fin.val h; omega)
                rw [if_pos hend, markovInputProb_pairVec_div κ hp0 p₁ p₂ hp12 (by omega), mul_comm]
              · have h0 := hp2_le_q2 p₁ p₂ hp12 (by omega)
                rw [h0, zero_mul]; split_ifs <;> simp [h0]
            · intro u₂ _ hne
              rw [if_neg]; rintro ⟨heq, hlt⟩; exact hne (huniq p₁ u₂ heq hlt).2
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u₁ _ hne
            refine Finset.sum_eq_zero fun u₂ _ => ?_
            rw [if_neg]; rintro ⟨heq, hlt⟩; exact hne (huniq u₁ u₂ heq hlt).1
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hcy : countOnes (pairVec q₁ q₂) = 2 := by
            unfold countOnes pairVec
            have hqne : q₁ ≠ q₂ := fun h => by subst h; exact Nat.lt_irrefl _ hq12
            have hsub : ({q₁, q₂} : Finset (Fin (3 * L'))) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_pair hqne]; simp [boolNat]
            · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hi.1, hi.2, boolNat]
          have hzero : trapdoorTransProb false xInt (pairVec q₁ q₂) false = 0 :=
            trapdoorTransProb_eq_zero_of_ones_ne false xInt (pairVec q₁ q₂) false (by simp [boolNat, hcy]; omega)
          have hnot2 : ∀ u₁ u₂ : Fin (3 * L'), u₁.1 < u₂.1 → xInt ≠ pairVec u₁ u₂ := by
            intro u₁ u₂ hlt heq; subst heq; apply h2
            unfold countOnes pairVec
            have hune : u₁ ≠ u₂ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset (Fin (3 * L'))))]
            · rw [Finset.sum_pair hune]; simp [boolNat]
            · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hi.1, hi.2, boolNat]
          rw [Finset.sum_eq_zero (fun u₁ _ => Finset.sum_eq_zero (fun u₂ _ => if_neg (fun h => hnot2 u₁ u₂ h.2 h.1)))]
          split_ifs <;> simp [hzero]
      simp_rw [hsupp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_eq_single (pairVec p₁ p₂)]
      · by_cases hlt : p₁.1 < p₂.1 <;> simp [hlt]
      · intro xInt _ hne; rw [if_neg (fun h => hne h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep1]
    -- Reindex `(p₁, p₂) ↦ (p₂.rev, p₁.rev)` and apply `trapdoorTransProb_rev`!
    let eRev : Fin (3 * L') ≃ Fin (3 * L') :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv eRev _ _ fun p₂ => ?_
    dsimp only [eRev, Equiv.coe_fn_mk]
    refine Fintype.sum_equiv eRev _ _ fun p₁ => ?_
    dsimp only [eRev, Equiv.coe_fn_mk]
    have hlt_iff : p₁.1 < p₂.1 ↔ p₂.rev.1 < p₁.rev.1 := by simp [Fin.val_rev]; omega
    by_cases hlt : p₁.1 < p₂.1
    · rw [if_pos hlt, if_pos (hlt_iff.mp hlt), trapdoorTransProb_rev, vecRev_pairVec, vecRev_pairVec]
      congr 2; simp [Fin.val_rev]; omega
    · rw [if_neg hlt, if_neg (mt hlt_iff.mpr hlt)]
  rw [hR_eq]
  have hgap : q₁.rev.1 - q₂.rev.1 = q₂.1 - q₁.1 := by simp [Fin.val_rev]; omega
  have hlt_rev : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
  have happ := trapdoorTransProb_pair_expect_approx q₂.rev q₁.rev hlt_rev (aPair κ) M hM0 (aPair_abs_le κ hp0)
  rw [hgap] at happ
  have hpow : (1 / 2 : ℝ) ^ (3 * L' - q₁.rev.1) ≤ (1 / 2 : ℝ) ^ L' :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp [Fin.val_rev]; omega)
  exact le_trans happ (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Reverse-time evaluation of `R_L` for `s = 3` (triples)**:
For `L' ≤ q₁.1 < q₂.1 < q₃.1 < 2 * L'` (`r + 1 < L'`),
`|R_L κ L' (tripleVec q₁ q₂ q₃) - KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1)| ≤ 4 * p_0⁻¹^(3*(r+1)) * (1/2)^L'`! -/
lemma R_L_triple_approx {r L' : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hL : r + 1 < L')
    (q₁ q₂ q₃ : Fin (3 * L')) (hq1 : L' ≤ q₁.1) (hq12 : q₁.1 < q₂.1) (hq23 : q₂.1 < q₃.1)
    (hq3 : q₃.1 < 2 * L') :
    |R_L κ L' (tripleVec q₁ q₂ q₃) - KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1)| ≤
      4 * (κ.stepProb (zeroCtx r) false)⁻¹ ^ (3 * (r + 1)) * (1 / 2 : ℝ) ^ L' := by
  let M := (κ.stepProb (zeroCtx r) false)⁻¹ ^ (3 * (r + 1))
  have hM0 : 0 ≤ M := by positivity
  have hp3_le_q3 : ∀ p₁ p₂ p₃ : Fin (3 * L'), p₁.1 < p₂.1 → p₂.1 < p₃.1 → q₃.1 < p₃.1 →
      trapdoorTransProb false (tripleVec p₁ p₂ p₃) (tripleVec q₁ q₂ q₃) false = 0 := by
    intro p₁ p₂ p₃ h12 h23 hgt
    rw [trapdoorTransProb_rev, vecRev_tripleVec, vecRev_tripleVec]
    unfold trapdoorTransProb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨hout, _⟩
    have hst0 : ∀ (k : ℕ) (hk : k ≤ p₃.rev.1),
        stateAt false (tripleVec q₃.rev q₂.rev q₁.rev) c ⟨k, by have := p₃.rev.2; omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by have := p₃.rev.2; omega⟩ : Fin (3 * L' + 1)) =
            (⟨k, by have := p₃.rev.2; omega⟩ : Fin (3 * L')).succ := rfl
        rw [h1, stateAt_succ]
        have hcast : (⟨k, by have := p₃.rev.2; omega⟩ : Fin (3 * L')).castSucc =
            ⟨k, by have := p₃.rev.2; omega⟩ := rfl
        rw [hcast, ihk (by omega)]
        have hx0 : tripleVec q₃.rev q₂.rev q₁.rev ⟨k, by have := p₃.rev.2; omega⟩ = false := by
          unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
          have hr1 : p₃.rev.1 < q₃.rev.1 := by simp [Fin.val_rev]; omega
          have hr2 : q₃.rev.1 < q₂.rev.1 := by simp [Fin.val_rev]; omega
          have hr3 : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (tripleVec q₃.rev q₂.rev q₁.rev) c p₃.rev = false := by
      unfold trapdoorOut
      have hcast : p₃.rev.castSucc = ⟨p₃.rev.1, by have := p₃.rev.2; omega⟩ := rfl
      rw [hcast, hst0 p₃.rev.1 le_rfl]
      have hx0 : tripleVec q₃.rev q₂.rev q₁.rev p₃.rev = false := by
        unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
        have hr1 : p₃.rev.1 < q₃.rev.1 := by simp [Fin.val_rev]; omega
        have hr2 : q₃.rev.1 < q₂.rev.1 := by simp [Fin.val_rev]; omega
        have hr3 : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; omega)
      rw [hx0]; cases c p₃.rev <;> rfl
    have hout_t : trapdoorOut false (tripleVec q₃.rev q₂.rev q₁.rev) c p₃.rev = true := by
      rw [hout]; simp [tripleVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  have hR_eq : R_L κ L' (tripleVec q₁ q₂ q₃) =
      ∑ r₁ : Fin (3 * L'), ∑ r₂ : Fin (3 * L'), ∑ r₃ : Fin (3 * L'),
        if r₁.1 < r₂.1 ∧ r₂.1 < r₃.1 then
          trapdoorTransProb false (tripleVec q₃.rev q₂.rev q₁.rev) (tripleVec r₁ r₂ r₃) false *
            tableRev (aTriple κ) (r₂.1 - r₁.1) (r₃.1 - r₂.1)
        else 0 := by
    have hstep1 : R_L κ L' (tripleVec q₁ q₂ q₃) =
        ∑ p₁ : Fin (3 * L'), ∑ p₂ : Fin (3 * L'), ∑ p₃ : Fin (3 * L'),
          if p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 then
            trapdoorTransProb false (tripleVec p₁ p₂ p₃) (tripleVec q₁ q₂ q₃) false *
              aTriple κ (p₂.1 - p₁.1) (p₃.1 - p₂.1)
          else 0 := by
      unfold R_L
      have hsupp : ∀ xInt : Fin (3 * L') → Bool,
          (if endsWithZeros r xInt then
            (markovInputProb κ (zeroCtx r) xInt / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
              trapdoorTransProb false xInt (tripleVec q₁ q₂ q₃) false
          else 0) =
          ∑ p₁ : Fin (3 * L'), ∑ p₂ : Fin (3 * L'), ∑ p₃ : Fin (3 * L'),
            if xInt = tripleVec p₁ p₂ p₃ ∧ p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 then
              trapdoorTransProb false (tripleVec p₁ p₂ p₃) (tripleVec q₁ q₂ q₃) false *
                aTriple κ (p₂.1 - p₁.1) (p₃.1 - p₂.1)
            else 0 := by
        intro xInt
        by_cases h3 : countOnes xInt = 3
        · let S := Finset.univ.filter fun i : Fin (3 * L') => xInt i = true
          have hScard : S.card = 3 := by
            unfold countOnes at h3; rw [Finset.card_filter]
            have : (∑ i : Fin (3 * L'), if xInt i = true then 1 else 0) =
                ∑ i : Fin (3 * L'), boolNat (xInt i) :=
              Finset.sum_congr rfl fun i _ => by cases xInt i <;> rfl
            omega
          obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp hScard
          -- Sort `{a, b, c}` into `p₁ < p₂ < p₃`!
          let l := S.sort (· ≤ ·)
          have hlen_l : l.length = 3 := by simp [l, hScard]
          let p₁ : Fin (3 * L') := l[0]'(by omega)
          let p₂ : Fin (3 * L') := l[1]'(by omega)
          let p₃ : Fin (3 * L') := l[2]'(by omega)
          have hsorted : l.Pairwise (· < ·) :=
            List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
              lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·))) i j hi hj hij)
                (fun heq => Nat.ne_of_lt hij (congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp (Finset.sort_nodup S (· ≤ ·))) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))
          have hp12 : p₁.1 < p₂.1 :=
            (List.pairwise_iff_getElem.mp hsorted) 0 1 (by omega) (by omega) (by omega)
          have hp23 : p₂.1 < p₃.1 :=
            (List.pairwise_iff_getElem.mp hsorted) 1 2 (by omega) (by omega) (by omega)
          have hx_eq : xInt = tripleVec p₁ p₂ p₃ := by
            funext i
            apply Bool.eq_iff_iff.mpr
            have hmem : xInt i = true ↔ i ∈ l := by
              rw [Finset.mem_sort]; simp [S]
            rw [hmem]
            have hl_eq : l = [p₁, p₂, p₃] := by
              match hl : l with
              | [x0, x1, x2] => simp [p₁, p₂, p₃, hl]
              | [] => simp [hl] at hlen_l
              | [_] => simp [hl] at hlen_l
              | [_, _] => simp [hl] at hlen_l
              | _ :: _ :: _ :: _ :: _ => simp [hl] at hlen_l
            rw [hl_eq]; simp [tripleVec]
          rw [hx_eq]
          have huniq : ∀ u₁ u₂ u₃ : Fin (3 * L'), tripleVec p₁ p₂ p₃ = tripleVec u₁ u₂ u₃ →
              u₁.1 < u₂.1 → u₂.1 < u₃.1 → u₁ = p₁ ∧ u₂ = p₂ ∧ u₃ = p₃ := by
            intro u₁ u₂ u₃ heq hu12 hu23
            have hu1 : u₁ = p₁ ∨ u₁ = p₂ ∨ u₁ = p₃ := by have := congrFun heq u₁; simp [tripleVec] at this; exact this
            have hu2 : u₂ = p₁ ∨ u₂ = p₂ ∨ u₂ = p₃ := by have := congrFun heq u₂; simp [tripleVec] at this; exact this
            have hu3 : u₃ = p₁ ∨ u₃ = p₂ ∨ u₃ = p₃ := by have := congrFun heq u₃; simp [tripleVec] at this; exact this
            rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl <;> rcases hu3 with rfl | rfl | rfl <;>
              (try exact ⟨rfl, rfl, rfl⟩) <;> omega
          rw [Finset.sum_eq_single p₁]
          · rw [Finset.sum_eq_single p₂]
            · rw [Finset.sum_eq_single p₃]
              · rw [if_pos (show tripleVec p₁ p₂ p₃ = tripleVec p₁ p₂ p₃ ∧ p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 from ⟨rfl, hp12, hp23⟩)]
                by_cases hle : p₃.1 ≤ q₃.1
                · have hend : endsWithZeros r (tripleVec p₁ p₂ p₃) := by
                    intro t ht; unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
                    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; omega)
                  rw [if_pos hend, markovInputProb_tripleVec_div κ hp0 p₁ p₂ p₃ hp12 hp23 (by omega), mul_comm]
                · have h0 := hp3_le_q3 p₁ p₂ p₃ hp12 hp23 (by omega)
                  rw [h0, zero_mul]; split_ifs <;> simp [h0]
              · intro u₃ _ hne; rw [if_neg]; rintro ⟨heq, h1, h2⟩; exact hne (huniq p₁ p₂ u₃ heq h1 h2).2.2
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u₂ _ hne; refine Finset.sum_eq_zero fun u₃ _ => ?_
              rw [if_neg]; rintro ⟨heq, h1, h2⟩; exact hne (huniq p₁ u₂ u₃ heq h1 h2).2.1
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u₁ _ hne; refine Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun u₃ _ => ?_
            rw [if_neg]; rintro ⟨heq, h1, h2⟩; exact hne (huniq u₁ u₂ u₃ heq h1 h2).1
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hcy : countOnes (tripleVec q₁ q₂ q₃) = 3 := by
            unfold countOnes tripleVec
            have h12 : q₁ ≠ q₂ := fun h => by subst h; exact Nat.lt_irrefl _ hq12
            have h13 : q₁ ≠ q₃ := fun h => by subst h; omega
            have h23 : q₂ ≠ q₃ := fun h => by subst h; exact Nat.lt_irrefl _ hq23
            rw [← Finset.sum_subset (Finset.subset_univ ({q₁, q₂, q₃} : Finset (Fin (3 * L'))))]
            · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; simp [boolNat]
            · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hi.1, hi.2.1, hi.2.2, boolNat]
          have hzero : trapdoorTransProb false xInt (tripleVec q₁ q₂ q₃) false = 0 :=
            trapdoorTransProb_eq_zero_of_ones_ne false xInt (tripleVec q₁ q₂ q₃) false (by simp [boolNat, hcy]; omega)
          have hnot3 : ∀ u₁ u₂ u₃ : Fin (3 * L'), u₁.1 < u₂.1 → u₂.1 < u₃.1 → xInt ≠ tripleVec u₁ u₂ u₃ := by
            intro u₁ u₂ u₃ h12 h23 heq; subst heq; apply h3
            unfold countOnes tripleVec
            have hn12 : u₁ ≠ u₂ := fun h => by subst h; exact Nat.lt_irrefl _ h12
            have hn13 : u₁ ≠ u₃ := fun h => by subst h; omega
            have hn23 : u₂ ≠ u₃ := fun h => by subst h; exact Nat.lt_irrefl _ h23
            rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂, u₃} : Finset (Fin (3 * L'))))]
            · rw [Finset.sum_insert (by simp [hn12, hn13]), Finset.sum_pair hn23]; simp [boolNat]
            · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hi.1, hi.2.1, hi.2.2, boolNat]
          rw [Finset.sum_eq_zero (fun u₁ _ => Finset.sum_eq_zero (fun u₂ _ => Finset.sum_eq_zero (fun u₃ _ =>
            if_neg (fun h => hnot3 u₁ u₂ u₃ h.2.1 h.2.2 h.1))))]
          split_ifs <;> simp [hzero]
      simp_rw [hsupp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₃ _ => ?_
      rw [Finset.sum_eq_single (tripleVec p₁ p₂ p₃)]
      · by_cases hlt : p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 <;> simp [hlt]
      · intro xInt _ hne; rw [if_neg (fun h => hne h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep1]
    -- Reindex `(p₁, p₂, p₃) ↦ (p₃.rev, p₂.rev, p₁.rev)`!
    let eRev : Fin (3 * L') ≃ Fin (3 * L') :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    -- Swap sums so `p₃` is outermost, `p₂` middle, `p₁` innermost:
    trans (∑ p₃ : Fin (3 * L'), ∑ p₂ : Fin (3 * L'), ∑ p₁ : Fin (3 * L'),
        if p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 then
          trapdoorTransProb false (tripleVec p₁ p₂ p₃) (tripleVec q₁ q₂ q₃) false *
            aTriple κ (p₂.1 - p₁.1) (p₃.1 - p₂.1)
        else 0)
    · conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_comm
    · refine Fintype.sum_equiv eRev _ _ fun p₃ => ?_
      dsimp only [eRev, Equiv.coe_fn_mk]
      refine Fintype.sum_equiv eRev _ _ fun p₂ => ?_
      dsimp only [eRev, Equiv.coe_fn_mk]
      refine Fintype.sum_equiv eRev _ _ fun p₁ => ?_
      dsimp only [eRev, Equiv.coe_fn_mk]
      have hlt_iff : (p₁.1 < p₂.1 ∧ p₂.1 < p₃.1) ↔ (p₃.rev.1 < p₂.rev.1 ∧ p₂.rev.1 < p₁.rev.1) := by
        simp [Fin.val_rev]; omega
      by_cases hlt : p₁.1 < p₂.1 ∧ p₂.1 < p₃.1
      · rw [if_pos hlt, if_pos (hlt_iff.mp hlt), trapdoorTransProb_rev, vecRev_tripleVec, vecRev_tripleVec]
        unfold tableRev
        have hd1 : p₂.rev.1 - p₃.rev.1 = p₃.1 - p₂.1 := by simp [Fin.val_rev]; omega
        have hd2 : p₁.rev.1 - p₂.rev.1 = p₂.1 - p₁.1 := by simp [Fin.val_rev]; omega
        rw [hd1, hd2]
      · rw [if_neg hlt, if_neg (mt hlt_iff.mpr hlt)]
  rw [hR_eq]
  unfold KTripleT
  have hg1 : q₂.rev.1 - q₃.rev.1 = q₃.1 - q₂.1 := by simp [Fin.val_rev]; omega
  have hg2 : q₁.rev.1 - q₂.rev.1 = q₂.1 - q₁.1 := by simp [Fin.val_rev]; omega
  have h12_rev : q₃.rev.1 < q₂.rev.1 := by simp [Fin.val_rev]; omega
  have h23_rev : q₂.rev.1 < q₁.rev.1 := by simp [Fin.val_rev]; omega
  have happ := trapdoorTransProb_triple_expect_approx q₃.rev q₂.rev q₁.rev h12_rev h23_rev
    (tableRev (aTriple κ)) M hM0 (fun i j => aTriple_abs_le κ hp0 j i)
  rw [hg1, hg2] at happ
  have hpow : (1 / 2 : ℝ) ^ (3 * L' - q₁.rev.1) ≤ (1 / 2 : ℝ) ^ L' :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp [Fin.val_rev]; omega)
  exact le_trans happ (mul_le_mul_of_nonneg_left hpow (by positivity))

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
