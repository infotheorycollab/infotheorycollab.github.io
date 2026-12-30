import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarKernel

/-!
# Local Zero-Background Perturbation Setup (Preliminaries for Lemma 7)

This module builds the reusable infrastructure for **Lemma 7 (`lem:localvar`)**:
1. `binaryEntropy_le_linear_log`: `binaryEntropy p ≤ p * (2 - log2 p)` for `0 < p ≤ 1/2`.
2. `telescoping_F_block_le_zero`: cell-by-cell telescoping against `lemma_joining_F_upper`
   and `F_block_ge_of_opt` (if every cell gains `≥ δ`, then `δ ≤ 0`).
3. `patCell`: zero-padded pattern `0^{3L'} u 0^{3L'-τ}` of length `m = 6L'`, its exact
   Markov ratio `markovInputProb κ c patCell = zeroBgRelProb κ u * markovInputProb κ c 0^m`,
   and context preservation `contextNat c patCell m = zeroCtx r`.
4. `cellPerturb` / `iterPerturb`: the forward and reverse `J`-cell perturbation family `ν J j`,
   with exact pointwise ratio `ν(s₀, x_pat) = a(u) * ν(s₀, x_zero)` and exact Markov
   factorization across cell `j`.
5. `blockMismatch_replaceCell_approx`: deterministic belief-sequence bound on the single-cell
   mismatch change `d_nu (ν_{j+1}) - d_nu (ν_j)`.
6. `trapdoor_post_cell_coalesce`: geometric `2^{-k}` post-cell output coalescence under
   identical coins, for the bad-trigger entropy bound.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Elementary `binaryEntropy` Upper Bound and `F_block` Telescoping -/

/-- For `0 < p ≤ 1/2`, `binaryEntropy p ≤ p * (2 - log2 p)`. -/
lemma binaryEntropy_le_linear_log {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    binaryEntropy p ≤ p * (2 - log2 p) := by
  unfold binaryEntropy negPLogP
  have h1mp_pos : 0 < 1 - p := by linarith
  rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr h1mp_pos)]
  -- `-log (1 - p) = log (1 / (1 - p)) = log (1 + p / (1 - p)) ≤ p / (1 - p)`
  have hlog : Real.log (1 / (1 - p)) ≤ p / (1 - p) := by
    have h1 : 1 / (1 - p) = 1 + p / (1 - p) := by field_simp; ring
    rw [h1]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + p / (1 - p) by positivity)
    linarith
  have hneg_log : -Real.log (1 - p) ≤ p / (1 - p) := by
    rw [← Real.log_inv, ← one_div]; exact hlog
  have hterm2 : -(1 - p) * log2 (1 - p) ≤ 2 * p := by
    unfold log2
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      have h1 : Real.log (1 / 2 : ℝ) ≤ -1 / 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
      rw [one_div, Real.log_inv] at h1; linarith
    have hmul : (1 - p) * (-Real.log (1 - p)) ≤ p := by
      calc (1 - p) * (-Real.log (1 - p)) ≤ (1 - p) * (p / (1 - p)) :=
            mul_le_mul_of_nonneg_left hneg_log (le_of_lt h1mp_pos)
        _ = p := mul_div_cancel₀ p (ne_of_gt h1mp_pos)
    have hdiv : (1 - p) * (-Real.log (1 - p)) / Real.log 2 ≤ p / (1 / 2) := by
      calc (1 - p) * (-Real.log (1 - p)) / Real.log 2
          ≤ p / Real.log 2 := div_le_div_of_nonneg_right hmul (by linarith)
        _ ≤ p / (1 / 2) := div_le_div_of_nonneg_left (le_of_lt hp0) (by norm_num) hlog2_ge
    have hrew : -(1 - p) * (Real.log (1 - p) / Real.log 2) =
        (1 - p) * (-Real.log (1 - p)) / Real.log 2 := by ring
    rw [hrew]; linarith
  linarith

/-- Geometric sum `∑ k ∈ Finset.range N, (1/2)^k * (c + k) ≤ 2 * c + 2` for `c ≥ 0`. -/
lemma sum_geom_linear_le (N : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (c + (k : ℝ))) ≤ 2 * c + 2 := by
  have h1 : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hrew : ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    rw [hrew]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  have h2 : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (k : ℝ)) ≤ 2 := by
    have hid : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k * (k : ℝ)) =
        2 - (1 / 2 : ℝ) ^ n * ((n : ℝ) + 2) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        push_cast; rw [pow_succ]; ring
    cases N with
    | zero => simp
    | succ n =>
      rw [hid n]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ n * ((n : ℝ) + 2) := by positivity
      linarith
  have hsplit : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (c + (k : ℝ))) =
      c * (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) +
      (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  nlinarith

/-- **Cell-by-cell telescoping against `C_TD`**:
For a capacity-achieving stationary Markov process `(κ, π)` and cell length `m ≥ 1`,
if for every `J ≥ 1` we have a sequence `ν J 0, ..., ν J J` starting at `markovNu κ π (J * m)`
whose `F_block` increases by at least `δ` at every cell step `j < J`, then `δ ≤ 0`. -/
theorem telescoping_F_block_le_zero {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (ν : (J : ℕ) → ℕ → ProbDist (Bool × (Fin (J * m) → Bool)))
    (h0 : ∀ J : ℕ, 1 ≤ J → ν J 0 = markovNu κ π (J * m))
    (hstep : ∀ (J : ℕ) (_ : 1 ≤ J) (j : ℕ) (_ : j < J),
      δ ≤ F_block (ν J (j + 1)) - F_block (ν J j)) :
    δ ≤ 0 := by
  by_contra hlt
  push_neg at hlt
  let J : ℕ := Nat.ceil (6 / δ) + 1
  have hJ1 : 1 ≤ J := by omega
  have hJm : 1 ≤ J * m := Nat.mul_pos hJ1 hm
  have htele : ∀ k : ℕ, k ≤ J → (k : ℝ) * δ ≤ F_block (ν J k) - F_block (ν J 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hk
      have h1 := ihk (by omega)
      have h2 := hstep J hJ1 k (by omega)
      push_cast; linarith
  have hJ_gain := htele J le_rfl
  have hupper : F_block (ν J J) ≤ ((J * m : ℕ) : ℝ) * C_TD + 5 :=
    lemma_joining_F_upper hJm (ν J J)
  have hlower : ((J * m : ℕ) : ℝ) * C_TD ≤ F_block (ν J 0) := by
    rw [h0 J hJ1]
    exact (markovStationaryProcess κ π hπ).F_block_ge_of_opt hopt hJm
  have hle5 : (J : ℝ) * δ ≤ 5 := by linarith
  have hJ_gt : 6 / δ < (J : ℝ) := by
    have h1 : 6 / δ ≤ (Nat.ceil (6 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (J : ℝ) = (Nat.ceil (6 / δ) : ℝ) + 1 := by simp [J]
    linarith
  have hgt6 : 6 < (J : ℝ) * δ := (div_lt_iff₀ hlt).mp hJ_gt
  linarith

/-! ### 2. Zero-Padded Cell Pattern `patCell` and Its Exact Markov Ratio -/

/-- Place a pattern `u : Fin τ → Bool` at offset `3 * L'` inside a cell of length `6 * L'`. -/
def patCell (L' : ℕ) {τ : ℕ} (u : Fin τ → Bool) : Fin (6 * L') → Bool :=
  fun t => if h : 3 * L' ≤ t.1 ∧ t.1 < 3 * L' + τ then u ⟨t.1 - 3 * L', by omega⟩ else false

/-- If all `r` bits of `x : Fin n → Bool` in `[k - r, k)` (`r ≤ k ≤ n`) are `false`,
then `contextNat c x k = zeroCtx r`. -/
lemma contextNat_allFalse_ge {r n : ℕ} (c : Fin r → Bool) (x : Fin n → Bool)
    (k : ℕ) (hrk : r ≤ k) (hkn : k ≤ n)
    (hz : ∀ (t : Fin n), k - r ≤ t.1 → t.1 < k → x t = false) :
    contextNat c x k = zeroCtx r := by
  let c1 := contextNat c x (k - r)
  let z : Fin r → Bool := fun _ => false
  have hsh : ∀ j : ℕ, j ≤ r → contextNat c x (k - r + j) = contextNat c1 z j := by
    intro j; induction j with
    | zero => intro _; simp [c1, contextNat]
    | succ j ihj =>
      intro hj
      have hj1 : j < r := Nat.lt_of_succ_le hj
      have hj2 : k - r + j < n := by omega
      have hadd : k - r + (j + 1) = (k - r + j) + 1 := by omega
      rw [hadd]; simp only [contextNat, hj1, hj2, ↓reduceDIte]
      rw [ihj (Nat.le_of_lt hj1)]
      rw [hz ⟨k - r + j, hj2⟩ (by dsimp only; omega) (by dsimp only; omega)]
  have hsub : k - r + r = k := Nat.sub_add_cancel hrk
  rw [← hsub, hsh r le_rfl]
  exact contextNat_allFalse_eq_zeroCtx c1 z le_rfl (fun _ _ => rfl)

/-- `patCell` ends with at least `r` zeros (when `r + τ < L'`), so `contextNat c patCell (6 * L') = zeroCtx r`. -/
lemma contextNat_patCell {r τ : ℕ} (L' : ℕ) (hL : r + τ < L')
    (c : Fin r → Bool) (u : Fin τ → Bool) :
    contextNat c (patCell L' u) (6 * L') = zeroCtx r :=
  contextNat_allFalse_ge c (patCell L' u) (6 * L') (by omega) le_rfl (fun t ht1 _ => by
    unfold patCell; rw [dif_neg]; omega)

/-- `contextNat c (fun _ : Fin (6 * L') => false) (6 * L') = zeroCtx r` when `r ≤ 6 * L'`. -/
lemma contextNat_zeroCell {r : ℕ} (L' : ℕ) (hL : r ≤ 6 * L') (c : Fin r → Bool) :
    contextNat c (fun _ : Fin (6 * L') => false) (6 * L') = zeroCtx r :=
  contextNat_allFalse_ge c (fun _ => false) (6 * L') hL le_rfl (fun _ _ _ => rfl)

/-- **Exact pointwise Markov ratio of `patCell` over `0^{6L'}` from ANY initial context `c`**:
`markovInputProb κ c (patCell L' u) = zeroBgRelProb κ u * markovInputProb κ c (fun _ => false)`. -/
lemma markovInputProb_patCell {r τ : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (L' : ℕ) (hL : r + τ < L')
    (c : Fin r → Bool) (u : Fin τ → Bool) :
    markovInputProb κ c (patCell L' u) =
      zeroBgRelProb κ u * markovInputProb κ c (fun _ : Fin (6 * L') => false) := by
  set p0 := κ.stepProb (zeroCtx r) false
  -- Split `6 * L' = 3 * L' + ((τ + r) + (3 * L' - τ - r))`!
  let n1 := 3 * L'
  let n2 := τ + r
  let n3 := 3 * L' - τ - r
  have hlen : n1 + (n2 + n3) = 6 * L' := by omega
  let xPat : Fin (n1 + (n2 + n3)) → Bool := fun i => patCell L' u ⟨i.1, by omega⟩
  let xZer : Fin (n1 + (n2 + n3)) → Bool := fun _ => false
  have hcastP : markovInputProb κ c (patCell L' u) = markovInputProb κ c xPat :=
    markovInputProb_cast hlen.symm κ c _ _ (fun _ => rfl)
  have hcastZ : markovInputProb κ c (fun _ : Fin (6 * L') => false) = markovInputProb κ c xZer :=
    markovInputProb_cast hlen.symm κ c _ _ (fun _ => rfl)
  rw [hcastP, hcastZ, markovInputProb_split_add κ c xPat, markovInputProb_split_add κ c xZer]
  have hpre_eq : vecPrefix xPat (Nat.le_add_right n1 (n2 + n3)) =
      vecPrefix xZer (Nat.le_add_right n1 (n2 + n3)) := by
    funext i; unfold vecPrefix xPat xZer patCell; dsimp only
    rw [dif_neg]; omega
  have hctx1_P : contextNat c xPat n1 = zeroCtx r :=
    contextNat_allFalse_ge c xPat n1 (by omega) (by omega) (fun t _ ht2 => by
      unfold xPat patCell; dsimp only; rw [dif_neg]; omega)
  have hctx1_Z : contextNat c xZer n1 = zeroCtx r :=
    contextNat_allFalse_ge c xZer n1 (by omega) (by omega) (fun _ _ _ => rfl)
  rw [hpre_eq, hctx1_P, hctx1_Z]
  rw [markovInputProb_split_add κ (zeroCtx r) (vecSlice xPat n1 (le_refl _)),
      markovInputProb_split_add κ (zeroCtx r) (vecSlice xZer n1 (le_refl _))]
  have hmid_P : vecPrefix (vecSlice xPat n1 (le_refl _)) (Nat.le_add_right n2 n3) = zeroPadRight r u := by
    funext i; dsimp only [vecPrefix, vecSlice, xPat, patCell, zeroPadRight]
    by_cases hi : i.1 < τ
    · rw [dif_pos ⟨by dsimp only [n1]; omega, by dsimp only [n1]; omega⟩, dif_pos hi]
      congr 1; exact Fin.ext (by dsimp only [n1]; omega)
    · rw [dif_neg (by dsimp only [n1]; omega), dif_neg hi]
  have hmid_Z : vecPrefix (vecSlice xZer n1 (le_refl _)) (Nat.le_add_right n2 n3) = fun _ => false := rfl
  have hctx2_P : contextNat (zeroCtx r) (vecSlice xPat n1 (le_refl _)) n2 = zeroCtx r := by
    have hpre_ctx : contextNat (zeroCtx r) (vecSlice xPat n1 (le_refl _)) n2 =
        contextNat (zeroCtx r) (zeroPadRight r u) n2 := by
      have h : ∀ k : ℕ, k ≤ n2 →
          contextNat (zeroCtx r) (vecSlice xPat n1 (le_refl _)) k =
          contextNat (zeroCtx r) (zeroPadRight r u) k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have hk1 : k < n2 := Nat.lt_of_succ_le hk
          have hk2 : k < n2 + n3 := by omega
          simp only [contextNat, hk1, hk2, ↓reduceDIte]
          rw [ihk (Nat.le_of_lt hk1)]
          have hbit := congrFun hmid_P ⟨k, hk1⟩
          rw [dif_pos (show k < τ + r from hk1)]; congr 1
      exact h n2 le_rfl
    rw [hpre_ctx]; exact contextNat_zeroPadRight (zeroCtx r) u
  have hctx2_Z : contextNat (zeroCtx r) (vecSlice xZer n1 (le_refl _)) n2 = zeroCtx r :=
    contextNat_allFalse_ge _ _ n2 (by omega) (by omega) (fun _ _ _ => rfl)
  have htail_P : vecSlice (vecSlice xPat n1 (le_refl _)) n2 (le_refl _) = fun _ => false := by
    funext i; dsimp only [vecSlice, xPat, patCell]; rw [dif_neg]; omega
  have htail_Z : vecSlice (vecSlice xZer n1 (le_refl _)) n2 (le_refl _) = fun _ => false := rfl
  rw [hmid_P, hmid_Z, hctx2_P, hctx2_Z, htail_P, htail_Z]
  simp_rw [markovInputProb_allFalse]
  unfold zeroBgRelProb
  have hp0_ne : p0 ^ (τ + r) ≠ 0 := pow_ne_zero _ (ne_of_gt hp0)
  dsimp only [p0, n2] at hp0_ne ⊢
  field_simp [hp0_ne]

/-! ### 3. Cell Decomposition and Cell-by-Cell Perturbation Family `iterPerturb` -/

/-- Extract cell `j` (length `m`) from a length `J * m` vector `x`. -/
def getCell {J m : ℕ} (j : Fin J) (x : Fin (J * m) → Bool) : Fin m → Bool :=
  fun t => x ⟨j.1 * m + t.1, by nlinarith [j.2, t.2]⟩

/-- Replace cell `j` (length `m`) of `x` with `w : Fin m → Bool`. -/
def replaceCell {J m : ℕ} (j : Fin J) (w : Fin m → Bool) (x : Fin (J * m) → Bool) :
    Fin (J * m) → Bool :=
  fun i => if h : j.1 * m ≤ i.1 ∧ i.1 < (j.1 + 1) * m then
    w ⟨i.1 - j.1 * m, by have h1 := h.1; have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
  else x i

lemma getCell_replaceCell_self {J m : ℕ} (j : Fin J) (w : Fin m → Bool) (x : Fin (J * m) → Bool) :
    getCell j (replaceCell j w x) = w := by
  funext t; unfold getCell replaceCell; dsimp only
  rw [dif_pos ⟨by omega, by nlinarith [t.2]⟩]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma getCell_replaceCell_ne {J m : ℕ} {j k : Fin J} (hne : k ≠ j) (w : Fin m → Bool)
    (x : Fin (J * m) → Bool) :
    getCell k (replaceCell j w x) = getCell k x := by
  funext t; unfold getCell replaceCell; dsimp only
  have hnot : ¬ (j.1 * m ≤ k.1 * m + t.1 ∧ k.1 * m + t.1 < (j.1 + 1) * m) := by
    have hkj : k.1 ≠ j.1 := fun h => hne (Fin.ext h)
    by_cases hlt : k.1 < j.1
    · have : k.1 + 1 ≤ j.1 := by omega
      intro h; nlinarith [t.2]
    · have : j.1 + 1 ≤ k.1 := by omega
      intro h; nlinarith [t.2]
  rw [dif_neg hnot]

lemma replaceCell_replaceCell {J m : ℕ} (j : Fin J) (w₁ w₂ : Fin m → Bool)
    (x : Fin (J * m) → Bool) :
    replaceCell j w₂ (replaceCell j w₁ x) = replaceCell j w₂ x := by
  funext i; unfold replaceCell; split_ifs <;> rfl

lemma replaceCell_getCell {J m : ℕ} (j : Fin J) (x : Fin (J * m) → Bool) :
    replaceCell j (getCell j x) x = x := by
  funext i; unfold replaceCell getCell; split_ifs with h
  · congr 1; exact Fin.ext (by dsimp only; omega)
  · rfl

/-- Single-cell perturbation kernel on `Bool × (Fin (J * m) → Bool)`:
whenever `getCell j x = src`, replace cell `j` by `dst` with probability `ε` (keeping `x` w.p. `1 - ε`);
otherwise keep `(s₀, x)` with probability `1`. Requires `src ≠ dst` and `0 ≤ ε ≤ 1`. -/
noncomputable def cellPerturb {J m : ℕ} (j : Fin J) (src dst : Fin m → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : ProbDist (Bool × (Fin (J * m) → Bool))) :
    ProbDist (Bool × (Fin (J * m) → Bool)) where
  pmf bx :=
    if getCell j bx.2 = src then (1 - ε) * ν.pmf bx
    else if getCell j bx.2 = dst then ν.pmf bx + ε * ν.pmf (bx.1, replaceCell j src bx.2)
    else ν.pmf bx
  nonneg bx := by
    split_ifs
    · exact mul_nonneg (by linarith) (ν.nonneg bx)
    · exact add_nonneg (ν.nonneg bx) (mul_nonneg hε0 (ν.nonneg _))
    · exact ν.nonneg bx
  sum_one := by
    have hsplit : ∀ bx : Bool × (Fin (J * m) → Bool),
        (if getCell j bx.2 = src then (1 - ε) * ν.pmf bx
         else if getCell j bx.2 = dst then ν.pmf bx + ε * ν.pmf (bx.1, replaceCell j src bx.2)
         else ν.pmf bx) =
        ν.pmf bx +
        (if getCell j bx.2 = dst then ε * ν.pmf (bx.1, replaceCell j src bx.2) else 0) -
        (if getCell j bx.2 = src then ε * ν.pmf bx else 0) := by
      intro bx
      by_cases h1 : getCell j bx.2 = src
      · have h2 : getCell j bx.2 ≠ dst := fun h => hne (h1.symm.trans h)
        rw [if_pos h1, if_neg h2, if_pos h1]; ring
      · by_cases h2 : getCell j bx.2 = dst
        · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h1]; ring
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ν.sum_one]
    -- Bijection between `{bx | getCell j bx.2 = dst}` and `{bx | getCell j bx.2 = src}` via `replaceCell j src`!
    have hbij : (∑ bx : Bool × (Fin (J * m) → Bool),
          if getCell j bx.2 = dst then ε * ν.pmf (bx.1, replaceCell j src bx.2) else 0) =
        ∑ bx : Bool × (Fin (J * m) → Bool),
          if getCell j bx.2 = src then ε * ν.pmf bx else 0 := by
      let e : Bool × (Fin (J * m) → Bool) ≃ Bool × (Fin (J * m) → Bool) :=
        { toFun := fun bx =>
            if getCell j bx.2 = dst then (bx.1, replaceCell j src bx.2)
            else if getCell j bx.2 = src then (bx.1, replaceCell j dst bx.2)
            else bx
          invFun := fun bx =>
            if getCell j bx.2 = dst then (bx.1, replaceCell j src bx.2)
            else if getCell j bx.2 = src then (bx.1, replaceCell j dst bx.2)
            else bx
          left_inv := fun ⟨s, x⟩ => by
            dsimp only
            by_cases h1 : getCell j x = dst
            · rw [if_pos h1]; dsimp only
              rw [if_neg (by rw [getCell_replaceCell_self]; exact hne),
                  if_pos (getCell_replaceCell_self j src x), replaceCell_replaceCell, ← h1, replaceCell_getCell]
            · by_cases h2 : getCell j x = src
              · rw [if_neg h1, if_pos h2]; dsimp only
                rw [if_pos (getCell_replaceCell_self j dst x), replaceCell_replaceCell, ← h2, replaceCell_getCell]
              · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          right_inv := fun ⟨s, x⟩ => by
            dsimp only
            by_cases h1 : getCell j x = dst
            · rw [if_pos h1]; dsimp only
              rw [if_neg (by rw [getCell_replaceCell_self]; exact hne),
                  if_pos (getCell_replaceCell_self j src x), replaceCell_replaceCell, ← h1, replaceCell_getCell]
            · by_cases h2 : getCell j x = src
              · rw [if_neg h1, if_pos h2]; dsimp only
                rw [if_pos (getCell_replaceCell_self j dst x), replaceCell_replaceCell, ← h2, replaceCell_getCell]
              · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2] }
      rw [Fintype.sum_equiv e _ _ (fun bx => ?_)]
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases h1 : getCell j bx.2 = dst
      · rw [if_pos h1, if_pos h1]; dsimp only
        rw [if_pos (getCell_replaceCell_self j src bx.2)]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : getCell j bx.2 = src
        · rw [if_pos h2]; dsimp only
          rw [if_neg (by rw [getCell_replaceCell_self]; exact hne.symm)]
        · rw [if_neg h2, if_neg h2]
    rw [hbij]; ring

/-- Iterated cell-by-cell perturbation: applies `cellPerturb` to cells `0, 1, ..., k - 1`. -/
noncomputable def iterPerturb {J m : ℕ} (src dst : Fin m → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν₀ : ProbDist (Bool × (Fin (J * m) → Bool))) :
    ℕ → ProbDist (Bool × (Fin (J * m) → Bool))
  | 0 => ν₀
  | k + 1 =>
    if hk : k < J then cellPerturb ⟨k, hk⟩ src dst hne ε hε0 hε1 (iterPerturb src dst hne ε hε0 hε1 ν₀ k)
    else iterPerturb src dst hne ε hε0 hε1 ν₀ k

/-- **Exact factorization of `iterPerturb` across cell `j`**:
When `src` and `dst` BOTH end with `r` zeros (so `contextNat c src m = zeroCtx r = contextNat c dst m`),
perturbing cells `0, ..., j - 1` NEVER alters the Markov transition law of cells `j, ..., J - 1`!
Specifically, for every `k ≤ j` (`j : Fin J`), the ratio of `iterPerturb ... k` when changing
cell `j` from `0^m` to `patCell L' u` is **identically** `zeroBgRelProb κ u`! -/
lemma iterPerturb_pat_ratio {r τ J L' : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hL : r + τ < L')
    (u : Fin τ → Bool) (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1)
    (s₀ : Bool) (x : Fin (J * (6 * L')) → Bool)
    (hx0 : getCell j x = fun _ => false) :
    (iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k).pmf
        (s₀, replaceCell j (patCell L' u) x) =
      zeroBgRelProb κ u *
        (iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k).pmf (s₀, x) := by
  induction k generalizing x with
  | zero =>
    -- Base case `k = 0`: `markovNu κ π (J * m)`!
    -- Split `J * m = (j * m) + (m + (J - 1 - j) * m)` and use `markovInputProb_patCell`!
    simp only [iterPerturb, markovNu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [mul_left_comm (zeroBgRelProb κ u)]
    congr 1
    let m := 6 * L'
    let nL := j.1 * m
    let nR := (J - 1 - j.1) * m
    have hlen : nL + (m + nR) = J * (6 * L') := by
      dsimp only [nL, nR, m]; have hj := j.2; zify [show 1 ≤ J by omega, show j.1 ≤ J - 1 by omega]; ring
    let xA : Fin (nL + (m + nR)) → Bool := fun i => replaceCell j (patCell L' u) x ⟨i.1, by have := i.2; omega⟩
    let xB : Fin (nL + (m + nR)) → Bool := fun i => x ⟨i.1, by have := i.2; omega⟩
    have hA : markovInputProb κ c₀ (replaceCell j (patCell L' u) x) = markovInputProb κ c₀ xA :=
      markovInputProb_cast hlen.symm κ c₀ _ _ (fun _ => rfl)
    have hB : markovInputProb κ c₀ x = markovInputProb κ c₀ xB :=
      markovInputProb_cast hlen.symm κ c₀ _ _ (fun _ => rfl)
    rw [hA, hB, markovInputProb_split_add κ c₀ xA, markovInputProb_split_add κ c₀ xB]
    have hpre : vecPrefix xA (Nat.le_add_right nL (m + nR)) =
        vecPrefix xB (Nat.le_add_right nL (m + nR)) := by
      funext i; dsimp only [vecPrefix, xA, xB, replaceCell]; rw [dif_neg]; have := i.2; dsimp only [nL, m] at this ⊢; omega
    have hctxL : contextNat c₀ xA nL = contextNat c₀ xB nL := by
      have h : ∀ t : ℕ, t ≤ nL → contextNat c₀ xA t = contextNat c₀ xB t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          have ht1 : t < nL := Nat.lt_of_succ_le ht
          have ht2 : t < nL + (m + nR) := by omega
          simp only [contextNat, ht2, ↓reduceDIte]
          rw [iht (Nat.le_of_lt ht1)]
          have hbit := congrFun hpre ⟨t, ht1⟩
          simpa [vecPrefix] using congrArg (shiftContext _) hbit
      exact h nL le_rfl
    rw [hpre, hctxL]
    rw [markovInputProb_split_add κ (contextNat c₀ xB nL) (vecSlice xA nL (le_refl _)),
        markovInputProb_split_add κ (contextNat c₀ xB nL) (vecSlice xB nL (le_refl _))]
    have hmidA : vecPrefix (vecSlice xA nL (le_refl _)) (Nat.le_add_right m nR) = patCell L' u := by
      funext t; dsimp only [vecPrefix, vecSlice, xA, replaceCell]
      have ht := t.2
      rw [dif_pos ⟨by dsimp only [nL, m]; omega, by dsimp only [nL, m]; rw [add_mul, one_mul]; omega⟩]
      congr 1; exact Fin.ext (by dsimp only [nL, m]; omega)
    have hmidB : vecPrefix (vecSlice xB nL (le_refl _)) (Nat.le_add_right m nR) = fun _ => false := by
      funext t
      have := congrFun hx0 t
      simpa [vecPrefix, vecSlice, xB, getCell, nL, m] using this
    have hctxM_A : contextNat (contextNat c₀ xB nL) (vecSlice xA nL (le_refl _)) m = zeroCtx r := by
      have h : ∀ t : ℕ, t ≤ m →
          contextNat (contextNat c₀ xB nL) (vecSlice xA nL (le_refl _)) t =
          contextNat (contextNat c₀ xB nL) (patCell L' u) t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          have ht1 : t < m := Nat.lt_of_succ_le ht
          have ht2 : t < m + nR := by omega
          simp only [contextNat, ht1, ht2, ↓reduceDIte]
          rw [iht (Nat.le_of_lt ht1)]
          have hbit := congrFun hmidA ⟨t, ht1⟩
          rw [dif_pos (show t < 6 * L' from ht1)]; congr 1
      rw [h m le_rfl]; exact contextNat_patCell L' hL _ u
    have hctxM_B : contextNat (contextNat c₀ xB nL) (vecSlice xB nL (le_refl _)) m = zeroCtx r := by
      have h : ∀ t : ℕ, t ≤ m →
          contextNat (contextNat c₀ xB nL) (vecSlice xB nL (le_refl _)) t =
          contextNat (contextNat c₀ xB nL) (fun _ : Fin m => false) t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          have ht1 : t < m := Nat.lt_of_succ_le ht
          have ht2 : t < m + nR := by omega
          simp only [contextNat, ht1, ht2, ↓reduceDIte]
          rw [iht (Nat.le_of_lt ht1)]
          have hbit := congrFun hmidB ⟨t, ht1⟩
          congr 1
      rw [h m le_rfl]; exact contextNat_zeroCell L' (by omega) _
    have htail : vecSlice (vecSlice xA nL (le_refl _)) m (le_refl _) =
        vecSlice (vecSlice xB nL (le_refl _)) m (le_refl _) := by
      funext t; dsimp only [vecSlice, xA, xB, replaceCell]
      rw [dif_neg]; dsimp only [nL, m]; rw [add_mul, one_mul]; omega
    rw [hmidA, hmidB, hctxM_A, hctxM_B, htail, markovInputProb_patCell κ hp0 L' hL]
    ring
  | succ k ihk =>
    have hkJ : k < J := by omega
    have hkj : (⟨k, hkJ⟩ : Fin J) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    simp only [iterPerturb, hkJ, ↓reduceDIte, cellPerturb]
    rw [getCell_replaceCell_ne hkj]
    have hcomm : replaceCell ⟨k, hkJ⟩ src (replaceCell j (patCell L' u) x) =
        replaceCell j (patCell L' u) (replaceCell ⟨k, hkJ⟩ src x) := by
      funext i; unfold replaceCell
      by_cases h1 : k * (6 * L') ≤ i.1 ∧ i.1 < (k + 1) * (6 * L')
      · have h2 : ¬ (j.1 * (6 * L') ≤ i.1 ∧ i.1 < (j.1 + 1) * (6 * L')) := by
          intro h2; nlinarith [show k + 1 ≤ j.1 by omega]
        simp [h1, h2]
      · simp [h1]
    have hx0' : getCell j (replaceCell ⟨k, hkJ⟩ src x) = fun _ => false := by
      rw [getCell_replaceCell_ne hkj.symm, hx0]
    by_cases h1 : getCell ⟨k, hkJ⟩ x = src
    · rw [if_pos h1, if_pos h1, ihk (by omega) x hx0]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : getCell ⟨k, hkJ⟩ x = dst
      · rw [if_pos h2, if_pos h2, hcomm, ihk (by omega) x hx0,
            ihk (by omega) (replaceCell ⟨k, hkJ⟩ src x) hx0']; ring
      · rw [if_neg h2, if_neg h2, ihk (by omega) x hx0]

/-- Perturbing cells `0, ..., k - 1` (`k ≤ j`) preserves the marginal probability of any event
depending ONLY on cell `j` (in particular the probability `b` that `getCell j x = 0^m`),
provided `src` and `dst` are distinct! Wait: in fact `cellPerturb ⟨k, _⟩` is a probability-preserving
bijection on cell `k`, leaving `getCell j x` untouched! -/
lemma iterPerturb_cell_prob {J m : ℕ} (src dst : Fin m → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν₀ : ProbDist (Bool × (Fin (J * m) → Bool)))
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1) (w : Fin m → Bool) :
    (∑ bx : Bool × (Fin (J * m) → Bool),
      if getCell j bx.2 = w then (iterPerturb src dst hne ε hε0 hε1 ν₀ k).pmf bx else 0) =
    ∑ bx : Bool × (Fin (J * m) → Bool), if getCell j bx.2 = w then ν₀.pmf bx else 0 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    have hkJ : k < J := by omega
    have hkj : (⟨k, hkJ⟩ : Fin J) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    let ν := iterPerturb src dst hne ε hε0 hε1 ν₀ k
    have hstep_eq : iterPerturb src dst hne ε hε0 hε1 ν₀ (k + 1) =
        cellPerturb ⟨k, hkJ⟩ src dst hne ε hε0 hε1 ν := by
      simp only [iterPerturb, hkJ, ↓reduceDIte, ν]
    rw [hstep_eq, ← ihk (by omega)]
    have hsplit : ∀ bx : Bool × (Fin (J * m) → Bool),
        (if getCell j bx.2 = w then (cellPerturb ⟨k, hkJ⟩ src dst hne ε hε0 hε1 ν).pmf bx else 0) =
        (if getCell j bx.2 = w then ν.pmf bx else 0) +
        (if getCell j bx.2 = w ∧ getCell ⟨k, hkJ⟩ bx.2 = dst then
          ε * ν.pmf (bx.1, replaceCell ⟨k, hkJ⟩ src bx.2) else 0) -
        (if getCell j bx.2 = w ∧ getCell ⟨k, hkJ⟩ bx.2 = src then ε * ν.pmf bx else 0) := by
      intro bx
      unfold cellPerturb; dsimp only
      by_cases hw : getCell j bx.2 = w
      · by_cases h1 : getCell ⟨k, hkJ⟩ bx.2 = src
        · have h2 : getCell ⟨k, hkJ⟩ bx.2 ≠ dst := fun h => hne (h1.symm.trans h)
          rw [if_pos hw, if_pos h1, if_pos hw, if_neg (fun h => h2 h.2), if_pos ⟨hw, h1⟩]; ring
        · by_cases h2 : getCell ⟨k, hkJ⟩ bx.2 = dst
          · rw [if_pos hw, if_neg h1, if_pos h2, if_pos hw, if_pos ⟨hw, h2⟩, if_neg (fun h => h1 h.2)]; ring
          · rw [if_pos hw, if_neg h1, if_neg h2, if_pos hw, if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]; ring
      · rw [if_neg hw, if_neg hw, if_neg (fun h => hw h.1), if_neg (fun h => hw h.1)]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hbij : (∑ bx : Bool × (Fin (J * m) → Bool),
          if getCell j bx.2 = w ∧ getCell ⟨k, hkJ⟩ bx.2 = dst then
            ε * ν.pmf (bx.1, replaceCell ⟨k, hkJ⟩ src bx.2) else 0) =
        ∑ bx : Bool × (Fin (J * m) → Bool),
          if getCell j bx.2 = w ∧ getCell ⟨k, hkJ⟩ bx.2 = src then ε * ν.pmf bx else 0 := by
      let e : Bool × (Fin (J * m) → Bool) ≃ Bool × (Fin (J * m) → Bool) :=
        { toFun := fun bx =>
            if getCell ⟨k, hkJ⟩ bx.2 = dst then (bx.1, replaceCell ⟨k, hkJ⟩ src bx.2)
            else if getCell ⟨k, hkJ⟩ bx.2 = src then (bx.1, replaceCell ⟨k, hkJ⟩ dst bx.2)
            else bx
          invFun := fun bx =>
            if getCell ⟨k, hkJ⟩ bx.2 = dst then (bx.1, replaceCell ⟨k, hkJ⟩ src bx.2)
            else if getCell ⟨k, hkJ⟩ bx.2 = src then (bx.1, replaceCell ⟨k, hkJ⟩ dst bx.2)
            else bx
          left_inv := fun ⟨s, x⟩ => by
            dsimp only
            by_cases h1 : getCell ⟨k, hkJ⟩ x = dst
            · rw [if_pos h1]; dsimp only
              rw [if_neg (by rw [getCell_replaceCell_self]; exact hne),
                  if_pos (getCell_replaceCell_self _ src x), replaceCell_replaceCell, ← h1, replaceCell_getCell]
            · by_cases h2 : getCell ⟨k, hkJ⟩ x = src
              · rw [if_neg h1, if_pos h2]; dsimp only
                rw [if_pos (getCell_replaceCell_self _ dst x), replaceCell_replaceCell, ← h2, replaceCell_getCell]
              · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          right_inv := fun ⟨s, x⟩ => by
            dsimp only
            by_cases h1 : getCell ⟨k, hkJ⟩ x = dst
            · rw [if_pos h1]; dsimp only
              rw [if_neg (by rw [getCell_replaceCell_self]; exact hne),
                  if_pos (getCell_replaceCell_self _ src x), replaceCell_replaceCell, ← h1, replaceCell_getCell]
            · by_cases h2 : getCell ⟨k, hkJ⟩ x = src
              · rw [if_neg h1, if_pos h2]; dsimp only
                rw [if_pos (getCell_replaceCell_self _ dst x), replaceCell_replaceCell, ← h2, replaceCell_getCell]
              · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2] }
      · rw [Fintype.sum_equiv e _ _ (fun bx => ?_)]
        dsimp only [e, Equiv.coe_fn_mk]
        by_cases h1 : getCell ⟨k, hkJ⟩ bx.2 = dst
        · rw [if_pos h1]; dsimp only
          rw [getCell_replaceCell_ne hkj.symm, getCell_replaceCell_self]
          by_cases hw : getCell j bx.2 = w
          · rw [if_pos ⟨hw, h1⟩, if_pos ⟨hw, rfl⟩]
          · rw [if_neg (fun h => hw h.1), if_neg (fun h => hw h.1)]
        · rw [if_neg h1]
          by_cases h2 : getCell ⟨k, hkJ⟩ bx.2 = src
          · rw [if_pos h2]; dsimp only
            rw [getCell_replaceCell_ne hkj.symm, getCell_replaceCell_self]
            rw [if_neg (fun h => h1 h.2), if_neg (fun h => hne.symm h.2)]
          · rw [if_neg h2, if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2)]
    rw [hbij]; ring

/-- Lower bound on the stationary probability of `0^m` in cell `j` under `markovNu κ π (J * m)`:
it is at least `π_ctx(0^r) * p_0^m`! -/
lemma markovNu_zeroCell_prob_ge {r J m : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (j : Fin J) :
    (∑ s : Bool, π.pmf (zeroCtx r, s)) * (κ.stepProb (zeroCtx r) false) ^ m ≤
      ∑ bx : Bool × (Fin (J * m) → Bool),
        if getCell j bx.2 = (fun _ => false) then (markovNu κ π (J * m)).pmf bx else 0 := by
  -- By stationarity of `markovNu`, the marginal of cell `j` is `markovNu κ π m`!
  -- Even simpler: use `markovStationaryProcess` shift-invariance (or direct `markovInputProb_split_add` + `IsJointStationary`)!
  -- Wait: for `t = j * m`, the `(c, s)` distribution at time `j * m` is STILL `π` by `IsJointStationary`!
  -- Let's prove: `∑_{x : Fin k → Bool} ∑ c, π_ctx(c) * markovInputProb κ c x * 1_{contextNat c x k = c'} = π_ctx(c')`!
  let πCtx : (Fin r → Bool) → ℝ := fun c => ∑ s : Bool, π.pmf (c, s)
  have hπCtx_stat : ∀ (k : ℕ) (c' : Fin r → Bool),
      (∑ c : Fin r → Bool, ∑ x : Fin k → Bool,
        if contextNat c x k = c' then πCtx c * markovInputProb κ c x else 0) = πCtx c' := by
    intro k; induction k with
    | zero =>
      intro c'
      have h1 : ∀ c : Fin r → Bool, (∑ x : Fin 0 → Bool,
          if contextNat c x 0 = c' then πCtx c * markovInputProb κ c x else 0) =
          if c = c' then πCtx c else 0 := fun c => by
        rw [Finset.sum_eq_single (fun i => i.elim0)]
        · simp [contextNat, markovInputProb]
        · intro x _ hne; exfalso; exact hne (funext fun i => i.elim0)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]; simp
    | succ k ihk =>
      intro c'
      -- Split `x : Fin (k + 1) → Bool` into `(vecPrefix x, x (Fin.last k))`!
      let eSnoc : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun ⟨v, b⟩ i => if h : i.1 < k then v ⟨i.1, h⟩ else b
          invFun := fun x => (vecPrefix x (Nat.le_succ k), x (Fin.last k))
          left_inv := fun ⟨v, b⟩ => Prod.ext (by funext i; simp [vecPrefix, i.2]) (by simp [Fin.last])
          right_inv := fun x => by
            funext i; by_cases h : i.1 < k
            · simp [h, vecPrefix]
            · have hi : i = Fin.last k := Fin.ext (by simp; omega); simp [h, hi] }
      have hstep_ctx : ∀ (c : Fin r → Bool) (v : Fin k → Bool) (b : Bool),
          contextNat c (eSnoc (v, b)) (k + 1) = shiftContext (contextNat c v k) b ∧
          markovInputProb κ c (eSnoc (v, b)) = markovInputProb κ c v * κ.stepProb (contextNat c v k) b := by
        intro c v b
        have hctx : ∀ t : ℕ, t ≤ k → contextNat c (eSnoc (v, b)) t = contextNat c v t := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht
            have ht1 : t < k := Nat.lt_of_succ_le ht
            simp only [contextNat, show t < k + 1 by omega, ht1, ↓reduceDIte]
            rw [iht (Nat.le_of_lt ht1)]; simp [eSnoc, ht1]
        refine ⟨?_, ?_⟩
        · simp only [contextNat, lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte]
          rw [hctx k le_rfl]; simp [eSnoc]
        · unfold markovInputProb; rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun t _ => ?_
            rw [Fin.val_castSucc, hctx t.1 (Nat.le_of_lt t.2)]; simp [eSnoc, t.2]
          · rw [Fin.val_last, hctx k le_rfl]; simp [eSnoc, Fin.last]
      trans (∑ c₁ : Fin r → Bool, ∑ b : Bool,
          if shiftContext c₁ b = c' then πCtx c₁ * κ.stepProb c₁ b else 0)
      · trans (∑ c : Fin r → Bool, ∑ v : Fin k → Bool, ∑ b : Bool,
            if shiftContext (contextNat c v k) b = c' then
              πCtx c * (markovInputProb κ c v * κ.stepProb (contextNat c v k) b)
            else 0)
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
          rw [(hstep_ctx c v b).1, (hstep_ctx c v b).2]
        · trans (∑ c₁ : Fin r → Bool, ∑ c : Fin r → Bool, ∑ v : Fin k → Bool, ∑ b : Bool,
              if contextNat c v k = c₁ then
                if shiftContext c₁ b = c' then πCtx c * markovInputProb κ c v * κ.stepProb c₁ b else 0
              else 0)
          · conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            symm
            rw [Finset.sum_eq_single (contextNat c v k)]
            · refine Finset.sum_congr rfl fun b _ => by simp [mul_assoc]
            · intro c₁ _ hne; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine Finset.sum_congr rfl fun c₁ _ => ?_
            trans (∑ b : Bool, (∑ c : Fin r → Bool, ∑ v : Fin k → Bool,
                if contextNat c v k = c₁ then πCtx c * markovInputProb κ c v else 0) *
                (if shiftContext c₁ b = c' then κ.stepProb c₁ b else 0))
            · trans (∑ c : Fin r → Bool, ∑ b : Bool, ∑ v : Fin k → Bool,
                  if contextNat c v k = c₁ then
                    if shiftContext c₁ b = c' then πCtx c * markovInputProb κ c v * κ.stepProb c₁ b else 0
                  else 0)
              · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            · simp_rw [ihk c₁]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      · -- One-step stationarity of `πCtx` from `IsJointStationary κ π`!
        unfold πCtx
        have hstat : ∀ s' : Bool, π.pmf (c', s') =
            ∑ z : JointState r, π.pmf z * jointStepProb κ z (c', s') :=
          fun s' => (hπ (c', s')).symm
        simp_rw [hstat]
        symm
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        trans (∑ s₁ : Bool, π.pmf (c₁, s₁) * ∑ s' : Bool, jointStepProb κ (c₁, s₁) (c', s'))
        · refine Finset.sum_congr rfl fun s₁ _ => by rw [Finset.mul_sum]
        · have hrow : ∀ s₁ : Bool, (∑ s' : Bool, jointStepProb κ (c₁, s₁) (c', s')) =
              ∑ b : Bool, if shiftContext c₁ b = c' then κ.stepProb c₁ b else 0 := fun s₁ => by
            unfold jointStepProb
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hsh : shiftContext c₁ b = c'
            · rw [if_pos hsh]
              trans (κ.stepProb c₁ b * ∑ s' : Bool, ∑ c_coin : Bool,
                  if (trapdoorStep s₁ b c_coin).2 = s' then (1 / 2 : ℝ) else 0)
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c_coin _ => by
                  by_cases hs : (trapdoorStep s₁ b c_coin).2 = s' <;> simp [hsh, hs]
              · have h1 : (∑ s' : Bool, ∑ c_coin : Bool,
                    if (trapdoorStep s₁ b c_coin).2 = s' then (1 / 2 : ℝ) else 0) = 1 := by
                  rw [Finset.sum_comm]
                  trans (∑ _c_coin : Bool, (1 / 2 : ℝ))
                  · refine Finset.sum_congr rfl fun c_coin _ => by
                      rw [Finset.sum_eq_single (trapdoorStep s₁ b c_coin).2]
                      · simp
                      · intro s' _ hne; simp [Ne.symm hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [Fintype.sum_bool]; norm_num
                rw [h1, mul_one]
            · rw [if_neg hsh]; exact Finset.sum_eq_zero fun s' _ => by simp [hsh]
          simp_rw [hrow, ← Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  -- Now split `J * m = (j * m) + (m + (J - 1 - j) * m)` in the RHS!
  let nL := j.1 * m
  let nR := (J - 1 - j.1) * m
  have hlen : nL + (m + nR) = J * m := by
    dsimp only [nL, nR]; have hj := j.2; zify [show 1 ≤ J by omega, show j.1 ≤ J - 1 by omega]; ring
  have hnm : nL + m ≤ J * m := by omega
  let eSplit : ((Fin nL → Bool) × (Fin m → Bool) × (Fin nR → Bool)) ≃ (Fin (J * m) → Bool) :=
    { toFun := fun ⟨xL, xC, xR⟩ i =>
        if h1 : i.1 < nL then xL ⟨i.1, h1⟩
        else if h2 : i.1 < nL + m then xC ⟨i.1 - nL, by omega⟩
        else xR ⟨i.1 - (nL + m), by omega⟩
      invFun := fun x =>
        (fun i => x ⟨i.1, by omega⟩, getCell j x, fun i => x ⟨nL + m + i.1, by omega⟩)
      left_inv := fun ⟨xL, xC, xR⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · dsimp only; rw [dif_pos i.2]
        · unfold getCell; dsimp only
          have hi := i.2
          rw [dif_neg (by dsimp only [nL]; omega), dif_pos (by dsimp only [nL]; omega)]
          congr 1; exact Fin.ext (by dsimp only [nL]; omega)
        · dsimp only
          have hi := i.2
          rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun x => by
        funext i; dsimp only
        by_cases h1 : i.1 < nL
        · rw [dif_pos h1]
        · by_cases h2 : i.1 < nL + m
          · rw [dif_neg h1, dif_pos h2]; unfold getCell; dsimp only; congr 1; exact Fin.ext (by dsimp only [nL]; omega)
          · rw [dif_neg h1, dif_neg h2]; congr 1; exact Fin.ext (by dsimp only; omega) }
  -- Rewrite the RHS sum over `s : Bool` and `x : Fin (J * m) → Bool` via `eSplit`!
  rw [Fintype.sum_prod_type]
  have hsum_s : (∑ s : Bool, ∑ x : Fin (J * m) → Bool,
        if getCell j x = (fun _ => false) then (markovNu κ π (J * m)).pmf (s, x) else 0) =
      ∑ c : Fin r → Bool, ∑ x : Fin (J * m) → Bool,
        if getCell j x = (fun _ => false) then πCtx c * markovInputProb κ c x else 0 := by
    simp only [markovNu]
    trans (∑ s : Bool, ∑ c : Fin r → Bool, ∑ x : Fin (J * m) → Bool,
        if getCell j x = (fun _ => false) then π.pmf (c, s) * markovInputProb κ c x else 0)
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : getCell j x = fun _ => false
      · simp only [h0, ↓reduceIte, πCtx, Finset.sum_mul]
      · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_s]
  have hfac : ∀ (c : Fin r → Bool) (xL : Fin nL → Bool) (xC : Fin m → Bool) (xR : Fin nR → Bool),
      markovInputProb κ c (eSplit (xL, xC, xR)) =
        markovInputProb κ c xL *
        markovInputProb κ (contextNat c xL nL) xC *
        markovInputProb κ (contextNat (contextNat c xL nL) xC m) xR := by
    intro c xL xC xR
    let x' : Fin (nL + (m + nR)) → Bool := fun i => eSplit (xL, xC, xR) ⟨i.1, by omega⟩
    have hc : markovInputProb κ c (eSplit (xL, xC, xR)) = markovInputProb κ c x' :=
      markovInputProb_cast hlen.symm κ c _ _ (fun _ => rfl)
    rw [hc, markovInputProb_split_add]
    have hpre : vecPrefix x' (Nat.le_add_right nL (m + nR)) = xL := by
      funext i; simp [vecPrefix, x', eSplit, i.2]
    have hctxL : contextNat c x' nL = contextNat c xL nL := by
      have h : ∀ t : ℕ, t ≤ nL → contextNat c x' t = contextNat c xL t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          have ht1 : t < nL := Nat.lt_of_succ_le ht
          have ht2 : t < nL + (m + nR) := by omega
          simp only [contextNat, ht1, ht2, ↓reduceDIte]
          rw [iht (Nat.le_of_lt ht1)]; simp [x', eSplit, ht1]
      exact h nL le_rfl
    rw [hpre, hctxL, markovInputProb_split_add, mul_assoc]
    have hmid : vecPrefix (vecSlice x' nL (le_refl _)) (Nat.le_add_right m nR) = xC := by
      funext i; dsimp only [vecPrefix, vecSlice, x', eSplit, Equiv.coe_fn_mk]
      have hi := i.2
      rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hctxM : contextNat (contextNat c xL nL) (vecSlice x' nL (le_refl _)) m =
        contextNat (contextNat c xL nL) xC m := by
      have h : ∀ t : ℕ, t ≤ m →
          contextNat (contextNat c xL nL) (vecSlice x' nL (le_refl _)) t =
          contextNat (contextNat c xL nL) xC t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          have ht1 : t < m := Nat.lt_of_succ_le ht
          have ht2 : t < m + nR := by omega
          simp only [contextNat, ht1, ht2, ↓reduceDIte]
          rw [iht (Nat.le_of_lt ht1)]
          have hbit := congrFun hmid ⟨t, ht1⟩
          congr 1
      exact h m le_rfl
    have htail : vecSlice (vecSlice x' nL (le_refl _)) m (le_refl _) = xR := by
      funext i; dsimp only [vecSlice, x', eSplit, Equiv.coe_fn_mk]
      have hi := i.2
      rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hmid, hctxM, htail]
  have hrhs_eq : (∑ c : Fin r → Bool, ∑ x : Fin (J * m) → Bool,
        if getCell j x = (fun _ => false) then πCtx c * markovInputProb κ c x else 0) =
      ∑ c : Fin r → Bool, ∑ xL : Fin nL → Bool,
        πCtx c * markovInputProb κ c xL * markovInputProb κ (contextNat c xL nL) (fun _ : Fin m => false) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xL _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hget : ∀ xR : Fin nR → Bool, getCell j (eSplit (xL, fun _ => false, xR)) = fun _ => false := fun xR => by
        funext t; dsimp only [getCell, eSplit, Equiv.coe_fn_mk]
        have ht := t.2
        rw [dif_neg (by dsimp only [nL]; omega), dif_pos (by dsimp only [nL]; omega)]
      simp only [hget, ↓reduceIte, hfac]
      trans (πCtx c * markovInputProb κ c xL * markovInputProb κ (contextNat c xL nL) (fun _ : Fin m => false) *
          ∑ xR : Fin nR → Bool, markovInputProb κ (contextNat (contextNat c xL nL) (fun _ : Fin m => false) m) xR)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xR _ => by ring
      · rw [markovInputProb_sum, mul_one]
    · intro xC _ hne
      exact Finset.sum_eq_zero fun xR _ => by
        have hget : getCell j (eSplit (xL, xC, xR)) = xC := by
          funext t; dsimp only [getCell, eSplit, Equiv.coe_fn_mk]
          have ht := t.2
          rw [dif_neg (by dsimp only [nL]; omega), dif_pos (by dsimp only [nL]; omega)]
          congr 1; exact Fin.ext (by dsimp only [nL]; omega)
        rw [hget, if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs_eq]
  -- Drop all terms with `contextNat c xL nL ≠ zeroCtx r`!
  calc πCtx (zeroCtx r) * (κ.stepProb (zeroCtx r) false) ^ m
      = (∑ c : Fin r → Bool, ∑ xL : Fin nL → Bool,
          if contextNat c xL nL = zeroCtx r then πCtx c * markovInputProb κ c xL else 0) *
          markovInputProb κ (zeroCtx r) (fun _ : Fin m => false) := by
        rw [hπCtx_stat nL (zeroCtx r), markovInputProb_allFalse]
    _ = ∑ c : Fin r → Bool, ∑ xL : Fin nL → Bool,
          if contextNat c xL nL = zeroCtx r then
            πCtx c * markovInputProb κ c xL * markovInputProb κ (contextNat c xL nL) (fun _ : Fin m => false)
          else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xL _ => by split_ifs with h <;> simp [h]
    _ ≤ ∑ c : Fin r → Bool, ∑ xL : Fin nL → Bool,
          πCtx c * markovInputProb κ c xL * markovInputProb κ (contextNat c xL nL) (fun _ : Fin m => false) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun xL _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun s _ => π.nonneg _)
            (markovInputProb_nonneg κ c xL)) (markovInputProb_nonneg κ _ _)

/-! ### 4. Deterministic Single-Cell Mismatch Change Bound -/

/-- Exact `beliefNat` recursion for `k` steps of `0` inputs: `beliefNat` halves each step. -/
lemma beliefNat_zeros {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t₀ k : ℕ) (hk : t₀ + k ≤ n)
    (hz : ∀ (r : ℕ) (hr : r < k), x ⟨t₀ + r, by omega⟩ = false) :
    beliefNat s₀ x (t₀ + k) = beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ihk =>
    have hlt : t₀ + k < n := by omega
    have hadd : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
    rw [hadd]
    simp only [beliefNat, hlt, ↓reduceDIte]
    rw [hz k (Nat.lt_succ_self k), ihk (by omega) (fun r hr => hz r (by omega))]
    simp [boolToReal, pow_succ]; ring

/-- Exact linearity of `beliefNat` difference when two inputs agree from `t₀` onward:
`|beliefNat s₀ x₁ (t₀ + k) - beliefNat s₀ x₀ (t₀ + k)| = |beliefNat s₀ x₁ t₀ - beliefNat s₀ x₀ t₀| * (1/2)^k`. -/
lemma beliefNat_diff_agree {n : ℕ} (s₀ : Bool) (x₀ x₁ : Fin n → Bool) (t₀ k : ℕ) (hk : t₀ + k ≤ n)
    (hag : ∀ (r : ℕ) (hr : r < k), x₁ ⟨t₀ + r, by omega⟩ = x₀ ⟨t₀ + r, by omega⟩) :
    beliefNat s₀ x₁ (t₀ + k) - beliefNat s₀ x₀ (t₀ + k) =
      (beliefNat s₀ x₁ t₀ - beliefNat s₀ x₀ t₀) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ihk =>
    have hlt : t₀ + k < n := by omega
    have hadd : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
    rw [hadd]; simp only [beliefNat, hlt, ↓reduceDIte]
    rw [hag k (Nat.lt_succ_self k)]
    have := ihk (by omega) (fun r hr => hag r (by omega))
    rw [pow_succ]; linarith

/-- Exact superposition of `beliefNat` on `[t₀, t₀ + K]` when `x₀` is all-zero on `[t₀, t₀ + K)`
and `x₁` equals `u_ext` on `[t₀, t₀ + K)`. -/
lemma beliefNat_superpos {n : ℕ} (s₀ : Bool) (x₀ x₁ : Fin n → Bool) (u_ext : ℕ → Bool)
    (t₀ k : ℕ) (hk : t₀ + k ≤ n) (heq0 : beliefNat s₀ x₁ t₀ = beliefNat s₀ x₀ t₀)
    (hz0 : ∀ (r : ℕ) (hr : r < k), x₀ ⟨t₀ + r, by omega⟩ = false)
    (hu1 : ∀ (r : ℕ) (hr : r < k), x₁ ⟨t₀ + r, by omega⟩ = u_ext r) :
    beliefNat s₀ x₁ (t₀ + k) = beliefNat s₀ x₀ (t₀ + k) + beliefSeq u_ext k := by
  induction k with
  | zero => simp [beliefSeq, heq0]
  | succ k ihk =>
    have hlt : t₀ + k < n := by omega
    have hadd : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
    rw [hadd]; simp only [beliefNat, hlt, ↓reduceDIte, beliefSeq]
    rw [hz0 k (Nat.lt_succ_self k), hu1 k (Nat.lt_succ_self k),
        ihk (by omega) (fun r hr => hz0 r (by omega)) (fun r hr => hu1 r (by omega))]
    simp [boolToReal]; ring

/-- `beliefNat s₀ x t ∈ [0, 1]` for all `t`. -/
lemma beliefNat_mem_Icc {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : ℕ) :
    0 ≤ beliefNat s₀ x t ∧ beliefNat s₀ x t ≤ 1 := by
  induction t with
  | zero => cases s₀ <;> simp [beliefNat, boolToReal]
  | succ t iht =>
    simp only [beliefNat]
    split_ifs with h
    · cases x ⟨t, h⟩ <;> simp [boolToReal] <;> constructor <;> linarith
    · exact iht

/-- **Deterministic single-cell mismatch change bound**:
For any `(s₀, x)` with `getCell j x = 0^{6L'}` (`τ < L'`), replacing cell `j` by `patCell L' u`
changes `∑ t : Fin (J * 6L'), |boolToReal (x t) - beliefNat s₀ x t|` by `Δ_mis` up to
`6 * (1/2)^L' + |∑_{k < 2L'} |u_ext k - beliefSeq u_ext k| - Δ_mis|`! -/
lemma blockMismatch_replaceCell_approx {J L' τ : ℕ} (hL : τ < L')
    (j : Fin J) (u : Fin τ → Bool) (s₀ : Bool) (x : Fin (J * (6 * L')) → Bool)
    (hx0 : getCell j x = fun _ => false) (Δ_mis : ℝ) :
    let x₁ := replaceCell j (patCell L' u) x
    let u_ext : ℕ → Bool := fun k => if h : k < τ then u ⟨k, h⟩ else false
    |((∑ t : Fin (J * (6 * L')), |boolToReal (x₁ t) - beliefNat s₀ x₁ t.1|) -
      (∑ t : Fin (J * (6 * L')), |boolToReal (x t) - beliefNat s₀ x t.1|)) - Δ_mis| ≤
      |(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
      6 * (1 / 2 : ℝ) ^ L' := by
  intro x₁ u_ext
  let N := J * (6 * L')
  let B := j.1 * (6 * L')
  have hB_end : B + 6 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = B + 6 * L' := by dsimp only [B]; ring
    omega
  have hB_succ : (j.1 + 1) * (6 * L') = B + 6 * L' := by dsimp only [B]; ring
  let t₀ := B + 3 * L'
  let t₁ := B + 5 * L'
  have hpre_eq : ∀ t : Fin N, t.1 < t₀ → x₁ t = x t := by
    intro t ht; unfold x₁ replaceCell
    by_cases h1 : B ≤ t.1 ∧ t.1 < (j.1 + 1) * (6 * L')
    · rw [dif_pos h1]
      have hx_t : x t = false := by
        have := congrFun hx0 ⟨t.1 - B, by omega⟩
        unfold getCell at this; dsimp only at this
        have hfin : (⟨B + (t.1 - B), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only [B]; omega)
        rwa [hfin] at this
      rw [hx_t]; unfold patCell; rw [dif_neg]; dsimp only; omega
    · rw [dif_neg h1]
  have hpre_bel : ∀ t : ℕ, t ≤ t₀ → beliefNat s₀ x₁ t = beliefNat s₀ x t := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t iht =>
      intro ht
      have ht1 : t < t₀ := Nat.lt_of_succ_le ht
      have ht2 : t < J * (6 * L') := by dsimp only [N] at hB_end; omega
      simp only [beliefNat, ht2, ↓reduceDIte]
      rw [iht (Nat.le_of_lt ht1), hpre_eq ⟨t, ht2⟩ ht1]
  have hpost_eq : ∀ t : Fin N, t₁ ≤ t.1 → x₁ t = x t := by
    intro t ht; unfold x₁ replaceCell
    by_cases h1 : B ≤ t.1 ∧ t.1 < (j.1 + 1) * (6 * L')
    · rw [dif_pos h1]
      have hx_t : x t = false := by
        have := congrFun hx0 ⟨t.1 - B, by omega⟩
        unfold getCell at this; dsimp only at this
        have hfin : (⟨B + (t.1 - B), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only [B]; omega)
        rwa [hfin] at this
      rw [hx_t]; unfold patCell; rw [dif_neg]; dsimp only; omega
    · rw [dif_neg h1]
  -- Bound `beliefNat s₀ x t₀ ≤ (1/2)^(3*L')`
  have hbel0 : 0 ≤ beliefNat s₀ x t₀ ∧ beliefNat s₀ x t₀ ≤ (1 / 2 : ℝ) ^ (3 * L') := by
    have hdec := beliefNat_zeros s₀ x B (3 * L') (by omega) (fun r hr => by
      have := congrFun hx0 ⟨r, by omega⟩; simpa [getCell, B] using this)
    have hmem := beliefNat_mem_Icc s₀ x B
    rw [show B + 3 * L' = t₀ by rfl] at hdec
    rw [hdec]; constructor
    · exact mul_nonneg hmem.1 (by positivity)
    · nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 * L') by positivity]
  -- Bound `beliefSeq u_ext (2 * L') ≤ (1/2)^L'`
  have hu_tail : 0 ≤ beliefSeq u_ext (2 * L') ∧ beliefSeq u_ext (2 * L') ≤ (1 / 2 : ℝ) ^ L' := by
    have hdec := beliefSeq_zeros u_ext τ (2 * L' - τ) (fun r _ => by
      unfold u_ext; rw [dif_neg]; omega)
    rw [show τ + (2 * L' - τ) = 2 * L' by omega] at hdec
    have hb_mem : ∀ k : ℕ, 0 ≤ beliefSeq u_ext k ∧ beliefSeq u_ext k ≤ 1 := by
      intro k; induction k with
      | zero => simp [beliefSeq]
      | succ k ihk =>
        rw [beliefSeq]
        cases u_ext k <;> simp only [boolToReal, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
    rw [hdec]
    have hpow : (1 / 2 : ℝ) ^ (2 * L' - τ) ≤ (1 / 2 : ℝ) ^ L' :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    constructor
    · exact mul_nonneg (hb_mem τ).1 (by positivity)
    · calc beliefSeq u_ext τ * (1 / 2 : ℝ) ^ (2 * L' - τ)
          ≤ 1 * (1 / 2 : ℝ) ^ (2 * L' - τ) := mul_le_mul_of_nonneg_right (hb_mem τ).2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (2 * L' - τ) := one_mul _
        _ ≤ (1 / 2 : ℝ) ^ L' := hpow
  -- Split `∑ t : Fin N, (|x₁ - β₁| - |x - β|)` into `[0, t₀)` (= 0), `[t₀, t₁)`, and `[t₁, N)`!
  let diffT : Fin N → ℝ := fun t =>
    |boolToReal (x₁ t) - beliefNat s₀ x₁ t.1| - |boolToReal (x t) - beliefNat s₀ x t.1|
  have hsum_diff : (∑ t : Fin N, |boolToReal (x₁ t) - beliefNat s₀ x₁ t.1|) -
      (∑ t : Fin N, |boolToReal (x t) - beliefNat s₀ x t.1|) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t) := by
    rw [← Finset.sum_sub_distrib]
    trans (∑ t : Fin N,
        ((if t₀ ≤ t.1 ∧ t.1 < t₁ then diffT t else 0) + (if t₁ ≤ t.1 then diffT t else 0)))
    · refine Finset.sum_congr rfl fun t _ => ?_
      change diffT t = _
      by_cases h1 : t.1 < t₀
      · have hzero : diffT t = 0 := by simp [diffT, hpre_eq t h1, hpre_bel t.1 (le_of_lt h1)]
        rw [hzero, if_neg (by omega), if_neg (by omega)]; ring
      · by_cases h2 : t.1 < t₁
        · rw [if_pos ⟨by omega, h2⟩, if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_pos (by omega), zero_add]
    · rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  -- Bound the middle sum `[t₀, t₁)` vs `∑_{k < 2L'} |u_ext k - beliefSeq u_ext k|`:
  have hmid_err : |(∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) -
      (∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|)| ≤
      4 * (1 / 2 : ℝ) ^ (3 * L') := by
    have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) =
        ∑ k : Fin (2 * L'), diffT ⟨t₀ + k.1, by have := k.2; omega⟩ := by
      refine Finset.sum_bij (fun t ht => ⟨t.1 - t₀, by have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 ht1 t2 ht2 h
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro k _
        have hk' := k.2
        exact ⟨⟨t₀ + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro t ht
        have h1 := (Finset.mem_filter.mp ht).2
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hrange_fin : (∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) =
        ∑ k : Fin (2 * L'), |boolToReal (u_ext k.1) - beliefSeq u_ext k.1| :=
      (Fin.sum_univ_eq_sum_range _ (2 * L')).symm
    rw [hbij, hrange_fin, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin (2 * L'), (diffT ⟨t₀ + k.1, by have := k.2; omega⟩ - |boolToReal (u_ext k.1) - beliefSeq u_ext k.1|)|
        ≤ ∑ k : Fin (2 * L'), |diffT ⟨t₀ + k.1, by have := k.2; omega⟩ - (|boolToReal (u_ext k.1) - beliefSeq u_ext k.1|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * L'), 2 * (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk' := k.2
          have hsup := beliefNat_superpos s₀ x x₁ u_ext t₀ k.1 (by omega) (hpre_bel t₀ le_rfl)
            (fun r hr => by
              have := congrFun hx0 ⟨3 * L' + r, by omega⟩
              simpa [getCell, t₀, B, add_assoc] using this)
            (fun r hr => by
              unfold x₁ replaceCell patCell u_ext; dsimp only
              rw [dif_pos ⟨by omega, by omega⟩]
              by_cases hrt : r < τ
              · rw [dif_pos ⟨by omega, by omega⟩, dif_pos hrt]
                congr 1; exact Fin.ext (by dsimp only [t₀, B]; omega)
              · rw [dif_neg (by omega), dif_neg hrt])
          have hdec := beliefNat_zeros s₀ x t₀ k.1 (by omega) (fun r hr => by
            have := congrFun hx0 ⟨3 * L' + r, by omega⟩
            simpa [getCell, t₀, B, add_assoc] using this)
          have hx_k : x ⟨t₀ + k.1, by omega⟩ = false := by
            have := congrFun hx0 ⟨3 * L' + k.1, by omega⟩; simpa [getCell, t₀, B, add_assoc] using this
          have hx1_k : x₁ ⟨t₀ + k.1, by omega⟩ = u_ext k.1 := by
            unfold x₁ replaceCell patCell u_ext; dsimp only
            rw [dif_pos ⟨by omega, by omega⟩]
            by_cases hkt : k.1 < τ
            · rw [dif_pos ⟨by omega, by omega⟩, dif_pos hkt]
              congr 1; exact Fin.ext (by dsimp only [t₀, B]; omega)
            · rw [dif_neg (by omega), dif_neg hkt]
          dsimp only [diffT]
          rw [hx_k, hx1_k, hsup, hdec]
          simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
          have hnn : 0 ≤ beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 := mul_nonneg hbel0.1 (by positivity)
          rw [abs_of_nonneg hnn]
          have htri1 := abs_abs_sub_abs_le_abs_sub (boolToReal (u_ext k.1) - (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 + beliefSeq u_ext k.1))
            (boolToReal (u_ext k.1) - beliefSeq u_ext k.1)
          have hsub_eq : (boolToReal (u_ext k.1) - (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 + beliefSeq u_ext k.1)) -
              (boolToReal (u_ext k.1) - beliefSeq u_ext k.1) = -(beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1) := by ring
          rw [hsub_eq, abs_neg, abs_of_nonneg hnn] at htri1
          have htri2 := abs_sub (|boolToReal (u_ext k.1) - (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 + beliefSeq u_ext k.1)| -
              |boolToReal (u_ext k.1) - beliefSeq u_ext k.1|) (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1)
          rw [abs_of_nonneg hnn] at htri2
          have hrew : |(if u_ext k.1 = true then (1 : ℝ) else 0) - (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 + beliefSeq u_ext k.1)| -
                beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 - |(if u_ext k.1 = true then (1 : ℝ) else 0) - beliefSeq u_ext k.1| =
              (|boolToReal (u_ext k.1) - (beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 + beliefSeq u_ext k.1)| -
                |boolToReal (u_ext k.1) - beliefSeq u_ext k.1|) - beliefNat s₀ x t₀ * (1 / 2 : ℝ) ^ k.1 := by
            unfold boolToReal; ring
          rw [hrew]; linarith
      _ = 2 * beliefNat s₀ x t₀ * ∑ k ∈ Finset.range (2 * L'), (1 / 2 : ℝ) ^ k := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ (3 * L') * 2 := by
          have hgeom : (∑ k ∈ Finset.range (2 * L'), (1 / 2 : ℝ) ^ k) ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hrew : ((1 / 2 : ℝ) ^ (2 * L') - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (2 * L') := by ring
            rw [hrew]
            have : 0 ≤ (1 / 2 : ℝ) ^ (2 * L') := by positivity
            linarith
          have hnn_sum : 0 ≤ ∑ k ∈ Finset.range (2 * L'), (1 / 2 : ℝ) ^ k :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith [hbel0.1, hbel0.2]
      _ = 4 * (1 / 2 : ℝ) ^ (3 * L') := by ring
  -- Bound the tail sum `[t₁, N)`:
  have htail_err : |∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t| ≤
      2 * (1 / 2 : ℝ) ^ L' := by
    have hbel_t1 : beliefNat s₀ x₁ t₁ - beliefNat s₀ x t₁ = beliefSeq u_ext (2 * L') := by
      have hsup := beliefNat_superpos s₀ x x₁ u_ext t₀ (2 * L') (by omega) (hpre_bel t₀ le_rfl)
        (fun r hr => by
          have := congrFun hx0 ⟨3 * L' + r, by omega⟩; simpa [getCell, t₀, B, add_assoc] using this)
        (fun r hr => by
          unfold x₁ replaceCell patCell u_ext; dsimp only
          rw [dif_pos ⟨by omega, by omega⟩]
          by_cases hrt : r < τ
          · rw [dif_pos ⟨by omega, by omega⟩, dif_pos hrt]
            congr 1; exact Fin.ext (by dsimp only [t₀, B]; omega)
          · rw [dif_neg (by omega), dif_neg hrt])
      have : t₀ + 2 * L' = t₁ := by omega
      rw [this] at hsup; linarith
    have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t) =
        ∑ k : Fin (N - t₁), diffT ⟨t₁ + k.1, by have := k.2; omega⟩ := by
      refine Finset.sum_nbij (fun t => ⟨t.1 - t₁, by have := t.2; omega⟩) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_univ _
      · intro t1' ht1' t2' ht2' h
        have h1 := (Finset.mem_filter.mp ht1').2; have h2 := (Finset.mem_filter.mp ht2').2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro k _
        have hk' := k.2
        exact ⟨⟨t₁ + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro t ht
        have h1 := (Finset.mem_filter.mp ht).2; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hbij]
    calc |∑ k : Fin (N - t₁), diffT ⟨t₁ + k.1, by have := k.2; omega⟩|
        ≤ ∑ k : Fin (N - t₁), |diffT ⟨t₁ + k.1, by have := k.2; omega⟩| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (N - t₁), (1 / 2 : ℝ) ^ L' * (1 / 2 : ℝ) ^ k.1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk' := k.2
          have hdiff := beliefNat_diff_agree s₀ x x₁ t₁ k.1 (by omega)
            (fun r hr => hpost_eq ⟨t₁ + r, by omega⟩ (by dsimp only; omega))
          dsimp only [diffT]
          rw [hpost_eq ⟨t₁ + k.1, by omega⟩ (by dsimp only; omega)]
          have htri := abs_abs_sub_abs_le_abs_sub
            (boolToReal (x ⟨t₁ + k.1, by omega⟩) - beliefNat s₀ x₁ (t₁ + k.1))
            (boolToReal (x ⟨t₁ + k.1, by omega⟩) - beliefNat s₀ x (t₁ + k.1))
          have hsub : (boolToReal (x ⟨t₁ + k.1, by omega⟩) - beliefNat s₀ x₁ (t₁ + k.1)) -
              (boolToReal (x ⟨t₁ + k.1, by omega⟩) - beliefNat s₀ x (t₁ + k.1)) =
              -(beliefNat s₀ x₁ (t₁ + k.1) - beliefNat s₀ x (t₁ + k.1)) := by ring
          have hpowk_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k.1 := by positivity
          rw [hsub, abs_neg, hdiff, hbel_t1, abs_mul, abs_of_nonneg hu_tail.1, abs_of_nonneg hpowk_nn] at htri
          exact le_trans htri (mul_le_mul_of_nonneg_right hu_tail.2 hpowk_nn)
      _ = (1 / 2 : ℝ) ^ L' * ∑ k ∈ Finset.range (N - t₁), (1 / 2 : ℝ) ^ k := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ L' * 2 := by
          have hgeom : (∑ k ∈ Finset.range (N - t₁), (1 / 2 : ℝ) ^ k) ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hrew : ((1 / 2 : ℝ) ^ (N - t₁) - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N - t₁) := by ring
            rw [hrew]
            have : 0 ≤ (1 / 2 : ℝ) ^ (N - t₁) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ L' := by ring
  rw [hsum_diff]
  have hpow3 : (1 / 2 : ℝ) ^ (3 * L') ≤ (1 / 2 : ℝ) ^ L' :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hrew : (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t) - Δ_mis =
      ((∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) -
        (∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|)) +
      ((∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t) := by ring
  rw [hrew]
  have h1 := abs_add_le
    (((∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) -
      (∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|)) +
      ((∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis))
    (∑ t ∈ Finset.univ.filter (fun t : Fin N => t₁ ≤ t.1), diffT t)
  have h2 := abs_add_le
    ((∑ t ∈ Finset.univ.filter (fun t : Fin N => t₀ ≤ t.1 ∧ t.1 < t₁), diffT t) -
      (∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|))
    ((∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis)
  linarith

/-! ### 5. Post-Cell Trapdoor Coalescence Under Identical Coins -/

/-- Under identical coins `c : Fin T → Bool` and identical input `x : Fin T → Bool`,
starting from two different initial box states `s₁, s₂ : Bool`, the probability that
the box states still differ at time `k ≤ T` is at most `(1 / 2)^k`. -/
lemma trapdoor_state_coalesce {T : ℕ} (s₁ s₂ : Bool) (x : Fin T → Bool) (k : ℕ) (hk : k ≤ T) :
    (∑ c : Fin T → Bool,
      if stateAt s₁ x c ⟨k, by omega⟩ ≠ stateAt s₂ x c ⟨k, by omega⟩ then (coinDist T).pmf c else 0) ≤
    (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    calc (∑ c : Fin T → Bool, if stateAt s₁ x c ⟨0, by omega⟩ ≠ stateAt s₂ x c ⟨0, by omega⟩ then (coinDist T).pmf c else 0)
        ≤ ∑ c : Fin T → Bool, (coinDist T).pmf c :=
          Finset.sum_le_sum fun c _ => by split_ifs; exact le_rfl; exact (coinDist T).nonneg c
      _ = 1 := (coinDist T).sum_one
      _ = (1 / 2 : ℝ) ^ 0 := by simp
  | succ k ihk =>
    -- At step `k`, if `stateAt s₁ x c k = stateAt s₂ x c k` then `stateAt (k+1)` also agrees.
    -- If `stateAt s₁ x c k ≠ stateAt s₂ x c k`, then one of them equals `x k` and the other differs from `x k`!
    -- For the one equal to `x k`, `next state = x k` regardless of `c k`; for the other, `next state = x k` w.p. `1/2` (when `c k = false`)!
    -- So averaging over `c k` multiplies the indicator by `≤ 1/2`!
    let kFin : Fin T := ⟨k, by omega⟩
    let eFlip : (Fin T → Bool) ≃ (Fin T → Bool) :=
      { toFun := fun c => Function.update c kFin (!(c kFin))
        invFun := fun c => Function.update c kFin (!(c kFin))
        left_inv := fun c => by funext i; by_cases h : i = kFin <;> simp [Function.update, h]
        right_inv := fun c => by funext i; by_cases h : i = kFin <;> simp [Function.update, h] }
    have hst_prev : ∀ (s : Bool) (c : Fin T → Bool),
        stateAt s x (eFlip c) ⟨k, by omega⟩ = stateAt s x c ⟨k, by omega⟩ := by
      intro s c
      have h : ∀ (j : ℕ) (hj : j ≤ k), stateAt s x (eFlip c) ⟨j, by omega⟩ = stateAt s x c ⟨j, by omega⟩ := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          have h1 : (⟨j + 1, by omega⟩ : Fin (T + 1)) = (⟨j, by omega⟩ : Fin T).succ := rfl
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨j, by omega⟩ : Fin T).castSucc = ⟨j, by omega⟩ := rfl
          rw [h2, ihj (by omega)]
          have hne : (⟨j, by omega⟩ : Fin T) ≠ kFin := fun h => by
            have := congrArg Fin.val h; dsimp only [kFin] at this; omega
          simp [eFlip, Function.update, hne]
      exact h k le_rfl
    have hpair_le : ∀ c : Fin T → Bool,
        (if stateAt s₁ x c ⟨k + 1, by omega⟩ ≠ stateAt s₂ x c ⟨k + 1, by omega⟩ then (coinDist T).pmf c else 0) +
        (if stateAt s₁ x (eFlip c) ⟨k + 1, by omega⟩ ≠ stateAt s₂ x (eFlip c) ⟨k + 1, by omega⟩ then (coinDist T).pmf (eFlip c) else 0) ≤
        if stateAt s₁ x c ⟨k, by omega⟩ ≠ stateAt s₂ x c ⟨k, by omega⟩ then (coinDist T).pmf c else 0 := by
      intro c
      have hpmf : (coinDist T).pmf (eFlip c) = (coinDist T).pmf c := by simp [coinDist_pmf]
      rw [hpmf]
      have hsucc : (⟨k + 1, by omega⟩ : Fin (T + 1)) = kFin.succ := rfl
      have hcast : kFin.castSucc = ⟨k, by omega⟩ := rfl
      rw [hsucc, stateAt_succ, stateAt_succ, stateAt_succ, stateAt_succ, hcast, hst_prev s₁ c, hst_prev s₂ c]
      have hflip_k : eFlip c kFin = !(c kFin) := by simp [eFlip]
      rw [hflip_k]
      cases stateAt s₁ x c ⟨k, by omega⟩ <;> cases stateAt s₂ x c ⟨k, by omega⟩ <;>
        cases x kFin <;> cases c kFin <;> simp [trapdoorStep] <;> linarith [(coinDist T).nonneg c]
    have hsum_eq : (∑ c : Fin T → Bool,
          if stateAt s₁ x (eFlip c) ⟨k + 1, by omega⟩ ≠ stateAt s₂ x (eFlip c) ⟨k + 1, by omega⟩ then (coinDist T).pmf (eFlip c) else 0) =
        ∑ c : Fin T → Bool,
          if stateAt s₁ x c ⟨k + 1, by omega⟩ ≠ stateAt s₂ x c ⟨k + 1, by omega⟩ then (coinDist T).pmf c else 0 :=
      Fintype.sum_equiv eFlip _ _ (fun _ => rfl)
    have h2le : 2 * (∑ c : Fin T → Bool,
          if stateAt s₁ x c ⟨k + 1, by omega⟩ ≠ stateAt s₂ x c ⟨k + 1, by omega⟩ then (coinDist T).pmf c else 0) ≤
        ∑ c : Fin T → Bool,
          if stateAt s₁ x c ⟨k, by omega⟩ ≠ stateAt s₂ x c ⟨k, by omega⟩ then (coinDist T).pmf c else 0 := by
      have hadd := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpair_le c)
      rw [Finset.sum_add_distrib, hsum_eq] at hadd; linarith
    have hih := ihk (by omega)
    rw [pow_succ]; linarith

/-- Under identical coins `c : Fin T → Bool` and identical input `x : Fin T → Bool`,
starting from `s₁, s₂ : Bool`, the probability that the output differs at time `k < T`
is at most `(1 / 2)^k`. -/
lemma trapdoor_out_coalesce {T : ℕ} (s₁ s₂ : Bool) (x : Fin T → Bool) (k : Fin T) :
    (∑ c : Fin T → Bool,
      if trapdoorOut s₁ x c k ≠ trapdoorOut s₂ x c k then (coinDist T).pmf c else 0) ≤
    (1 / 2 : ℝ) ^ k.1 := by
  calc (∑ c : Fin T → Bool,
        if trapdoorOut s₁ x c k ≠ trapdoorOut s₂ x c k then (coinDist T).pmf c else 0)
      ≤ ∑ c : Fin T → Bool,
        if stateAt s₁ x c ⟨k.1, by omega⟩ ≠ stateAt s₂ x c ⟨k.1, by omega⟩ then (coinDist T).pmf c else 0 := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hst : stateAt s₁ x c ⟨k.1, by omega⟩ = stateAt s₂ x c ⟨k.1, by omega⟩
        · have hout : trapdoorOut s₁ x c k = trapdoorOut s₂ x c k := by
            unfold trapdoorOut
            have hcast : k.castSucc = ⟨k.1, by omega⟩ := rfl
            rw [hcast, hst]
          simp [hout, hst]
        · rw [if_pos hst]; split_ifs; exact le_rfl; exact (coinDist T).nonneg c
    _ ≤ (1 / 2 : ℝ) ^ k.1 := trapdoor_state_coalesce s₁ s₂ x k.1 (le_of_lt k.2)

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
