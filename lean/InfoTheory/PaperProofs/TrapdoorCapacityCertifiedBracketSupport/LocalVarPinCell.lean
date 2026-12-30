import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarTransfer

/-!
# Zero-Pin Decomposition and Unpinned Remainder Bound for Lemma 7

For a cell `j : Fin J` of length `6 * L'` inside a block of length `N = J * (6 * L')`,
this file establishes:
1. `iterPerturb_inner_pin_ratio`: exact Markov factorization across the inner `3 * L'` window
   `[j * 6L' + 2L', j * 6L' + 5L')` whenever the `r` bits before `2L'` and before `5L'` are `0^r`.
2. `iterPerturb_cell_prob_le_countOnes`: marginal bound on `Pr[getCell j x = w]` in terms of
   `countOnes w`.
3. Good exteriors `GoodExt J L' j` and good interiors `GoodInt L' s`, with injective disjoint
   constructors `mkZero` and `mkPat`.
4. Exact pinned/unpinned decomposition `Q_nu_mkZero_eq` and `Q_nu_mkPat_eq` (producing `R_L κ L' yInt * D e`).
5. `unpinned_remainder_sum_le`: exponential tail bound on `∑ B₀ + ∑ B_y`.
-/

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

open scoped BigOperators
open InfoTheory

/-! ### 1. Inner-Window Operations and Exact Pin Factorization -/

/-- Extract the inner `3 * L'` window `[j * 6L' + 2L', j * 6L' + 5L')` of cell `j`. -/
def getInner {J L' : ℕ} (j : Fin J) (x : Fin (J * (6 * L')) → Bool) : Fin (3 * L') → Bool :=
  fun t => x ⟨j.1 * (6 * L') + 2 * L' + t.1, by
    have hj : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have hmul : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
    omega⟩

/-- Replace the inner `3 * L'` window `[j * 6L' + 2L', j * 6L' + 5L')` of cell `j` by `v`. -/
def replaceInner {J L' : ℕ} (j : Fin J) (v : Fin (3 * L') → Bool)
    (x : Fin (J * (6 * L')) → Bool) : Fin (J * (6 * L')) → Bool :=
  fun t =>
    if h : j.1 * (6 * L') + 2 * L' ≤ t.1 ∧ t.1 < j.1 * (6 * L') + 5 * L' then
      v ⟨t.1 - (j.1 * (6 * L') + 2 * L'), by omega⟩
    else x t

lemma getInner_replaceInner {J L' : ℕ} (j : Fin J) (v : Fin (3 * L') → Bool)
    (x : Fin (J * (6 * L')) → Bool) :
    getInner j (replaceInner j v x) = v := by
  funext t; unfold getInner replaceInner; dsimp only
  have ht := t.2
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma replaceInner_replaceInner {J L' : ℕ} (j : Fin J) (v₁ v₂ : Fin (3 * L') → Bool)
    (x : Fin (J * (6 * L')) → Bool) :
    replaceInner j v₁ (replaceInner j v₂ x) = replaceInner j v₁ x := by
  funext t; unfold replaceInner; split_ifs <;> rfl

lemma replaceInner_getInner {J L' : ℕ} (j : Fin J) (x : Fin (J * (6 * L')) → Bool) :
    replaceInner j (getInner j x) x = x := by
  funext t; unfold replaceInner getInner
  split_ifs with h
  · congr 1; exact Fin.ext (by dsimp only; omega)
  · rfl

lemma getCell_replaceInner_ne {J L' : ℕ} {j k : Fin J} (hne : k ≠ j)
    (v : Fin (3 * L') → Bool) (x : Fin (J * (6 * L')) → Bool) :
    getCell k (replaceInner j v x) = getCell k x := by
  funext t; unfold getCell replaceInner
  have hne' : k.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have ht := t.2
  rw [dif_neg]
  rintro ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have : (k.1 + 1) * (6 * L') ≤ j.1 * (6 * L') := Nat.mul_le_mul_right _ hlt
    have : (k.1 + 1) * (6 * L') = k.1 * (6 * L') + 6 * L' := by ring
    dsimp only at h1 h2; omega
  · have : (j.1 + 1) * (6 * L') ≤ k.1 * (6 * L') := Nat.mul_le_mul_right _ hgt
    have : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
    dsimp only at h1 h2; omega

lemma replaceCell_replaceInner_comm {J L' : ℕ} {j k : Fin J} (hne : k ≠ j)
    (w : Fin (6 * L') → Bool) (v : Fin (3 * L') → Bool) (x : Fin (J * (6 * L')) → Bool) :
    replaceCell k w (replaceInner j v x) = replaceInner j v (replaceCell k w x) := by
  funext t; unfold replaceCell replaceInner
  have hne' : k.1 ≠ j.1 := fun h => hne (Fin.ext h)
  by_cases hk : k.1 * (6 * L') ≤ t.1 ∧ t.1 < (k.1 + 1) * (6 * L')
  · have hnotj : ¬(j.1 * (6 * L') + 2 * L' ≤ t.1 ∧ t.1 < j.1 * (6 * L') + 5 * L') := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (k.1 + 1) * (6 * L') ≤ j.1 * (6 * L') := Nat.mul_le_mul_right _ hlt
        omega
      · have : (j.1 + 1) * (6 * L') ≤ k.1 * (6 * L') := Nat.mul_le_mul_right _ hgt
        have : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
        omega
    simp only [hk, hnotj, ↓reduceDIte]
  · by_cases hj : j.1 * (6 * L') + 2 * L' ≤ t.1 ∧ t.1 < j.1 * (6 * L') + 5 * L'
    · simp only [hk, hj, ↓reduceDIte]
    · simp only [hk, hj, ↓reduceDIte]

/-- Exact Markov factorization across the inner `3 * L'` window of cell `j` under `iterPerturb ... k`
for any `k ≤ j.1`: if `x` has `0^r` just before `j * 6L' + 2L'` and `0^{3L'}` on the inner window,
and `v` ends with `0^r`, replacing the inner window by `v` scales the probability by
`markovInputProb κ (zeroCtx r) v / p₀^{3L'}`. -/
lemma iterPerturb_inner_pin_ratio {r J L' : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hrL : r ≤ L')
    (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1)
    (s₀ : Bool) (x : Fin (J * (6 * L')) → Bool)
    (hpre0 : ∀ t : Fin (J * (6 * L')), j.1 * (6 * L') + 2 * L' - r ≤ t.1 → t.1 < j.1 * (6 * L') + 2 * L' → x t = false)
    (hin0 : getInner j x = fun _ => false)
    (v : Fin (3 * L') → Bool) (hv_end : endsWithZeros r v) :
    (iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k).pmf
        (s₀, replaceInner j v x) =
      (markovInputProb κ (zeroCtx r) v / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
        (iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k).pmf (s₀, x) := by
  induction k generalizing x with
  | zero =>
    simp only [iterPerturb, markovNu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [mul_left_comm (markovInputProb κ (zeroCtx r) v / (κ.stepProb (zeroCtx r) false) ^ (3 * L'))]
    congr 1
    let N := J * (6 * L')
    let nL := j.1 * (6 * L') + 2 * L'
    let nM := 3 * L'
    let nR := N - (nL + nM)
    have hj_bound : nL + nM ≤ N := by
      have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
      have h2 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
      dsimp only [N, nL, nM]; omega
    have hlen : nL + (nM + nR) = N := by dsimp only [nR]; omega
    let xA : Fin (nL + (nM + nR)) → Bool := fun i => replaceInner j v x ⟨i.1, by omega⟩
    let xB : Fin (nL + (nM + nR)) → Bool := fun i => x ⟨i.1, by omega⟩
    have hcast : ∀ (u : Fin N → Bool),
        markovInputProb κ c₀ u = markovInputProb κ c₀ (fun i : Fin (nL + (nM + nR)) => u ⟨i.1, by omega⟩) := by
      intro u
      have hgen : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₁ → Bool),
          markovInputProb κ c₀ w = markovInputProb κ c₀ (fun i : Fin n₂ => w ⟨i.1, by omega⟩) := by
        rintro n₁ _ rfl w; rfl
      exact hgen hlen.symm u
    rw [hcast (replaceInner j v x), hcast x]
    change markovInputProb κ c₀ xA =
      (markovInputProb κ (zeroCtx r) v / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) * markovInputProb κ c₀ xB
    rw [markovInputProb_split_add κ c₀ xA, markovInputProb_split_add κ c₀ xB]
    have hpref : vecPrefix xA (Nat.le_add_right nL (nM + nR)) = vecPrefix xB (Nat.le_add_right nL (nM + nR)) := by
      funext t; dsimp only [vecPrefix, xA, xB, replaceInner]; rw [dif_neg]; have := t.2; dsimp only [nL] at this; omega
    have hctx_eq : contextNat c₀ xA nL = contextNat c₀ xB nL := by
      have h1 : ∀ (k : ℕ) (hk : k ≤ nL), contextNat c₀ xA k = contextNat c₀ xB k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          simp only [contextNat, show k < nL + (nM + nR) by omega, ↓reduceDIte]
          rw [ihk (by omega)]
          have : xA ⟨k, by omega⟩ = xB ⟨k, by omega⟩ := by
            dsimp only [xA, xB, replaceInner]; rw [dif_neg]; dsimp only [nL] at hk; omega
          rw [this]
      exact h1 nL le_rfl
    have hcL : contextNat c₀ xB nL = zeroCtx r := by
      refine contextNat_allFalse_ge c₀ xB nL (by dsimp only [nL]; omega) (by omega) ?_
      intro t ht1 ht2
      exact hpre0 ⟨t.1, by omega⟩ (by dsimp only [nL] at ht1 ⊢; omega) (by dsimp only [nL] at ht2 ⊢; omega)
    rw [hpref, hctx_eq, hcL]
    let xA_tail := vecSlice xA nL (le_refl (nL + (nM + nR)))
    let xB_tail := vecSlice xB nL (le_refl (nL + (nM + nR)))
    change markovInputProb κ c₀ (vecPrefix xB (Nat.le_add_right nL (nM + nR))) * markovInputProb κ (zeroCtx r) xA_tail =
      (markovInputProb κ (zeroCtx r) v / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
        (markovInputProb κ c₀ (vecPrefix xB (Nat.le_add_right nL (nM + nR))) * markovInputProb κ (zeroCtx r) xB_tail)
    rw [markovInputProb_split_add κ (zeroCtx r) xA_tail,
        markovInputProb_split_add κ (zeroCtx r) xB_tail]
    have hmidA : vecPrefix xA_tail (Nat.le_add_right nM nR) = v := by
      funext t; dsimp only [vecPrefix, xA_tail, vecSlice, xA, replaceInner, nL, nM]
      have ht := t.2
      rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hmidB : vecPrefix xB_tail (Nat.le_add_right nM nR) = (fun _ : Fin nM => false) := by
      funext t
      have := congrFun hin0 t
      dsimp only [getInner] at this
      dsimp only [vecPrefix, xB_tail, vecSlice, xB, nL]
      exact this
    have hcM_A : contextNat (zeroCtx r) xA_tail nM = zeroCtx r := by
      refine contextNat_allFalse_ge (zeroCtx r) xA_tail nM (by dsimp only [nM]; omega) (by omega) ?_
      intro t ht1 ht2
      have h1 : xA_tail t = v ⟨t.1, ht2⟩ := congrFun hmidA ⟨t.1, ht2⟩
      rw [h1]; exact hv_end ⟨t.1, ht2⟩ ht1
    have hcM_B : contextNat (zeroCtx r) xB_tail nM = zeroCtx r := by
      refine contextNat_allFalse_ge (zeroCtx r) xB_tail nM (by dsimp only [nM]; omega) (by omega) ?_
      intro t _ ht2
      exact congrFun hmidB ⟨t.1, ht2⟩
    have htail : vecSlice xA_tail nM (le_refl (nM + nR)) = vecSlice xB_tail nM (le_refl (nM + nR)) := by
      funext t; dsimp only [vecSlice, xA_tail, xB_tail, xA, xB, replaceInner, nL, nM]
      rw [dif_neg]; omega
    rw [hmidA, hmidB, hcM_A, hcM_B, htail, markovInputProb_allFalse]
    have hp0_pow : (κ.stepProb (zeroCtx r) false) ^ (3 * L') ≠ 0 := pow_ne_zero _ (ne_of_gt hp0)
    field_simp [hp0_pow]; ring
  | succ k ihk =>
    have hkJ : k < J := by omega
    have hkj : (⟨k, hkJ⟩ : Fin J) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    let ν := iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k
    have hstep_eq : iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) (k + 1) =
        cellPerturb ⟨k, hkJ⟩ src dst hne ε hε0 hε1 ν := by
      simp only [iterPerturb, hkJ, ↓reduceDIte, ν]
    rw [hstep_eq]
    simp only [cellPerturb, getCell_replaceInner_ne hkj]
    have hpre0_src : ∀ t : Fin (J * (6 * L')),
        j.1 * (6 * L') + 2 * L' - r ≤ t.1 → t.1 < j.1 * (6 * L') + 2 * L' →
        replaceCell ⟨k, hkJ⟩ src x t = false := by
      intro t ht1 ht2
      unfold replaceCell
      rw [dif_neg]
      · exact hpre0 t ht1 ht2
      · rintro ⟨_, hlt⟩
        have : (k + 1) * (6 * L') ≤ j.1 * (6 * L') := Nat.mul_le_mul_right _ (by omega)
        dsimp only at hlt; omega
    have hin0_src : getInner j (replaceCell ⟨k, hkJ⟩ src x) = fun _ => false := by
      funext t; unfold getInner replaceCell
      rw [dif_neg]
      · exact congrFun hin0 t
      · rintro ⟨_, hlt⟩
        have : (k + 1) * (6 * L') ≤ j.1 * (6 * L') := Nat.mul_le_mul_right _ (by omega)
        dsimp only at hlt; omega
    by_cases hsrc : getCell ⟨k, hkJ⟩ x = src
    · rw [if_pos hsrc, if_pos hsrc, ihk (by omega) x hpre0 hin0]; ring
    · rw [if_neg hsrc, if_neg hsrc]
      by_cases hdst : getCell ⟨k, hkJ⟩ x = dst
      · rw [if_pos hdst, if_pos hdst, replaceCell_replaceInner_comm hkj,
            ihk (by omega) x hpre0 hin0,
            ihk (by omega) (replaceCell ⟨k, hkJ⟩ src x) hpre0_src hin0_src]
        ring
      · rw [if_neg hdst, if_neg hdst, ihk (by omega) x hpre0 hin0]

/-- Marginal probability of seeing cell word `w` in cell `j` under `iterPerturb ... k` (`k ≤ j.1`)
is bounded by `p₀⁻¹ ^ (countOnes w * (r + 1) + r) * p₀ ^ (6 * L')`. -/
lemma iterPerturb_cell_prob_le_countOnes {r J L' : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false)
    (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1) (w : Fin (6 * L') → Bool) :
    (∑ bx : Bool × (Fin (J * (6 * L')) → Bool),
      if getCell j bx.2 = w then
        (iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k).pmf bx
      else 0) ≤
      (κ.stepProb (zeroCtx r) false)⁻¹ ^ (countOnes w * (r + 1) + r) *
        (κ.stepProb (zeroCtx r) false) ^ (6 * L') := by
  rw [iterPerturb_cell_prob src dst hne ε hε0 hε1 _ j k hk w]
  -- Evaluate under `markovNu κ π (J * 6L')` by splitting `x` into `xL, w, xR`!
  let m := 6 * L'
  let nL := j.1 * m
  let nR := (J - 1 - j.1) * m
  have hlen : nL + (m + nR) = J * m := by
    dsimp only [nL, nR, m]
    have hj := j.2
    zify [show 1 ≤ J by omega, show j.1 ≤ J - 1 by omega]; ring
  let B := (κ.stepProb (zeroCtx r) false)⁻¹ ^ (countOnes w * (r + 1) + r) *
    (κ.stepProb (zeroCtx r) false) ^ (6 * L')
  -- Rewrite sum over `bx = (s₀, x)` via `markovNu`
  have hrew : (∑ bx : Bool × (Fin (J * (6 * L')) → Bool),
        if getCell j bx.2 = w then (markovNu κ π (J * (6 * L'))).pmf bx else 0) =
      ∑ s₀ : Bool, ∑ c₀ : Fin r → Bool, π.pmf (c₀, s₀) *
        ∑ x : Fin (J * (6 * L')) → Bool, if getCell j x = w then markovInputProb κ c₀ x else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp only [markovNu]
    trans (∑ x : Fin (J * (6 * L')) → Bool, ∑ c₀ : Fin r → Bool,
        π.pmf (c₀, s₀) * (if getCell j x = w then markovInputProb κ c₀ x else 0))
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : getCell j x = w
      · simp [h]
      · simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ => by rw [← Finset.mul_sum]
  rw [hrew]
  -- Bound the inner sum over `x` for every `c₀` by `B`!
  have hinner : ∀ c₀ : Fin r → Bool,
      (∑ x : Fin (J * (6 * L')) → Bool, if getCell j x = w then markovInputProb κ c₀ x else 0) ≤ B := by
    intro c₀
    -- Biject `{x // getCell j x = w}` with `(Fin nL → Bool) × (Fin nR → Bool)`!
    let glue : (Fin nL → Bool) × (Fin nR → Bool) → (Fin (J * (6 * L')) → Bool) := fun ⟨xL, xR⟩ t =>
      if h1 : t.1 < nL then xL ⟨t.1, h1⟩
      else if h2 : t.1 < nL + m then w ⟨t.1 - nL, by omega⟩
      else xR ⟨t.1 - (nL + m), by have := t.2; dsimp only [nL, nR, m] at *; omega⟩
    have hsum_eq : (∑ x : Fin (J * (6 * L')) → Bool, if getCell j x = w then markovInputProb κ c₀ x else 0) =
        ∑ p : (Fin nL → Bool) × (Fin nR → Bool), markovInputProb κ c₀ (glue p) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => glue p)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases p with ⟨xL, xR⟩
          funext t; unfold getCell glue; dsimp only
          have ht := t.2
          rw [dif_neg (by dsimp only [nL, m]; omega), dif_pos (by dsimp only [nL, m]; omega)]
          congr 1; exact Fin.ext (by dsimp only [nL, m]; omega)⟩)
        (fun p₁ _ p₂ _ h => by
          rcases p₁ with ⟨xL1, xR1⟩; rcases p₂ with ⟨xL2, xR2⟩
          have hnm : nL + m + nR = J * (6 * L') := by dsimp only [m] at hlen ⊢; omega
          ext t
          · have ht := congrFun h ⟨t.1, by have := t.2; omega⟩
            dsimp only [glue] at ht; rw [dif_pos t.2, dif_pos t.2] at ht; exact ht
          · have ht := congrFun h ⟨nL + m + t.1, by have := t.2; omega⟩
            dsimp only [glue] at ht
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at ht
            convert ht using 2 <;> exact Fin.ext (by dsimp only; omega))
        (fun x hx => by
          have hgw := (Finset.mem_filter.mp hx).2
          have hnm : nL + m + nR = J * (6 * L') := by dsimp only [m] at hlen ⊢; omega
          refine ⟨(fun t => x ⟨t.1, by have := t.2; omega⟩,
                   fun t => x ⟨nL + m + t.1, by have := t.2; omega⟩),
            Finset.mem_univ _, ?_⟩
          funext t; dsimp only [glue]
          split_ifs with h1 h2
          · rfl
          · have := congrFun hgw ⟨t.1 - nL, by omega⟩
            dsimp only [getCell] at this
            rw [← this]; congr 1; exact Fin.ext (by dsimp only [nL, m] at h1 h2 ⊢; omega)
          · congr 1; exact Fin.ext (by dsimp only; omega))
        (fun _ _ => rfl)
    rw [hsum_eq, Fintype.sum_prod_type]
    have hsplit : ∀ (xL : Fin nL → Bool) (xR : Fin nR → Bool),
        markovInputProb κ c₀ (glue (xL, xR)) =
          markovInputProb κ c₀ xL *
            markovInputProb κ (contextNat c₀ xL nL) w *
              markovInputProb κ (contextNat (contextNat c₀ xL nL) w m) xR := by
      intro xL xR
      have hnm : nL + m + nR = J * (6 * L') := by dsimp only [m] at hlen ⊢; omega
      let gCast : Fin (nL + (m + nR)) → Bool := fun i => glue (xL, xR) ⟨i.1, by have := i.2; omega⟩
      have hcast : markovInputProb κ c₀ (glue (xL, xR)) = markovInputProb κ c₀ gCast :=
        markovInputProb_cast hlen.symm κ c₀ _ _ (fun _ => rfl)
      rw [hcast, markovInputProb_split_add κ c₀ gCast]
      have hL_eq : vecPrefix gCast (Nat.le_add_right nL (m + nR)) = xL := by
        funext t; dsimp only [vecPrefix, gCast, glue]; rw [dif_pos t.2]
      have hctxL : contextNat c₀ gCast nL = contextNat c₀ xL nL := by
        have h1 : ∀ (k : ℕ) (hk : k ≤ nL), contextNat c₀ gCast k = contextNat c₀ xL k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            simp only [contextNat, show k < nL + (m + nR) by omega, show k < nL by omega, ↓reduceDIte]
            rw [ihk (by omega)]
            have : gCast ⟨k, by omega⟩ = xL ⟨k, by omega⟩ := by dsimp only [gCast, glue]; rw [dif_pos (by omega)]
            rw [this]
        exact h1 nL le_rfl
      rw [hL_eq, hctxL, markovInputProb_split_add κ (contextNat c₀ xL nL) (vecSlice gCast nL (le_refl _))]
      have hM_eq : vecPrefix (vecSlice gCast nL (le_refl _)) (Nat.le_add_right m nR) = w := by
        funext t; dsimp only [vecPrefix, vecSlice, gCast, glue]
        have ht := t.2
        rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hctxM : contextNat (contextNat c₀ xL nL) (vecSlice gCast nL (le_refl _)) m =
          contextNat (contextNat c₀ xL nL) w m := by
        have h1 : ∀ (k : ℕ) (hk : k ≤ m),
            contextNat (contextNat c₀ xL nL) (vecSlice gCast nL (le_refl _)) k =
            contextNat (contextNat c₀ xL nL) w k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            simp only [contextNat, show k < m + nR by omega, show k < 6 * L' by dsimp only [m] at hk; omega, ↓reduceDIte]
            rw [ihk (by omega)]
            have : vecSlice gCast nL (le_refl _) ⟨k, by omega⟩ = w ⟨k, by omega⟩ :=
              congrFun hM_eq ⟨k, by omega⟩
            rw [this]
        exact h1 m le_rfl
      have hR_eq : vecSlice (vecSlice gCast nL (le_refl _)) m (le_refl _) = xR := by
        funext t; dsimp only [vecSlice, gCast, glue]
        rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hM_eq, hctxM, hR_eq]; ring
    simp_rw [hsplit]
    have hsumR : ∀ xL : Fin nL → Bool,
        (∑ xR : Fin nR → Bool,
          markovInputProb κ c₀ xL * markovInputProb κ (contextNat c₀ xL nL) w *
            markovInputProb κ (contextNat (contextNat c₀ xL nL) w m) xR) =
        markovInputProb κ c₀ xL * markovInputProb κ (contextNat c₀ xL nL) w := fun xL => by
      rw [← Finset.mul_sum, markovInputProb_sum, mul_one]
    simp_rw [hsumR]
    calc (∑ xL : Fin nL → Bool, markovInputProb κ c₀ xL * markovInputProb κ (contextNat c₀ xL nL) w)
        ≤ ∑ xL : Fin nL → Bool, markovInputProb κ c₀ xL * B := by
          refine Finset.sum_le_sum fun xL _ => mul_le_mul_of_nonneg_left ?_ (markovInputProb_nonneg κ _ _)
          exact markovInputProb_le_pow_countOnes κ hp0 (contextNat c₀ xL nL) w
      _ = (∑ xL : Fin nL → Bool, markovInputProb κ c₀ xL) * B := by rw [← Finset.sum_mul]
      _ = B := by rw [markovInputProb_sum, one_mul]
  calc (∑ s₀ : Bool, ∑ c₀ : Fin r → Bool, π.pmf (c₀, s₀) *
          ∑ x : Fin (J * (6 * L')) → Bool, if getCell j x = w then markovInputProb κ c₀ x else 0)
      ≤ ∑ s₀ : Bool, ∑ c₀ : Fin r → Bool, π.pmf (c₀, s₀) * B :=
        Finset.sum_le_sum fun s₀ _ => Finset.sum_le_sum fun c₀ _ =>
          mul_le_mul_of_nonneg_left (hinner c₀) (π.nonneg _)
    _ = (∑ s₀ : Bool, ∑ c₀ : Fin r → Bool, π.pmf (c₀, s₀)) * B := by
        simp_rw [← Finset.sum_mul]
    _ = B := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type, π.sum_one, one_mul]

/-! ### 2. Good Exteriors, Good Interiors, and Ball Conservation -/

private lemma stateAt_succ_shift {T : ℕ} (s₀ : Bool) (x c : Fin (T + 1) → Bool) (k : Fin (T + 1)) :
    stateAt s₀ x c k.succ = stateAt (trapdoorStep s₀ (x 0) (c 0)).2 (Fin.tail x) (Fin.tail c) k := by
  induction k using Fin.inductionOn with
  | zero => rfl
  | succ k ih =>
    rw [stateAt_succ, stateAt_succ, show k.succ.castSucc = k.castSucc.succ from rfl, ih]; rfl

/-- Ball conservation on any finite window: `countOnes x ≤ countOnes (trapdoorOut s₀ x c) + 1`. -/
lemma countOnes_input_le_output_add_one {T : ℕ} (s₀ : Bool) (x c : Fin T → Bool) :
    countOnes x ≤ countOnes (trapdoorOut s₀ x c) + 1 := by
  have hinv : countOnes x + (if s₀ then 1 else 0) =
      countOnes (trapdoorOut s₀ x c) + (if stateAt s₀ x c (Fin.last T) then 1 else 0) := by
    induction T generalizing s₀ with
    | zero => simp [countOnes, stateAt, trapdoorStateNat]
    | succ T ih =>
      have hcx : countOnes x = boolNat (x 0) + countOnes (Fin.tail x) := by
        unfold countOnes; rw [Fin.sum_univ_succ]; rfl
      have hcy : countOnes (trapdoorOut s₀ x c) =
          boolNat (trapdoorOut s₀ x c 0) +
            countOnes (trapdoorOut (trapdoorStep s₀ (x 0) (c 0)).2 (Fin.tail x) (Fin.tail c)) := by
        unfold countOnes; rw [Fin.sum_univ_succ]
        congr 1; refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : trapdoorOut s₀ x c t.succ =
            trapdoorOut (trapdoorStep s₀ (x 0) (c 0)).2 (Fin.tail x) (Fin.tail c) t := by
          unfold trapdoorOut
          rw [show t.succ.castSucc = t.castSucc.succ from rfl, stateAt_succ_shift]; rfl
        rw [h1]
      have hst : stateAt s₀ x c (Fin.last (T + 1)) =
          stateAt (trapdoorStep s₀ (x 0) (c 0)).2 (Fin.tail x) (Fin.tail c) (Fin.last T) := by
        have h1 : (Fin.last (T + 1) : Fin (T + 2)) = (Fin.last T).succ := rfl
        rw [h1, stateAt_succ_shift]
      have hstep : boolNat (x 0) + (if s₀ then 1 else 0) =
          boolNat (trapdoorOut s₀ x c 0) + (if (trapdoorStep s₀ (x 0) (c 0)).2 then 1 else 0) := by
        unfold trapdoorOut trapdoorStep boolNat
        have h0 : stateAt s₀ x c (0 : Fin (T + 1)).castSucc = s₀ := rfl
        rw [h0]
        cases s₀ <;> cases x 0 <;> cases c 0 <;> rfl
      have hih := ih (trapdoorStep s₀ (x 0) (c 0)).2 (Fin.tail x) (Fin.tail c)
      rw [hcx, hcy, hst]; omega
  split_ifs at hinv <;> omega

/-- Number of binary vectors `w : Fin m → Bool` with `countOnes w ≤ k` is at most `(m + 1) ^ k`. -/
lemma card_countOnes_le (m k : ℕ) :
    (Finset.univ.filter (fun w : Fin m → Bool => countOnes w ≤ k)).card ≤ (m + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : Finset.univ.filter (fun w : Fin m → Bool => countOnes w ≤ 0) ⊆ {fun _ => false} := by
      intro w hw
      rw [Finset.mem_singleton]
      have h0 : countOnes w = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hw).2
      funext t
      by_contra ht
      have h1 : 1 ≤ countOnes w := by
        have hle := Finset.single_le_sum (f := fun i => boolNat (w i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        cases hwt : w t
        · exact absurd hwt ht
        · rw [hwt] at hle; exact hle
      omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ k ih =>
    let S := Finset.univ.filter (fun w : Fin m → Bool => countOnes w ≤ k)
    let f : Option (Fin m) × (Fin m → Bool) → (Fin m → Bool) := fun ⟨o, w'⟩ =>
      match o with
      | none => w'
      | some pos => Function.update w' pos true
    have hsub : Finset.univ.filter (fun w : Fin m → Bool => countOnes w ≤ k + 1) ⊆
        (Finset.univ ×ˢ S).image f := by
      intro w hw
      have hle := (Finset.mem_filter.mp hw).2
      by_cases h0 : countOnes w ≤ k
      · exact Finset.mem_image.mpr ⟨(none, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩, rfl⟩
      · have hpos : ∃ pos : Fin m, w pos = true := by
          by_contra hall; push Not at hall
          have hz : countOnes w = 0 := Finset.sum_eq_zero fun i _ => by rw [Bool.eq_false_iff.mpr (hall i)]; rfl
          omega
        obtain ⟨pos, hpos_t⟩ := hpos
        let w' := Function.update w pos false
        have hcw' : countOnes w' + 1 = countOnes w := by
          unfold countOnes
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pos),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ pos)]
          have h1 : boolNat (w' pos) = 0 := by simp [w', boolNat]
          have h2 : boolNat (w pos) = 1 := by simp [hpos_t, boolNat]
          have hrest : (∑ i ∈ Finset.univ.erase pos, boolNat (w' i)) =
              ∑ i ∈ Finset.univ.erase pos, boolNat (w i) :=
            Finset.sum_congr rfl fun i hi => by rw [show w' i = w i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          rw [h1, h2, hrest]; omega
        refine Finset.mem_image.mpr ⟨(some pos, w'),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩, ?_⟩
        dsimp only [f, w']; funext i
        by_cases hi : i = pos
        · subst hi; simp [hpos_t]
        · simp [hi]
    calc (Finset.univ.filter (fun w : Fin m → Bool => countOnes w ≤ k + 1)).card
        ≤ ((Finset.univ ×ˢ S).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ ×ˢ S).card := Finset.card_image_le
      _ = (m + 1) * S.card := by simp [Finset.card_product, Fintype.card_option]
      _ ≤ (m + 1) * (m + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (k + 1) := by rw [pow_succ']

/-- A good exterior output `e : Fin (J * 6L') → Bool` for cell `j`:
at most one `1` in `[0, L')` of cell `j`, and all `0` on `[L', 6L')` of cell `j`. -/
def IsGoodExt {J L' : ℕ} (j : Fin J) (e : Fin (J * (6 * L')) → Bool) : Prop :=
  countOnes (fun t : Fin L' => getCell j e ⟨t.1, by omega⟩) ≤ 1 ∧
  ∀ t : Fin (6 * L'), L' ≤ t.1 → getCell j e t = false

instance {J L' : ℕ} (j : Fin J) (e : Fin (J * (6 * L')) → Bool) : Decidable (IsGoodExt j e) := by
  unfold IsGoodExt; infer_instance

abbrev GoodExt (J L' : ℕ) (j : Fin J) := { e : Fin (J * (6 * L')) → Bool // IsGoodExt j e }

/-- A good interior output `yInt : Fin (3 * L') → Bool` of weight `s ≥ 1`:
`countOnes yInt = s` and all `1`s lie strictly inside `[L', 2*L')`. -/
def IsGoodInt (L' s : ℕ) (yInt : Fin (3 * L') → Bool) : Prop :=
  countOnes yInt = s ∧ ∀ t : Fin (3 * L'), t.1 < L' ∨ 2 * L' ≤ t.1 → yInt t = false

instance (L' s : ℕ) (yInt : Fin (3 * L') → Bool) : Decidable (IsGoodInt L' s yInt) := by
  unfold IsGoodInt; infer_instance

abbrev GoodInt (L' s : ℕ) := { yInt : Fin (3 * L') → Bool // IsGoodInt L' s yInt }

def mkZero {J L' : ℕ} {j : Fin J} (e : GoodExt J L' j) : Fin (J * (6 * L')) → Bool := e.1

def mkPat {J L' s : ℕ} {j : Fin J} (e : GoodExt J L' j) (yInt : GoodInt L' s) :
    Fin (J * (6 * L')) → Bool :=
  replaceInner j yInt.1 e.1

lemma mkZero_injective {J L' : ℕ} {j : Fin J} : Function.Injective (@mkZero J L' j) :=
  Subtype.val_injective

lemma mkPat_injective {J L' s : ℕ} {j : Fin J}
    (e₁ : GoodExt J L' j) (y₁ : GoodInt L' s) (e₂ : GoodExt J L' j) (y₂ : GoodInt L' s)
    (h : mkPat e₁ y₁ = mkPat e₂ y₂) : e₁ = e₂ ∧ y₁ = y₂ := by
  have hy : y₁.1 = y₂.1 := by
    have := congrArg (getInner j) h
    simpa [mkPat, getInner_replaceInner] using this
  have he : e₁.1 = e₂.1 := by
    funext t
    by_cases hin : j.1 * (6 * L') + 2 * L' ≤ t.1 ∧ t.1 < j.1 * (6 * L') + 5 * L'
    · have h1 := e₁.2.2 ⟨t.1 - j.1 * (6 * L'), by omega⟩ (by dsimp only; omega)
      have h2 := e₂.2.2 ⟨t.1 - j.1 * (6 * L'), by omega⟩ (by dsimp only; omega)
      dsimp only [getCell] at h1 h2
      have h1' : e₁.1 t = false := by convert h1 using 2; exact Fin.ext (by dsimp only; omega)
      have h2' : e₂.1 t = false := by convert h2 using 2; exact Fin.ext (by dsimp only; omega)
      rw [h1', h2']
    · have ht := congrFun h t
      dsimp only [mkPat, replaceInner] at ht
      rwa [dif_neg hin, dif_neg hin] at ht
  exact ⟨Subtype.ext he, Subtype.ext hy⟩

lemma mkZero_ne_mkPat {J L' s : ℕ} {j : Fin J} (hs : 1 ≤ s)
    (e₁ e₂ : GoodExt J L' j) (yInt : GoodInt L' s) :
    mkZero e₁ ≠ mkPat e₂ yInt := by
  intro h
  have h0 : getInner j (mkZero e₁) = fun _ => false := by
    funext t
    have ht := t.2
    have := e₁.2.2 ⟨2 * L' + t.1, by omega⟩ (by dsimp only; omega)
    dsimp only [getCell] at this
    dsimp only [getInner, mkZero]
    convert this using 2; exact Fin.ext (by dsimp only; omega)
  have h1 : getInner j (mkPat e₂ yInt) = yInt.1 := getInner_replaceInner j yInt.1 e₂.1
  have hy0 : yInt.1 = fun _ => false := by rw [← h1, ← h, h0]
  have hc : countOnes yInt.1 = 0 := by rw [hy0]; simp [countOnes, boolNat]
  linarith [yInt.2.1]

/-! ### 3. Zero-Pin Event, `D` / `B₀` / `B_y` Decomposition, and Remainder Bound -/

/-- The zero-pin event at both cuts `base + 2*L'` and `base + 5*L'` of cell `j`:
trapdoor state is `false` and the last `r` input bits are `0^r` at both cuts. -/
def PinEvent {r J L' : ℕ} (j : Fin J) (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool) : Prop :=
  stateAt s₀ x c ⟨j.1 * (6 * L') + 2 * L', by
      have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
      have h2 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
      omega⟩ = false ∧
  (∀ t : Fin (J * (6 * L')), j.1 * (6 * L') + 2 * L' - r ≤ t.1 → t.1 < j.1 * (6 * L') + 2 * L' → x t = false) ∧
  stateAt s₀ x c ⟨j.1 * (6 * L') + 5 * L', by
      have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
      have h2 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
      omega⟩ = false ∧
  endsWithZeros r (getInner j x)

instance {r J L' : ℕ} (j : Fin J) (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool) :
    Decidable (@PinEvent r J L' j s₀ x c) := by
  unfold PinEvent; infer_instance

/-- Pinned zero-interior output mass `D(e)` under input distribution `ν`. -/
noncomputable def D_mass {J L' : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) : ℝ :=
  ∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
    if trapdoorOut bx.1 bx.2 c = mkZero e ∧ @PinEvent r J L' j bx.1 bx.2 c then
      ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L'))
    else 0

/-- Unpinned zero-interior output mass `B₀(e)`. -/
noncomputable def B0_mass {J L' : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) : ℝ :=
  ∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
    if trapdoorOut bx.1 bx.2 c = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
      ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L'))
    else 0

/-- Unpinned patterned-interior output mass `B_y(e, yInt)`. -/
noncomputable def By_mass {J L' s : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool)))
    (e : GoodExt J L' j) (yInt : GoodInt L' s) : ℝ :=
  ∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
    if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
      ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L'))
    else 0

lemma D_mass_nonneg {J L' : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) :
    0 ≤ D_mass r j ν e := by
  unfold D_mass; refine Finset.sum_nonneg fun bx _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
  · exact le_rfl

lemma B0_mass_nonneg {J L' : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) :
    0 ≤ B0_mass r j ν e := by
  unfold B0_mass; refine Finset.sum_nonneg fun bx _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
  · exact le_rfl

lemma By_mass_nonneg {J L' s : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool)))
    (e : GoodExt J L' j) (yInt : GoodInt L' s) :
    0 ≤ By_mass r j ν e yInt := by
  unfold By_mass; refine Finset.sum_nonneg fun bx _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
  · exact le_rfl

/-- Explicit sum formula for `(Q_nu ν).pmf y`. -/
lemma Q_nu_pmf_eq {n : ℕ} (ν : ProbDist (Bool × (Fin n → Bool))) (y : Fin n → Bool) :
    (Q_nu ν).pmf y =
      ∑ bx : Bool × (Fin n → Bool), ∑ c : Fin n → Bool,
        if trapdoorOut bx.1 bx.2 c = y then ν.pmf bx * (1 / 2 : ℝ) ^ n else 0 := by
  unfold Q_nu ProbDist.snd channelJointDistB ProbDist.map ProbDist.prod coinDist ProbDist.uniform
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div, inv_pow]
  refine Finset.sum_congr rfl fun bx _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single bx]
  · refine Finset.sum_congr rfl fun c _ => by simp
  · intro bx' _ hne; exact Finset.sum_eq_zero fun c _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Q_nu_mkZero_eq {J L' : ℕ} (r : ℕ) (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) :
    (Q_nu ν).pmf (mkZero e) = D_mass r j ν e + B0_mass r j ν e := by
  rw [Q_nu_pmf_eq]
  unfold D_mass B0_mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bx _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : trapdoorOut bx.1 bx.2 c = mkZero e <;>
    by_cases h2 : @PinEvent r J L' j bx.1 bx.2 c <;> simp [h1, h2]

/-- Helper: `stateAt` on a sub-window `[t₀, t₀ + m]` equals `stateAt` starting from `stateAt t₀`. -/
lemma stateAt_window {N : ℕ} (s₀ : Bool) (x c : Fin N → Bool) (t₀ m : ℕ) (hm : t₀ + m ≤ N)
    (k : Fin (m + 1)) :
    stateAt s₀ x c ⟨t₀ + k.1, by omega⟩ =
      stateAt (stateAt s₀ x c ⟨t₀, by omega⟩)
        (fun i : Fin m => x ⟨t₀ + i.1, by omega⟩)
        (fun i : Fin m => c ⟨t₀ + i.1, by omega⟩) k := by
  induction k using Fin.inductionOn with
  | zero => simp [stateAt, trapdoorStateNat]
  | succ k ih =>
    have h1 : (⟨t₀ + k.succ.1, by omega⟩ : Fin (N + 1)) = (⟨t₀ + k.1, by omega⟩ : Fin N).succ :=
      Fin.ext (by simp; omega)
    rw [h1, stateAt_succ, stateAt_succ]
    have h2 : (⟨t₀ + k.1, by omega⟩ : Fin N).castSucc = ⟨t₀ + k.castSucc.1, by omega⟩ :=
      Fin.ext (by simp)
    rw [h2, ih]

/-- Helper: `trapdoorOut` on a sub-window `[t₀, t₀ + m)` equals `trapdoorOut` starting from `stateAt t₀`. -/
lemma trapdoorOut_window {N : ℕ} (s₀ : Bool) (x c : Fin N → Bool) (t₀ m : ℕ) (hm : t₀ + m ≤ N)
    (k : Fin m) :
    trapdoorOut s₀ x c ⟨t₀ + k.1, by omega⟩ =
      trapdoorOut (stateAt s₀ x c ⟨t₀, by omega⟩)
        (fun i : Fin m => x ⟨t₀ + i.1, by omega⟩)
        (fun i : Fin m => c ⟨t₀ + i.1, by omega⟩) k := by
  unfold trapdoorOut
  have h1 : (⟨t₀ + k.1, by omega⟩ : Fin N).castSucc = ⟨t₀ + k.castSucc.1, by omega⟩ := Fin.ext (by simp)
  rw [h1, stateAt_window s₀ x c t₀ m hm k.castSucc]

/-- Helper: if `stateAt` at `t₀` is `false` and `trapdoorOut` on `[t₀, t₀ + m)` is `0^m`
and `stateAt` at `t₀ + m` is `false`, then the input on `[t₀, t₀ + m)` MUST be `0^m`! -/
lemma input_allZero_of_pin_zero_out {m : ℕ} (x c : Fin m → Bool)
    (hout : trapdoorOut false x c = fun _ => false)
    (hst : stateAt false x c (Fin.last m) = false) :
    x = fun _ => false := by
  have h0 : countOnes x = 0 := by
    induction m with
    | zero => simp [countOnes]
    | succ m ih =>
      have hx0 : x 0 = false := by
        by_contra hx
        have hxt : x 0 = true := Bool.eq_true_of_not_eq_false hx
        have hst_true : stateAt false x c (Fin.last (m + 1)) = true :=
          stateAt_true_of_one_in_zero_out false x c hout ⟨0, hxt⟩
        rw [hst] at hst_true; exact Bool.noConfusion hst_true
      have hnext : (trapdoorStep false (x 0) (c 0)).2 = false := by rw [hx0]; cases c 0 <;> rfl
      have htail_out : trapdoorOut false (Fin.tail x) (Fin.tail c) = fun _ => false := by
        funext t
        have := congrFun hout t.succ
        unfold trapdoorOut at this ⊢
        rw [show t.succ.castSucc = t.castSucc.succ from rfl, stateAt_succ_shift, hnext] at this
        exact this
      have htail_st : stateAt false (Fin.tail x) (Fin.tail c) (Fin.last m) = false := by
        have h1 : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
        rw [h1, stateAt_succ_shift, hnext] at hst
        exact hst
      have htail0 := ih (Fin.tail x) (Fin.tail c) htail_out htail_st
      have hcx : countOnes x = boolNat (x 0) + countOnes (Fin.tail x) := by
        unfold countOnes; rw [Fin.sum_univ_succ]; rfl
      rw [hcx, hx0, htail0]; rfl
  funext t
  by_contra ht
  have h1 : 1 ≤ countOnes x := by
    have hle := Finset.single_le_sum (f := fun i => boolNat (x i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    cases hxt : x t
    · exact absurd hxt ht
    · rw [hxt] at hle; exact hle
  omega

/-- **Exact pinned factorization for patterned interior**:
Under `ν = iterPerturb ... k` (`k ≤ j.1`, `r ≤ L'`),
`(Q_nu ν).pmf (mkPat e yInt) = R_L κ L' yInt.1 * D_mass r j ν e + By_mass r j ν e yInt`! -/
lemma Q_nu_mkPat_eq {r J L' s : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hrL : r ≤ L')
    (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1)
    (e : GoodExt J L' j) (yInt : GoodInt L' s) :
    let ν := iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k
    (Q_nu ν).pmf (mkPat e yInt) = R_L κ L' yInt.1 * D_mass r j ν e + By_mass r j ν e yInt := by
  intro ν
  rw [Q_nu_pmf_eq]
  -- Split `(Q_nu ν).pmf (mkPat e yInt)` into `PinEvent` part + `By_mass`!
  have hsplit : (∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
        if trapdoorOut bx.1 bx.2 c = mkPat e yInt then ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L')) else 0) =
      (∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
        if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ @PinEvent r J L' j bx.1 bx.2 c then
          ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L')) else 0) +
      By_mass r j ν e yInt := by
    unfold By_mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : trapdoorOut bx.1 bx.2 c = mkPat e yInt <;>
      by_cases h2 : @PinEvent r J L' j bx.1 bx.2 c <;> simp [h1, h2]
  rw [hsplit]
  congr 1
  -- Now prove the pinned sum equals `R_L κ L' yInt.1 * D_mass r j ν e`!
  let N := J * (6 * L')
  let base := j.1 * (6 * L') + 2 * L'
  have hbase_end : base + 3 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
    dsimp only [N, base]; omega
  -- Equivalence splitting a vector `Fin N → Bool` into its zeroed-inner version + inner `Fin (3 * L') → Bool`!
  let ZeroInner := { z : Fin N → Bool // getInner j z = fun _ => false }
  let eVec : (ZeroInner × (Fin (3 * L') → Bool)) ≃ (Fin N → Bool) :=
    { toFun := fun ⟨z, v⟩ => replaceInner j v z.1
      invFun := fun x => (⟨replaceInner j (fun _ => false) x, getInner_replaceInner j _ x⟩, getInner j x)
      left_inv := fun ⟨⟨z, hz⟩, v⟩ => by
        ext
        · have : replaceInner j (fun _ => false) (replaceInner j v z) = z := by
            rw [replaceInner_replaceInner, ← hz, replaceInner_getInner]
          exact congrFun this _
        · exact congrFun (getInner_replaceInner j v z) _
      right_inv := fun x => by
        dsimp only
        rw [replaceInner_replaceInner, replaceInner_getInner] }
  -- Helper: given `s₀`, `z : ZeroInner`, `c₀ : ZeroInner`, `v, cInt : Fin (3 * L') → Bool`,
  -- characterize `trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = mkPat e yInt ∧ PinEvent`
  -- as: (exterior condition depending ONLY on `(s₀, z, c₀)`) ∧ `endsWithZeros r v` ∧
  --     `trapdoorOut false v cInt = yInt.1 ∧ stateAt false v cInt (Fin.last (3 * L')) = false`!
  have hchar : ∀ (s₀ : Bool) (z c₀ : ZeroInner) (v cInt : Fin (3 * L') → Bool)
      (yTarget : Fin (3 * L') → Bool),
      (trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = replaceInner j yTarget e.1 ∧
        @PinEvent r J L' j s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1)) ↔
      ((trapdoorOut s₀ z.1 c₀.1 = mkZero e ∧ @PinEvent r J L' j s₀ z.1 c₀.1) ∧
        endsWithZeros r v ∧
        trapdoorOut false v cInt = yTarget ∧
        stateAt false v cInt (Fin.last (3 * L')) = false) := by
    intro s₀ z c₀ v cInt yTarget
    let x := replaceInner j v z.1
    let c := replaceInner j cInt c₀.1
    -- `stateAt` and `trapdoorOut` strictly before `base` agree between `(x, c)` and `(z.1, c₀.1)`!
    have hpre_st : ∀ (t : ℕ) (ht : t ≤ base),
        stateAt s₀ x c ⟨t, by omega⟩ = stateAt s₀ z.1 c₀.1 ⟨t, by omega⟩ := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        have h1 : (⟨t + 1, by omega⟩ : Fin (N + 1)) = (⟨t, by omega⟩ : Fin N).succ := rfl
        rw [h1, stateAt_succ, stateAt_succ]
        have h2 : (⟨t, by omega⟩ : Fin N).castSucc = ⟨t, by omega⟩ := rfl
        rw [h2, iht (by omega)]
        have hx : x ⟨t, by omega⟩ = z.1 ⟨t, by omega⟩ := by
          dsimp only [x, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
        have hc : c ⟨t, by omega⟩ = c₀.1 ⟨t, by omega⟩ := by
          dsimp only [c, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
        rw [hx, hc]
    have hpre_out : ∀ (t : Fin N), t.1 < base → trapdoorOut s₀ x c t = trapdoorOut s₀ z.1 c₀.1 t := by
      intro t ht; unfold trapdoorOut
      have h1 : t.castSucc = ⟨t.1, by omega⟩ := rfl
      rw [h1, hpre_st t.1 (by omega)]
      have hx : x t = z.1 t := by dsimp only [x, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
      have hc : c t = c₀.1 t := by dsimp only [c, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
      rw [hx, hc]
    -- When `stateAt` at `base + 3*L'` is `false` for both, `trapdoorOut` after `base + 3*L'` agrees too!
    have hpost_out : stateAt s₀ x c ⟨base + 3 * L', by omega⟩ = false →
        stateAt s₀ z.1 c₀.1 ⟨base + 3 * L', by omega⟩ = false →
        ∀ (t : Fin N), base + 3 * L' ≤ t.1 → trapdoorOut s₀ x c t = trapdoorOut s₀ z.1 c₀.1 t := by
      intro hsx hsz t ht
      have hst_post : ∀ (d : ℕ) (hd : base + 3 * L' + d ≤ N),
          stateAt s₀ x c ⟨base + 3 * L' + d, by omega⟩ = stateAt s₀ z.1 c₀.1 ⟨base + 3 * L' + d, by omega⟩ := by
        intro d; induction d with
        | zero => intro _; simpa [hsx, hsz]
        | succ d ihd =>
          intro hd
          have h1 : (⟨base + 3 * L' + (d + 1), by omega⟩ : Fin (N + 1)) =
              (⟨base + 3 * L' + d, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨base + 3 * L' + d, by omega⟩ : Fin N).castSucc = ⟨base + 3 * L' + d, by omega⟩ := rfl
          rw [h2, ihd (by omega)]
          have hx : x ⟨base + 3 * L' + d, by omega⟩ = z.1 ⟨base + 3 * L' + d, by omega⟩ := by
            dsimp only [x, replaceInner]; rw [dif_neg]; dsimp only [base]; omega
          have hc : c ⟨base + 3 * L' + d, by omega⟩ = c₀.1 ⟨base + 3 * L' + d, by omega⟩ := by
            dsimp only [c, replaceInner]; rw [dif_neg]; dsimp only [base]; omega
          rw [hx, hc]
      unfold trapdoorOut
      have h1 : t.castSucc = ⟨base + 3 * L' + (t.1 - (base + 3 * L')), by omega⟩ := Fin.ext (by simp; omega)
      rw [h1, hst_post (t.1 - (base + 3 * L')) (by omega)]
      have hx : x t = z.1 t := by dsimp only [x, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
      have hc : c t = c₀.1 t := by dsimp only [c, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
      rw [hx, hc]
    -- Under `(z.1, c₀.1)` with `stateAt base = false`, on `[base, base + 3*L')` input is `0^{3L'}` so
    -- output is `0^{3L'}` and exit state is `false`!
    have hz_in_st : stateAt s₀ z.1 c₀.1 ⟨base, by omega⟩ = false →
        stateAt s₀ z.1 c₀.1 ⟨base + 3 * L', by omega⟩ = false ∧
        ∀ k : Fin (3 * L'), trapdoorOut s₀ z.1 c₀.1 ⟨base + k.1, by omega⟩ = false := by
      intro hst0
      have hz_in : (fun i : Fin (3 * L') => z.1 ⟨base + i.1, by omega⟩) = fun _ => false := z.2
      have hall : ∀ (k : ℕ) (hk : k ≤ 3 * L'),
          stateAt false (fun _ : Fin (3 * L') => false)
            (fun i : Fin (3 * L') => c₀.1 ⟨base + i.1, by omega⟩) ⟨k, by omega⟩ = false := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have h1 : (⟨k + 1, by omega⟩ : Fin (3 * L' + 1)) = (⟨k, by omega⟩ : Fin (3 * L')).succ := rfl
          rw [h1, stateAt_succ]
          have h2 : (⟨k, by omega⟩ : Fin (3 * L')).castSucc = ⟨k, by omega⟩ := rfl
          rw [h2, ihk (by omega)]; cases c₀.1 _ <;> rfl
      constructor
      · have h1 := stateAt_window s₀ z.1 c₀.1 base (3 * L') hbase_end (Fin.last (3 * L'))
        rw [hst0, hz_in] at h1
        exact h1.trans (hall (3 * L') le_rfl)
      · intro k
        rw [trapdoorOut_window s₀ z.1 c₀.1 base (3 * L') hbase_end k, hst0, hz_in]
        unfold trapdoorOut
        have h2 : k.castSucc = ⟨k.1, by omega⟩ := rfl
        rw [h2, hall k.1 (by omega)]; dsimp only; cases c₀.1 _ <;> rfl
    have hx_pre0_iff :
        (∀ t : Fin N, base - r ≤ t.1 → t.1 < base → x t = false) ↔
        (∀ t : Fin N, base - r ≤ t.1 → t.1 < base → z.1 t = false) := by
      refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun ht => ?_
      have hx : x t = z.1 t := by dsimp only [x, replaceInner]; rw [dif_neg]; dsimp only [base] at ht; omega
      rw [hx]
    have hx_in_eq : (fun i : Fin (3 * L') => x ⟨base + i.1, by omega⟩) = v := getInner_replaceInner j v z.1
    have hc_in_eq : (fun i : Fin (3 * L') => c ⟨base + i.1, by omega⟩) = cInt := getInner_replaceInner j cInt c₀.1
    constructor
    · rintro ⟨hout, hst1, hpre, hst2, hend⟩
      have hst1_z : stateAt s₀ z.1 c₀.1 ⟨base, by omega⟩ = false := by
        rw [← hpre_st base le_rfl]; exact hst1
      have ⟨hst2_z, hout_z_in⟩ := hz_in_st hst1_z
      have hst2_eq : stateAt s₀ x c ⟨base + 3 * L', by omega⟩ = false := by
        convert hst2 using 2; exact Fin.ext (by dsimp only [base]; omega)
      refine ⟨⟨?_, hst1_z, hx_pre0_iff.mp hpre, ?_, ?_⟩, ?_, ?_, ?_⟩
      · funext t
        by_cases ht1 : t.1 < base
        · rw [← hpre_out t ht1, hout]
          dsimp only [replaceInner, mkZero]; rw [dif_neg]; dsimp only [base] at ht1; omega
        · by_cases ht2 : t.1 < base + 3 * L'
          · have h1 := hout_z_in ⟨t.1 - base, by omega⟩
            have h2 := e.2.2 ⟨t.1 - j.1 * (6 * L'), by dsimp only [base] at ht1 ht2; omega⟩ (by dsimp only [base] at ht1; dsimp only; omega)
            dsimp only [getCell] at h2
            have h1' : trapdoorOut s₀ z.1 c₀.1 t = false := by convert h1 using 2; exact Fin.ext (by dsimp only; omega)
            have h2' : mkZero e t = false := by
              have hbase_le : j.1 * (6 * L') ≤ t.1 := by dsimp only [base] at ht1; omega
              exact (congrArg e.1 (Fin.ext (by dsimp only; omega))).trans h2
            rw [h1', h2']
          · rw [← hpost_out hst2_eq hst2_z t (by omega), hout]
            dsimp only [replaceInner, mkZero]; rw [dif_neg]; dsimp only [base] at ht2; omega
      · convert hst2_z using 2; exact Fin.ext (by dsimp only [base]; omega)
      · rw [z.2]; intro _ _; rfl
      · simpa [x, getInner_replaceInner] using hend
      · funext k
        have hk := k.2
        have h1 := trapdoorOut_window s₀ x c base (3 * L') hbase_end k
        rw [hst1, hx_in_eq, hc_in_eq] at h1
        rw [← h1, hout]
        dsimp only [replaceInner, base]
        rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have h1 := stateAt_window s₀ x c base (3 * L') hbase_end (Fin.last (3 * L'))
        rw [hst1, hx_in_eq, hc_in_eq] at h1
        rw [← h1]; exact hst2_eq
    · rintro ⟨⟨hout_z, hst1_z, hpre_z, hst2_z, _⟩, hend_v, hout_v, hst_v⟩
      have hst1_x : stateAt s₀ x c ⟨base, by omega⟩ = false := by
        rw [hpre_st base le_rfl]; exact hst1_z
      have hst2_x : stateAt s₀ x c ⟨base + 3 * L', by omega⟩ = false := by
        have h1 := stateAt_window s₀ x c base (3 * L') hbase_end (Fin.last (3 * L'))
        rw [hst1_x, hx_in_eq, hc_in_eq] at h1
        exact h1.trans hst_v
      have hst2_z' : stateAt s₀ z.1 c₀.1 ⟨base + 3 * L', by omega⟩ = false := by
        convert hst2_z using 2; exact Fin.ext (by dsimp only [base]; omega)
      refine ⟨?_, hst1_x, hx_pre0_iff.mpr hpre_z, ?_, ?_⟩
      · funext t
        by_cases ht1 : t.1 < base
        · rw [hpre_out t ht1, hout_z]
          dsimp only [replaceInner, mkZero]; rw [dif_neg]; dsimp only [base] at ht1; omega
        · by_cases ht2 : t.1 < base + 3 * L'
          · have h1 := trapdoorOut_window s₀ x c base (3 * L') hbase_end ⟨t.1 - base, by omega⟩
            rw [hst1_x, hx_in_eq, hc_in_eq, hout_v] at h1
            have h1' : trapdoorOut s₀ x c t = yTarget ⟨t.1 - base, by omega⟩ := by
              convert h1 using 2; exact Fin.ext (by dsimp only; omega)
            rw [h1']
            dsimp only [replaceInner, base]; rw [dif_pos ⟨by dsimp only [base] at ht1; omega, by dsimp only [base] at ht2; omega⟩]
          · rw [hpost_out hst2_x hst2_z' t (by omega), hout_z]
            dsimp only [replaceInner, mkZero]; rw [dif_neg]; dsimp only [base] at ht2; omega
      · convert hst2_x using 2; exact Fin.ext (by dsimp only [base]; omega)
      · simpa [x, getInner_replaceInner] using hend_v
  -- Now reindex the sum over `(s₀, x, c)` via `eVec` for BOTH `x` and `c`!
  rw [Fintype.sum_prod_type]
  have hLHS : (∑ s₀ : Bool, ∑ x : Fin N → Bool, ∑ c : Fin N → Bool,
        if trapdoorOut s₀ x c = mkPat e yInt ∧ @PinEvent r J L' j s₀ x c then
          ν.pmf (s₀, x) * (1 / 2 : ℝ) ^ N else 0) =
      R_L κ L' yInt.1 *
        ∑ s₀ : Bool, ∑ z : ZeroInner, ∑ c₀ : ZeroInner,
          if trapdoorOut s₀ z.1 c₀.1 = mkZero e ∧ @PinEvent r J L' j s₀ z.1 c₀.1 then
            ν.pmf (s₀, z.1) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (3 * L') else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [← Fintype.sum_equiv eVec _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    trans (∑ v : Fin (3 * L') → Bool, ∑ c₀ : ZeroInner, ∑ cInt : Fin (3 * L') → Bool,
        if trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = replaceInner j yInt.1 e.1 ∧
           @PinEvent r J L' j s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) then
          ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Fintype.sum_equiv eVec _ _ (fun _ => rfl), Fintype.sum_prod_type]; rfl
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      by_cases hgood : trapdoorOut s₀ z.1 c₀.1 = mkZero e ∧ @PinEvent r J L' j s₀ z.1 c₀.1
      · rw [if_pos hgood]
        have hpre_z : ∀ t : Fin N, j.1 * (6 * L') + 2 * L' - r ≤ t.1 → t.1 < j.1 * (6 * L') + 2 * L' →
            z.1 t = false := hgood.2.2.1
        have hsum_v : (∑ v : Fin (3 * L') → Bool, ∑ cInt : Fin (3 * L') → Bool,
              if trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = replaceInner j yInt.1 e.1 ∧
                 @PinEvent r J L' j s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) then
                ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N else 0) =
            ∑ v : Fin (3 * L') → Bool,
              if endsWithZeros r v then
                (markovInputProb κ (zeroCtx r) v / (κ.stepProb (zeroCtx r) false) ^ (3 * L')) *
                  trapdoorTransProb false v yInt.1 false *
                    (ν.pmf (s₀, z.1) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (3 * L'))
              else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : endsWithZeros r v
          · rw [if_pos hv]
            have hrat := iterPerturb_inner_pin_ratio κ π hp0 hrL src dst hne ε hε0 hε1 j k hk s₀ z.1 hpre_z z.2 v hv
            have hinner_c : (∑ cInt : Fin (3 * L') → Bool,
                  if trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = replaceInner j yInt.1 e.1 ∧
                     @PinEvent r J L' j s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) then
                    ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N else 0) =
                (∑ cInt : Fin (3 * L') → Bool,
                  if trapdoorOut false v cInt = yInt.1 ∧ stateAt false v cInt (Fin.last (3 * L')) = false then
                    (1 / 2 : ℝ) ^ (3 * L') else 0) *
                (ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (3 * L')) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun cInt _ => ?_
              simp only [hchar s₀ z c₀ v cInt yInt.1, hgood, hv, true_and]
              split_ifs
              · have h2 : (1 / 2 : ℝ) ^ (3 * L') * (2 : ℝ) ^ (3 * L') = 1 := by
                  rw [← mul_pow]; norm_num
                calc ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N
                    = ((1 / 2 : ℝ) ^ (3 * L') * (2 : ℝ) ^ (3 * L')) *
                        (ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N) := by rw [h2, one_mul]
                  _ = (1 / 2 : ℝ) ^ (3 * L') *
                        (ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (3 * L')) := by ring
              · ring
            rw [hinner_c, hrat]; unfold trapdoorTransProb
            simp only [coinDist_pmf]; ring
          · rw [if_neg hv]
            refine Finset.sum_eq_zero fun cInt _ => ?_
            simp only [hchar s₀ z c₀ v cInt yInt.1, hv, false_and, and_false, ↓reduceIte]
        rw [hsum_v]; unfold R_L; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      · rw [if_neg hgood, mul_zero]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun cInt _ => ?_
        simp only [hchar s₀ z c₀ v cInt yInt.1, hgood, false_and, ↓reduceIte]
  -- Similarly express `D_mass r j ν e` as the EXACT SAME sum over `(s₀, z, c₀)`!
  have hD : D_mass r j ν e =
      ∑ s₀ : Bool, ∑ z : ZeroInner, ∑ c₀ : ZeroInner,
        if trapdoorOut s₀ z.1 c₀.1 = mkZero e ∧ @PinEvent r J L' j s₀ z.1 c₀.1 then
          ν.pmf (s₀, z.1) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (3 * L') else 0 := by
    unfold D_mass; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [← Fintype.sum_equiv eVec _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    trans (∑ v : Fin (3 * L') → Bool, ∑ c₀ : ZeroInner, ∑ cInt : Fin (3 * L') → Bool,
        if trapdoorOut s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) = replaceInner j (fun _ => false) e.1 ∧
           @PinEvent r J L' j s₀ (replaceInner j v z.1) (replaceInner j cInt c₀.1) then
          ν.pmf (s₀, replaceInner j v z.1) * (1 / 2 : ℝ) ^ N else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Fintype.sum_equiv eVec _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hmk0 : mkZero e = replaceInner j (fun _ => false) e.1 := by
        funext t; unfold mkZero replaceInner
        split_ifs with h
        · have := e.2.2 ⟨t.1 - j.1 * (6 * L'), by omega⟩ (by dsimp only; omega)
          dsimp only [getCell] at this
          convert this using 2; exact Fin.ext (by dsimp only; omega)
        · rfl
      simp_rw [hmk0]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      by_cases hgood : trapdoorOut s₀ z.1 c₀.1 = mkZero e ∧ @PinEvent r J L' j s₀ z.1 c₀.1
      · rw [if_pos hgood]
        rw [Finset.sum_eq_single (fun _ : Fin (3 * L') => false)]
        · have hrep_z : replaceInner j (fun _ => false) z.1 = z.1 := by
            simpa [z.2] using replaceInner_getInner j z.1
          have hcard : (∑ cInt : Fin (3 * L') → Bool,
              if trapdoorOut s₀ (replaceInner j (fun _ => false) z.1) (replaceInner j cInt c₀.1) =
                 replaceInner j (fun _ => false) e.1 ∧
                 @PinEvent r J L' j s₀ (replaceInner j (fun _ => false) z.1) (replaceInner j cInt c₀.1) then
                ν.pmf (s₀, replaceInner j (fun _ => false) z.1) * (1 / 2 : ℝ) ^ N else 0) =
              ∑ _cInt : Fin (3 * L') → Bool, ν.pmf (s₀, z.1) * (1 / 2 : ℝ) ^ N := by
            refine Finset.sum_congr rfl fun cInt _ => ?_
            simp only [hchar s₀ z c₀ (fun _ => false) cInt (fun _ => false)]
            rw [hrep_z]
            have hall0 : trapdoorOut false (fun _ : Fin (3 * L') => false) cInt = (fun _ => false) ∧
                stateAt false (fun _ : Fin (3 * L') => false) cInt (Fin.last (3 * L')) = false := by
              have hst : ∀ (m : ℕ) (hm : m ≤ 3 * L'),
                  stateAt false (fun _ : Fin (3 * L') => false) cInt ⟨m, by omega⟩ = false := by
                intro m; induction m with
                | zero => intro _; rfl
                | succ m ihm =>
                  intro hm
                  have h1 : (⟨m + 1, by omega⟩ : Fin (3 * L' + 1)) = (⟨m, by omega⟩ : Fin (3 * L')).succ := rfl
                  rw [h1, stateAt_succ]
                  have h2 : (⟨m, by omega⟩ : Fin (3 * L')).castSucc = ⟨m, by omega⟩ := rfl
                  rw [h2, ihm (by omega)]; cases cInt _ <;> rfl
              refine ⟨funext fun t => ?_, hst (3 * L') le_rfl⟩
              unfold trapdoorOut
              have h2 : t.castSucc = ⟨t.1, by omega⟩ := rfl
              rw [h2, hst t.1 (by omega)]; cases cInt t <;> rfl
            rw [if_pos ⟨hgood, fun _ _ => rfl, hall0.1, hall0.2⟩]
          rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
        · intro v _ hvne
          refine Finset.sum_eq_zero fun cInt _ => ?_
          simp only [hchar s₀ z c₀ v cInt (fun _ => false)]
          rw [if_neg]; rintro ⟨_, _, hout_v, hst_v⟩
          exact hvne (input_allZero_of_pin_zero_out v cInt hout_v hst_v)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hgood]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun cInt _ => ?_
        simp only [hchar s₀ z c₀ v cInt (fun _ => false), hgood, false_and, ↓reduceIte]
  rw [hLHS, ← hD]

/-- **Unpinned remainder sum bound** (`∑ B₀ + ∑ B_y = O((6L'+1)^{s+2} p₀^{6L'} 2^{-L'})`):
Summing `B₀(e)` and `B_y(e, yInt)` over all good exteriors `e` and good interiors `yInt` of weight `s`
gives at most `2 * (6 * L' + 1)^(s + 2) * p₀⁻¹^((s + 2)*(r + 1) + r) * p₀^(6 * L') * (1/2)^L'`. -/
theorem unpinned_remainder_sum_le {r J L' s : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hrL : r ≤ L') (hs : 1 ≤ s)
    (src dst : Fin (6 * L') → Bool) (hne : src ≠ dst)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Fin J) (k : ℕ) (hk : k ≤ j.1) :
    let ν := iterPerturb src dst hne ε hε0 hε1 (markovNu κ π (J * (6 * L'))) k
    (∑ e : GoodExt J L' j, B0_mass r j ν e) +
      (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
      2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) *
        (κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
        (κ.stepProb (zeroCtx r) false) ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by
  intro ν
  let N := J * (6 * L')
  let base0 := j.1 * (6 * L')
  have hcell_end : base0 + 6 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
    dsimp only [N]; omega
  -- Define the set `GoodOut` of all outputs `y` of the form `mkZero e` or `mkPat e yInt`!
  -- Every such `y` is uniquely represented (by `mkZero_injective`, `mkPat_injective`, `mkZero_ne_mkPat`),
  -- and has:
  --  (1) `countOnes (getCell j y) ≤ s + 1`,
  --  (2) `y = 0` on `[base0 + L', base0 + 3*L')` and `[base0 + 4*L', base0 + 6*L')`!
  have hsum_le_bad :
      (∑ e : GoodExt J L' j, B0_mass r j ν e) +
        (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
      ∑ bx : Bool × (Fin N → Bool),
        if countOnes (getCell j bx.2) ≤ s + 2 then
          ν.pmf bx * ∑ c : Fin N → Bool,
            if (stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∨
               (stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false)
            then (1 / 2 : ℝ) ^ N else 0
        else 0 := by
    -- Pull `∑ bx, ∑ c` to the outside of the LHS!
    unfold B0_mass By_mass
    rw [Finset.sum_comm]
    have hswap1 : (∑ bx : Bool × (Fin N → Bool), ∑ e : GoodExt J L' j, ∑ c : Fin N → Bool,
          if trapdoorOut bx.1 bx.2 c = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
            ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
        ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool, ∑ e : GoodExt J L' j,
          if trapdoorOut bx.1 bx.2 c = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
            ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1]
    have hswap2 : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
          ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
        ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
          ∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
            if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
      trans (∑ p : GoodExt J L' j × GoodInt L' s, ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
          if trapdoorOut bx.1 bx.2 c = mkPat p.1 p.2 ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
            ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)
      · exact (Fintype.sum_prod_type (fun p : GoodExt J L' j × GoodInt L' s =>
          ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if trapdoorOut bx.1 bx.2 c = mkPat p.1 p.2 ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Fintype.sum_prod_type _
    rw [hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun bx _ => ?_
    rw [← Finset.sum_add_distrib]
    have hfactor : (if countOnes (getCell j bx.2) ≤ s + 2 then
          ν.pmf bx * ∑ c : Fin N → Bool,
            if (stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∨
               (stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false)
            then (1 / 2 : ℝ) ^ N else 0
        else 0) =
        ∑ c : Fin N → Bool,
          if countOnes (getCell j bx.2) ≤ s + 2 ∧
             ((stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∨
              (stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false))
          then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
      by_cases hc : countOnes (getCell j bx.2) ≤ s + 2
      · rw [if_pos hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by simp [hc]
      · rw [if_neg hc]; symm; exact Finset.sum_eq_zero fun c _ => if_neg (fun h => hc h.1)
    rw [hfactor]
    refine Finset.sum_le_sum fun c _ => ?_
    -- Pointwise in `(bx, c)`: at most ONE `(e)` or `(e, yInt)` matches `y = trapdoorOut bx.1 bx.2 c`,
    -- and if one matches with `¬ PinEvent`, then `countOnes (getCell j bx.2) ≤ s + 2` AND one of the two
    -- zero-corridor failure events holds!
    let y := trapdoorOut bx.1 bx.2 c
    have hpoint : ∀ (hy_w : countOnes (getCell j y) ≤ s + 1)
        (hy_cor1 : ∀ t : Fin L', y ⟨base0 + L' + t.1, by omega⟩ = false)
        (hy_cor2 : ∀ t : Fin L', y ⟨base0 + 2 * L' + t.1, by omega⟩ = false)
        (hy_cor3 : ∀ t : Fin L', y ⟨base0 + 4 * L' + t.1, by omega⟩ = false)
        (hy_cor4 : ∀ t : Fin L', y ⟨base0 + 5 * L' + t.1, by omega⟩ = false)
        (hnpin : ¬ @PinEvent r J L' j bx.1 bx.2 c),
        countOnes (getCell j bx.2) ≤ s + 2 ∧
        ((stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
            ∀ t : Fin L', y ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∨
         (stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
            ∀ t : Fin L', y ⟨base0 + 5 * L' + t.1, by omega⟩ = false)) := by
      intro hy_w hy_cor1 hy_cor2 hy_cor3 hy_cor4 hnpin
      have hcons : countOnes (getCell j bx.2) ≤ s + 2 := by
        have hwin : trapdoorOut (stateAt bx.1 bx.2 c ⟨base0, by omega⟩) (getCell j bx.2) (getCell j c) =
            getCell j y := by
          funext t
          exact (trapdoorOut_window bx.1 bx.2 c base0 (6 * L') hcell_end t).symm
        have h1 := countOnes_input_le_output_add_one (stateAt bx.1 bx.2 c ⟨base0, by omega⟩)
          (getCell j bx.2) (getCell j c)
        rw [hwin] at h1; omega
      refine ⟨hcons, ?_⟩
      -- If `stateAt (base0 + 2*L') = false` and `stateAt (base0 + 5*L') = false`, then `PinEvent` MUST hold!
      by_cases hst1 : stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true
      · exact Or.inl ⟨hst1, hy_cor2⟩
      · by_cases hst2 : stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true
        · exact Or.inr ⟨hst2, hy_cor4⟩
        · exfalso; apply hnpin
          have hst1f : stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = false := Bool.eq_false_iff.mpr hst1
          have hst2f : stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = false := Bool.eq_false_iff.mpr hst2
          refine ⟨hst1f, ?_, hst2f, ?_⟩
          · intro t ht1 ht2
            by_contra hxt
            have hx1 : bx.2 t = true := Bool.eq_true_of_not_eq_false hxt
            have hst_t : stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true := by
              have hwin := stateAt_window bx.1 bx.2 c (base0 + L') L' (by omega) (Fin.last L')
              have heq : (⟨base0 + L' + (Fin.last L').1, by omega⟩ : Fin (N + 1)) = ⟨base0 + 2 * L', by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [← heq, hwin]
              refine stateAt_true_of_one_in_zero_out _ _ _ ?_ ⟨⟨t.1 - (base0 + L'), by omega⟩, ?_⟩
              · funext k
                rw [← trapdoorOut_window bx.1 bx.2 c (base0 + L') L' (by omega) k]
                exact hy_cor1 k
              · have : (⟨base0 + L' + (t.1 - (base0 + L')), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only; omega)
                simpa [this] using hx1
            rw [hst1f] at hst_t; exact Bool.noConfusion hst_t
          · intro t ht
            by_contra hxt
            have hx1 : getInner j bx.2 t = true := Bool.eq_true_of_not_eq_false hxt
            have hst_t : stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true := by
              have hwin := stateAt_window bx.1 bx.2 c (base0 + 4 * L') L' (by omega) (Fin.last L')
              have heq : (⟨base0 + 4 * L' + (Fin.last L').1, by omega⟩ : Fin (N + 1)) = ⟨base0 + 5 * L', by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [← heq, hwin]
              refine stateAt_true_of_one_in_zero_out _ _ _ ?_ ⟨⟨t.1 - 2 * L', by have := t.2; omega⟩, ?_⟩
              · funext k
                rw [← trapdoorOut_window bx.1 bx.2 c (base0 + 4 * L') L' (by omega) k]
                exact hy_cor3 k
              · dsimp only [getInner] at hx1
                have : (⟨base0 + 4 * L' + (t.1 - 2 * L'), by omega⟩ : Fin N) = ⟨j.1 * (6 * L') + 2 * L' + t.1, by omega⟩ :=
                  Fin.ext (by dsimp only [base0]; omega)
                simpa [this] using hx1
            rw [hst2f] at hst_t; exact Bool.noConfusion hst_t
    by_cases hnpin : ¬ @PinEvent r J L' j bx.1 bx.2 c
    · by_cases hZ : ∃ e : GoodExt J L' j, y = mkZero e
      · obtain ⟨e₀, hy_eq⟩ := hZ
        have hS1 : (∑ e : GoodExt J L' j, if y = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = ν.pmf bx * (1 / 2 : ℝ) ^ N := by
          rw [Finset.sum_eq_single e₀]
          · simp [hy_eq, hnpin]
          · intro e _ hne; rw [if_neg]; rintro ⟨h, _⟩; exact hne (mkZero_injective (h.symm.trans hy_eq))
          · intro h; exact absurd (Finset.mem_univ _) h
        have hS2 : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
              if y = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
                ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun yInt _ => if_neg ?_
          rintro ⟨h, _⟩; exact mkZero_ne_mkPat hs e₀ e yInt (hy_eq.symm.trans h)
        rw [hS1, hS2, add_zero]
        have hy_w : countOnes (getCell j y) ≤ s + 1 := by
          rw [hy_eq]
          have hle1 : countOnes (getCell j (mkZero e₀)) ≤ 1 := by
            unfold countOnes
            have h1 : (∑ t : Fin (6 * L'), boolNat (getCell j e₀.1 t)) =
                ∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => t.1 < L'),
                  boolNat (getCell j e₀.1 t) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases ht : t.1 < L'
              · rw [if_pos ht]
              · rw [if_neg ht, e₀.2.2 t (by omega)]; rfl
            have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => t.1 < L'),
                  boolNat (getCell j e₀.1 t)) =
                ∑ t : Fin L', boolNat (getCell j e₀.1 ⟨t.1, by omega⟩) :=
              Finset.sum_bij (fun t ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin L'))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [show mkZero e₀ = e₀.1 from rfl, h1, h2]; exact e₀.2.1
          omega
        have hcor : (∀ t : Fin L', y ⟨base0 + L' + t.1, by omega⟩ = false) ∧
            (∀ t : Fin L', y ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∧
            (∀ t : Fin L', y ⟨base0 + 4 * L' + t.1, by omega⟩ = false) ∧
            (∀ t : Fin L', y ⟨base0 + 5 * L' + t.1, by omega⟩ = false) := by
          rw [hy_eq]
          refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
          · have := e₀.2.2 ⟨L' + t.1, by omega⟩ (by dsimp only; omega)
            dsimp only [getCell] at this; exact (congrArg e₀.1 (Fin.ext (by dsimp only [base0]; omega))).trans this
          · have := e₀.2.2 ⟨2 * L' + t.1, by omega⟩ (by dsimp only; omega)
            dsimp only [getCell] at this; exact (congrArg e₀.1 (Fin.ext (by dsimp only [base0]; omega))).trans this
          · have := e₀.2.2 ⟨4 * L' + t.1, by omega⟩ (by dsimp only; omega)
            dsimp only [getCell] at this; exact (congrArg e₀.1 (Fin.ext (by dsimp only [base0]; omega))).trans this
          · have := e₀.2.2 ⟨5 * L' + t.1, by omega⟩ (by dsimp only; omega)
            dsimp only [getCell] at this; exact (congrArg e₀.1 (Fin.ext (by dsimp only [base0]; omega))).trans this
        rw [if_pos (hpoint hy_w hcor.1 hcor.2.1 hcor.2.2.1 hcor.2.2.2 hnpin)]
      · by_cases hP : ∃ e : GoodExt J L' j, ∃ yInt : GoodInt L' s, y = mkPat e yInt
        · obtain ⟨e₀, y₀, hy_eq⟩ := hP
          have hS1 : (∑ e : GoodExt J L' j, if y = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
                ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
            Finset.sum_eq_zero fun e _ => if_neg (fun h => hZ ⟨e, h.1⟩)
          have hS2 : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
                if y = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
                  ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = ν.pmf bx * (1 / 2 : ℝ) ^ N := by
            rw [Finset.sum_eq_single e₀]
            · rw [Finset.sum_eq_single y₀]
              · simp [hy_eq, hnpin]
              · intro yInt _ hne; rw [if_neg]; rintro ⟨h, _⟩
                exact hne (mkPat_injective _ _ _ _ (h.symm.trans hy_eq)).2
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro e _ hne
              refine Finset.sum_eq_zero fun yInt _ => if_neg ?_
              rintro ⟨h, _⟩; exact hne (mkPat_injective _ _ _ _ (h.symm.trans hy_eq)).1
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hS1, hS2, zero_add]
          have hy_w : countOnes (getCell j y) ≤ s + 1 := by
            rw [hy_eq]
            unfold countOnes
            have hsplit_sum : (∑ t : Fin (6 * L'), boolNat (getCell j (mkPat e₀ y₀) t)) =
                (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => t.1 < L'),
                  boolNat (getCell j (mkPat e₀ y₀) t)) +
                (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => 2 * L' ≤ t.1 ∧ t.1 < 5 * L'),
                  boolNat (getCell j (mkPat e₀ y₀) t)) := by
              rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h1 : t.1 < L'
              · rw [if_pos h1, if_neg (by omega), add_zero]
              · by_cases h2 : 2 * L' ≤ t.1 ∧ t.1 < 5 * L'
                · rw [if_neg h1, if_pos h2, zero_add]
                · rw [if_neg h1, if_neg h2, add_zero]
                  have hf : getCell j (mkPat e₀ y₀) t = false := by
                    unfold getCell mkPat replaceInner
                    rw [dif_neg (by dsimp only; omega)]
                    exact e₀.2.2 t (by omega)
                  rw [hf]; rfl
            have hpart1 : (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => t.1 < L'),
                  boolNat (getCell j (mkPat e₀ y₀) t)) ≤ 1 := by
              have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => t.1 < L'),
                    boolNat (getCell j (mkPat e₀ y₀) t)) =
                  ∑ t : Fin L', boolNat (getCell j e₀.1 ⟨t.1, by omega⟩) :=
                Finset.sum_bij (fun t ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin L'))
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, Fin.ext rfl⟩)
                  fun t ht => by
                    have hlt := (Finset.mem_filter.mp ht).2
                    have heq : getCell j (mkPat e₀ y₀) t = getCell j e₀.1 ⟨t.1, by omega⟩ := by
                      unfold getCell mkPat replaceInner; rw [dif_neg (by dsimp only; omega)]
                    rw [heq]
              rw [h2]; exact e₀.2.1
            have hpart2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => 2 * L' ≤ t.1 ∧ t.1 < 5 * L'),
                  boolNat (getCell j (mkPat e₀ y₀) t)) = s := by
              have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (6 * L') => 2 * L' ≤ t.1 ∧ t.1 < 5 * L'),
                    boolNat (getCell j (mkPat e₀ y₀) t)) = countOnes y₀.1 :=
                Finset.sum_bij (fun t ht => (⟨t.1 - 2 * L', by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (3 * L')))
                  (fun _ _ => Finset.mem_univ _)
                  (fun t1 ht1 t2 ht2 h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp ht1).2
                    have h2 := (Finset.mem_filter.mp ht2).2
                    have := congrArg Fin.val h; dsimp only at this; omega))
                  (fun t _ => ⟨⟨2 * L' + t.1, by have := t.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t.2; dsimp only; omega, by have := t.2; dsimp only; omega⟩,
                    Fin.ext (by dsimp only; omega)⟩)
                  fun t ht => by
                    have h1 := (Finset.mem_filter.mp ht).2
                    have heq : getCell j (mkPat e₀ y₀) t = y₀.1 ⟨t.1 - 2 * L', by omega⟩ := by
                      unfold getCell mkPat replaceInner
                      rw [dif_pos ⟨by dsimp only; omega, by dsimp only; omega⟩]
                      exact congrArg y₀.1 (Fin.ext (by dsimp only; omega))
                    rw [heq]
              rw [h2]; exact y₀.2.1
            rw [hsplit_sum, hpart2]; omega
          have hcor : (∀ t : Fin L', y ⟨base0 + L' + t.1, by omega⟩ = false) ∧
              (∀ t : Fin L', y ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∧
              (∀ t : Fin L', y ⟨base0 + 4 * L' + t.1, by omega⟩ = false) ∧
              (∀ t : Fin L', y ⟨base0 + 5 * L' + t.1, by omega⟩ = false) := by
            rw [hy_eq]
            refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
            · unfold mkPat replaceInner; rw [dif_neg (by dsimp only [base0]; omega)]
              have := e₀.2.2 ⟨L' + t.1, by omega⟩ (by dsimp only; omega)
              dsimp only [getCell] at this; convert this using 2; exact Fin.ext (by dsimp only [base0]; omega)
            · unfold mkPat replaceInner; rw [dif_pos ⟨by dsimp only [base0]; omega, by dsimp only [base0]; omega⟩]
              exact y₀.2.2 _ (Or.inl (by dsimp only [base0]; omega))
            · unfold mkPat replaceInner; rw [dif_pos ⟨by dsimp only [base0]; omega, by dsimp only [base0]; omega⟩]
              exact y₀.2.2 _ (Or.inr (by dsimp only [base0]; omega))
            · unfold mkPat replaceInner; rw [dif_neg (by dsimp only [base0]; omega)]
              have := e₀.2.2 ⟨5 * L' + t.1, by omega⟩ (by dsimp only; omega)
              dsimp only [getCell] at this; convert this using 2; exact Fin.ext (by dsimp only [base0]; omega)
          rw [if_pos (hpoint hy_w hcor.1 hcor.2.1 hcor.2.2.1 hcor.2.2.2 hnpin)]
        · have hS1 : (∑ e : GoodExt J L' j, if y = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
                ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
            Finset.sum_eq_zero fun e _ => if_neg (fun h => hZ ⟨e, h.1⟩)
          have hS2 : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
                if y = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
                  ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
            Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun yInt _ => if_neg (fun h => hP ⟨e, yInt, h.1⟩)
          rw [hS1, hS2, add_zero]
          split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
          · exact le_rfl
    · have hS1 : (∑ e : GoodExt J L' j, if y = mkZero e ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
            ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg (fun h => hnpin h.2)
      have hS2 : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s,
            if y = mkPat e yInt ∧ ¬ @PinEvent r J L' j bx.1 bx.2 c then
              ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun yInt _ => if_neg (fun h => hnpin h.2)
      rw [hS1, hS2, add_zero]
      split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
      · exact le_rfl
  -- Step 2: For any `bx` and any corridor start `t₀` with `t₀ + L' ≤ N`, the coin probability
  -- of `stateAt t₀ = true ∧ zero output on [t₀, t₀ + L')` is at most `(1 / 2) ^ L'`!
  have hcor_prob : ∀ (bx : Bool × (Fin N → Bool)) (t₀ : ℕ) (ht₀ : t₀ + L' ≤ N),
      (∑ c : Fin N → Bool,
        if stateAt bx.1 bx.2 c ⟨t₀, by omega⟩ = true ∧
           ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨t₀ + t.1, by omega⟩ = false
        then (1 / 2 : ℝ) ^ N else 0) ≤ (1 / 2 : ℝ) ^ L' := by
    intro bx t₀ ht₀
    let ZeroWin := { c₀ : Fin N → Bool // ∀ t : Fin L', c₀ ⟨t₀ + t.1, by omega⟩ = false }
    let repWin : (Fin L' → Bool) → (Fin N → Bool) → (Fin N → Bool) := fun cIn c₀ i =>
      if h : t₀ ≤ i.1 ∧ i.1 < t₀ + L' then cIn ⟨i.1 - t₀, by omega⟩ else c₀ i
    let eC : (ZeroWin × (Fin L' → Bool)) ≃ (Fin N → Bool) :=
      { toFun := fun ⟨c₀, cIn⟩ => repWin cIn c₀.1
        invFun := fun c =>
          (⟨repWin (fun _ => false) c, fun t => by have := t.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]⟩,
           fun t => c ⟨t₀ + t.1, by omega⟩)
        left_inv := fun ⟨⟨c₀, hc₀⟩, cIn⟩ => by
          ext i
          · dsimp only [repWin]
            by_cases h : t₀ ≤ i.1 ∧ i.1 < t₀ + L'
            · rw [dif_pos h]; have := hc₀ ⟨i.1 - t₀, by omega⟩
              symm; convert this using 2; exact Fin.ext (by dsimp only; omega)
            · rw [dif_neg h, dif_neg h]
          · have hi := i.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun c => by
          funext i; dsimp only [repWin]
          by_cases h : t₀ ≤ i.1 ∧ i.1 < t₀ + L'
          · rw [dif_pos h]; congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [dif_neg h, dif_neg h] }
    rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hpre_st : ∀ (c₀ : ZeroWin) (cIn : Fin L' → Bool),
        stateAt bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀, by omega⟩ = stateAt bx.1 bx.2 c₀.1 ⟨t₀, by omega⟩ := by
      intro c₀ cIn
      have hall : ∀ (m : ℕ) (hm : m ≤ t₀),
          stateAt bx.1 bx.2 (repWin cIn c₀.1) ⟨m, by omega⟩ = stateAt bx.1 bx.2 c₀.1 ⟨m, by omega⟩ := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          have h1 : (⟨m + 1, by omega⟩ : Fin (N + 1)) = (⟨m, by omega⟩ : Fin N).succ := rfl
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨m, by omega⟩ : Fin N).castSucc = ⟨m, by omega⟩ := rfl
          rw [h2, ihm (by omega)]
          have hc : repWin cIn c₀.1 ⟨m, by omega⟩ = c₀.1 ⟨m, by omega⟩ := by
            dsimp only [repWin]; rw [dif_neg]; omega
          rw [hc]
      exact hall t₀ le_rfl
    have hcard_ZW : (Fintype.card ZeroWin : ℝ) = (2 : ℝ) ^ (N - L') := by
      have hcard_eq : Fintype.card ZeroWin * Fintype.card (Fin L' → Bool) = Fintype.card (Fin N → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eC
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard_eq
      have hpow : 2 ^ N = 2 ^ (N - L') * 2 ^ L' := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow] at hcard_eq
      have hnat : Fintype.card ZeroWin = 2 ^ (N - L') := Nat.eq_of_mul_eq_mul_right (by positivity) hcard_eq
      rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    calc (∑ c₀ : ZeroWin, ∑ cIn : Fin L' → Bool,
            if stateAt bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀, by omega⟩ = true ∧
               ∀ t : Fin L', trapdoorOut bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀ + t.1, by omega⟩ = false
            then (1 / 2 : ℝ) ^ N else 0)
        ≤ ∑ _c₀ : ZeroWin, (1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L' := by
          refine Finset.sum_le_sum fun c₀ _ => ?_
          by_cases hst : stateAt bx.1 bx.2 c₀.1 ⟨t₀, by omega⟩ = true
          · have hsplit_pow : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L' := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hbound := trapdoor_held_emit_allZero_le (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩)
            have heq_in : (∑ cIn : Fin L' → Bool,
                  if stateAt bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀, by omega⟩ = true ∧
                     ∀ t : Fin L', trapdoorOut bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀ + t.1, by omega⟩ = false
                  then (1 / 2 : ℝ) ^ N else 0) =
                (1 / 2 : ℝ) ^ (N - L') * ∑ cIn : Fin L' → Bool,
                  if trapdoorOut true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn = fun _ => false
                  then (1 / 2 : ℝ) ^ L' else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cIn _ => ?_
              rw [hpre_st c₀ cIn, hsplit_pow]
              have hiff : (stateAt bx.1 bx.2 c₀.1 ⟨t₀, by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀ + t.1, by omega⟩ = false) ↔
                  trapdoorOut true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn = fun _ => false := by
                simp only [hst, true_and, funext_iff]
                refine forall_congr' fun t => ?_
                rw [trapdoorOut_window bx.1 bx.2 (repWin cIn c₀.1) t₀ L' ht₀ t, hpre_st c₀ cIn, hst]
                have hcIn_eq : (fun i : Fin L' => repWin cIn c₀.1 ⟨t₀ + i.1, by omega⟩) = cIn := by
                  funext i; have hi := i.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
                rw [hcIn_eq]
              by_cases h : trapdoorOut true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn = fun _ => false
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
            rw [heq_in]
            have hbound' : (∑ cIn : Fin L' → Bool,
                  if trapdoorOut true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn = fun _ => false
                  then (1 / 2 : ℝ) ^ L' else 0) ≤ (1 / 2 : ℝ) ^ L' := by
              have hsum_sT : (∑ sT : Bool, trapdoorTransProb true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) (fun _ => false) sT) =
                  ∑ cIn : Fin L' → Bool,
                    if trapdoorOut true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn = fun _ => false
                    then (1 / 2 : ℝ) ^ L' else 0 := by
                rw [Fintype.sum_bool]; unfold trapdoorTransProb; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun cIn _ => by
                  cases stateAt true (fun t : Fin L' => bx.2 ⟨t₀ + t.1, by omega⟩) cIn (Fin.last L') <;>
                    simp [coinDist_pmf]
              rw [← hsum_sT]; exact hbound
            exact mul_le_mul_of_nonneg_left hbound' (by positivity)
          · have h0 : (∑ cIn : Fin L' → Bool,
                if stateAt bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀, by omega⟩ = true ∧
                   ∀ t : Fin L', trapdoorOut bx.1 bx.2 (repWin cIn c₀.1) ⟨t₀ + t.1, by omega⟩ = false
                then (1 / 2 : ℝ) ^ N else 0) = 0 :=
              Finset.sum_eq_zero fun cIn _ => by rw [hpre_st c₀ cIn, if_neg (fun h => hst h.1)]
            rw [h0]; positivity
      _ = (Fintype.card ZeroWin : ℝ) * ((1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L') := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) ^ L' := by
          rw [hcard_ZW, ← mul_assoc, ← mul_pow]; norm_num
  -- Step 3: Combine `hsum_le_bad`, `hcor_prob`, `iterPerturb_cell_prob_le_countOnes`, and `card_countOnes_le`!
  have hp0_le1 : κ.stepProb (zeroCtx r) false ≤ 1 := by
    have h1 := κ.stepProb_sum (zeroCtx r)
    rw [Fintype.sum_bool] at h1
    have h2 := κ.stepProb_nonneg (zeroCtx r) true
    linarith
  have hp0_inv_ge : 1 ≤ (κ.stepProb (zeroCtx r) false)⁻¹ :=
    one_le_inv₀ hp0 |>.mpr hp0_le1
  have hgroup : (∑ bx : Bool × (Fin N → Bool),
        if countOnes (getCell j bx.2) ≤ s + 2 then ν.pmf bx * (2 * (1 / 2 : ℝ) ^ L') else 0) =
      (∑ w ∈ Finset.univ.filter (fun w : Fin (6 * L') → Bool => countOnes w ≤ s + 2),
        ∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = w then ν.pmf bx else 0) * (2 * (1 / 2 : ℝ) ^ L') := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bx _ => ?_
    by_cases hc : countOnes (getCell j bx.2) ≤ s + 2
    · rw [if_pos hc]
      symm
      rw [Finset.sum_eq_single (getCell j bx.2)]
      · simp
      · intro w _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (getCell j bx.2), hc⟩) h
    · rw [if_neg hc]; symm
      exact Finset.sum_eq_zero fun w hw => by
        have hne : getCell j bx.2 ≠ w := fun heq => hc (heq ▸ (Finset.mem_filter.mp hw).2)
        rw [if_neg hne, zero_mul]
  have hstep1 : (∑ e : GoodExt J L' j, B0_mass r j ν e) +
      (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
      ∑ bx : Bool × (Fin N → Bool),
        if countOnes (getCell j bx.2) ≤ s + 2 then ν.pmf bx * (2 * (1 / 2 : ℝ) ^ L') else 0 := by
    refine le_trans hsum_le_bad (Finset.sum_le_sum fun bx _ => ?_)
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg _)
      have h1 := hcor_prob bx (base0 + 2 * L') (by omega)
      have h2 := hcor_prob bx (base0 + 5 * L') (by omega)
      have hor : (∑ c : Fin N → Bool,
            if (stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false) ∨
               (stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
                  ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false)
            then (1 / 2 : ℝ) ^ N else 0) ≤
          (∑ c : Fin N → Bool,
            if stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
               ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false
            then (1 / 2 : ℝ) ^ N else 0) +
          (∑ c : Fin N → Bool,
            if stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
               ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false
            then (1 / 2 : ℝ) ^ N else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases ha : stateAt bx.1 bx.2 c ⟨base0 + 2 * L', by omega⟩ = true ∧
            ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 2 * L' + t.1, by omega⟩ = false <;>
        by_cases hb : stateAt bx.1 bx.2 c ⟨base0 + 5 * L', by omega⟩ = true ∧
            ∀ t : Fin L', trapdoorOut bx.1 bx.2 c ⟨base0 + 5 * L' + t.1, by omega⟩ = false <;>
        simp [ha, hb] <;> positivity
      linarith
    · exact le_rfl
  calc (∑ e : GoodExt J L' j, B0_mass r j ν e) +
        (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt)
      ≤ (∑ w ∈ Finset.univ.filter (fun w : Fin (6 * L') → Bool => countOnes w ≤ s + 2),
          ∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = w then ν.pmf bx else 0) * (2 * (1 / 2 : ℝ) ^ L') := by
        rw [← hgroup]; exact hstep1
    _ ≤ (∑ _w ∈ Finset.univ.filter (fun w : Fin (6 * L') → Bool => countOnes w ≤ s + 2),
          (κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
            (κ.stepProb (zeroCtx r) false) ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L') := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w hw => ?_) (by positivity)
        have hle := (Finset.mem_filter.mp hw).2
        calc (∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = w then ν.pmf bx else 0)
            ≤ (κ.stepProb (zeroCtx r) false)⁻¹ ^ (countOnes w * (r + 1) + r) *
                (κ.stepProb (zeroCtx r) false) ^ (6 * L') :=
              iterPerturb_cell_prob_le_countOnes κ π hp0 src dst hne ε hε0 hε1 j k hk w
          _ ≤ (κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
                (κ.stepProb (zeroCtx r) false) ^ (6 * L') :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp0_inv_ge (by nlinarith))
                (pow_nonneg (le_of_lt hp0) _)
    _ = ((Finset.univ.filter (fun w : Fin (6 * L') → Bool => countOnes w ≤ s + 2)).card : ℝ) *
          ((κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
            (κ.stepProb (zeroCtx r) false) ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((6 * L' + 1 : ℝ) ^ (s + 2)) *
          ((κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
            (κ.stepProb (zeroCtx r) false) ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L') := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        have hcard : ((Finset.univ.filter (fun w : Fin (6 * L') → Bool => countOnes w ≤ s + 2)).card : ℝ) ≤
            (((6 * L' + 1) ^ (s + 2) : ℕ) : ℝ) := by
          exact_mod_cast card_countOnes_le (6 * L') (s + 2)
        simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcard
    _ = 2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) *
          (κ.stepProb (zeroCtx r) false)⁻¹ ^ ((s + 2) * (r + 1) + r) *
          (κ.stepProb (zeroCtx r) false) ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by ring

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket