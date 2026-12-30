import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ZeroRunFull
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ReversalAndExcessMis

/-!
# Zero-Background Pattern Ratios and Entropy-Transfer Calculus (Preliminaries for Lemma 7)

This module defines:
1. Zero-background relative probabilities `zeroBgRelProb κ u`, `a1 κ`, `aPair κ d`, `aTriple κ i j`,
   and proves their order-`r` Markov factorization (`aPair_eq_a1_sq` for `d > r`,
   `aTriple_eq_a1_mul_aPair` for `i > r`, `aTriple_eq_aPair_mul_a1` for `j > r`) and uniform bounds.
2. Exact finite-alphabet entropy-transfer lower bounds (`entropy_transfer_forward_lb` and
   `entropy_transfer_reverse_lb`) via the Mean Value Theorem on `t ↦ H(P_t)`, avoiding
   Bochner integration altogether.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Zero-Background Relative Probabilities and Markov Factorization -/

/-- Append `r` zeros (`false`) to the right of a binary word `u : Fin τ → Bool`. -/
def zeroPadRight (r : ℕ) {τ : ℕ} (u : Fin τ → Bool) : Fin (τ + r) → Bool :=
  fun i => if h : i.1 < τ then u ⟨i.1, h⟩ else false

/-- Prepend `k` zeros (`false`) to the left of a binary word `u : Fin τ → Bool`. -/
def zeroPadLeft (k : ℕ) {τ : ℕ} (u : Fin τ → Bool) : Fin (k + τ) → Bool :=
  fun i => if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else false

/-- Zero-background relative probability `a(u) = P(0^r u 0^r) / P(0^{2r+τ}) =
markovInputProb κ 0^r (u ++ 0^r) / p_0^{τ+r}`. -/
noncomputable def zeroBgRelProb {r τ : ℕ} (κ : MarkovKernel r) (u : Fin τ → Bool) : ℝ :=
  markovInputProb κ (zeroCtx r) (zeroPadRight r u) / (κ.stepProb (zeroCtx r) false) ^ (τ + r)

/-- Singleton word `1 : Fin 1 → Bool`. -/
def singletonWord : Fin 1 → Bool := fun _ => true

/-- Isolated pair word `1 0^{d-1} 1 : Fin (d + 1) → Bool` (for `d ≥ 1`). -/
def pairWord (d : ℕ) : Fin (d + 1) → Bool :=
  fun i => decide (i.1 = 0 ∨ i.1 = d)

/-- Isolated triple word `1 0^{i-1} 1 0^{j-1} 1 : Fin (i + j + 1) → Bool` (for `i, j ≥ 1`). -/
def tripleWord (i j : ℕ) : Fin (i + j + 1) → Bool :=
  fun k => decide (k.1 = 0 ∨ k.1 = i ∨ k.1 = i + j)

/-- Singleton zero-background relative probability `a_1`. -/
noncomputable def a1 {r : ℕ} (κ : MarkovKernel r) : ℝ :=
  zeroBgRelProb κ singletonWord

/-- Pair zero-background relative probability `a_pair(d)` (`d ≥ 1`). -/
noncomputable def aPair {r : ℕ} (κ : MarkovKernel r) (d : ℕ) : ℝ :=
  zeroBgRelProb κ (pairWord d)

/-- Triple zero-background relative probability `a_triple(i, j)` (`i, j ≥ 1`). -/
noncomputable def aTriple {r : ℕ} (κ : MarkovKernel r) (i j : ℕ) : ℝ :=
  zeroBgRelProb κ (tripleWord i j)

lemma zeroBgRelProb_nonneg {r τ : ℕ} (κ : MarkovKernel r) (u : Fin τ → Bool) :
    0 ≤ zeroBgRelProb κ u :=
  div_nonneg (markovInputProb_nonneg κ _ _) (pow_nonneg (κ.stepProb_nonneg _ _) _)

/-- Splitting `markovInputProb` at an arbitrary cut `m` (`m + k` bits). -/
lemma markovInputProb_split_add {r m k : ℕ} (κ : MarkovKernel r) (c : Fin r → Bool)
    (x : Fin (m + k) → Bool) :
    markovInputProb κ c x =
      markovInputProb κ c (vecPrefix x (Nat.le_add_right m k)) *
      markovInputProb κ (contextNat c x m) (vecSlice x m (le_refl (m + k))) := by
  unfold markovInputProb
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hctx : ∀ j : ℕ, j ≤ m → contextNat c x j = contextNat c (vecPrefix x (Nat.le_add_right m k)) j := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        have hj1 : j < m := Nat.lt_of_succ_le hj
        have hj2 : j < m + k := by omega
        simp only [contextNat, hj1, hj2, ↓reduceDIte]
        rw [ihj (Nat.le_of_lt hj1)]; rfl
    rw [Fin.val_castAdd, hctx t.1 (Nat.le_of_lt t.2)]; rfl
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hctx : ∀ j : ℕ, j ≤ k →
        contextNat c x (m + j) = contextNat (contextNat c x m) (vecSlice x m (le_refl (m + k))) j := by
      intro j; induction j with
      | zero => intro _; simp [contextNat]
      | succ j ihj =>
        intro hj
        have hj1 : j < k := Nat.lt_of_succ_le hj
        have hj2 : m + j < m + k := by omega
        have hadd : m + (j + 1) = (m + j) + 1 := by omega
        rw [hadd]
        simp only [contextNat, hj1, hj2, ↓reduceDIte]
        rw [ihj (Nat.le_of_lt hj1)]; rfl
    rw [Fin.val_natAdd, hctx t.1 (Nat.le_of_lt t.2)]; rfl

/-- `markovInputProb` of `k` zeros from `0^r` is `p_0^k`. -/
lemma markovInputProb_allFalse {r k : ℕ} (κ : MarkovKernel r) :
    markovInputProb κ (zeroCtx r) (fun _ : Fin k => false) = (κ.stepProb (zeroCtx r) false) ^ k := by
  unfold markovInputProb
  have hctx : ∀ j : ℕ, contextNat (zeroCtx r) (fun _ : Fin k => false) j = zeroCtx r := by
    intro j; induction j with
    | zero => rfl
    | succ j ihj =>
      simp only [contextNat]
      split_ifs with h
      · rw [ihj]; funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
      · exact ihj
  simp_rw [hctx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- After reading `zeroPadRight r u`, the context is `zeroCtx r`. -/
lemma contextNat_zeroPadRight {r τ : ℕ} (c : Fin r → Bool) (u : Fin τ → Bool) :
    contextNat c (zeroPadRight r u) (τ + r) = zeroCtx r := by
  -- Use `contextNat_allFalse_eq_zeroCtx` on the last `r` zeros!
  let c1 := contextNat c (zeroPadRight r u) τ
  let z : Fin r → Bool := fun _ => false
  have hshift : ∀ k : ℕ, k ≤ r → contextNat c (zeroPadRight r u) (τ + k) = contextNat c1 z k := by
    intro k; induction k with
    | zero => intro _; simp [c1, contextNat]
    | succ k ihk =>
      intro hk
      have hk1 : k < r := Nat.lt_of_succ_le hk
      have hk2 : τ + k < τ + r := by omega
      have hadd : τ + (k + 1) = (τ + k) + 1 := by omega
      rw [hadd]; simp only [contextNat, hk1, hk2, ↓reduceDIte]
      rw [ihk (Nat.le_of_lt hk1)]
      unfold zeroPadRight z
      have hnot : ¬ τ + k < τ := by omega
      simp [hnot]
  rw [hshift r le_rfl]
  exact contextNat_allFalse_eq_zeroCtx c1 z le_rfl (fun _ _ => rfl)

/-- Reindexing `markovInputProb` along an equality `n = n'`. -/
lemma markovInputProb_cast {r n n' : ℕ} (h : n = n') (κ : MarkovKernel r) (c : Fin r → Bool)
    (x : Fin n → Bool) (x' : Fin n' → Bool) (hx : ∀ i : Fin n, x i = x' (Fin.cast h i)) :
    markovInputProb κ c x = markovInputProb κ c x' := by
  subst h
  have hfun : x = x' := funext fun i => hx i
  rw [hfun]

/-- Extra zeros on the right multiply `markovInputProb` from `0^r` by `p_0^k`. -/
lemma markovInputProb_zeroPadRight_add {r τ k : ℕ} (κ : MarkovKernel r) (u : Fin τ → Bool) :
    markovInputProb κ (zeroCtx r) (zeroPadRight (r + k) u) =
      markovInputProb κ (zeroCtx r) (zeroPadRight r u) * (κ.stepProb (zeroCtx r) false) ^ k := by
  let x' : Fin ((τ + r) + k) → Bool := fun i => zeroPadRight (r + k) u ⟨i.1, by omega⟩
  have hcast : markovInputProb κ (zeroCtx r) (zeroPadRight (r + k) u) =
      markovInputProb κ (zeroCtx r) x' :=
    markovInputProb_cast (by omega) κ (zeroCtx r) _ x' (fun i => rfl)
  rw [hcast, markovInputProb_split_add]
  have hpre : vecPrefix x' (Nat.le_add_right (τ + r) k) = zeroPadRight r u := by
    funext i; unfold vecPrefix x' zeroPadRight; simp
  have hsuf : vecSlice x' (τ + r) (le_refl ((τ + r) + k)) = fun _ => false := by
    funext i; unfold vecSlice x' zeroPadRight
    have hnot : ¬ (τ + r + i.1) < τ := by omega
    simp [hnot]
  have hctx : contextNat (zeroCtx r) x' (τ + r) = zeroCtx r := by
    have h1 : ∀ j : ℕ, j ≤ τ + r → contextNat (zeroCtx r) x' j = contextNat (zeroCtx r) (zeroPadRight r u) j := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        have hj1 : j < τ + r := Nat.lt_of_succ_le hj
        have hj2 : j < (τ + r) + k := by omega
        simp only [contextNat, hj1, hj2, ↓reduceDIte]
        rw [ihj (Nat.le_of_lt hj1)]
        unfold x' zeroPadRight; simp
    rw [h1 (τ + r) le_rfl, contextNat_zeroPadRight]
  rw [hpre, hctx, hsuf, markovInputProb_allFalse]

/-- Extra zeros on the left multiply `markovInputProb` from `0^r` by `p_0^k`. -/
lemma markovInputProb_zeroPadLeft_add {r k τ : ℕ} (κ : MarkovKernel r) (u : Fin τ → Bool) :
    markovInputProb κ (zeroCtx r) (zeroPadLeft k u) =
      (κ.stepProb (zeroCtx r) false) ^ k * markovInputProb κ (zeroCtx r) u := by
  rw [markovInputProb_split_add]
  have hpre : vecPrefix (zeroPadLeft k u) (Nat.le_add_right k τ) = fun _ => false := by
    funext i; unfold vecPrefix zeroPadLeft
    have hnot : ¬ k ≤ i.1 := by omega
    simp [hnot]
  have hsuf : vecSlice (zeroPadLeft k u) k (le_refl (k + τ)) = u := by
    funext i; unfold vecSlice zeroPadLeft; simp
  have hctx : contextNat (zeroCtx r) (zeroPadLeft k u) k = zeroCtx r := by
    have h1 : ∀ j : ℕ, j ≤ k → contextNat (zeroCtx r) (zeroPadLeft k u) j = zeroCtx r := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        have hj1 : j < k := Nat.lt_of_succ_le hj
        have hj2 : j < k + τ := by omega
        simp only [contextNat, hj1, hj2, ↓reduceDIte]
        rw [ihj (Nat.le_of_lt hj1)]
        unfold zeroPadLeft; simp only [show ¬ k ≤ j by omega, ↓reduceDIte]
        funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
    exact h1 k le_rfl
  rw [hpre, hctx, hsuf, markovInputProb_allFalse]

/-- General concatenation factorization: if `u1 : Fin τ1 → Bool` and `u2 : Fin τ2 → Bool`
are separated by `g ≥ r` zeros, then `zeroBgRelProb κ (u1 ++ 0^g ++ u2) = zeroBgRelProb κ u1 * zeroBgRelProb κ u2`. -/
lemma zeroBgRelProb_sep {r τ1 g τ2 : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hg : r ≤ g)
    (u1 : Fin τ1 → Bool) (u2 : Fin τ2 → Bool)
    (w : Fin (τ1 + g + τ2) → Bool)
    (hw1 : ∀ i : Fin τ1, w ⟨i.1, by omega⟩ = u1 i)
    (hw0 : ∀ i : Fin (τ1 + g + τ2), τ1 ≤ i.1 → i.1 < τ1 + g → w i = false)
    (hw2 : ∀ i : Fin τ2, w ⟨τ1 + g + i.1, by omega⟩ = u2 i) :
    zeroBgRelProb κ w = zeroBgRelProb κ u1 * zeroBgRelProb κ u2 := by
  unfold zeroBgRelProb
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_ne : p0 ≠ 0 := ne_of_gt hp0
  -- Split `zeroPadRight r w` of length `(τ1 + g + τ2) + r = (τ1 + g) + (τ2 + r)`!
  let x' : Fin ((τ1 + g) + (τ2 + r)) → Bool := fun i => zeroPadRight r w ⟨i.1, by omega⟩
  have hcast : markovInputProb κ (zeroCtx r) (zeroPadRight r w) = markovInputProb κ (zeroCtx r) x' :=
    markovInputProb_cast (by omega) κ (zeroCtx r) _ x' (fun _ => rfl)
  rw [hcast, markovInputProb_split_add]
  have hpre : vecPrefix x' (Nat.le_add_right (τ1 + g) (τ2 + r)) =
      fun i : Fin (τ1 + g) => zeroPadRight (r + (g - r)) u1 ⟨i.1, by omega⟩ := by
    funext i; unfold vecPrefix x' zeroPadRight
    dsimp only
    have hi1 : i.1 < τ1 + g + τ2 := by omega
    simp only [hi1, ↓reduceDIte]
    by_cases hlt : i.1 < τ1
    · simp only [hlt, ↓reduceDIte]; exact hw1 ⟨i.1, hlt⟩
    · simp only [hlt, ↓reduceDIte]; exact hw0 ⟨i.1, hi1⟩ (by dsimp only; omega) i.2
  have hpre_prob : markovInputProb κ (zeroCtx r) (vecPrefix x' (Nat.le_add_right (τ1 + g) (τ2 + r))) =
      markovInputProb κ (zeroCtx r) (zeroPadRight r u1) * p0 ^ (g - r) := by
    rw [hpre]
    have hc : markovInputProb κ (zeroCtx r) (fun i : Fin (τ1 + g) => zeroPadRight (r + (g - r)) u1 ⟨i.1, by omega⟩) =
        markovInputProb κ (zeroCtx r) (zeroPadRight (r + (g - r)) u1) :=
      markovInputProb_cast (by omega) κ (zeroCtx r) _ _ (fun _ => rfl)
    rw [hc, markovInputProb_zeroPadRight_add]
  have hctx : contextNat (zeroCtx r) x' (τ1 + g) = zeroCtx r := by
    -- Last `r` bits before `τ1 + g` are all `false`!
    let c1 := contextNat (zeroCtx r) x' (τ1 + g - r)
    let z : Fin r → Bool := fun _ => false
    have hsh : ∀ k : ℕ, k ≤ r → contextNat (zeroCtx r) x' (τ1 + g - r + k) = contextNat c1 z k := by
      intro k; induction k with
      | zero => intro _; simp [c1, contextNat]
      | succ k ihk =>
        intro hk
        have hk1 : k < r := Nat.lt_of_succ_le hk
        have hk2 : τ1 + g - r + k < (τ1 + g) + (τ2 + r) := by omega
        have hadd : τ1 + g - r + (k + 1) = (τ1 + g - r + k) + 1 := by omega
        rw [hadd]; simp only [contextNat, hk1, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
        unfold x' zeroPadRight z; dsimp only
        have hlt : τ1 + g - r + k < τ1 + g + τ2 := by omega
        simp only [hlt, ↓reduceDIte]
        rw [hw0 ⟨τ1 + g - r + k, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)]
    have hadd_eq : τ1 + g - r + r = τ1 + g := by omega
    have hsh_r := hsh r le_rfl
    rw [hadd_eq] at hsh_r
    rw [hsh_r]
    exact contextNat_allFalse_eq_zeroCtx c1 z le_rfl (fun _ _ => rfl)
  have hsuf : vecSlice x' (τ1 + g) (le_refl ((τ1 + g) + (τ2 + r))) = zeroPadRight r u2 := by
    funext i; unfold vecSlice x' zeroPadRight; dsimp only
    by_cases hlt : i.1 < τ2
    · have hlt2 : τ1 + g + i.1 < τ1 + g + τ2 := by omega
      simp only [hlt, hlt2, ↓reduceDIte]
      exact hw2 ⟨i.1, hlt⟩
    · have hnot : ¬ (τ1 + g + i.1) < τ1 + g + τ2 := by omega
      simp [hlt, hnot]
  rw [hpre_prob, hctx, hsuf]
  have hexp : τ1 + g + τ2 + r + (g - r) = (τ1 + r) + (τ2 + r) + (g - r) + (g - r) := by omega
  have hpow_eq : p0 ^ (τ1 + g + τ2 + r) = p0 ^ (τ1 + r) * p0 ^ (τ2 + r) * p0 ^ (g - r) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow_eq]
  field_simp [hp0_ne]

/-- Pair Markov factorization: `aPair κ d = (a1 κ)^2` for `d > r`. -/
lemma aPair_eq_a1_sq {r d : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hd : r < d) :
    aPair κ d = (a1 κ) ^ 2 := by
  unfold aPair a1
  have heq : 1 + (d - 1) + 1 = d + 1 := by omega
  let w : Fin (1 + (d - 1) + 1) → Bool := fun i => pairWord d ⟨i.1, by omega⟩
  have hcast : zeroBgRelProb κ (pairWord d) = zeroBgRelProb κ w := by
    unfold zeroBgRelProb
    have hlen : d + 1 + r = 1 + (d - 1) + 1 + r := by omega
    congr 1
    · exact markovInputProb_cast (by omega) κ (zeroCtx r) _ _ (fun i => by
        unfold zeroPadRight w; dsimp only
        by_cases h : i.1 < d + 1
        · simp only [h, Fin.coe_cast, show i.1 < 1 + (d - 1) + 1 by omega, ↓reduceDIte]
        · simp only [h, Fin.coe_cast, show ¬ i.1 < 1 + (d - 1) + 1 by omega, ↓reduceDIte])
    · rw [hlen]
  rw [hcast, zeroBgRelProb_sep κ hp0 (by omega) singletonWord singletonWord w
    (fun i => by unfold w pairWord singletonWord; simp [show i.1 = 0 by omega])
    (fun i h1 h2 => by unfold w pairWord; dsimp only; simp only [decide_eq_false_iff_not, not_or]; omega)
    (fun i => by unfold w pairWord singletonWord; dsimp only; simp only [decide_eq_true_eq]; omega), sq]

/-- Triple Markov factorization (left): `aTriple κ i j = a1 κ * aPair κ j` for `i > r`, `j ≥ 1`. -/
lemma aTriple_eq_a1_mul_aPair {r i j : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hi : r < i) (hj : 1 ≤ j) :
    aTriple κ i j = a1 κ * aPair κ j := by
  unfold aTriple a1 aPair
  let w : Fin (1 + (i - 1) + (j + 1)) → Bool := fun k => tripleWord i j ⟨k.1, by omega⟩
  have hcast : zeroBgRelProb κ (tripleWord i j) = zeroBgRelProb κ w := by
    unfold zeroBgRelProb
    have hlen : i + j + 1 + r = 1 + (i - 1) + (j + 1) + r := by omega
    congr 1
    · exact markovInputProb_cast (by omega) κ (zeroCtx r) _ _ (fun k => by
        unfold zeroPadRight w; dsimp only
        by_cases h : k.1 < i + j + 1
        · simp only [h, Fin.coe_cast, show k.1 < 1 + (i - 1) + (j + 1) by omega, ↓reduceDIte]
        · simp only [h, Fin.coe_cast, show ¬ k.1 < 1 + (i - 1) + (j + 1) by omega, ↓reduceDIte])
    · rw [hlen]
  rw [hcast, zeroBgRelProb_sep κ hp0 (by omega) singletonWord (pairWord j) w
    (fun k => by unfold w tripleWord singletonWord; simp [show k.1 = 0 by omega])
    (fun k h1 h2 => by unfold w tripleWord; dsimp only; simp only [decide_eq_false_iff_not, not_or]; omega)
    (fun k => by
      unfold w tripleWord pairWord; dsimp only
      by_cases hk0 : k.1 = 0
      · simp [hk0, show 1 + (i - 1) = i by omega]
      · by_cases hkj : k.1 = j
        · simp [hkj, show 1 + (i - 1) + j = i + j by omega]
        · have hne1 : 1 + (i - 1) + k.1 ≠ 0 := by omega
          have hne2 : 1 + (i - 1) + k.1 ≠ i := by omega
          have hne3 : 1 + (i - 1) + k.1 ≠ i + j := by omega
          simp [hk0, hkj, hne1, hne2, hne3])]

/-- Triple Markov factorization (right): `aTriple κ i j = aPair κ i * a1 κ` for `i ≥ 1`, `j > r`. -/
lemma aTriple_eq_aPair_mul_a1 {r i j : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (hi : 1 ≤ i) (hj : r < j) :
    aTriple κ i j = aPair κ i * a1 κ := by
  unfold aTriple a1 aPair
  let w : Fin ((i + 1) + (j - 1) + 1) → Bool := fun k => tripleWord i j ⟨k.1, by omega⟩
  have hcast : zeroBgRelProb κ (tripleWord i j) = zeroBgRelProb κ w := by
    unfold zeroBgRelProb
    have hlen : i + j + 1 + r = (i + 1) + (j - 1) + 1 + r := by omega
    congr 1
    · exact markovInputProb_cast (by omega) κ (zeroCtx r) _ _ (fun k => by
        unfold zeroPadRight w; dsimp only
        by_cases h : k.1 < i + j + 1
        · simp only [h, Fin.coe_cast, show k.1 < (i + 1) + (j - 1) + 1 by omega, ↓reduceDIte]
        · simp only [h, Fin.coe_cast, show ¬ k.1 < (i + 1) + (j - 1) + 1 by omega, ↓reduceDIte])
    · rw [hlen]
  rw [hcast, zeroBgRelProb_sep κ hp0 (by omega) (pairWord i) singletonWord w
    (fun k => by
      unfold w tripleWord pairWord; dsimp only
      have hk_lt : k.1 < i + 1 := k.2
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · by_cases hki : k.1 = i
        · simp [hki]
        · have hne3 : k.1 ≠ i + j := by omega
          simp [hk0, hki, hne3])
    (fun k h1 h2 => by unfold w tripleWord; dsimp only; simp only [decide_eq_false_iff_not, not_or]; omega)
    (fun k => by unfold w tripleWord singletonWord; dsimp only; simp only [decide_eq_true_eq]; omega)]

/-- Uniform upper bound on `zeroBgRelProb` for any word `u` with `s = countOnes u`:
`zeroBgRelProb κ u ≤ p_0^{-(s * (r + 1))}` (since every step `t` whose preceding `r` bits and
current bit are all `false` contributes factor `p_0`, canceling its denominator `p_0`, and at most
`s * (r + 1)` steps have a `true` within `[t - r, t]`). -/
lemma zeroBgRelProb_le_pow {r τ : ℕ} (κ : MarkovKernel r)
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) (u : Fin τ → Bool) :
    zeroBgRelProb κ u ≤ (κ.stepProb (zeroCtx r) false)⁻¹ ^ (countOnes u * (r + 1)) := by
  set p0 := κ.stepProb (zeroCtx r) false
  have hp0_le1 : p0 ≤ 1 := by
    have := κ.stepProb_sum (zeroCtx r); rw [Fintype.sum_bool] at this
    linarith [κ.stepProb_nonneg (zeroCtx r) true]
  -- Define `goodSet`: indices `t : Fin (τ + r)` where `zeroPadRight r u t = false` AND
  -- `contextNat (zeroCtx r) (zeroPadRight r u) t.1 = zeroCtx r`.
  -- For `t ∈ goodSet`, the factor is `p0 / p0 = 1`; for `t ∉ goodSet`, the factor is `≤ 1 / p0`!
  let x := zeroPadRight r u
  let badSet : Finset (Fin (τ + r)) :=
    Finset.univ.filter fun t : Fin (τ + r) =>
      ∃ k : Fin τ, u k = true ∧ k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r
  have hgood_ctx : ∀ t : Fin (τ + r), t ∉ badSet →
      contextNat (zeroCtx r) x t.1 = zeroCtx r ∧ x t = false := by
    intro t ht
    have hno : ∀ k : Fin τ, u k = true → ¬ (k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r) := by
      intro k hk hband; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hband⟩)
    have hxt : x t = false := by
      unfold x zeroPadRight; split_ifs with hlt
      · cases h : u ⟨t.1, hlt⟩
        · rfl
        · exfalso; exact hno ⟨t.1, hlt⟩ h ⟨le_rfl, by dsimp only; omega⟩
      · rfl
    refine ⟨?_, hxt⟩
    -- Every bit in `[t.1 - r, t.1)` is `false`, so `contextNat (zeroCtx r) x t.1 = zeroCtx r`!
    by_cases htr : r ≤ t.1
    · let c1 := contextNat (zeroCtx r) x (t.1 - r)
      let z : Fin r → Bool := fun _ => false
      have hsh : ∀ j : ℕ, j ≤ r → contextNat (zeroCtx r) x (t.1 - r + j) = contextNat c1 z j := by
        intro j; induction j with
        | zero => intro _; simp [c1, contextNat]
        | succ j ihj =>
          intro hj
          have hj1 : j < r := Nat.lt_of_succ_le hj
          have hj2 : t.1 - r + j < τ + r := by omega
          have hadd : t.1 - r + (j + 1) = (t.1 - r + j) + 1 := by omega
          rw [hadd]; simp only [contextNat, hj1, hj2, ↓reduceDIte]
          rw [ihj (Nat.le_of_lt hj1)]
          have hx0 : x ⟨t.1 - r + j, hj2⟩ = false := by
            unfold x zeroPadRight; split_ifs with hlt
            · cases h : u ⟨t.1 - r + j, hlt⟩
              · rfl
              · exfalso; exact hno ⟨t.1 - r + j, hlt⟩ h ⟨by dsimp only; omega, by dsimp only; omega⟩
            · rfl
          rw [hx0]
      have hadd_eq : t.1 - r + r = t.1 := Nat.sub_add_cancel htr
      rw [← hadd_eq, hsh r le_rfl]
      exact contextNat_allFalse_eq_zeroCtx c1 z le_rfl (fun _ _ => rfl)
    · -- `t.1 < r`: all bits in `[0, t.1)` are `false`, so `contextNat (zeroCtx r) x j = zeroCtx r` for all `j ≤ t.1`!
      have hall : ∀ j : ℕ, j ≤ t.1 → contextNat (zeroCtx r) x j = zeroCtx r := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          have hj1 : j < t.1 := Nat.lt_of_succ_le hj
          have hj2 : j < τ + r := by omega
          simp only [contextNat, hj2, ↓reduceDIte]
          rw [ihj (Nat.le_of_lt hj1)]
          have hx0 : x ⟨j, hj2⟩ = false := by
            unfold x zeroPadRight; split_ifs with hlt
            · cases h : u ⟨j, hlt⟩
              · rfl
              · exfalso; exact hno ⟨j, hlt⟩ h ⟨by dsimp only; omega, by dsimp only; omega⟩
            · rfl
          rw [hx0]; funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
      exact hall t.1 le_rfl
  -- Bound `badSet.card ≤ countOnes u * (r + 1)`
  have hbad_card : badSet.card ≤ countOnes u * (r + 1) := by
    let onesU := Finset.univ.filter fun k : Fin τ => u k = true
    have hones_card : onesU.card = countOnes u := by
      unfold countOnes; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun k _ => by cases u k <;> rfl
    have hsub : badSet ⊆ onesU.biUnion fun k =>
        Finset.univ.filter fun t : Fin (τ + r) => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r := by
      intro t ht
      obtain ⟨k, hk, h1, h2⟩ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
    calc badSet.card
        ≤ (onesU.biUnion fun k => Finset.univ.filter fun t : Fin (τ + r) => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ onesU, (Finset.univ.filter fun t : Fin (τ + r) => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ onesU, (r + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hbij : (Finset.univ.filter fun t : Fin (τ + r) => k.1 ≤ t.1 ∧ t.1 ≤ k.1 + r).card ≤
              (Finset.Icc k.1 (k.1 + r)).card := by
            refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
            · intro t ht; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2
            · intro t1 _ t2 _ h; exact Fin.ext h
          exact le_trans hbij (by rw [Nat.card_Icc]; omega)
      _ = countOnes u * (r + 1) := by rw [Finset.sum_const, smul_eq_mul, hones_card]
  -- Now bound `markovInputProb κ (zeroCtx r) x / p0^(τ + r) = ∏ t, (stepProb / p0) ≤ p0⁻¹ ^ badSet.card`!
  unfold zeroBgRelProb
  have hprod_div : markovInputProb κ (zeroCtx r) x / p0 ^ (τ + r) =
      ∏ t : Fin (τ + r), (κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) / p0) := by
    unfold markovInputProb
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_div]
  calc ∏ t : Fin (τ + r), (κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) / p0)
      ≤ ∏ t : Fin (τ + r), if t ∈ badSet then p0⁻¹ else 1 := by
        have hle_pt : ∀ t : Fin (τ + r),
            0 ≤ κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) / p0 ∧
            κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) / p0 ≤ if t ∈ badSet then p0⁻¹ else 1 := by
          intro t
          refine ⟨div_nonneg (κ.stepProb_nonneg _ _) (le_of_lt hp0), ?_⟩
          by_cases ht : t ∈ badSet
          · rw [if_pos ht, div_eq_mul_inv]
            have hle1 : κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) ≤ 1 := by
              have := κ.stepProb_sum (contextNat (zeroCtx r) x t.1); rw [Fintype.sum_bool] at this
              cases x t <;> linarith [κ.stepProb_nonneg (contextNat (zeroCtx r) x t.1) true,
                κ.stepProb_nonneg (contextNat (zeroCtx r) x t.1) false]
            nlinarith [inv_pos.mpr hp0]
          · rw [if_neg ht]
            obtain ⟨hctx, hxt⟩ := hgood_ctx t ht
            rw [hctx, hxt, div_self (ne_of_gt hp0)]
        have hind : ∀ s : Finset (Fin (τ + r)),
            ∏ t ∈ s, (κ.stepProb (contextNat (zeroCtx r) x t.1) (x t) / p0) ≤
              ∏ t ∈ s, if t ∈ badSet then p0⁻¹ else 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hle_pt a).2 ih
              (Finset.prod_nonneg fun t _ => (hle_pt t).1)
              (by split_ifs; exact le_of_lt (inv_pos.mpr hp0); norm_num)
        exact hind Finset.univ
    _ = p0⁻¹ ^ badSet.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ p0⁻¹ ^ (countOnes u * (r + 1)) := by
        have hge1 : 1 ≤ p0⁻¹ := one_le_inv₀ hp0 |>.mpr hp0_le1
        exact pow_le_pow_right₀ hge1 hbad_card

/-! ### 2. Elementary Log Linearization, Jensen, and MVT Entropy-Transfer Calculus -/

/-- Pointwise log₂ linearization: for `R ≥ 0`, `ε > 0`, `δ ≥ 0`,
`log2 (R + ε + δ) ≤ log2 (R + ε) + δ / (ε * Real.log 2)`. -/
lemma log2_add_le_linear {R ε δ : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hδ : 0 ≤ δ) :
    log2 (R + ε + δ) ≤ log2 (R + ε) + δ / (ε * Real.log 2) := by
  have hRe : 0 < R + ε := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log ((R + ε + δ) / (R + ε)) ≤ δ / (R + ε) := by
    have hpos : 0 < (R + ε + δ) / (R + ε) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    have hsub : (R + ε + δ) / (R + ε) - 1 = δ / (R + ε) := by field_simp [ne_of_gt hRe]; ring
    linarith
  have h2 : δ / (R + ε) ≤ δ / ε := div_le_div_of_nonneg_left hδ hε (by linarith)
  unfold log2
  rw [Real.log_div (by positivity) (ne_of_gt hRe)] at h1
  have hdiv := div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt hlog2)
  have heq : (δ / ε) / Real.log 2 = δ / (ε * Real.log 2) := by rw [div_div]
  have hsub_div : (Real.log (R + ε + δ) - Real.log (R + ε)) / Real.log 2 =
      Real.log (R + ε + δ) / Real.log 2 - Real.log (R + ε) / Real.log 2 := sub_div _ _ _
  linarith

/-- Finite Jensen's inequality for `x ↦ -log2 x`: for weights `p_i ≥ 0` summing to `1` and `x_i > 0`,
`-log2 (∑ i, p_i * x_i) ≤ ∑ i, p_i * (-log2 (x_i))`. -/
lemma neg_log2_jensen {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) (hx : ∀ i, 0 < x i) :
    -log2 (∑ i : ι, p i * x i) ≤ ∑ i : ι, p i * (-log2 (x i)) := by
  have hS : 0 < ∑ i : ι, p i * x i := by
    by_contra hle
    have h0 : ∑ i : ι, p i * x i = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (le_of_lt (hx i)))
    have hall0 : ∀ i : ι, p i = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp0 j) (le_of_lt (hx j)))).mp h0 i (Finset.mem_univ _)
      exact (mul_eq_zero.mp hi).resolve_right (ne_of_gt (hx i))
    have : ∑ i : ι, p i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `Real.log (x_i / S) ≤ x_i / S - 1`, multiply by `p_i` and sum!
  have hsum : ∑ i : ι, p i * Real.log (x i / (∑ j : ι, p j * x j)) ≤ 0 := by
    calc ∑ i : ι, p i * Real.log (x i / (∑ j : ι, p j * x j))
        ≤ ∑ i : ι, p i * (x i / (∑ j : ι, p j * x j) - 1) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hx i) hS)) (hp0 i)
      _ = (∑ i : ι, p i * x i) / (∑ j : ι, p j * x j) - ∑ i : ι, p i := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
      _ = 0 := by rw [div_self (ne_of_gt hS), hp1, sub_self]
  have hrew : ∑ i : ι, p i * Real.log (x i / (∑ j : ι, p j * x j)) =
      (∑ i : ι, p i * Real.log (x i)) - Real.log (∑ j : ι, p j * x j) := by
    trans (∑ i : ι, (p i * Real.log (x i) - p i * Real.log (∑ j : ι, p j * x j)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_div (ne_of_gt (hx i)) (ne_of_gt hS), mul_sub]
    · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [hrew] at hsum
  unfold log2
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hlog2)
  rw [zero_div, sub_div, Finset.sum_div] at hdiv
  have hR : ∑ i : ι, p i * -(Real.log (x i) / Real.log 2) =
      -(∑ i : ι, p i * Real.log (x i) / Real.log 2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Derivative of `t ↦ negPLogP (a + t * v)` at any `t` where `a + t * v > 0`. -/
lemma hasDerivAt_negPLogP_affine {a v t : ℝ} (hpos : 0 < a + t * v) :
    HasDerivAt (fun s : ℝ => negPLogP (a + s * v)) (-v * (Real.log (a + t * v) + 1) / Real.log 2) t := by
  have heq : (fun s : ℝ => negPLogP (a + s * v)) =ᶠ[nhds t]
      fun s => -((a + s * v) * Real.log (a + s * v)) / Real.log 2 := by
    have hcont : Continuous (fun s : ℝ => a + s * v) := continuous_const.add (continuous_id.mul continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with s hs
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hs)]; ring
  rw [heq.hasDerivAt_iff]
  have haff : HasDerivAt (fun s : ℝ => a + s * v) v t := by
    convert (hasDerivAt_const t a).add ((hasDerivAt_id' t).mul_const v) using 1
    ring
  have hprod : HasDerivAt (fun s : ℝ => (a + s * v) * Real.log (a + s * v))
      (v * Real.log (a + t * v) + (a + t * v) * (v / (a + t * v))) t :=
    haff.mul (haff.log (ne_of_gt hpos))
  have hd := (hprod.neg).div_const (Real.log 2)
  convert hd using 1
  have hne : a + t * v ≠ 0 := ne_of_gt hpos
  rw [mul_div_cancel₀ _ hne]
  ring

/-- **MVT Entropy-Transfer Identity (Finite Alphabet):**
If `P₀` and `P₁` are probability distributions on a finite type `α` and `P_t = (1 - t) P₀ + t P₁`
(equivalently `P_t(x) = P₀(x) + t * v(x)` where `v(x) = P₁(x) - P₀(x)` satisfies `∑ v = 0`),
then for any `ε > 0` such that `P₀ + ε * v` is a probability distribution, there exists
`ξ ∈ Set.Ioo 0 ε` such that
`(H(P_ε) - H(P₀)) / ε = ∑_{x : v(x) ≠ 0} (-v(x)) * log2 (P₀(x) + ξ * v(x))`. -/
lemma shannonEntropy_transfer_mvt {α : Type*} [Fintype α] [DecidableEq α]
    (P₀ : ProbDist α) (v : α → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hv_sum : ∑ x : α, v x = 0)
    (hPε_nn : ∀ x : α, 0 ≤ P₀.pmf x + ε * v x) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) ε,
      (shannonEntropy ⟨fun x => P₀.pmf x + ε * v x, hPε_nn, by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, P₀.sum_one]⟩ -
        shannonEntropy P₀) / ε =
      ∑ x : α, if v x = 0 then 0 else -v x * log2 (P₀.pmf x + ξ * v x) := by
  let f : ℝ → ℝ := fun t => ∑ x : α, negPLogP (P₀.pmf x + t * v x)
  have hcont : ContinuousOn f (Set.Icc 0 ε) := by
    have hc1 : Continuous negPLogP := by
      have heq : negPLogP = fun x => -(max x 0 * Real.log (max x 0)) / Real.log 2 := by
        funext x; unfold negPLogP log2
        by_cases h : x ≤ 0
        · rw [if_pos h, max_eq_right h]; simp
        · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
      rw [heq]
      exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
    refine Continuous.continuousOn ?_
    have hfin_cont : ∀ s : Finset α, Continuous (fun t : ℝ => ∑ x ∈ s, negPLogP (P₀.pmf x + t * v x)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun t : ℝ => ∑ x ∈ insert a s, negPLogP (P₀.pmf x + t * v x)) =
            fun t => negPLogP (P₀.pmf a + t * v a) + ∑ x ∈ s, negPLogP (P₀.pmf x + t * v x) :=
          funext fun t => Finset.sum_insert ha
        rw [heq]
        exact (hc1.comp (continuous_const.add (continuous_id.mul continuous_const))).add ih
    exact hfin_cont Finset.univ
  have hderiv : ∀ t ∈ Set.Ioo 0 ε,
      HasDerivAt f (∑ x : α, if v x = 0 then 0 else -v x * log2 (P₀.pmf x + t * v x)) t := by
    intro t ht
    have hterm : ∀ x : α, HasDerivAt (fun s : ℝ => negPLogP (P₀.pmf x + s * v x))
        (if v x = 0 then 0 else -v x * (Real.log (P₀.pmf x + t * v x) + 1) / Real.log 2) t := by
      intro x
      by_cases hv : v x = 0
      · rw [if_pos hv]
        simp_rw [hv, mul_zero, add_zero]
        exact hasDerivAt_const t _
      · rw [if_neg hv]
        -- Since `v x ≠ 0`, `P₀.pmf x ≥ 0`, `P₀.pmf x + ε * v x ≥ 0`, and `0 < t < ε`,
        -- we MUST have `P₀.pmf x + t * v x > 0`!
        have hpos : 0 < P₀.pmf x + t * v x := by
          have h0 := P₀.nonneg x
          have h1 := hPε_nn x
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · nlinarith [ht.1, ht.2]
          · nlinarith [ht.1, ht.2]
        exact hasDerivAt_negPLogP_affine hpos
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
    -- Notice `∑_{v x ≠ 0} (-v x) / Real.log 2 = -(∑ v x) / Real.log 2 = 0`!
    have hconst0 : (∑ x : α, if v x = 0 then (0 : ℝ) else -v x / Real.log 2) = 0 := by
      trans (∑ x : α, -v x / Real.log 2)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hv : v x = 0 <;> simp [hv]
      · rw [← Finset.sum_div, Finset.sum_neg_distrib, hv_sum, neg_zero, zero_div]
    convert hsum using 1
    trans (∑ x : α, ((if v x = 0 then (0 : ℝ) else -v x * log2 (P₀.pmf x + t * v x)) +
        (if v x = 0 then (0 : ℝ) else -v x / Real.log 2)))
    · rw [Finset.sum_add_distrib, hconst0, add_zero]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hv : v x = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, log2]; ring
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f _ hε hcont hderiv
  refine ⟨ξ, hξ_mem, ?_⟩
  have hf0 : f 0 = shannonEntropy P₀ := by unfold f shannonEntropy; simp
  have hfε : f ε = shannonEntropy ⟨fun x => P₀.pmf x + ε * v x, hPε_nn, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, P₀.sum_one]⟩ := rfl
  rw [hf0, hfε, sub_zero] at hξ_eq
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

