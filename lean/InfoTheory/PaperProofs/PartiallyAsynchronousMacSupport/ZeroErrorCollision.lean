import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs

/-!
# Explicit Zero-Error Codes for the Collision MAC `W_K` (Proposition 1(1))

The encoder and decoder constructions give exact zero error at all sufficiently large
blocklengths, followed by membership of the boundary rates in the operational closure.
1. Axis zero-error codes (Scheme B): `(log2 K, 0) ∈ C_α(W_K)` and `(0, log2 K) ∈ C_α(W_K)`
   for all `K ≥ 2` and `α ∈ (0, 1)`.
2. Periodic-extension TDMA zero-error codes (Scheme A):
   `((λ - α) * log2 K, (1 - λ - α) * log2 K) ∈ C_α(W_K)`
   for all `K ≥ 2`, `α ∈ (0, 1/2)`, and `λ ∈ (α, 1 - α)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Achievability with exact message-averaged error zero for each admissible delay. -/
def IsPartAsyncMacZeroErrorAchievable {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ N : ℕ, ∃ hN : 1 ≤ N, ∀ (n : ℕ) (hn : N ≤ n),
    let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
      (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂),
      ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
        asyncMacBlockError W
          (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))
          enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ = 0

theorem partAsyncMacAchievable_of_zeroError {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    {W : MACChannel X₁ X₂ Y} {α R₁ R₂ : ℝ}
    (h : IsPartAsyncMacZeroErrorAchievable W α R₁ R₂) :
    IsPartAsyncMacAchievable W α R₁ R₂ := by
  obtain ⟨h₁, h₂, N, hN₁, hN⟩ := h
  refine ⟨h₁, h₂, fun ε hε => ⟨N, hN₁, fun n hn => ?_⟩⟩
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hN n hn
  exact ⟨enc₁, enc₂, dec, fun d₁ d₂ hd₁ hd₂ =>
    (herr d₁ d₂ hd₁ hd₂).le.trans hε.le⟩

/-! ### Base-`K` Digit Encoding / Decoding on `Fin (K ^ k)` -/

/-- Extract base-`K` digits of a natural number `m < K ^ k`. -/
def toDigits (K k : ℕ) (hK : 0 < K) (m : ℕ) : Fin k → Fin K :=
  fun i => ⟨(m / K ^ i.val) % K, Nat.mod_lt _ hK⟩

/-- Reconstruct a natural number from its `k` base-`K` digits. -/
def fromDigits (K k : ℕ) (d : Fin k → Fin K) : ℕ :=
  ∑ i : Fin k, (d i).val * K ^ i.val

lemma fromDigits_toDigits (K : ℕ) (hK : 0 < K) :
    ∀ (k m : ℕ), m < K ^ k → fromDigits K k (toDigits K k hK m) = m := by
  intro k
  induction k with
  | zero =>
    intro m hm; simp only [pow_zero] at hm; unfold fromDigits; simp; omega
  | succ k ih =>
    intro m hm
    unfold fromDigits toDigits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv_lt : m / K < K ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hm)
    have hih := ih (m / K) hdiv_lt
    unfold fromDigits toDigits at hih
    have hsum : (∑ i : Fin k, (m / (K * K ^ i.val)) % K * (K * K ^ i.val)) =
        K * ∑ i : Fin k, ((m / K) / K ^ i.val) % K * K ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul]; ring
    rw [hsum, hih, Nat.mod_add_div]

/-- Helper: for any `M ≤ K ^ k`, there exist `enc : Fin M → (Fin k → Fin K)` and
    `dec : (Fin k → Fin K) → Fin M` with `dec (enc m) = m`. -/
lemma exists_digit_codec {K k M : ℕ} (hK : 0 < K) (hM : 0 < M) (hMK : M ≤ K ^ k) :
    ∃ (enc : Fin M → Fin k → Fin K) (dec : (Fin k → Fin K) → Fin M),
      ∀ m : Fin M, dec (enc m) = m := by
  refine ⟨fun m => toDigits K k hK m.val,
    fun d => if h : fromDigits K k d < M then ⟨fromDigits K k d, h⟩ else ⟨0, hM⟩,
    fun m => ?_⟩
  have hm : m.val < K ^ k := lt_of_lt_of_le m.isLt hMK
  dsimp only
  rw [fromDigits_toDigits K hK k m.val hm, dif_pos m.isLt]

/-- Deterministic-channel zero-error helper: if `dec (fun t => collisionOut K (sh₁ t) (sh₂ t)) = (m₁c, m₂c)`
    for all 6-tuples, then `asyncMacBlockError (collisionMac K) = 0`. -/
lemma asyncMacBlockError_collisionMac_zero {K n d M₁ M₂ : ℕ} (hd : d < n)
    (enc₁ : Fin M₁ → Fin n → Fin (K + 1)) (enc₂ : Fin M₂ → Fin n → Fin (K + 1))
    (dec : (Fin (n + d) → Fin (2 * K + 2)) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d)
    (hzero : ∀ (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂),
      dec (fun t => collisionOut K
        (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
        (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)) = (m₁c, m₂c)) :
    asyncMacBlockError (collisionMac K) hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ = 0 := by
  unfold asyncMacBlockError
  split_ifs with hM
  · rfl
  · suffices h : ∀ (m₁p m₁c m₁n : Fin M₁) (m₂p m₂c m₂n : Fin M₂) (y : Fin (n + d) → Fin (2 * K + 2)),
        (if dec y ≠ (m₁c, m₂c) then
          ((collisionMac K).power (n + d)).trans
            (fun t => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t,
                       shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)) y
        else 0) = 0 by
      simp [h]
    intro m₁p m₁c m₁n m₂p m₂c m₂n y
    split_ifs with hne
    · -- Since `dec y ≠ (m₁c, m₂c)`, `y` cannot equal the deterministic output sequence!
      have hy_ne : y ≠ fun t => collisionOut K
          (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
          (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t) := by
        intro heq; apply hne; rw [heq]; exact hzero m₁p m₁c m₁n m₂p m₂c m₂n
      have hex : ∃ t : Fin (n + d), y t ≠ collisionOut K
          (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
          (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t) := by
        by_contra hall; push_neg at hall; exact hy_ne (funext hall)
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [collisionMac, ht])
    · rfl

/-! ### Scheme B: Zero-Error Axis Codes `(log2 K, 0)` and `(0, log2 K)` -/

/-- Scheme B: for every `K ≥ 2`, `α ∈ (0, 1)`, and `0 ≤ R₁ < log2 K`,
    `(R₁, 0)` is operationally achievable on `W_K` with zero error. -/
theorem collisionMac_axis1_zeroError {K : ℕ} (hK : 2 ≤ K) {α R₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR₁0 : 0 ≤ R₁) (hR₁ : R₁ < log2 (K : ℝ)) :
    IsPartAsyncMacZeroErrorAchievable (collisionMac K) α R₁ 0 := by
  have hKpos : 0 < K := by omega
  have hgap : 0 < log2 (K : ℝ) - R₁ := sub_pos.mpr hR₁
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (log2 (K : ℝ) / (log2 (K : ℝ) - R₁)))
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  refine ⟨hR₁0, le_rfl, N, by omega, fun n hn => ?_⟩
  let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
  have hd : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hM₂_eq : M₂ = 1 := by simp [M₂]
  -- Show `M₁ ≤ K ^ (n - 1)`
  have hM₁_le : M₁ ≤ K ^ (n - 1) := by
    have h1_le : 1 ≤ K ^ (n - 1) := Nat.one_le_pow _ _ hKpos
    have hfl_le : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) ≤ K ^ (n - 1) := by
      have hn_gt : log2 (K : ℝ) / (log2 (K : ℝ) - R₁) < (n : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) (Nat.cast_le.mpr hn)
      have hmul : log2 (K : ℝ) < (n : ℝ) * (log2 (K : ℝ) - R₁) := (div_lt_iff₀ hgap).mp hn_gt
      have hexp : (n : ℝ) * R₁ ≤ ((n - 1 : ℕ) : ℝ) * log2 (K : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      have hrpow : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤ ((K ^ (n - 1) : ℕ) : ℝ) := by
        have hKcast : ((K ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * log2 (K : ℝ)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) (n - 1)]
          have h2log : (2 : ℝ) ^ (log2 (K : ℝ)) = (K : ℝ) := by
            unfold log2
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            rw [mul_div_cancel₀ _ hlog2, Real.exp_log (Nat.cast_pos.mpr hKpos)]
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2log]
        rw [hKcast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact Nat.floor_le_of_le hrpow
    exact max_le h1_le hfl_le
  obtain ⟨dEnc, dDec, hdInv⟩ := exists_digit_codec (K := K) (k := n - 1) (M := M₁) hKpos hM₁_pos hM₁_le
  -- Encoder 1: position 0 is idle `0`, positions `1..n-1` carry nonzero digits `1..K`
  let enc₁ : Fin M₁ → Fin n → Fin (K + 1) := fun m i =>
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else ⟨(dEnc m ⟨i.val - 1, by omega⟩).val + 1, by have := (dEnc m ⟨i.val - 1, by omega⟩).isLt; omega⟩
  -- Encoder 2: always idle `0`
  let enc₂ : Fin M₂ → Fin n → Fin (K + 1) := fun _ _ => ⟨0, by omega⟩
  -- Blind decoder: find first `t : Fin (n + d)` with `y t = 0`, read `n - 1` payload symbols after it!
  let dec : (Fin (n + d) → Fin (2 * K + 2)) → Fin M₁ × Fin M₂ := fun y =>
    let zeros := Finset.univ.filter (fun t : Fin (n + d) => (y t).val = 0)
    let d1hat := if h : zeros.Nonempty then (zeros.min' h).val else 0
    let digits : Fin (n - 1) → Fin K := fun i =>
      if h : d1hat + 1 + i.val < n + d then
        let v := (y ⟨d1hat + 1 + i.val, h⟩).val
        if hv : 1 ≤ v ∧ v ≤ K then ⟨v - 1, by omega⟩ else ⟨0, hKpos⟩
      else ⟨0, hKpos⟩
    (dDec digits, ⟨0, by omega⟩)
  refine ⟨enc₁, enc₂, dec, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have herr0 : asyncMacBlockError (collisionMac K) hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ = 0 := by
    apply asyncMacBlockError_collisionMac_zero hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    intro m₁p m₁c m₁n m₂p m₂c m₂n
    have hm2_eq : m₂c = ⟨0, by omega⟩ := by apply Fin.ext; have := m₂c.isLt; omega
    -- Show `y t = (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t).val`
    have hy_val : ∀ t : Fin (n + d),
        (collisionOut K (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
          (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)).val =
        (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t).val := fun t => by
      have hx2 : (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t).val = 0 := by
        unfold shiftedSym enc₂; split_ifs <;> rfl
      unfold collisionOut
      by_cases hx1 : (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t).val = 0
      · simp [hx1, hx2]
      · simp [hx1, hx2]
    -- Show `y t = 0 ↔ t.val = d₁ ∨ t.val = d₁ + n`
    have hy_zero_iff : ∀ t : Fin (n + d),
        (collisionOut K (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
          (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)).val = 0 ↔
          t.val = d₁ ∨ t.val = d₁ + n := fun t => by
      rw [hy_val t]
      unfold shiftedSym enc₁
      by_cases h1 : t.val < d₁
      · rw [dif_pos h1]
        have hnz : n - d₁ + t.val ≠ 0 := by omega
        simp [hnz]; omega
      · rw [dif_neg h1]
        by_cases h2 : t.val < d₁ + n
        · rw [dif_pos h2]
          by_cases h0 : t.val - d₁ = 0
          · simp [h0]; omega
          · simp [h0]; omega
        · rw [dif_neg h2]
          by_cases h0 : t.val - d₁ - n = 0
          · simp [h0]; omega
          · simp [h0]; omega
    -- Therefore `d1hat = d₁`
    let y : Fin (n + d) → Fin (2 * K + 2) := fun t =>
      collisionOut K (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ t)
        (shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ t)
    let zeros := Finset.univ.filter (fun t : Fin (n + d) => (y t).val = 0)
    have hd1_mem : (⟨d₁, by omega⟩ : Fin (n + d)) ∈ zeros := by
      simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hy_zero_iff ⟨d₁, by omega⟩).mpr (Or.inl rfl)
    have hzeros_ne : zeros.Nonempty := ⟨⟨d₁, by omega⟩, hd1_mem⟩
    have hmin_eq : zeros.min' hzeros_ne = ⟨d₁, by omega⟩ := by
      apply le_antisymm
      · exact Finset.min'_le zeros ⟨d₁, by omega⟩ hd1_mem
      · rw [Finset.le_min'_iff]
        intro t ht
        simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases (hy_zero_iff t).mp ht with h | h
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact Fin.mk_le_mk.mpr (by omega)
    -- Now verify the decoded digits equal `dEnc m₁c`
    apply Prod.ext
    · dsimp only [dec]
      change dDec _ = m₁c
      have hdigits : (fun i : Fin (n - 1) =>
          let d1hat := if h : zeros.Nonempty then (zeros.min' h).val else 0
          if h : d1hat + 1 + i.val < n + d then
            let v := (y ⟨d1hat + 1 + i.val, h⟩).val
            if hv : 1 ≤ v ∧ v ≤ K then ⟨v - 1, by omega⟩ else ⟨0, hKpos⟩
          else ⟨0, hKpos⟩) = dEnc m₁c := by
        funext i
        have hd1hat : (if h : zeros.Nonempty then (zeros.min' h).val else 0) = d₁ := by
          rw [dif_pos hzeros_ne, hmin_eq]
        dsimp only
        simp only [hd1hat]
        rw [dif_pos (by omega)]
        have hyt : (y ⟨d₁ + 1 + i.val, by omega⟩).val = (dEnc m₁c i).val + 1 := by
          dsimp only [y]; rw [hy_val]
          have hi := i.isLt
          unfold shiftedSym enc₁; dsimp only
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
          dsimp only; congr 3; apply Fin.ext; dsimp only; omega
        have hv : 1 ≤ (y ⟨d₁ + 1 + i.val, by omega⟩).val ∧ (y ⟨d₁ + 1 + i.val, by omega⟩).val ≤ K := by
          rw [hyt]; have := (dEnc m₁c i).isLt; omega
        rw [dif_pos hv]
        apply Fin.ext; dsimp only; rw [hyt]; omega
      rw [hdigits, hdInv m₁c]
    · exact hm2_eq.symm
  exact herr0

theorem collisionMac_axis1_achievable {K : ℕ} (hK : 2 ≤ K) {α R₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR₁0 : 0 ≤ R₁) (hR₁ : R₁ < log2 (K : ℝ)) :
    IsPartAsyncMacAchievable (collisionMac K) α R₁ 0 :=
  partAsyncMacAchievable_of_zeroError (collisionMac_axis1_zeroError hK hα0 hα1 hR₁0 hR₁)

/-- The second-axis zero-error code is the first-axis code with users and output labels swapped. -/
theorem collisionMac_axis2_zeroError {K : ℕ} (hK : 2 ≤ K) {α R₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR₂0 : 0 ≤ R₂) (hR₂ : R₂ < log2 (K : ℝ)) :
    IsPartAsyncMacZeroErrorAchievable (collisionMac K) α 0 R₂ := by
  -- Map `collisionMac_axis1_zeroError` via swapping users (and relabeling outputs `x ↔ K + x`)
  have h1 := collisionMac_axis1_zeroError hK hα0 hα1 hR₂0 hR₂
  obtain ⟨_, _, N, hN1, hN⟩ := h1
  refine ⟨le_rfl, hR₂0, N, hN1, fun n hn => ?_⟩
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hN n hn
  -- Swap output labels `1..K` ↔ `K+1..2K`
  let swapY : Fin (2 * K + 2) → Fin (2 * K + 2) := fun y =>
    if h0 : y.val = 0 then ⟨0, by omega⟩
    else if h1 : y.val ≤ K then ⟨K + y.val, by omega⟩
    else if h2 : y.val ≤ 2 * K then ⟨y.val - K, by omega⟩
    else ⟨2 * K + 1, by omega⟩
  have hswap_out : ∀ x₁ x₂ : Fin (K + 1),
      swapY (collisionOut K x₁ x₂) = collisionOut K x₂ x₁ := fun x₁ x₂ => by
    unfold swapY collisionOut
    by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0
    · simp [hx1, hx2]
    · simp [hx1, hx2, show K + x₂.val ≠ 0 by omega, show ¬ K + x₂.val ≤ K by omega,
        show K + x₂.val ≤ 2 * K by have := x₂.isLt; omega]
    · simp [hx1, hx2, show x₁.val ≤ K by have := x₁.isLt; omega]
    · simp [hx1, hx2, show 2 * K + 1 ≠ 0 by omega, show ¬ 2 * K + 1 ≤ K by omega,
        show ¬ 2 * K + 1 ≤ 2 * K by omega]
  have hswap_invol : ∀ y : Fin (2 * K + 2), swapY (swapY y) = y := fun y => by
    apply Fin.ext; unfold swapY
    by_cases h0 : y.val = 0
    · simp [h0]
    · by_cases h1 : y.val ≤ K
      · simp [h0, h1, show K + y.val ≠ 0 by omega, show ¬ K + y.val ≤ K by omega,
          show K + y.val ≤ 2 * K by omega]
      · by_cases h2 : y.val ≤ 2 * K
        · simp [h0, h1, h2, show y.val - K ≠ 0 by omega, show y.val - K ≤ K by omega]; omega
        · have hy : y.val = 2 * K + 1 := by have := y.isLt; omega
          simp [hy, show ¬ 2 * K + 1 = 0 by omega, show ¬ 2 * K + 1 ≤ K by omega, show ¬ 2 * K + 1 ≤ 2 * K by omega]
  let dec' : (Fin (n + min (Nat.floor (α * (n : ℝ))) (n - 1)) → Fin (2 * K + 2)) →
      Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) ×
      Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) :=
    fun y => (dec (fun t => swapY (y t))).swap
  refine ⟨enc₂, enc₁, dec', fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hz := herr d₂ d₁ hd₂ hd₁
  have heq : asyncMacBlockError (collisionMac K)
      (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n)) enc₂ enc₁ dec' d₁ d₂ hd₁ hd₂ =
      asyncMacBlockError (collisionMac K)
      (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n)) enc₁ enc₂ dec d₂ d₁ hd₂ hd₁ := by
    unfold asyncMacBlockError
    have hne1 : ¬ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 0 ∨
        Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) = 0) := by
      rintro (h | h) <;> (change max 1 _ = 0 at h; omega)
    have hne2 : ¬ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) = 0 ∨
        Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 0) := by
      rintro (h | h) <;> (change max 1 _ = 0 at h; omega)
    simp only [hne1, hne2, ↓reduceIte, Nat.mul_comm]
    congr 1
    let eY : (Fin (n + min (Nat.floor (α * (n : ℝ))) (n - 1)) → Fin (2 * K + 2)) ≃
        (Fin (n + min (Nat.floor (α * (n : ℝ))) (n - 1)) → Fin (2 * K + 2)) :=
      { toFun := fun y t => swapY (y t)
        invFun := fun y t => swapY (y t)
        left_inv := fun y => funext fun t => hswap_invol (y t)
        right_inv := fun y => funext fun t => hswap_invol (y t) }
    have hswap_sum : ∀ (f : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) →
        Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) →
        Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))) →
        Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) →
        Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) →
        Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) → ℝ),
        (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, f a1 a2 a3 b1 b2 b3) =
        (∑ b1, ∑ b2, ∑ b3, ∑ a1, ∑ a2, ∑ a3, f a1 a2 a3 b1 b2 b3) := by
      intro f
      have h1 : ∀ a1 a2, (∑ a3, ∑ b1, ∑ b2, ∑ b3, f a1 a2 a3 b1 b2 b3) =
          ∑ b1, ∑ b2, ∑ b3, ∑ a3, f a1 a2 a3 b1 b2 b3 := fun a1 a2 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ a1, (∑ a2, ∑ b1, ∑ b2, ∑ b3, ∑ a3, f a1 a2 a3 b1 b2 b3) =
          ∑ b1, ∑ b2, ∑ b3, ∑ a2, ∑ a3, f a1 a2 a3 b1 b2 b3 := fun a1 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap_sum]
    refine Finset.sum_congr rfl fun m₁p _ => Finset.sum_congr rfl fun m₁c _ =>
      Finset.sum_congr rfl fun m₁n _ => Finset.sum_congr rfl fun m₂p _ =>
      Finset.sum_congr rfl fun m₂c _ => Finset.sum_congr rfl fun m₂n _ => ?_
    rw [Fintype.sum_equiv eY _ _ (fun y => ?_)]
    dsimp only [eY, dec', DMC.power, collisionMac]
    have hiff : (dec (fun t => swapY (y t))).swap ≠ (m₂c, m₁c) ↔
        dec (fun t => swapY (y t)) ≠ (m₁c, m₂c) := by
      constructor <;> intro h heq <;> apply h
      · rw [heq]; rfl
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hd_lt : min (Nat.floor (α * (n : ℝ))) (n - 1) < n :=
      Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hprod : (∏ i, if y i = collisionOut K
          (shiftedSym hd_lt enc₂ m₂p m₂c m₂n d₁ hd₁ i) (shiftedSym hd_lt enc₁ m₁p m₁c m₁n d₂ hd₂ i)
        then (1 : ℝ) else 0) =
        (∏ i, if swapY (y i) = collisionOut K
          (shiftedSym hd_lt enc₁ m₁p m₁c m₁n d₂ hd₂ i) (shiftedSym hd_lt enc₂ m₂p m₂c m₂n d₁ hd₁ i)
        then (1 : ℝ) else 0) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      conv_rhs => rw [← hswap_out]
      have hbij : y i = collisionOut K
          (shiftedSym hd_lt enc₂ m₂p m₂c m₂n d₁ hd₁ i) (shiftedSym hd_lt enc₁ m₁p m₁c m₁n d₂ hd₂ i) ↔
          swapY (y i) = swapY (collisionOut K
          (shiftedSym hd_lt enc₂ m₂p m₂c m₂n d₁ hd₁ i) (shiftedSym hd_lt enc₁ m₁p m₁c m₁n d₂ hd₂ i)) := by
        constructor
        · intro h; rw [h]
        · intro h; have := congrArg swapY h; simpa [hswap_invol] using this
      exact if_congr hbij rfl rfl
    simp [hiff, hprod]
  exact heq.trans hz

/-- Corollary: `(log2 K, 0) ∈ C_α(W_K)` and `(0, log2 K) ∈ C_α(W_K)`. -/
theorem collisionMac_axes_mem {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (log2 (K : ℝ), 0) ∈ partAsyncMacCapacityRegion (collisionMac K) α ∧
    (0, log2 (K : ℝ)) ∈ partAsyncMacCapacityRegion (collisionMac K) α := by
  have hLpos : 0 < log2 (K : ℝ) := by
    unfold log2
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) (Real.log_pos (by norm_num))
  constructor
  · rw [partAsyncMacCapacityRegion, Metric.mem_closure_iff]
    intro δ hδ
    let R₁ := max 0 (log2 (K : ℝ) - δ / 2)
    refine ⟨(R₁, 0), collisionMac_axis1_achievable hK hα0 hα1 (le_max_left _ _) (max_lt hLpos (by linarith)), ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    dsimp only [R₁]
    rcases le_total 0 (log2 (K : ℝ) - δ / 2) with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h, sub_zero, abs_of_nonneg hLpos.le]; linarith
  · -- Symmetric by swapping users 1 and 2 in `collisionMac`
    rw [partAsyncMacCapacityRegion, Metric.mem_closure_iff]
    intro δ hδ
    let R₂ := max 0 (log2 (K : ℝ) - δ / 2)
    have hach2 : IsPartAsyncMacAchievable (collisionMac K) α 0 R₂ :=
      partAsyncMacAchievable_of_zeroError
        (collisionMac_axis2_zeroError hK hα0 hα1 (le_max_left _ _) (max_lt hLpos (by linarith)))
    refine ⟨(0, R₂), hach2, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    dsimp only [R₂]
    rcases le_total 0 (log2 (K : ℝ) - δ / 2) with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h, sub_zero, abs_of_nonneg hLpos.le]; linarith

/-! ### Scheme A: Zero-Error Periodic-Extension TDMA -/

set_option maxHeartbeats 800000 in
/-- Scheme A: for every `K ≥ 2`, `α ∈ (0, 1/2)`, `λ ∈ (α, 1 - α)`, and
    `0 ≤ R₁ < (λ - α) log2 K`, `0 ≤ R₂ < (1 - λ - α) log2 K`, `(R₁, R₂)` is achievable
    on `W_K` with zero error. -/
theorem collisionMac_tdma_zeroError {K : ℕ} (hK : 2 ≤ K) {α lam R₁ R₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hlam1 : α < lam) (hlam2 : lam < 1 - α)
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ < (lam - α) * log2 (K : ℝ)) (hR₂ : R₂ < (1 - lam - α) * log2 (K : ℝ)) :
    IsPartAsyncMacZeroErrorAchievable (collisionMac K) α R₁ R₂ := by
  have hKpos : 0 < K := by omega
  have hLpos : 0 < log2 (K : ℝ) := by
    unfold log2
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) (Real.log_pos (by norm_num))
  have hgap1 : 0 < (lam - α) * log2 (K : ℝ) - R₁ := sub_pos.mpr hR₁
  have hgap2 : 0 < (1 - lam - α) * log2 (K : ℝ) - R₂ := sub_pos.mpr hR₂
  let Nbound := max (max 4 (2 / (lam - α)))
    (max (2 / (1 - lam - α)) (max (2 * log2 (K : ℝ) / ((lam - α) * log2 (K : ℝ) - R₁))
      (2 * log2 (K : ℝ) / ((1 - lam - α) * log2 (K : ℝ) - R₂))))
  obtain ⟨N, hN⟩ := exists_nat_gt Nbound
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    exact_mod_cast this.le
  refine ⟨hR₁0, hR₂0, N, by omega, fun n hn => ?_⟩
  let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
  have hd_eq : d = Nat.floor (α * (n : ℝ)) := min_eq_left (by
    have hlt : α * (n : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have := (Nat.floor_lt (by positivity)).mpr hlt
    omega)
  have hd : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  let N₁ := Nat.floor (lam * (n : ℝ))
  let N₂ := n - N₁
  have hd_le_real : (d : ℝ) ≤ α * (n : ℝ) := by rw [hd_eq]; exact Nat.floor_le (by positivity)
  have hN₁_gt : lam * (n : ℝ) - 1 < (N₁ : ℝ) := by linarith [Nat.lt_floor_add_one (lam * (n : ℝ))]
  have hN₁_le : (N₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hn_gt1 : 2 / (lam - α) < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN) (Nat.cast_le.mpr hn)
  have hn_gt2 : 2 / (1 - lam - α) < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN) (Nat.cast_le.mpr hn)
  have hd_lt_N₁ : d < N₁ := by
    have h1 : 2 < (n : ℝ) * (lam - α) := (div_lt_iff₀ (sub_pos.mpr hlam1)).mp hn_gt1
    have h2 : (d : ℝ) < (N₁ : ℝ) := by linarith
    exact_mod_cast h2
  have hN₁_lt_n : N₁ < n := by
    have : (N₁ : ℝ) < (n : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    exact_mod_cast this
  have hd_lt_N₂ : d < N₂ := by
    have h1 : 2 < (n : ℝ) * (1 - lam - α) := (div_lt_iff₀ (by linarith)).mp hn_gt2
    have hN2_cast : (N₂ : ℝ) = (n : ℝ) - (N₁ : ℝ) := Nat.cast_sub (by omega)
    have h2 : (d : ℝ) < (N₂ : ℝ) := by linarith
    exact_mod_cast h2
  let k₁ := N₁ - d
  let k₂ := N₂ - d
  have hk₁ : 0 < k₁ := by omega
  have hk₂ : 0 < k₂ := by omega
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hM₂_pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  -- Show `M₁ ≤ K ^ k₁` and `M₂ ≤ K ^ k₂`
  have hpow_bound : ∀ (R : ℝ) (k : ℕ), 0 ≤ R → (n : ℝ) * R ≤ (k : ℝ) * log2 (K : ℝ) →
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ K ^ k := by
    intro R k hR hexp
    refine max_le (Nat.one_le_pow _ _ hKpos) (Nat.floor_le_of_le ?_)
    have hKcast : ((K ^ k : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) * log2 (K : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) k]
      have h2log : (2 : ℝ) ^ (log2 (K : ℝ)) = (K : ℝ) := by
        unfold log2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [mul_div_cancel₀ _ hlog2, Real.exp_log (Nat.cast_pos.mpr hKpos)]
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2log]
    rw [hKcast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hM₁_le : M₁ ≤ K ^ k₁ := by
    apply hpow_bound R₁ k₁ hR₁0
    have hn_gt : 2 * log2 (K : ℝ) / ((lam - α) * log2 (K : ℝ) - R₁) < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hN) (Nat.cast_le.mpr hn)
    have hmul : 2 * log2 (K : ℝ) < (n : ℝ) * ((lam - α) * log2 (K : ℝ) - R₁) := (div_lt_iff₀ hgap1).mp hn_gt
    have hk1_cast : (k₁ : ℝ) = (N₁ : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
    rw [hk1_cast]
    nlinarith
  have hM₂_le : M₂ ≤ K ^ k₂ := by
    apply hpow_bound R₂ k₂ hR₂0
    have hn_gt : 2 * log2 (K : ℝ) / ((1 - lam - α) * log2 (K : ℝ) - R₂) < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hN) (Nat.cast_le.mpr hn)
    have hmul : 2 * log2 (K : ℝ) < (n : ℝ) * ((1 - lam - α) * log2 (K : ℝ) - R₂) := (div_lt_iff₀ hgap2).mp hn_gt
    have hk2_cast : (k₂ : ℝ) = (n : ℝ) - (N₁ : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hk2_cast]
    nlinarith
  obtain ⟨dEnc₁, dDec₁, hdInv₁⟩ := exists_digit_codec (K := K) (k := k₁) (M := M₁) hKpos hM₁_pos hM₁_le
  obtain ⟨dEnc₂, dDec₂, hdInv₂⟩ := exists_digit_codec (K := K) (k := k₂) (M := M₂) hKpos hM₂_pos hM₂_le
  -- Periodic-extension encoders
  let enc₁ : Fin M₁ → Fin n → Fin (K + 1) := fun m i =>
    if i.val < N₁ then
      ⟨(dEnc₁ m ⟨i.val % k₁, Nat.mod_lt _ hk₁⟩).val + 1, by
        have := (dEnc₁ m ⟨i.val % k₁, Nat.mod_lt _ hk₁⟩).isLt; omega⟩
    else ⟨0, by omega⟩
  let enc₂ : Fin M₂ → Fin n → Fin (K + 1) := fun m i =>
    if i.val < N₁ then ⟨0, by omega⟩
    else
      ⟨(dEnc₂ m ⟨(i.val - N₁) % k₂, Nat.mod_lt _ hk₂⟩).val + 1, by
        have := (dEnc₂ m ⟨(i.val - N₁) % k₂, Nat.mod_lt _ hk₂⟩).isLt; omega⟩
  -- Blind decoder
  let dec : (Fin (n + d) → Fin (2 * K + 2)) → Fin M₁ × Fin M₂ := fun y =>
    let S₁ := Finset.univ.filter (fun t : Fin (n + d) =>
      (1 ≤ (y t).val ∧ (y t).val ≤ K) ∨ (y t).val = 2 * K + 1)
    let S₂ := Finset.univ.filter (fun t : Fin (n + d) =>
      N₁ ≤ t.val ∧ ((K + 1 ≤ (y t).val ∧ (y t).val ≤ 2 * K) ∨ (y t).val = 2 * K + 1))
    let d1hat := if h : S₁.Nonempty then (S₁.min' h).val else 0
    let d2hat := if h : S₂.Nonempty then (S₂.min' h).val - N₁ else 0
    let digits₁ : Fin k₁ → Fin K := fun r =>
      let cand := Finset.univ.filter (fun i : Fin N₁ =>
        i.val % k₁ = r.val ∧
        ∃ h : d1hat + i.val < n + d,
          1 ≤ (y ⟨d1hat + i.val, h⟩).val ∧ (y ⟨d1hat + i.val, h⟩).val ≤ K)
      if h : cand.Nonempty then
        let i := cand.min' h
        if hi : d1hat + i.val < n + d then
          let v := (y ⟨d1hat + i.val, hi⟩).val
          if hv : 1 ≤ v ∧ v ≤ K then ⟨v - 1, by omega⟩ else ⟨0, hKpos⟩
        else ⟨0, hKpos⟩
      else ⟨0, hKpos⟩
    let digits₂ : Fin k₂ → Fin K := fun r =>
      let cand := Finset.univ.filter (fun i : Fin N₂ =>
        i.val % k₂ = r.val ∧
        ∃ h : d2hat + N₁ + i.val < n + d,
          K + 1 ≤ (y ⟨d2hat + N₁ + i.val, h⟩).val ∧ (y ⟨d2hat + N₁ + i.val, h⟩).val ≤ 2 * K)
      if h : cand.Nonempty then
        let i := cand.min' h
        if hi : d2hat + N₁ + i.val < n + d then
          let v := (y ⟨d2hat + N₁ + i.val, hi⟩).val
          if hv : K + 1 ≤ v ∧ v ≤ 2 * K then ⟨v - K - 1, by omega⟩ else ⟨0, hKpos⟩
        else ⟨0, hKpos⟩
      else ⟨0, hKpos⟩
    (dDec₁ digits₁, dDec₂ digits₂)
  refine ⟨enc₁, enc₂, dec, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have herr0 : asyncMacBlockError (collisionMac K) hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ = 0 := by
    apply asyncMacBlockError_collisionMac_zero hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂
    intro m₁p m₁c m₁n m₂p m₂c m₂n
    let x₁ := shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁
    let x₂ := shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂
    let y : Fin (n + d) → Fin (2 * K + 2) := fun t => collisionOut K (x₁ t) (x₂ t)
    -- Characterize activity of `x₁ t` and `x₂ t`
    have hx1_act : ∀ t : Fin (n + d), (x₁ t).val ≠ 0 ↔ (d₁ ≤ t.val ∧ t.val < d₁ + N₁) ∨ d₁ + n ≤ t.val := by
      intro t; dsimp only [x₁]; unfold shiftedSym enc₁
      by_cases h1 : t.val < d₁
      · rw [dif_pos h1]
        have hge : ¬ (n - d₁ + t.val < N₁) := by omega
        simp [hge]; omega
      · rw [dif_neg h1]
        by_cases h2 : t.val < d₁ + n
        · rw [dif_pos h2]
          by_cases h3 : t.val - d₁ < N₁
          · simp [h3]; omega
          · simp [h3]; omega
        · rw [dif_neg h2]
          have hlt : t.val - d₁ - n < N₁ := by omega
          simp [hlt]; omega
    have hx2_act : ∀ t : Fin (n + d), (x₂ t).val ≠ 0 ↔ t.val < d₂ ∨ (d₂ + N₁ ≤ t.val ∧ t.val < d₂ + n) := by
      intro t; dsimp only [x₂]; unfold shiftedSym enc₂
      by_cases h1 : t.val < d₂
      · rw [dif_pos h1]
        have hge : ¬ (n - d₂ + t.val < N₁) := by omega
        simp [hge, h1]
      · rw [dif_neg h1]
        by_cases h2 : t.val < d₂ + n
        · rw [dif_pos h2]
          by_cases h3 : t.val - d₂ < N₁
          · simp [h3]; omega
          · simp [h3]; omega
        · rw [dif_neg h2]
          have hlt : t.val - d₂ - n < N₁ := by omega
          simp [hlt]; omega
    -- Output indicators match `x₁ ≠ 0` and `x₂ ≠ 0`
    have hy_s1 : ∀ t : Fin (n + d), ((1 ≤ (y t).val ∧ (y t).val ≤ K) ∨ (y t).val = 2 * K + 1) ↔ (x₁ t).val ≠ 0 := by
      intro t; dsimp only [y]; unfold collisionOut
      by_cases h1 : (x₁ t).val = 0 <;> by_cases h2 : (x₂ t).val = 0 <;>
        simp [h1, h2] <;> have := (x₁ t).isLt <;> have := (x₂ t).isLt <;> omega
    have hy_s2 : ∀ t : Fin (n + d), ((K + 1 ≤ (y t).val ∧ (y t).val ≤ 2 * K) ∨ (y t).val = 2 * K + 1) ↔ (x₂ t).val ≠ 0 := by
      intro t; dsimp only [y]; unfold collisionOut
      by_cases h1 : (x₁ t).val = 0 <;> by_cases h2 : (x₂ t).val = 0 <;>
        simp [h1, h2] <;> have := (x₁ t).isLt <;> have := (x₂ t).isLt <;> omega
    -- Recover `d1hat = d₁` and `d2hat = d₂`
    let S₁ := Finset.univ.filter (fun t : Fin (n + d) =>
      (1 ≤ (y t).val ∧ (y t).val ≤ K) ∨ (y t).val = 2 * K + 1)
    let S₂ := Finset.univ.filter (fun t : Fin (n + d) =>
      N₁ ≤ t.val ∧ ((K + 1 ≤ (y t).val ∧ (y t).val ≤ 2 * K) ∨ (y t).val = 2 * K + 1))
    have hd1_mem : (⟨d₁, by omega⟩ : Fin (n + d)) ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hy_s1, hx1_act]; omega
    have hS1_ne : S₁.Nonempty := ⟨⟨d₁, by omega⟩, hd1_mem⟩
    have hS1_min : S₁.min' hS1_ne = ⟨d₁, by omega⟩ := by
      apply le_antisymm (Finset.min'_le _ _ hd1_mem)
      refine Finset.le_min' _ _ _ fun t ht => ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hy_s1, hx1_act] at ht
      exact Fin.mk_le_mk.mpr (by omega)
    have hd2_mem : (⟨d₂ + N₁, by omega⟩ : Fin (n + d)) ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, hy_s2, hx2_act]; omega
    have hS2_ne : S₂.Nonempty := ⟨⟨d₂ + N₁, by omega⟩, hd2_mem⟩
    have hS2_min : S₂.min' hS2_ne = ⟨d₂ + N₁, by omega⟩ := by
      apply le_antisymm (Finset.min'_le _ _ hd2_mem)
      refine Finset.le_min' _ _ _ fun t ht => ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, hy_s2, hx2_act] at ht
      exact Fin.mk_le_mk.mpr (by omega)
    have hd1hat : (if h : S₁.Nonempty then (S₁.min' h).val else 0) = d₁ := by
      rw [dif_pos hS1_ne, hS1_min]
    have hd2hat : (if h : S₂.Nonempty then (S₂.min' h).val - N₁ else 0) = d₂ := by
      rw [dif_pos hS2_ne, hS2_min]; dsimp only; omega
    -- Recover every digit of `m₁c` and `m₂c`!
    -- Helper: any interval `[a, a + k)` of length `k > 0` contains a representative of every `r : Fin k` mod `k`!
    have hexists_mod : ∀ {a k : ℕ} (hk : 0 < k) (r : Fin k), ∃ j : ℕ, a ≤ j ∧ j < a + k ∧ j % k = r.val := by
      intro a k hk r
      let off := (r.val + k - a % k) % k
      refine ⟨a + off, by omega, by have := Nat.mod_lt (r.val + k - a % k) hk; omega, ?_⟩
      have h1 : (a + off) % k = (a % k + (r.val + k - a % k) % k) % k := by
        dsimp only [off]; rw [Nat.add_mod, Nat.mod_mod]
      have h2 : (a % k + (r.val + k - a % k) % k) % k = (a % k + (r.val + k - a % k)) % k := by
        rw [Nat.add_mod_mod]
      rw [h1, h2, show a % k + (r.val + k - a % k) = r.val + k by
        have := Nat.mod_lt a hk; omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    apply Prod.ext
    · dsimp only [dec]; change dDec₁ _ = m₁c
      have hdig1 : (fun r : Fin k₁ =>
          let d1hat := if h : S₁.Nonempty then (S₁.min' h).val else 0
          let cand := Finset.univ.filter (fun i : Fin N₁ =>
            i.val % k₁ = r.val ∧
            ∃ h : d1hat + i.val < n + d,
              1 ≤ (y ⟨d1hat + i.val, h⟩).val ∧ (y ⟨d1hat + i.val, h⟩).val ≤ K)
          if h : cand.Nonempty then
            let i := cand.min' h
            if hi : d1hat + i.val < n + d then
              let v := (y ⟨d1hat + i.val, hi⟩).val
              if hv : 1 ≤ v ∧ v ≤ K then ⟨v - 1, by omega⟩ else ⟨0, hKpos⟩
            else ⟨0, hKpos⟩
          else ⟨0, hKpos⟩) = dEnc₁ m₁c := by
        funext r; dsimp only; simp only [hd1hat]
        -- Construct an uncollided `i₀ : Fin N₁` with `i₀.val % k₁ = r.val`
        have hcand_ne : (Finset.univ.filter (fun i : Fin N₁ =>
            i.val % k₁ = r.val ∧
            ∃ h : d₁ + i.val < n + d,
              1 ≤ (y ⟨d₁ + i.val, h⟩).val ∧ (y ⟨d₁ + i.val, h⟩).val ≤ K)).Nonempty := by
          let start := if d₁ ≤ d₂ then d₂ - d₁ else 0
          obtain ⟨j, hj1, hj2, hjmod⟩ := hexists_mod (a := start) hk₁ r
          have hj_lt : j < N₁ := by dsimp [start] at hj2; split_ifs at hj2 <;> omega
          have ht_lt : d₁ + j < n + d := by omega
          have hx2_0 : (x₂ ⟨d₁ + j, ht_lt⟩).val = 0 := by
            by_contra hne
            have hact := (hx2_act ⟨d₁ + j, ht_lt⟩).mp hne
            dsimp only at hact
            dsimp [start] at hj1 hj2; split_ifs at hj1 hj2 <;> omega
          have hx1_val : (x₁ ⟨d₁ + j, ht_lt⟩).val = (dEnc₁ m₁c r).val + 1 := by
            dsimp only [x₁]; unfold shiftedSym enc₁
            dsimp only
            rw [dif_neg (by omega), dif_pos (by omega), if_pos (by omega)]
            dsimp only; congr 3; apply Fin.ext; dsimp only; rw [show d₁ + j - d₁ = j by omega, hjmod]
          have hy_eq : (y ⟨d₁ + j, ht_lt⟩).val = (dEnc₁ m₁c r).val + 1 := by
            dsimp only [y]; unfold collisionOut
            rw [if_neg (by omega), if_pos hx2_0]; exact hx1_val
          refine ⟨⟨j, hj_lt⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hjmod, ht_lt, by rw [hy_eq]; have := (dEnc₁ m₁c r).isLt; omega⟩
        rw [dif_pos hcand_ne]
        set i := (Finset.univ.filter _).min' hcand_ne
        have hi_mem := Finset.min'_mem _ hcand_ne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        obtain ⟨himod, hilt, hv1, hv2⟩ := hi_mem
        rw [dif_pos hilt, dif_pos ⟨hv1, hv2⟩]
        -- Since `1 ≤ y (d₁ + i) ≤ K`, `x₂ (d₁ + i) = 0` and `y (d₁ + i) = x₁ (d₁ + i) = dEnc₁ m₁c r + 1`!
        have hx2_0 : (x₂ ⟨d₁ + i.val, hilt⟩).val = 0 := by
          by_contra hne
          generalize ht : (⟨d₁ + i.val, hilt⟩ : Fin (n + d)) = t at hv1 hv2 hne
          change 1 ≤ (collisionOut K (x₁ t) (x₂ t)).val at hv1
          change (collisionOut K (x₁ t) (x₂ t)).val ≤ K at hv2
          unfold collisionOut at hv1 hv2
          by_cases hx1 : (x₁ t).val = 0
          · rw [if_neg (by omega), if_neg hne, if_pos hx1] at hv1 hv2; dsimp only at hv1 hv2; omega
          · rw [if_neg (by omega), if_neg hne, if_neg hx1] at hv1 hv2; dsimp only at hv1 hv2; omega
        have hy_eq : (y ⟨d₁ + i.val, hilt⟩).val = (dEnc₁ m₁c r).val + 1 := by
          have hx1_val : (x₁ ⟨d₁ + i.val, hilt⟩).val = (dEnc₁ m₁c r).val + 1 := by
            dsimp only [x₁]; unfold shiftedSym enc₁; dsimp only
            rw [dif_neg (by omega), dif_pos (by omega), if_pos (by omega)]
            dsimp only; congr 3; apply Fin.ext; dsimp only; rw [show d₁ + i.val - d₁ = i.val by omega, himod]
          dsimp only [y]; unfold collisionOut
          rw [if_neg (by omega), if_pos hx2_0]; exact hx1_val
        apply Fin.ext; dsimp only; rw [hy_eq]; omega
      rw [hdig1, hdInv₁ m₁c]
    · dsimp only [dec]; change dDec₂ _ = m₂c
      have hdig2 : (fun r : Fin k₂ =>
          let d2hat := if h : S₂.Nonempty then (S₂.min' h).val - N₁ else 0
          let cand := Finset.univ.filter (fun i : Fin N₂ =>
            i.val % k₂ = r.val ∧
            ∃ h : d2hat + N₁ + i.val < n + d,
              K + 1 ≤ (y ⟨d2hat + N₁ + i.val, h⟩).val ∧ (y ⟨d2hat + N₁ + i.val, h⟩).val ≤ 2 * K)
          if h : cand.Nonempty then
            let i := cand.min' h
            if hi : d2hat + N₁ + i.val < n + d then
              let v := (y ⟨d2hat + N₁ + i.val, hi⟩).val
              if hv : K + 1 ≤ v ∧ v ≤ 2 * K then ⟨v - K - 1, by omega⟩ else ⟨0, hKpos⟩
            else ⟨0, hKpos⟩
          else ⟨0, hKpos⟩) = dEnc₂ m₂c := by
        funext r; dsimp only; simp only [hd2hat]
        have hcand_ne : (Finset.univ.filter (fun i : Fin N₂ =>
            i.val % k₂ = r.val ∧
            ∃ h : d₂ + N₁ + i.val < n + d,
              K + 1 ≤ (y ⟨d₂ + N₁ + i.val, h⟩).val ∧ (y ⟨d₂ + N₁ + i.val, h⟩).val ≤ 2 * K)).Nonempty := by
          let start := if d₂ ≤ d₁ then d₁ - d₂ else 0
          obtain ⟨j, hj1, hj2, hjmod⟩ := hexists_mod (a := start) hk₂ r
          have hj_lt : j < N₂ := by dsimp [start] at hj2; split_ifs at hj2 <;> omega
          have ht_lt : d₂ + N₁ + j < n + d := by omega
          have hx1_0 : (x₁ ⟨d₂ + N₁ + j, ht_lt⟩).val = 0 := by
            by_contra hne
            have hact := (hx1_act ⟨d₂ + N₁ + j, ht_lt⟩).mp hne
            dsimp only at hact; dsimp [start] at hj1 hj2; split_ifs at hj1 hj2 <;> omega
          have hx2_val : (x₂ ⟨d₂ + N₁ + j, ht_lt⟩).val = (dEnc₂ m₂c r).val + 1 := by
            dsimp only [x₂]; unfold shiftedSym enc₂; dsimp only
            rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega)]
            dsimp only; congr 3; apply Fin.ext; dsimp only; rw [show d₂ + N₁ + j - d₂ - N₁ = j by omega, hjmod]
          have hy_eq : (y ⟨d₂ + N₁ + j, ht_lt⟩).val = K + ((dEnc₂ m₂c r).val + 1) := by
            dsimp only [y]; unfold collisionOut
            rw [if_neg (by omega), if_neg (by omega), if_pos hx1_0]; dsimp only; omega
          refine ⟨⟨j, hj_lt⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hjmod, ht_lt, by rw [hy_eq]; have := (dEnc₂ m₂c r).isLt; omega⟩
        rw [dif_pos hcand_ne]
        set i := (Finset.univ.filter _).min' hcand_ne
        have hi_mem := Finset.min'_mem _ hcand_ne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        obtain ⟨himod, hilt, hv1, hv2⟩ := hi_mem
        rw [dif_pos hilt, dif_pos ⟨hv1, hv2⟩]
        have hx1_0 : (x₁ ⟨d₂ + N₁ + i.val, hilt⟩).val = 0 := by
          by_contra hne
          generalize ht : (⟨d₂ + N₁ + i.val, hilt⟩ : Fin (n + d)) = t at hv1 hv2 hne
          change K + 1 ≤ (collisionOut K (x₁ t) (x₂ t)).val at hv1
          change (collisionOut K (x₁ t) (x₂ t)).val ≤ 2 * K at hv2
          unfold collisionOut at hv1 hv2
          have := (x₁ t).isLt
          by_cases hx2 : (x₂ t).val = 0
          · rw [if_neg (by omega), if_pos hx2] at hv1 hv2; dsimp only at hv1 hv2; omega
          · rw [if_neg (by omega), if_neg hx2, if_neg hne] at hv1 hv2; dsimp only at hv1 hv2; omega
        have hy_eq : (y ⟨d₂ + N₁ + i.val, hilt⟩).val = K + ((dEnc₂ m₂c r).val + 1) := by
          have hx2_val : (x₂ ⟨d₂ + N₁ + i.val, hilt⟩).val = (dEnc₂ m₂c r).val + 1 := by
            dsimp only [x₂]; unfold shiftedSym enc₂; dsimp only
            rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega)]
            dsimp only; congr 3; apply Fin.ext; dsimp only; rw [show d₂ + N₁ + i.val - d₂ - N₁ = i.val by omega, himod]
          dsimp only [y]; unfold collisionOut
          rw [if_neg (by omega), if_neg (by omega), if_pos hx1_0]; dsimp only; omega
        apply Fin.ext; dsimp only; rw [hy_eq]; omega
      rw [hdig2, hdInv₂ m₂c]
  exact herr0

theorem collisionMac_tdma_achievable {K : ℕ} (hK : 2 ≤ K) {α lam R₁ R₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hlam1 : α < lam) (hlam2 : lam < 1 - α)
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ < (lam - α) * log2 (K : ℝ)) (hR₂ : R₂ < (1 - lam - α) * log2 (K : ℝ)) :
    IsPartAsyncMacAchievable (collisionMac K) α R₁ R₂ :=
  partAsyncMacAchievable_of_zeroError
    (collisionMac_tdma_zeroError hK hα0 hα1 hlam1 hlam2 hR₁0 hR₂0 hR₁ hR₂)

/-- Corollary: `((λ - α) log2 K, (1 - λ - α) log2 K) ∈ C_α(W_K)`. -/
theorem collisionMac_tdma_mem {K : ℕ} (hK : 2 ≤ K) {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hlam1 : α < lam) (hlam2 : lam < 1 - α) :
    ((lam - α) * log2 (K : ℝ), (1 - lam - α) * log2 (K : ℝ)) ∈
      partAsyncMacCapacityRegion (collisionMac K) α := by
  have hLpos : 0 < log2 (K : ℝ) := by
    unfold log2
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) (Real.log_pos (by norm_num))
  rw [partAsyncMacCapacityRegion, Metric.mem_closure_iff]
  intro δ hδ
  let R₁ := max 0 ((lam - α) * log2 (K : ℝ) - δ / 2)
  let R₂ := max 0 ((1 - lam - α) * log2 (K : ℝ) - δ / 2)
  refine ⟨(R₁, R₂), collisionMac_tdma_achievable hK hα0 hα1 hlam1 hlam2 (le_max_left _ _)
    (le_max_left _ _) (max_lt (mul_pos (sub_pos.mpr hlam1) hLpos) (by linarith))
    (max_lt (mul_pos (by linarith) hLpos) (by linarith)), ?_⟩
  rw [Prod.dist_eq]
  have hd1 : dist R₁ ((lam - α) * log2 (K : ℝ)) ≤ δ / 2 := by
    rw [Real.dist_eq]; dsimp only [R₁]
    rcases le_total 0 ((lam - α) * log2 (K : ℝ) - δ / 2) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h, abs_of_nonpos (by nlinarith)]; linarith
  have hd2 : dist R₂ ((1 - lam - α) * log2 (K : ℝ)) ≤ δ / 2 := by
    rw [Real.dist_eq]; dsimp only [R₂]
    rcases le_total 0 ((1 - lam - α) * log2 (K : ℝ) - δ / 2) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h, abs_of_nonpos (by nlinarith)]; linarith
  exact lt_of_le_of_lt (max_le
    (show dist _ (R₁, R₂).1 ≤ δ / 2 from (dist_comm _ _).trans_le hd1)
    (show dist _ (R₁, R₂).2 ≤ δ / 2 from (dist_comm _ _).trans_le hd2)) (by linarith)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
