import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Channel

/-!
# Coin-Coupling Block Joining and Existence of `C_TD` (Lemma 3)

This module proves **Lemma 3 (Coin-coupling block joining)** (`lem:joining`):
1. Single-block entropy & mismatch coupling (`|H(Ỹ^k) - H(Q_ν)| ≤ 3` and `|d̃ - d_ν| ≤ 2`).
2. Multi-block concatenation lower bound (`I(X^{(1)},...,X^{(m)}; Ỹ^N) ≥ ∑_j (F(ν_j) - 5)`).
3. Block functional upper bound (`F(ν) ≤ k C_TD + 5`) and existence of the capacity limit
   `C_n(s₀) → C_TD` for both `s₀ ∈ {0, 1}`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Truncated Geometric Waiting Time `firstZero` -/

/-- Index of the first `false` coin in `c : Fin k → Bool`, or `k` if all coins are `true`. -/
def firstZeroNat {k : ℕ} (c : Fin k → Bool) : ℕ → ℕ
  | 0 => k
  | m + 1 =>
    let prev := firstZeroNat c m
    if h : m < k then
      if c ⟨m, h⟩ = false then min prev m else prev
    else prev

/-- Cleaner recursive definition of first `false` coin from index `i` onward. -/
def firstZeroFrom {k : ℕ} (c : Fin k → Bool) : ℕ → ℕ
  | i =>
    if h : i < k then
      if c ⟨i, h⟩ = false then i else firstZeroFrom c (i + 1)
    else k
termination_by i => k - i

lemma firstZeroFrom_le {k : ℕ} (c : Fin k → Bool) (i : ℕ) :
    firstZeroFrom c i ≤ k := by
  unfold firstZeroFrom; dsimp only
  split_ifs with h1 h2
  · exact Nat.le_of_lt h1
  · exact firstZeroFrom_le c (i + 1)
  · exact le_rfl
termination_by k - i

def firstZero {k : ℕ} (c : Fin k → Bool) : Fin (k + 1) :=
  ⟨firstZeroFrom c 0, Nat.lt_succ_of_le (firstZeroFrom_le c 0)⟩

lemma firstZeroFrom_ge {k : ℕ} (c : Fin k → Bool) (i : ℕ) (hi : i ≤ k) :
    i ≤ firstZeroFrom c i := by
  unfold firstZeroFrom; dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_trans (Nat.le_succ i) (firstZeroFrom_ge c (i + 1) h1)
  · exact hi
termination_by k - i

lemma firstZeroFrom_eq_iff {k : ℕ} (c : Fin k → Bool) (i t : ℕ) (hi : i ≤ t) (ht : t < k) :
    firstZeroFrom c i = t ↔ (∀ j : Fin k, i ≤ j.1 → j.1 < t → c j = true) ∧ c ⟨t, ht⟩ = false := by
  unfold firstZeroFrom
  have hik : i < k := Nat.lt_of_le_of_lt hi ht
  rw [dif_pos hik]
  by_cases hci : c ⟨i, hik⟩ = false
  · rw [if_pos hci]
    constructor
    · intro heq
      subst heq
      exact ⟨fun j hj1 hj2 => by omega, hci⟩
    · rintro ⟨hall, hct⟩
      by_contra hne
      have hlt : i < t := Nat.lt_of_le_of_ne hi hne
      have htrue := hall ⟨i, hik⟩ le_rfl hlt
      rw [hci] at htrue
      cases htrue
  · rw [if_neg hci]
    have hci_true : c ⟨i, hik⟩ = true := by cases h : c ⟨i, hik⟩ <;> simp_all
    by_cases hit : i = t
    · subst hit
      constructor
      · intro heq
        have hge := firstZeroFrom_ge c (i + 1) hik
        omega
      · rintro ⟨_, hct⟩
        exact absurd hct hci
    · have hi1 : i + 1 ≤ t := by omega
      rw [firstZeroFrom_eq_iff c (i + 1) t hi1 ht]
      constructor
      · rintro ⟨hall, hct⟩
        refine ⟨fun j hj1 hj2 => ?_, hct⟩
        by_cases hji : j.1 = i
        · have : j = ⟨i, hik⟩ := Fin.ext hji
          rw [this]; exact hci_true
        · exact hall j (by omega) hj2
      · rintro ⟨hall, hct⟩
        exact ⟨fun j hj1 hj2 => hall j (by omega) hj2, hct⟩
termination_by k - i

lemma firstZeroFrom_eq_k_iff {k : ℕ} (c : Fin k → Bool) (i : ℕ) (hi : i ≤ k) :
    firstZeroFrom c i = k ↔ ∀ j : Fin k, i ≤ j.1 → c j = true := by
  unfold firstZeroFrom
  by_cases hik : i < k
  · rw [dif_pos hik]
    by_cases hci : c ⟨i, hik⟩ = false
    · rw [if_pos hci]
      constructor
      · intro h; omega
      · intro hall; have := hall ⟨i, hik⟩ le_rfl; rw [hci] at this; cases this
    · rw [if_neg hci]
      have hci_true : c ⟨i, hik⟩ = true := by cases h : c ⟨i, hik⟩ <;> simp_all
      rw [firstZeroFrom_eq_k_iff c (i + 1) hik]
      constructor
      · intro hall j hj
        by_cases hji : j.1 = i
        · have : j = ⟨i, hik⟩ := Fin.ext hji
          rw [this]; exact hci_true
        · exact hall j (by omega)
      · intro hall j hj; exact hall j (by omega)
  · rw [dif_neg hik]
    constructor
    · intro _ j hj; omega
    · intro _; rfl
termination_by k - i

lemma firstZero_pmf {k : ℕ} (t : Fin (k + 1)) :
    ((coinDist k).map firstZero).pmf t =
      if t.1 < k then (1 / 2 : ℝ) ^ (t.1 + 1) else (1 / 2 : ℝ) ^ k := by
  classical
  unfold ProbDist.map
  simp only [coinDist_pmf]
  by_cases ht : t.1 < k
  · rw [if_pos ht]
    have hiff : ∀ c : Fin k → Bool,
        firstZero c = t ↔ (∀ j : Fin k, j.1 < t.1 → c j = true) ∧ c ⟨t.1, ht⟩ = false := by
      intro c
      constructor
      · intro h
        have h1 : firstZeroFrom c 0 = t.1 := congrArg Fin.val h
        have ⟨ha, hb⟩ := (firstZeroFrom_eq_iff c 0 t.1 (Nat.zero_le _) ht).mp h1
        exact ⟨fun j hj => ha j (Nat.zero_le _) hj, hb⟩
      · rintro ⟨ha, hb⟩
        exact Fin.ext ((firstZeroFrom_eq_iff c 0 t.1 (Nat.zero_le _) ht).mpr
          ⟨fun j _ hj => ha j hj, hb⟩)
    let S := Finset.univ.filter (fun c : Fin k → Bool =>
      (∀ j : Fin k, j.1 < t.1 → c j = true) ∧ c ⟨t.1, ht⟩ = false)
    have hsum : (∑ c : Fin k → Bool, if firstZero c = t then (1 / 2 : ℝ) ^ k else 0) =
        (S.card : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun c : Fin k → Bool => firstZero c = t) = S := by
        ext c; simp [S, hiff]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hcard : S.card = 2 ^ (k - (t.1 + 1)) := by
      let e : { c : Fin k → Bool // (∀ j : Fin k, j.1 < t.1 → c j = true) ∧ c ⟨t.1, ht⟩ = false } ≃
          (Fin (k - (t.1 + 1)) → Bool) :=
        { toFun := fun c j => c.1 ⟨t.1 + 1 + j.1, by omega⟩
          invFun := fun g =>
            ⟨fun i => if h1 : i.1 < t.1 then true else if h2 : i.1 = t.1 then false else g ⟨i.1 - (t.1 + 1), by omega⟩,
             ⟨fun j hj => by simp [hj], by simp⟩⟩
          left_inv := fun ⟨c, ⟨ha, hb⟩⟩ => by
            ext i
            by_cases h1 : i.1 < t.1
            · simp [h1, ha i h1]
            · by_cases h2 : i.1 = t.1
              · have hi : i = ⟨t.1, ht⟩ := Fin.ext h2
                simp [h1, h2, hi, hb]
              · simp only [h1, h2, ↓reduceDIte]
                congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun g => by
            funext j
            have h1 : ¬ (t.1 + 1 + j.1 < t.1) := by omega
            have h2 : ¬ (t.1 + 1 + j.1 = t.1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
      have h1 : S.card = Fintype.card { c : Fin k → Bool //
          (∀ j : Fin k, j.1 < t.1 → c j = true) ∧ c ⟨t.1, ht⟩ = false } := (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - (t.1 + 1)) * (1 / 2 : ℝ) ^ (t.1 + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [if_neg ht]
    have htk : t.1 = k := by omega
    have hiff : ∀ c : Fin k → Bool, firstZero c = t ↔ c = (fun _ => true) := by
      intro c
      constructor
      · intro h
        have h1 : firstZeroFrom c 0 = k := (congrArg Fin.val h).trans htk
        have hall := (firstZeroFrom_eq_k_iff c 0 (Nat.zero_le _)).mp h1
        funext j; exact hall j (Nat.zero_le _)
      · intro hc
        subst hc
        apply Fin.ext
        rw [htk]
        exact (firstZeroFrom_eq_k_iff (fun _ => true) 0 (Nat.zero_le _)).mpr (fun _ _ => rfl)
    rw [Finset.sum_eq_single (fun _ => true)]
    · rw [if_pos ((hiff _).mpr rfl)]
    · intro c _ hne
      rw [if_neg (fun h => hne ((hiff c).mp h))]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Key geometric sum identity: `∑_{t < k} (t + 1) 2^{-(t+1)} + k 2^{-k} = 2 - 2 * 2^{-k}`. -/
lemma geom_trunc_sum (k : ℕ) :
    (∑ t ∈ Finset.range k, ((t + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1)) +
      (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [pow_succ]
    linarith

lemma shannonEntropy_firstZero_le_two (k : ℕ) :
    shannonEntropy ((coinDist k).map firstZero) ≤ 2 := by
  unfold shannonEntropy
  rw [Fin.sum_univ_castSucc]
  simp_rw [firstZero_pmf]
  have hcast : ∀ i : Fin k,
      negPLogP (if i.castSucc.1 < k then (1 / 2 : ℝ) ^ (i.castSucc.1 + 1) else (1 / 2 : ℝ) ^ k) =
        ((i.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (i.1 + 1) := by
    intro i
    simp only [Fin.val_castSucc, i.2, ↓reduceIte]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i.1 + 1) := by positivity
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hpos), Real.log_pow, one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2]
  have hlast :
      negPLogP (if (Fin.last k).1 < k then (1 / 2 : ℝ) ^ ((Fin.last k).1 + 1) else (1 / 2 : ℝ) ^ k) =
        (k : ℝ) * (1 / 2 : ℝ) ^ k := by
    simp only [Fin.val_last, lt_irrefl, ↓reduceIte]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hpos), Real.log_pow, one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2]
  simp_rw [hcast, hlast]
  rw [Fin.sum_univ_eq_sum_range (fun t => ((t + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1))]
  rw [geom_trunc_sum]
  have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith

/-! ### 2. Coin-Coupling Trajectory Identities -/

/-- Under identical inputs and coins, two runs from initial balls `s₁, s₂` satisfy:
- for `t ≤ firstZero c`: `stateAt s₁ x c t = s₁` and `stateAt s₂ x c t = s₂`;
- for `t > firstZero c`: `stateAt s₁ x c t = stateAt s₂ x c t`. -/
lemma stateAt_coupling_le {k : ℕ} (s : Bool) (x c : Fin k → Bool) (t : Fin (k + 1))
    (ht : t.1 ≤ (firstZero c).1) :
    stateAt s x c t = s := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi_lt : i.1 < (firstZero c).1 := by simp [Fin.val_succ] at ht; omega
    have hprev := ih (Nat.le_of_lt hi_lt)
    rw [stateAt_succ, hprev]
    -- Since `i.1 < (firstZero c).1`, coin `c i` must be `true`
    have hci : c i = true := by
      by_cases hf : (firstZero c).1 < k
      · have ⟨ha, _⟩ := (firstZeroFrom_eq_iff c 0 (firstZero c).1 (Nat.zero_le _) hf).mp rfl
        exact ha i (Nat.zero_le _) hi_lt
      · have hfk : firstZeroFrom c 0 = k := by
          have hle := firstZeroFrom_le c 0
          change (firstZero c).1 = k; omega
        exact (firstZeroFrom_eq_k_iff c 0 (Nat.zero_le _)).mp hfk i (Nat.zero_le _)
    rw [hci, trapdoorStep_true]

lemma stateAt_coupling_gt {k : ℕ} (s₁ s₂ : Bool) (x c : Fin k → Bool) (t : Fin (k + 1))
    (ht : (firstZero c).1 < t.1) :
    stateAt s₁ x c t = stateAt s₂ x c t := by
  induction t using Fin.induction with
  | zero => simp at ht
  | succ i ih =>
    by_cases hgt : (firstZero c).1 < i.1
    · rw [stateAt_succ, stateAt_succ, ih hgt]
    · have heq : i.1 = (firstZero c).1 := by simp [Fin.val_succ] at ht; omega
      -- At `i = firstZero c`, `c i = false`, so both transition to `x i`!
      have hci : c i = false := by
        have hf : (firstZero c).1 < k := by rw [← heq]; exact i.2
        have ⟨_, hb⟩ := (firstZeroFrom_eq_iff c 0 (firstZero c).1 (Nat.zero_le _) hf).mp rfl
        have hi_eq : i = ⟨(firstZero c).1, hf⟩ := Fin.ext heq
        rw [hi_eq]; exact hb
      rw [stateAt_succ, stateAt_succ, hci, trapdoorStep_false, trapdoorStep_false]

/-- Under identical inputs and coins, `trapdoorOut s₁ x c` and `trapdoorOut s₂ x c`
agree at every `t ≠ firstZero c`, and at `t = firstZero c` (when `s₁ ≠ s₂`) they are complements! -/
lemma trapdoorOut_coupling {k : ℕ} (s₁ s₂ : Bool) (x c : Fin k → Bool) (t : Fin k) :
    trapdoorOut s₁ x c t =
      if s₁ ≠ s₂ ∧ t.1 = (firstZero c).1 then !(trapdoorOut s₂ x c t)
      else trapdoorOut s₂ x c t := by
  by_cases hss : s₁ = s₂
  · subst hss; simp
  · by_cases ht : t.1 = (firstZero c).1
    · rw [if_pos ⟨hss, ht⟩]
      have hci : c t = false := by
        have hf : (firstZero c).1 < k := by rw [← ht]; exact t.2
        have ⟨_, hb⟩ := (firstZeroFrom_eq_iff c 0 (firstZero c).1 (Nat.zero_le _) hf).mp rfl
        have ht_eq : t = ⟨(firstZero c).1, hf⟩ := Fin.ext ht
        rw [ht_eq]; exact hb
      have hs1 := stateAt_coupling_le s₁ x c t.castSucc (by simp [ht])
      have hs2 := stateAt_coupling_le s₂ x c t.castSucc (by simp [ht])
      unfold trapdoorOut
      rw [hs1, hs2, hci, trapdoorStep_false, trapdoorStep_false]
      cases s₁ <;> cases s₂ <;> simp_all
    · rw [if_neg (fun h => ht h.2)]
      by_cases hlt : t.1 < (firstZero c).1
      · have hci : c t = true := by
          by_cases hf : (firstZero c).1 < k
          · have ⟨ha, _⟩ := (firstZeroFrom_eq_iff c 0 (firstZero c).1 (Nat.zero_le _) hf).mp rfl
            exact ha t (Nat.zero_le _) hlt
          · have hfk : firstZeroFrom c 0 = k := by
              have hle := firstZeroFrom_le c 0
              change (firstZero c).1 = k; omega
            exact (firstZeroFrom_eq_k_iff c 0 (Nat.zero_le _)).mp hfk t (Nat.zero_le _)
        unfold trapdoorOut
        rw [hci, trapdoorStep_true, trapdoorStep_true]
      · have hgt : (firstZero c).1 < t.1 := by omega
        have hst := stateAt_coupling_gt s₁ s₂ x c t.castSucc hgt
        unfold trapdoorOut
        rw [hst]

/-! ### 3. Block Functional `F(ν)` and Single-Block Coupling (Lemma 3, Part 1) -/

/-- Output marginal `Q_ν` of a block law `ν` on `(B, X^k)`. -/
noncomputable def Q_nu {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool))) :
    ProbDist (Fin k → Bool) :=
  (channelJointDistB ν).snd

/-- Expected mismatch sum `d_ν = ∑_t Pr_ν(S_{t-1} ≠ X_t)`. -/
noncomputable def d_nu {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool))) : ℝ :=
  ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
    ∑ t : Fin k, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|

/-- Block mutual information functional `F(ν) = H(Q_ν) - d_ν`. -/
noncomputable def F_block {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool))) : ℝ :=
  shannonEntropy (Q_nu ν) - d_nu ν

/-- **Lemma 3 (single-block entropy coupling):** `|H(Ỹ^k) - H(Q_ν)| ≤ 3`. -/
theorem lemma_joining_single_entropy {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool))) (s : Bool) :
    |shannonEntropy (channelJointDist s ν.snd).snd - shannonEntropy (Q_nu ν)| ≤ 3 := by
  -- Couple `(B, X^k, C^k) ~ ν × coinDist k`
  let P := ν.prod (coinDist k)
  let Y_of : (Bool × (Fin k → Bool)) × (Fin k → Bool) → (Fin k → Bool) :=
    fun bxc => trapdoorOut bxc.1.1 bxc.1.2 bxc.2
  let Yt_of : (Bool × (Fin k → Bool)) × (Fin k → Bool) → (Fin k → Bool) :=
    fun bxc => trapdoorOut s bxc.1.2 bxc.2
  let diff_of : (Bool × (Fin k → Bool)) × (Fin k → Bool) → Bool :=
    fun bxc => bxc.1.1 != s
  let T_of : (Bool × (Fin k → Bool)) × (Fin k → Bool) → Fin (k + 1) :=
    fun bxc => firstZero bxc.2
  let flipAt : (Fin k → Bool) × Bool × Fin (k + 1) → (Fin k → Bool) :=
    fun ⟨y, d, t⟩ i => if d = true ∧ i.1 = t.1 then !(y i) else y i
  have hY_eq : P.map Y_of = Q_nu ν := by
    classical
    apply probDist_ext; intro y
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bxc _ => ?_
    rw [Finset.sum_eq_single bxc.1]
    · simp [Y_of, P]
    · intro bx _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hYt_eq : P.map Yt_of = (channelJointDist s ν.snd).snd := by
    classical
    apply probDist_ext; intro y
    unfold P channelJointDist ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    trans (∑ c : Fin k → Bool, if trapdoorOut s x c = y then (∑ b : Bool, ν.pmf (b, x)) * (coinDist k).pmf c else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      split_ifs with h
      · simp [Yt_of, h]
      · simp [Yt_of, h]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hrecon1 : Y_of = flipAt ∘ (fun bxc => (Yt_of bxc, diff_of bxc, T_of bxc)) := by
    funext ⟨⟨b, x⟩, c⟩ i
    simp only [Function.comp_apply, Y_of, Yt_of, diff_of, T_of, flipAt]
    rw [trapdoorOut_coupling b s x c i]
    cases b <;> cases s <;> simp
  have hrecon2 : Yt_of = flipAt ∘ (fun bxc => (Y_of bxc, diff_of bxc, T_of bxc)) := by
    funext ⟨⟨b, x⟩, c⟩ i
    simp only [Function.comp_apply, Y_of, Yt_of, diff_of, T_of, flipAt]
    rw [trapdoorOut_coupling s b x c i]
    cases b <;> cases s <;> simp
  have hbound : ∀ (f g : (Bool × (Fin k → Bool)) × (Fin k → Bool) → (Fin k → Bool)),
      f = flipAt ∘ (fun bxc => (g bxc, diff_of bxc, T_of bxc)) →
      shannonEntropy (P.map f) ≤ shannonEntropy (P.map g) + 3 := by
    intro f g hfg
    have h1 : shannonEntropy (P.map f) ≤
        shannonEntropy (P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))) := by
      rw [hfg, ← map_comp_eq]
      exact shannonEntropy_map_le flipAt _
    have h2 : shannonEntropy (P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))) ≤
        shannonEntropy ((P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))).fst) +
        shannonEntropy ((P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))).snd) :=
      shannonEntropy_subadd _
    have hfst : (P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))).fst = P.map g := by
      classical
      apply probDist_ext; intro y
      unfold ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bxc _ => ?_
      rw [Finset.sum_eq_single (diff_of bxc, T_of bxc)]
      · simp
      · intro p _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd : (P.map (fun bxc => (g bxc, (diff_of bxc, T_of bxc)))).snd =
        P.map (fun bxc => (diff_of bxc, T_of bxc)) := by
      classical
      apply probDist_ext; intro dt
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bxc _ => ?_
      rw [Finset.sum_eq_single (g bxc)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : shannonEntropy (P.map (fun bxc => (diff_of bxc, T_of bxc))) ≤
        shannonEntropy ((P.map (fun bxc => (diff_of bxc, T_of bxc))).fst) +
        shannonEntropy ((P.map (fun bxc => (diff_of bxc, T_of bxc))).snd) :=
      shannonEntropy_subadd _
    have hd_le : shannonEntropy ((P.map (fun bxc => (diff_of bxc, T_of bxc))).fst) ≤ 1 := by
      have hcard := shannonEntropy_le_log2_card ((P.map (fun bxc => (diff_of bxc, T_of bxc))).fst)
      have hlog : log2 (Fintype.card Bool : ℝ) = 1 := by
        simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
        exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
      linarith
    have hT_eq : (P.map (fun bxc => (diff_of bxc, T_of bxc))).snd = (coinDist k).map firstZero := by
      classical
      apply probDist_ext; intro t
      unfold P ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      have hinner : ∀ bx c,
          (∑ d : Bool, if (diff_of (bx, c), T_of (bx, c)) = (d, t) then ν.pmf bx * (coinDist k).pmf c else 0) =
          if firstZero c = t then ν.pmf bx * (coinDist k).pmf c else 0 := by
        intro bx c
        rw [Finset.sum_eq_single (diff_of (bx, c))]
        · simp [T_of]
        · intro d _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2' : ∑ bx : Bool × (Fin k → Bool), ∑ c : Fin k → Bool,
          (if firstZero c = t then ν.pmf bx * (coinDist k).pmf c else 0) =
          ∑ c : Fin k → Bool, if firstZero c = t then (coinDist k).pmf c else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : firstZero c = t
        · simp [hc, ← Finset.sum_mul, ν.sum_one]
        · simp [hc]
      convert (Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => hinner bx c).trans h2'
    have hT_le : shannonEntropy ((P.map (fun bxc => (diff_of bxc, T_of bxc))).snd) ≤ 2 := by
      rw [hT_eq]; exact shannonEntropy_firstZero_le_two k
    rw [hfst, hsnd] at h2
    linarith
  have hA := hbound Y_of Yt_of hrecon1
  have hB := hbound Yt_of Y_of hrecon2
  rw [hY_eq, hYt_eq] at hA hB
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 3 (single-block mismatch coupling):** `|d̃ - d_ν| ≤ 2`. -/
theorem lemma_joining_single_mismatch {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool))) (s : Bool) :
    |(∑ x : Fin k → Bool, ν.snd.pmf x *
        ∑ t : Fin k, |boolToReal (x t) - belief s x t.castSucc|) - d_nu ν| ≤ 2 := by
  -- Express both mismatch sums as expectations over `(bx, c) ~ ν × coinDist k`
  have hL : (∑ x : Fin k → Bool, ν.snd.pmf x *
      ∑ t : Fin k, |boolToReal (x t) - belief s x t.castSucc|) =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
        ∑ c : Fin k → Bool, (coinDist k).pmf c *
          ∑ t : Fin k, (if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0) := by
    unfold ProbDist.snd
    simp_rw [Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp_rw [← mismatch_prob_eq_abs_sub_belief]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hR : d_nu ν =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
        ∑ c : Fin k → Bool, (coinDist k).pmf c *
          ∑ t : Fin k, (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0) := by
    unfold d_nu
    refine Finset.sum_congr rfl fun bx _ => ?_
    congr 1
    simp_rw [← mismatch_prob_eq_abs_sub_belief]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [hL, hR, ← Finset.sum_sub_distrib]
  -- Pointwise bound: for any `bx, c`, the difference in mismatch counts is at most `min (firstZero c + 1) k`
  have hpt : ∀ (bx : Bool × (Fin k → Bool)) (c : Fin k → Bool),
      |(∑ t : Fin k, (if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0)) -
       (∑ t : Fin k, (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0))| ≤
      ((min ((firstZero c).1 + 1) k : ℕ) : ℝ) := by
    intro bx c
    rw [← Finset.sum_sub_distrib]
    calc |∑ t : Fin k, ((if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0) -
            (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0))|
        ≤ ∑ t : Fin k, |(if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0) -
            (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin k, (if t.1 ≤ (firstZero c).1 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : t.1 ≤ (firstZero c).1
          · rw [if_pos ht]
            split_ifs <;> norm_num
          · rw [if_neg ht]
            have hgt : (firstZero c).1 < t.1 := by omega
            have hst := stateAt_coupling_gt s bx.1 bx.2 c t.castSucc hgt
            rw [hst, sub_self, abs_zero]
      _ = ((min ((firstZero c).1 + 1) k : ℕ) : ℝ) := by
          rw [Finset.sum_boole]
          congr 1
          have hcard : (Finset.univ.filter (fun t : Fin k => t.1 ≤ (firstZero c).1)).card =
              min ((firstZero c).1 + 1) k := by
            let e : { t : Fin k // t.1 ≤ (firstZero c).1 } ≃ Fin (min ((firstZero c).1 + 1) k) :=
              { toFun := fun t => ⟨t.1.1, by omega⟩
                invFun := fun i => ⟨⟨i.1, by omega⟩, by dsimp only; omega⟩
                left_inv := fun ⟨⟨t, _⟩, _⟩ => rfl
                right_inv := fun ⟨i, _⟩ => rfl }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
          exact hcard
  have hE_T : (∑ c : Fin k → Bool, (coinDist k).pmf c * ((min ((firstZero c).1 + 1) k : ℕ) : ℝ)) ≤ 2 := by
    -- Push forward along `firstZero`
    have hpush : (∑ c : Fin k → Bool, (coinDist k).pmf c * ((min ((firstZero c).1 + 1) k : ℕ) : ℝ)) =
        ∑ t : Fin (k + 1), ((coinDist k).map firstZero).pmf t * ((min (t.1 + 1) k : ℕ) : ℝ) := by
      classical
      unfold ProbDist.map; dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (firstZero c)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpush, Fin.sum_univ_castSucc]
    simp_rw [firstZero_pmf]
    have h1 : ∀ i : Fin k,
        (if i.castSucc.1 < k then (1 / 2 : ℝ) ^ (i.castSucc.1 + 1) else (1 / 2 : ℝ) ^ k) *
          ((min (i.castSucc.1 + 1) k : ℕ) : ℝ) =
        ((i.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (i.1 + 1) := by
      intro i
      simp only [Fin.val_castSucc, i.2, ↓reduceIte, Nat.min_eq_left (Nat.succ_le_of_lt i.2)]
      ring
    have h2 : (if (Fin.last k).1 < k then (1 / 2 : ℝ) ^ ((Fin.last k).1 + 1) else (1 / 2 : ℝ) ^ k) *
        ((min ((Fin.last k).1 + 1) k : ℕ) : ℝ) =
        (k : ℝ) * (1 / 2 : ℝ) ^ k := by
      simp only [Fin.val_last, lt_irrefl, ↓reduceIte, Nat.min_eq_right (Nat.le_succ k)]
      ring
    simp_rw [h1, h2]
    rw [Fin.sum_univ_eq_sum_range (fun t => ((t + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1))]
    rw [geom_trunc_sum]
    have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
    linarith
  calc |∑ bx : Bool × (Fin k → Bool),
        (ν.pmf bx * (∑ c : Fin k → Bool, (coinDist k).pmf c *
          ∑ t : Fin k, (if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0)) -
         ν.pmf bx * (∑ c : Fin k → Bool, (coinDist k).pmf c *
          ∑ t : Fin k, (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0)))|
      ≤ ∑ bx : Bool × (Fin k → Bool),
        ν.pmf bx * (∑ c : Fin k → Bool, (coinDist k).pmf c *
          |(∑ t : Fin k, (if stateAt s bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0)) -
           (∑ t : Fin k, (if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (1 : ℝ) else 0))|) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun bx _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (ν.nonneg bx)]
        refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg bx)
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ((coinDist k).nonneg c)]
    _ ≤ ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * 2 := by
        refine Finset.sum_le_sum fun bx _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg bx)
        calc _ ≤ ∑ c : Fin k → Bool, (coinDist k).pmf c * ((min ((firstZero c).1 + 1) k : ℕ) : ℝ) :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul_of_nonneg_left (hpt bx c) ((coinDist k).nonneg c)
          _ ≤ 2 := hE_T
    _ = 2 := by rw [← Finset.sum_mul, ν.sum_one, one_mul]

/-! ### 4. Two-Block Concatenation, Multi-Block Joining, and Existence of `C_TD` -/

/-- Concatenate two binary vectors `x₁ : Fin n₁ → Bool` and `x₂ : Fin n₂ → Bool`. -/
def vecAppend {n₁ n₂ : ℕ} (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool) : Fin (n₁ + n₂) → Bool :=
  fun i => if h : i.1 < n₁ then x₁ ⟨i.1, h⟩ else x₂ ⟨i.1 - n₁, by omega⟩

/-- Independent concatenation of two input laws `P₁` and `P₂`. -/
noncomputable def concatDist {n₁ n₂ : ℕ} (P₁ : ProbDist (Fin n₁ → Bool))
    (P₂ : ProbDist (Fin n₂ → Bool)) : ProbDist (Fin (n₁ + n₂) → Bool) :=
  (P₁.prod P₂).map (fun p => vecAppend p.1 p.2)

set_option maxHeartbeats 1600000 in
/-- Two-block concatenation lower bound:
`I(X^{(1)}, X^{(2)}; Ỹ^{n₁+n₂}) ≥ I(X^{(1)}; Ỹ^{(1)}) + (F(ν₂) - 5)`. -/
theorem lemma_joining_two_blocks {n₁ n₂ : ℕ} (s₀ : Bool)
    (P₁ : ProbDist (Fin n₁ → Bool)) (ν₂ : ProbDist (Bool × (Fin n₂ → Bool))) :
    mutualInfo (channelJointDist s₀ (concatDist P₁ ν₂.snd)) ≥
      mutualInfo (channelJointDist s₀ P₁) + (F_block ν₂ - 5) := by
  classical
  -- Split `(X^{n₁+n₂}, Y^{n₁+n₂})` into prefix `(X₁, Y₁)`, intermediate state `S₁`, and suffix `(X₂, Y₂)`
  let P_all : ProbDist (((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool))) :=
    (P₁.prod (coinDist n₁)).prod (ν₂.snd.prod (coinDist n₂))
  let out1 : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) → Fin n₁ → Bool :=
    fun xc1 => trapdoorOut s₀ xc1.1 xc1.2
  let st1 : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) → Bool :=
    fun xc1 => stateAt s₀ xc1.1 xc1.2 (Fin.last n₁)
  let out2 : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool)) → Fin n₂ → Bool :=
    fun p => trapdoorOut (st1 p.1) p.2.1 p.2.2
  -- Key bijection between `Fin (n₁ + n₂) → Bool` and `(Fin n₁ → Bool) × (Fin n₂ → Bool)`
  let eSplit : (Fin (n₁ + n₂) → Bool) ≃ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) :=
    { toFun := fun v => (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨n₁ + j.1, by omega⟩)
      invFun := fun p => vecAppend p.1 p.2
      left_inv := fun v => by
        funext i; unfold vecAppend
        by_cases h : i.1 < n₁
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨v1, v2⟩ => by
        apply Prod.ext
        · funext i; simp [vecAppend, i.2]
        · funext j; have h : ¬ (n₁ + j.1 < n₁) := by omega
          simp only [vecAppend, h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  -- Show `trapdoorOut s₀ (vecAppend x1 x2) (vecAppend c1 c2) = vecAppend (out1 (x1, c1)) (out2 ((x1, c1), (x2, c2)))`
  have hst_pre : ∀ (x1 c1 : Fin n₁ → Bool) (x2 c2 : Fin n₂ → Bool) (t : Fin (n₁ + 1)),
      stateAt s₀ (vecAppend x1 x2) (vecAppend c1 c2) ⟨t.1, by omega⟩ = stateAt s₀ x1 c1 t := by
    intro x1 c1 x2 c2 t
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h1 : (⟨i.succ.1, by omega⟩ : Fin (n₁ + n₂ + 1)) = (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).succ := rfl
      rw [h1, stateAt_succ, stateAt_succ]
      have hcast : (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
      rw [hcast, ih]
      simp [vecAppend, i.2]
  have hst_suf : ∀ (x1 c1 : Fin n₁ → Bool) (x2 c2 : Fin n₂ → Bool) (t : Fin (n₂ + 1)),
      stateAt s₀ (vecAppend x1 x2) (vecAppend c1 c2) ⟨n₁ + t.1, by omega⟩ =
        stateAt (st1 (x1, c1)) x2 c2 t := by
    intro x1 c1 x2 c2 t
    induction t using Fin.induction with
    | zero => simpa [st1] using hst_pre x1 c1 x2 c2 (Fin.last n₁)
    | succ i ih =>
      have h1 : (⟨n₁ + i.succ.1, by omega⟩ : Fin (n₁ + n₂ + 1)) = (⟨n₁ + i.1, by omega⟩ : Fin (n₁ + n₂)).succ := by
        ext; simp [Fin.val_succ, Nat.add_assoc]
      rw [h1, stateAt_succ, stateAt_succ]
      have hcast : (⟨n₁ + i.1, by omega⟩ : Fin (n₁ + n₂)).castSucc = ⟨n₁ + i.castSucc.1, by omega⟩ := rfl
      rw [hcast, ih]
      have hnot : ¬ (n₁ + i.1 < n₁) := by omega
      simp [vecAppend, hnot]
  have hout_app : ∀ x1 c1 x2 c2,
      trapdoorOut s₀ (vecAppend x1 x2) (vecAppend c1 c2) =
        vecAppend (out1 (x1, c1)) (out2 ((x1, c1), (x2, c2))) := by
    intro x1 c1 x2 c2
    funext i
    unfold trapdoorOut
    by_cases h : i.1 < n₁
    · have hcast : i.castSucc = ⟨(⟨i.1, h⟩ : Fin n₁).castSucc.1, by omega⟩ := rfl
      rw [hcast, hst_pre]
      simp [vecAppend, out1, trapdoorOut, h]
    · have hcast : i.castSucc = ⟨n₁ + (⟨i.1 - n₁, by omega⟩ : Fin n₂).castSucc.1, by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_castSucc]; omega
      rw [hcast, hst_suf]
      simp [vecAppend, out2, trapdoorOut, h]
  -- Output joint distribution `(Y₁, Y₂)` under `P_all` equals `(channelJointDist s₀ (concatDist P₁ ν₂.snd)).snd.map eSplit`
  have hY_dist : (channelJointDist s₀ (concatDist P₁ ν₂.snd)).snd.map eSplit =
      P_all.map (fun p => (out1 p.1, out2 p)) := by
    apply probDist_ext; rintro ⟨y1, y2⟩
    unfold channelJointDist concatDist ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    trans (∑ xc : (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool),
        if trapdoorOut s₀ xc.1 xc.2 = vecAppend y1 y2 then
          P₁.pmf (eSplit xc.1).1 * ν₂.snd.pmf (eSplit xc.1).2 * (coinDist (n₁ + n₂)).pmf xc.2
        else 0)
    · rw [Finset.sum_eq_single (vecAppend y1 y2)]
      · have h_e : eSplit (vecAppend y1 y2) = (y1, y2) := eSplit.right_inv (y1, y2)
        rw [if_pos h_e, Finset.sum_comm]
        refine Finset.sum_congr rfl fun xc _ => ?_
        rw [Finset.sum_eq_single xc.1]
        · have h_x : (∑ p : (Fin n₁ → Bool) × (Fin n₂ → Bool),
              if vecAppend p.1 p.2 = xc.1 then P₁.pmf p.1 * ν₂.snd.pmf p.2 else 0) =
              P₁.pmf (eSplit xc.1).1 * ν₂.snd.pmf (eSplit xc.1).2 := by
            rw [Finset.sum_eq_single (eSplit xc.1)]
            · have hl : vecAppend (eSplit xc.1).1 (eSplit xc.1).2 = xc.1 := eSplit.left_inv xc.1
              simp [hl]
            · intro p _ hne
              have hne' : vecAppend p.1 p.2 ≠ xc.1 := fun h =>
                hne ((eSplit.right_inv p).symm.trans (congrArg eSplit h))
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          by_cases hy : trapdoorOut s₀ xc.1 xc.2 = vecAppend y1 y2
          · simp only [hy, ↓reduceIte]
            congr 1
            rw [← h_x]
            refine Finset.sum_congr rfl fun p _ => by
              by_cases hp : vecAppend p.1 p.2 = xc.1 <;> simp [hp, ProbDist.snd]
          · simp [hy]
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne
        have hne' : eSplit y ≠ (y1, y2) := fun h =>
          hne ((eSplit.left_inv y).symm.trans (congrArg eSplit.symm h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · let e4 : ((Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool)) ≃
          (((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool))) :=
        { toFun := fun ⟨x, c⟩ => (((eSplit x).1, (eSplit c).1), ((eSplit x).2, (eSplit c).2))
          invFun := fun ⟨⟨x1, c1⟩, ⟨x2, c2⟩⟩ => (vecAppend x1 x2, vecAppend c1 c2)
          left_inv := fun ⟨x, c⟩ => Prod.ext (eSplit.left_inv x) (eSplit.left_inv c)
          right_inv := fun ⟨⟨x1, c1⟩, ⟨x2, c2⟩⟩ => by
            dsimp only
            have hx : eSplit (vecAppend x1 x2) = (x1, x2) := eSplit.right_inv (x1, x2)
            have hc : eSplit (vecAppend c1 c2) = (c1, c2) := eSplit.right_inv (c1, c2)
            rw [hx, hc] }
      rw [← Fintype.sum_equiv e4.symm _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun ⟨⟨x1, c1⟩, ⟨x2, c2⟩⟩ _ => ?_
      have he4 : e4.symm ((x1, c1), (x2, c2)) = (vecAppend x1 x2, vecAppend c1 c2) := rfl
      have hx : eSplit (vecAppend x1 x2) = (x1, x2) := eSplit.right_inv (x1, x2)
      rw [he4]
      simp only [P_all, ProbDist.prod]
      rw [hx, hout_app]
      have hcoin : (coinDist (n₁ + n₂)).pmf (vecAppend c1 c2) =
          (coinDist n₁).pmf c1 * (coinDist n₂).pmf c2 := by
        simp [coinDist_pmf, pow_add]
      rw [hcoin]
      have hiff : vecAppend (out1 (x1, c1)) (out2 ((x1, c1), (x2, c2))) = vecAppend y1 y2 ↔
          (out1 (x1, c1), out2 ((x1, c1), (x2, c2))) = (y1, y2) := by
        constructor
        · intro h
          exact eSplit.symm.injective h
        · intro h
          exact congrArg₂ vecAppend (congrArg Prod.fst h) (congrArg Prod.snd h)
      by_cases h : (out1 (x1, c1), out2 ((x1, c1), (x2, c2))) = (y1, y2)
      · rw [if_pos (hiff.mpr h), if_pos h]; ring
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  -- Step 1: Lower bound `H(Y₁, Y₂) ≥ H(Y₁) + H(Y₂ | S₁) ≥ H(Y₁) + H(Q_ν₂) - 3`
  have hHY : shannonEntropy (channelJointDist s₀ (concatDist P₁ ν₂.snd)).snd ≥
      shannonEntropy (channelJointDist s₀ P₁).snd + (shannonEntropy (Q_nu ν₂) - 3) := by
    rw [← shannonEntropy_map_equiv eSplit, hY_dist]
    -- Apply chain rule `H(Y₁, Y₂) = H(Y₁) + H(Y₂ | Y₁)` and conditioning reduces entropy `H(Y₂ | Y₁) ≥ H(Y₂ | Y₁, S₁) = H(Y₂ | S₁)`
    let P_Y1Y2S1 : ProbDist ((Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool) :=
      P_all.map (fun p => (out1 p.1, out2 p, st1 p.1))
    -- Note `Y₁ — S₁ — Y₂` is a Markov chain! So `H(Y₁, Y₂, S₁) = H(Y₁, S₁) + H(Y₂, S₁) - H(S₁)`
    have hMI_zero : condMutualInfo P_Y1Y2S1 = 0 := by
      rw [condMutualInfo_eq_zero_iff]
      apply probDist_ext
      rintro ⟨y1, y2, s1⟩
      -- Explicit factorization: `P(y1, y2, s1) * P(s1) = P(y1, s1) * P(y2, s1)`
      -- because `(x2, c2)` is independent of `(x1, c1)` and `out2` depends on `(x1, c1)` only through `s1 = st1 (x1, c1)`!
      let p1 := fun y s => ∑ xc1 : (Fin n₁ → Bool) × (Fin n₁ → Bool),
        if out1 xc1 = y ∧ st1 xc1 = s then (P₁.prod (coinDist n₁)).pmf xc1 else 0
      let q2 := fun s y => (channelJointDist s ν₂.snd).snd.pmf y
      have h3 : ∀ y1' y2' s1', P_Y1Y2S1.pmf (y1', y2', s1') = p1 y1' s1' * q2 s1' y2' := by
        intro y1' y2' s1'
        unfold P_Y1Y2S1 P_all ProbDist.map ProbDist.prod
        dsimp only
        rw [Fintype.sum_prod_type]
        simp_rw [p1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xc1 _ => ?_
        by_cases h1 : out1 xc1 = y1' ∧ st1 xc1 = s1'
        · rw [if_pos h1]
          have hq2 : q2 s1' y2' = ∑ xc2 : (Fin n₂ → Bool) × (Fin n₂ → Bool),
              if trapdoorOut s1' xc2.1 xc2.2 = y2' then (ν₂.snd.prod (coinDist n₂)).pmf xc2 else 0 := by
            unfold q2 channelJointDist ProbDist.snd ProbDist.map ProbDist.prod
            dsimp only
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xc2 _ => ?_
            rw [Finset.sum_eq_single xc2.1]
            · simp
            · intro x' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hq2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xc2 _ => ?_
          simp only [out2, h1.1, h1.2, ProbDist.prod]
          by_cases hy : trapdoorOut s1' xc2.1 xc2.2 = y2' <;> simp [hy]
        · rw [if_neg h1, zero_mul]
          apply Finset.sum_eq_zero; intro xc2 _
          have hne : (out1 xc1, out2 (xc1, xc2), st1 xc1) ≠ (y1', y2', s1') := by
            intro heq; apply h1
            exact ⟨congrArg Prod.fst heq, congrArg (fun t => t.2.2) heq⟩
          simp [hne]
      have h13 : (P_Y1Y2S1.map (fun t => (t.1, t.2.2))).pmf (y1, s1) = p1 y1 s1 := by
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        have hsum_y2 : ∑ y2' : Fin n₂ → Bool, q2 s1 y2' = 1 := (channelJointDist s1 ν₂.snd).snd.sum_one
        have hterm : ∀ y1' y2' s1',
            (if (y1', s1') = (y1, s1) then P_Y1Y2S1.pmf (y1', y2', s1') else 0) =
            if y1' = y1 ∧ s1' = s1 then p1 y1 s1 * q2 s1 y2' else 0 := by
          intro y1' y2' s1'
          by_cases h : y1' = y1 ∧ s1' = s1
          · obtain ⟨rfl, rfl⟩ := h; simp [h3]
          · simp [h, Prod.mk.injEq]
        trans (∑ y1' : Fin n₁ → Bool, ∑ y2' : Fin n₂ → Bool, ∑ s1' : Bool,
            if y1' = y1 ∧ s1' = s1 then p1 y1 s1 * q2 s1 y2' else 0)
        · refine Finset.sum_congr rfl fun y1' _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y2' _ => Finset.sum_congr rfl fun s1' _ => ?_
          convert hterm y1' y2' s1'
        · rw [Finset.sum_eq_single y1]
          · rw [Finset.sum_comm, Finset.sum_eq_single s1]
            · simp [← Finset.mul_sum, hsum_y2]
            · intro s1' _ hne; apply Finset.sum_eq_zero; intro y2' _; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y1' _ hne; apply Finset.sum_eq_zero; intro y2' _; apply Finset.sum_eq_zero; intro s1' _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hS_pmf : (P_Y1Y2S1.map (fun t => t.2.2)).pmf s1 = ∑ y1' : Fin n₁ → Bool, p1 y1' s1 := by
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y1' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s1]
        · simp only [↓reduceIte, h3, ← Finset.mul_sum]
          unfold q2
          rw [(channelJointDist s1 ν₂.snd).snd.sum_one, mul_one]
        · intro s1' _ hne; apply Finset.sum_eq_zero; intro y2' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h23 : (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2))).pmf (y2, s1) =
          (P_Y1Y2S1.map (fun t => t.2.2)).pmf s1 * q2 s1 y2 := by
        rw [hS_pmf, Finset.sum_mul]
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y1' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y2]
        · rw [Finset.sum_eq_single s1]
          · simp only [↓reduceIte, h3]
          · intro s1' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y2' _ hne; apply Finset.sum_eq_zero; intro s1' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold condIndepDist; dsimp only
      rw [h3, h13, h23]
      by_cases hz : (P_Y1Y2S1.map (fun t => t.2.2)).pmf s1 = 0
      · rw [if_pos hz]
        have hp0 : p1 y1 s1 = 0 := by
          have hnn : ∀ y1' : Fin n₁ → Bool, 0 ≤ p1 y1' s1 := fun y1' =>
            Finset.sum_nonneg fun xc1 _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl
          have hsum0 : ∑ y1' : Fin n₁ → Bool, p1 y1' s1 = 0 := by rw [← hS_pmf, hz]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y1' _ => hnn y1')).mp hsum0 y1 (Finset.mem_univ _)
        rw [hp0, zero_mul]
      · rw [if_neg hz]
        field_simp [hz]
    -- From `H(Y₁, Y₂) ≥ H(Y₁, Y₂, S₁) - H(S₁ | Y₁, Y₂)`? Even simpler:
    -- `H(Y₁, Y₂) = H(Y₁) + H(Y₂ | Y₁) ≥ H(Y₁) + H(Y₂ | Y₁, S₁) = H(Y₁) + H(Y₂ | S₁)`!
    -- Wait: `H(Y₁, Y₂) - H(Y₁) ≥ H(Y₁, Y₂, S₁) - H(Y₁, S₁)` is `I(Y₂; S₁ | Y₁) ≥ 0`!
    -- And `H(Y₁, Y₂, S₁) - H(Y₁, S₁) = H(Y₂, S₁) - H(S₁)` by `hMI_zero`!
    have hSSA : 0 ≤ condMutualInfo (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2, t.1))) :=
      condMutualInfo_nonneg _
    unfold condMutualInfo at hMI_zero hSSA
    -- Identify entropies
    have hmap1 : shannonEntropy (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2, t.1))) =
        shannonEntropy P_Y1Y2S1 := by
      let e : ((Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool) ≃ ((Fin n₂ → Bool) × Bool × (Fin n₁ → Bool)) :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact shannonEntropy_map_equiv e P_Y1Y2S1
    have hmap_xz : shannonEntropy ((P_Y1Y2S1.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2))) =
        shannonEntropy (P_all.map (fun p => (out1 p.1, out2 p))) := by
      rw [map_comp_eq]
      have : shannonEntropy (P_Y1Y2S1.map (fun t => (t.2.1, t.1))) =
          shannonEntropy (P_all.map (fun p => (out1 p.1, out2 p))) := by
        rw [← shannonEntropy_swap]
        congr 1; rw [map_comp_eq, map_comp_eq]; rfl
      exact this
    have hmap_yz : shannonEntropy ((P_Y1Y2S1.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.2.1, t.2.2))) =
        shannonEntropy (P_Y1Y2S1.map (fun t => (t.1, t.2.2))) := by
      rw [map_comp_eq, ← shannonEntropy_swap]
      congr 1; rw [map_comp_eq]; rfl
    have hmap_z : shannonEntropy ((P_Y1Y2S1.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => t.2.2)) =
        shannonEntropy (channelJointDist s₀ P₁).snd := by
      rw [map_comp_eq]
      congr 1
      apply probDist_ext; intro y1
      unfold P_Y1Y2S1 P_all channelJointDist ProbDist.snd ProbDist.map ProbDist.prod
      dsimp only
      have hL : (∑ x : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
          if x.1 = y1 then
            ∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
              ∑ b : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                if (out1 a, out2 (a, b), st1 a) = x then
                  (P₁.prod (coinDist n₁)).pmf a * (ν₂.snd.prod (coinDist n₂)).pmf b
                else 0
          else 0) =
          ∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
            if out1 a = y1 then (P₁.prod (coinDist n₁)).pmf a else 0 := by
        trans (∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
            ∑ b : (Fin n₂ → Bool) × (Fin n₂ → Bool),
              ∑ x : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                if x.1 = y1 then
                  if (out1 a, out2 (a, b), st1 a) = x then
                    (P₁.prod (coinDist n₁)).pmf a * (ν₂.snd.prod (coinDist n₂)).pmf b
                  else 0
                else 0)
        · rw [Finset.sum_comm]
          conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : x.1 = y1
            · simp only [hx, ↓reduceIte]; exact Finset.sum_comm
            · simp [hx]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hinner : ∀ b,
              (∑ x : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                if x.1 = y1 then
                  if (out1 a, out2 (a, b), st1 a) = x then
                    (P₁.prod (coinDist n₁)).pmf a * (ν₂.snd.prod (coinDist n₂)).pmf b
                  else 0
                else 0) =
              if out1 a = y1 then (P₁.prod (coinDist n₁)).pmf a * (ν₂.snd.prod (coinDist n₂)).pmf b else 0 := by
            intro b
            rw [Finset.sum_eq_single (out1 a, out2 (a, b), st1 a)]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hinner]
          by_cases h : out1 a = y1
          · simp [h, ← Finset.mul_sum, (ν₂.snd.prod (coinDist n₂)).sum_one]
          · simp [h]
      have hR : (∑ x : Fin n₁ → Bool,
          ∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
            if (a.1, trapdoorOut s₀ a.1 a.2) = (x, y1) then P₁.pmf a.1 * (coinDist n₁).pmf a.2 else 0) =
          ∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
            if out1 a = y1 then (P₁.prod (coinDist n₁)).pmf a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a.1]
        · simp [out1, ProbDist.prod]
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hL2 : (∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
          if a.1 = y1 then
            ∑ b : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool)),
              if (out1 b.1, out2 b, st1 b.1) = a then
                (P₁.prod (coinDist n₁)).pmf b.1 * (ν₂.snd.prod (coinDist n₂)).pmf b.2
              else 0
          else 0) =
          ∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
            if out1 a = y1 then (P₁.prod (coinDist n₁)).pmf a else 0 := by
        rw [← hL]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · exact Fintype.sum_prod_type _
        · rfl
      trans (∑ a : (Fin n₁ → Bool) × (Fin n₁ → Bool),
          if out1 a = y1 then (P₁.prod (coinDist n₁)).pmf a else 0)
      · rw [← hL2]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.1 = y1
        · simp only [Function.comp_apply, ha, ↓reduceIte]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : (out1 b.1, out2 b, st1 b.1) = a
          · simp [hb, ProbDist.prod, ProbDist.snd]
          · simp [hb]
        · simp [Function.comp_apply, ha]
      · symm
        rw [← hR]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by
          by_cases h : (a.1, trapdoorOut s₀ a.1 a.2) = (x, y1) <;> simp [h]
    -- Now `H(Y₂ | S₁) = ∑_{s1} P(S₁ = s1) * H(Y₂ | S₁ = s1) ≥ H(Q_ν₂) - 3`
    have hcond_S1 : shannonEntropy (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2))) -
        shannonEntropy (P_Y1Y2S1.map (fun t => t.2.2)) ≥ shannonEntropy (Q_nu ν₂) - 3 := by
      set PS1 := P_Y1Y2S1.map (fun t => t.2.2)
      have hpmf_Y2S1 : ∀ y2 s1,
          (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2))).pmf (y2, s1) =
            PS1.pmf s1 * (channelJointDist s1 ν₂.snd).snd.pmf y2 := by
        intro y2 s1
        -- Re-use the exact factorization from above
        unfold PS1 P_Y1Y2S1 P_all ProbDist.map ProbDist.prod; dsimp only
        rw [Fintype.sum_prod_type]
        have hLHS : (∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
            if (a.2.1, a.2.2) = (y2, s1) then
              ∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
                ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                  if (out1 x, out2 (x, y), st1 x) = a then
                    (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                  else 0
            else 0) =
            (∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
              if st1 x = s1 then P₁.pmf x.1 * (coinDist n₁).pmf x.2 else 0) *
            (∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
              if trapdoorOut s1 y.1 y.2 = y2 then ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2 else 0) := by
          rw [Finset.sum_mul]
          trans (∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
              ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                if out2 (x, y) = y2 ∧ st1 x = s1 then
                  (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                else 0)
          · rw [Finset.sum_comm]
            have h1 : ∀ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
                (∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                  if (a.2.1, a.2.2) = (y2, s1) then
                    ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                      if (out1 x, out2 (x, y), st1 x) = a then
                        (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                      else 0
                  else 0) =
                ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                  if out2 (x, y) = y2 ∧ st1 x = s1 then
                    (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                  else 0 := by
              intro x
              trans (∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                  ∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                    if (a.2.1, a.2.2) = (y2, s1) then
                      if (out1 x, out2 (x, y), st1 x) = a then
                        (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                      else 0
                    else 0)
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                split_ifs <;> simp
              · refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single (out1 x, out2 (x, y), st1 x)]
                · simp [Prod.mk.injEq]
                · intro a _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
            trans (∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
                ∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                  if (a.2.1, a.2.2) = (y2, s1) then
                    ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                      if (out1 x, out2 (x, y), st1 x) = a then
                        (P₁.pmf x.1 * (coinDist n₁).pmf x.2) * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                      else 0
                  else 0)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
            · exact (Finset.sum_congr rfl fun x _ => h1 x).trans Finset.sum_comm
          · refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hs : st1 x = s1
            · rw [if_pos hs, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp [out2, hs]
            · rw [if_neg hs, zero_mul]
              apply Finset.sum_eq_zero; intro y _; simp [hs]
        have hS1_eq : (∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
            if a.2.2 = s1 then
              ∑ b : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool)),
                if (out1 b.1, out2 b, st1 b.1) = a then
                  (P₁.pmf b.1.1 * (coinDist n₁).pmf b.1.2) * (ν₂.snd.pmf b.2.1 * (coinDist n₂).pmf b.2.2)
                else 0
            else 0) =
            ∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
              if st1 x = s1 then P₁.pmf x.1 * (coinDist n₁).pmf x.2 else 0 := by
          trans (∑ b : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool)),
              if st1 b.1 = s1 then
                (P₁.pmf b.1.1 * (coinDist n₁).pmf b.1.2) * (ν₂.snd.pmf b.2.1 * (coinDist n₂).pmf b.2.2)
              else 0)
          · trans (∑ b : ((Fin n₁ → Bool) × (Fin n₁ → Bool)) × ((Fin n₂ → Bool) × (Fin n₂ → Bool)),
                ∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
                  if a.2.2 = s1 then
                    if (out1 b.1, out2 b, st1 b.1) = a then
                      (P₁.pmf b.1.1 * (coinDist n₁).pmf b.1.2) * (ν₂.snd.pmf b.2.1 * (coinDist n₂).pmf b.2.2)
                    else 0
                  else 0)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> simp
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single (out1 b.1, out2 b, st1 b.1)]
              · simp
              · intro a _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hs : st1 x = s1
            · rw [if_pos hs]
              simp_rw [if_pos hs, ← Finset.mul_sum]
              have h1 : (∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                  ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2) = 1 :=
                (ν₂.snd.prod (coinDist n₂)).sum_one
              rw [h1, mul_one]
            · simp [hs]
        have hY2_eq : (channelJointDist s1 ν₂.snd).snd.pmf y2 =
            ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
              if trapdoorOut s1 y.1 y.2 = y2 then ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2 else 0 := by
          unfold channelJointDist ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single y.1]
          · simp
          · intro x' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ a : (Fin n₁ → Bool) × (Fin n₂ → Bool) × Bool,
            if (a.2.1, a.2.2) = (y2, s1) then
              ∑ x : (Fin n₁ → Bool) × (Fin n₁ → Bool),
                ∑ y : (Fin n₂ → Bool) × (Fin n₂ → Bool),
                  if (out1 x, out2 (x, y), st1 x) = a then
                    P₁.pmf x.1 * (coinDist n₁).pmf x.2 * (ν₂.snd.pmf y.1 * (coinDist n₂).pmf y.2)
                  else 0
            else 0)
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h : (y.1, y.2) = (y2, s1)
          · simp only [h, ↓reduceIte]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => by
              by_cases h2 : (out1 x1, out2 (x1, y1), st1 x1) = (x, y) <;> simp [h2]
          · simp [h]
        · rw [hLHS, ← hS1_eq, ← hY2_eq]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by
            by_cases ha : a.2.2 = s1
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun b _ => by
                by_cases hb : (out1 b.1, out2 b, st1 b.1) = a <;> simp [hb]
            · simp [ha]
      -- Expand `shannonEntropy (Y₂, S₁) - shannonEntropy S₁ = ∑_{s1} PS1(s1) * H(Y₂ | S₁ = s1)`
      have hexp : shannonEntropy (P_Y1Y2S1.map (fun t => (t.2.1, t.2.2))) - shannonEntropy PS1 =
          ∑ s1 : Bool, PS1.pmf s1 * shannonEntropy (channelJointDist s1 ν₂.snd).snd := by
        unfold shannonEntropy
        rw [Fintype.sum_prod_type_right]
        simp_rw [hpmf_Y2S1]
        have hsplit : ∀ s1 : Bool,
            ∑ y2 : Fin n₂ → Bool, negPLogP (PS1.pmf s1 * (channelJointDist s1 ν₂.snd).snd.pmf y2) =
              negPLogP (PS1.pmf s1) +
                PS1.pmf s1 * ∑ y2 : Fin n₂ → Bool, negPLogP ((channelJointDist s1 ν₂.snd).snd.pmf y2) := by
          intro s1
          by_cases hs : PS1.pmf s1 ≤ 0
          · have hs0 : PS1.pmf s1 = 0 := le_antisymm hs (PS1.nonneg s1)
            simp [hs0, negPLogP]
          · have hspos : 0 < PS1.pmf s1 := lt_of_not_ge hs
            have hterm : ∀ y2 : Fin n₂ → Bool,
                negPLogP (PS1.pmf s1 * (channelJointDist s1 ν₂.snd).snd.pmf y2) =
                  (channelJointDist s1 ν₂.snd).snd.pmf y2 * negPLogP (PS1.pmf s1) +
                  PS1.pmf s1 * negPLogP ((channelJointDist s1 ν₂.snd).snd.pmf y2) := by
              intro y2
              by_cases hy : (channelJointDist s1 ν₂.snd).snd.pmf y2 ≤ 0
              · have hy0 : (channelJointDist s1 ν₂.snd).snd.pmf y2 = 0 :=
                  le_antisymm hy ((channelJointDist s1 ν₂.snd).snd.nonneg y2)
                simp [hy0, negPLogP]
              · have hypos : 0 < (channelJointDist s1 ν₂.snd).snd.pmf y2 := lt_of_not_ge hy
                have hmul : 0 < PS1.pmf s1 * (channelJointDist s1 ν₂.snd).snd.pmf y2 := mul_pos hspos hypos
                unfold negPLogP
                rw [if_neg (not_le.mpr hmul), if_neg (not_le.mpr hspos), if_neg (not_le.mpr hypos),
                    log2_mul_pos hspos hypos]
                ring
            simp_rw [hterm]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                (channelJointDist s1 ν₂.snd).snd.sum_one, one_mul]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        ring
      rw [hexp]
      calc ∑ s1 : Bool, PS1.pmf s1 * shannonEntropy (channelJointDist s1 ν₂.snd).snd
          ≥ ∑ s1 : Bool, PS1.pmf s1 * (shannonEntropy (Q_nu ν₂) - 3) := by
            refine Finset.sum_le_sum fun s1 _ => mul_le_mul_of_nonneg_left ?_ (PS1.nonneg s1)
            have h := (abs_le.mp (lemma_joining_single_entropy ν₂ s1)).1
            linarith
        _ = shannonEntropy (Q_nu ν₂) - 3 := by
            rw [← Finset.sum_mul, PS1.sum_one, one_mul]
    dsimp only at hSSA hMI_zero
    rw [hmap1, hmap_xz, hmap_yz, hmap_z] at hSSA
    linarith
  -- Step 2: Upper bound `H(Y^{n₁+n₂} | X^{n₁+n₂}) ≤ H(Y₁ | X₁) + d_ν₂ + 2`
  have hHcond : condEntropy ((channelJointDist s₀ (concatDist P₁ ν₂.snd)).map Prod.swap) ≤
      condEntropy ((channelJointDist s₀ P₁).map Prod.swap) + (d_nu ν₂ + 2) := by
    rw [lemma_belief_inputLaw, lemma_belief_inputLaw]
    -- Split the sum over `t : Fin (n₁ + n₂)` into `Fin n₁` and `Fin n₂`
    have hsum_split : ∀ f : Fin (n₁ + n₂) → ℝ,
        ∑ t : Fin (n₁ + n₂), f t =
          (∑ t : Fin n₁, f ⟨t.1, by omega⟩) + (∑ t : Fin n₂, f ⟨n₁ + t.1, by omega⟩) := by
      intro f
      let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
      rfl
    rw [hsum_split]
    -- For each `t`, rewrite the expectation over `x ~ concatDist P₁ ν₂.snd` as expectation over `(x1, x2)`
    have hpull : ∀ g : (Fin (n₁ + n₂) → Bool) → ℝ,
        (∑ x : Fin (n₁ + n₂) → Bool, (concatDist P₁ ν₂.snd).pmf x * g x) =
          ∑ x1 : Fin n₁ → Bool, P₁.pmf x1 *
            ∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 * g (vecAppend x1 x2) := by
      intro g
      unfold concatDist ProbDist.map ProbDist.prod; dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.sum_eq_single (vecAppend x1 x2)]
      · simp; ring
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Part 1: first `n₁` steps match `condEntropy ((channelJointDist s₀ P₁).map Prod.swap)` exactly
    have hpart1 : (∑ t : Fin n₁, ∑ x : Fin (n₁ + n₂) → Bool,
        (concatDist P₁ ν₂.snd).pmf x *
          |boolToReal (x ⟨t.1, by omega⟩) - belief s₀ x (⟨t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc|) =
        ∑ t : Fin n₁, ∑ x1 : Fin n₁ → Bool, P₁.pmf x1 *
          |boolToReal (x1 t) - belief s₀ x1 t.castSucc| := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hpull]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      have hbel : ∀ (x2 : Fin n₂ → Bool) (k : Fin (n₁ + 1)),
          belief s₀ (vecAppend x1 x2) ⟨k.1, by omega⟩ = belief s₀ x1 k := by
        intro x2 k
        induction k using Fin.induction with
        | zero => rfl
        | succ i ih =>
          have h1 : (⟨i.succ.1, by omega⟩ : Fin (n₁ + n₂ + 1)) = (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).succ := rfl
          rw [h1, belief_succ, belief_succ]
          have hcast : (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
          rw [hcast, ih]
          simp [vecAppend, i.2]
      have hconst : ∀ x2 : Fin n₂ → Bool,
          |boolToReal (vecAppend x1 x2 ⟨t.1, by omega⟩) -
            belief s₀ (vecAppend x1 x2) (⟨t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc| =
          |boolToReal (x1 t) - belief s₀ x1 t.castSucc| := by
        intro x2
        have hcast : (⟨t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc = ⟨t.castSucc.1, by omega⟩ := rfl
        rw [hcast, hbel x2 t.castSucc]
        simp [vecAppend, t.2]
      simp_rw [hconst, ← Finset.sum_mul, ν₂.snd.sum_one, one_mul]
    -- Part 2: last `n₂` steps are bounded by `d_nu ν₂ + 2` by conditioning on `S_{n₁}` and `lemma_joining_single_mismatch`
    have hpart2 : (∑ t : Fin n₂, ∑ x : Fin (n₁ + n₂) → Bool,
        (concatDist P₁ ν₂.snd).pmf x *
          |boolToReal (x ⟨n₁ + t.1, by omega⟩) - belief s₀ x (⟨n₁ + t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc|) ≤
        d_nu ν₂ + 2 := by
      -- For fixed `(x1, x2)`, `|x_t - β_{t-1}|` is the mismatch prob averaged over `S_{n₁}`
      have hstep2 : ∀ (x1 : Fin n₁ → Bool) (x2 : Fin n₂ → Bool) (t : Fin n₂),
          |boolToReal (vecAppend x1 x2 ⟨n₁ + t.1, by omega⟩) -
            belief s₀ (vecAppend x1 x2) (⟨n₁ + t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc| =
          (1 - belief s₀ x1 (Fin.last n₁)) * |boolToReal (x2 t) - belief false x2 t.castSucc| +
          belief s₀ x1 (Fin.last n₁) * |boolToReal (x2 t) - belief true x2 t.castSucc| := by
        intro x1 x2 t
        -- First prove affine dependence of `belief` on `s₀`:
        -- `belief s₀ (vecAppend x1 x2) (n₁ + k) = (1 - β_{n₁}) * belief false x2 k + β_{n₁} * belief true x2 k`
        have hbel_aff : ∀ k : Fin (n₂ + 1),
            belief s₀ (vecAppend x1 x2) ⟨n₁ + k.1, by omega⟩ =
              (1 - belief s₀ x1 (Fin.last n₁)) * belief false x2 k +
              belief s₀ x1 (Fin.last n₁) * belief true x2 k := by
          intro k
          induction k using Fin.induction with
          | zero =>
            simp only [Fin.val_zero, Nat.add_zero, belief_zero, boolToReal_false, boolToReal_true,
                mul_zero, mul_one, zero_add]
            -- `belief s₀ (vecAppend x1 x2) n₁ = belief s₀ x1 n₁`
            have hpre : ∀ j : Fin (n₁ + 1),
                belief s₀ (vecAppend x1 x2) ⟨j.1, by omega⟩ = belief s₀ x1 j := by
              intro j
              induction j using Fin.induction with
              | zero => rfl
              | succ i ih =>
                have h1 : (⟨i.succ.1, by omega⟩ : Fin (n₁ + n₂ + 1)) = (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).succ := rfl
                rw [h1, belief_succ, belief_succ]
                have hcast : (⟨i.1, by omega⟩ : Fin (n₁ + n₂)).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
                rw [hcast, ih]; simp [vecAppend, i.2]
            exact hpre (Fin.last n₁)
          | succ i ih =>
            have h1 : (⟨n₁ + i.succ.1, by omega⟩ : Fin (n₁ + n₂ + 1)) =
                (⟨n₁ + i.1, by omega⟩ : Fin (n₁ + n₂)).succ := by
              ext; simp [Fin.val_succ, Nat.add_assoc]
            rw [h1, belief_succ, belief_succ, belief_succ]
            have hcast : (⟨n₁ + i.1, by omega⟩ : Fin (n₁ + n₂)).castSucc =
                ⟨n₁ + i.castSucc.1, by omega⟩ := rfl
            rw [hcast, ih]
            have hnot : ¬ (n₁ + i.1 < n₁) := by omega
            simp only [vecAppend, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
            ring
        have hcast : (⟨n₁ + t.1, by omega⟩ : Fin (n₁ + n₂)).castSucc =
            ⟨n₁ + t.castSucc.1, by omega⟩ := rfl
        have hnot : ¬ (n₁ + t.1 < n₁) := by omega
        rw [hcast, hbel_aff t.castSucc]
        simp only [vecAppend, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hβ1 := belief_mem_Icc s₀ x1 (Fin.last n₁)
        have hβF := belief_mem_Icc false x2 t.castSucc
        have hβT := belief_mem_Icc true x2 t.castSucc
        cases x2 t
        · simp only [boolToReal_false, zero_sub, abs_neg]
          rw [abs_of_nonneg (by nlinarith), abs_of_nonneg hβF.1, abs_of_nonneg hβT.1]
        · simp only [boolToReal_true]
          rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (sub_nonneg.mpr hβF.2),
              abs_of_nonneg (sub_nonneg.mpr hβT.2)]
          ring
      simp_rw [hpull, hstep2]
      rw [Finset.sum_comm]
      have hF := (abs_le.mp (lemma_joining_single_mismatch ν₂ false)).2
      have hT := (abs_le.mp (lemma_joining_single_mismatch ν₂ true)).2
      have hper : ∀ x1 : Fin n₁ → Bool,
          ∑ t : Fin n₂, ∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
            ((1 - belief s₀ x1 (Fin.last n₁)) * |boolToReal (x2 t) - belief false x2 t.castSucc| +
             belief s₀ x1 (Fin.last n₁) * |boolToReal (x2 t) - belief true x2 t.castSucc|) ≤
          d_nu ν₂ + 2 := by
        intro x1
        set p := belief s₀ x1 (Fin.last n₁)
        have hp := belief_mem_Icc s₀ x1 (Fin.last n₁)
        have hrew : (∑ t : Fin n₂, ∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
              ((1 - p) * |boolToReal (x2 t) - belief false x2 t.castSucc| +
               p * |boolToReal (x2 t) - belief true x2 t.castSucc|)) =
            (1 - p) * (∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
              ∑ t : Fin n₂, |boolToReal (x2 t) - belief false x2 t.castSucc|) +
            p * (∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
              ∑ t : Fin n₂, |boolToReal (x2 t) - belief true x2 t.castSucc|) := by
          rw [Finset.sum_comm]
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x2 _ => ?_
            refine Finset.sum_congr rfl fun t _ => by ring
          · refine Finset.sum_congr rfl fun x2 _ => ?_
            refine Finset.sum_congr rfl fun t _ => by ring
        rw [hrew]
        nlinarith
      calc ∑ x1 : Fin n₁ → Bool, ∑ t : Fin n₂, P₁.pmf x1 *
            ∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
              ((1 - belief s₀ x1 (Fin.last n₁)) * |boolToReal (x2 t) - belief false x2 t.castSucc| +
               belief s₀ x1 (Fin.last n₁) * |boolToReal (x2 t) - belief true x2 t.castSucc|)
          = ∑ x1 : Fin n₁ → Bool, P₁.pmf x1 *
              ∑ t : Fin n₂, ∑ x2 : Fin n₂ → Bool, ν₂.snd.pmf x2 *
                ((1 - belief s₀ x1 (Fin.last n₁)) * |boolToReal (x2 t) - belief false x2 t.castSucc| +
                 belief s₀ x1 (Fin.last n₁) * |boolToReal (x2 t) - belief true x2 t.castSucc|) := by
            refine Finset.sum_congr rfl fun x1 _ => by rw [← Finset.mul_sum]
        _ ≤ ∑ x1 : Fin n₁ → Bool, P₁.pmf x1 * (d_nu ν₂ + 2) :=
            Finset.sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_left (hper x1) (P₁.nonneg x1)
        _ = d_nu ν₂ + 2 := by rw [← Finset.sum_mul, P₁.sum_one, one_mul]
    rw [hpart1]; linarith
  -- Combine `hHY` and `hHcond`
  have hI1 : mutualInfo (channelJointDist s₀ (concatDist P₁ ν₂.snd)) =
      shannonEntropy (channelJointDist s₀ (concatDist P₁ ν₂.snd)).snd -
        condEntropy ((channelJointDist s₀ (concatDist P₁ ν₂.snd)).map Prod.swap) := by
    unfold mutualInfo condEntropy
    rw [shannonEntropy_swap, snd_map_swap]; ring
  have hI2 : mutualInfo (channelJointDist s₀ P₁) =
      shannonEntropy (channelJointDist s₀ P₁).snd -
        condEntropy ((channelJointDist s₀ P₁).map Prod.swap) := by
    unfold mutualInfo condEntropy
    rw [shannonEntropy_swap, snd_map_swap]; ring
  rw [hI1, hI2]
  unfold F_block
  linarith

/-- **Lemma 3 (multi-block joining, `eq:multi_join`):** Concatenating `m` independent input
blocks drawn from the input marginals of `ν_1, ..., ν_m` achieves
`I(X^{(1)},...,X^{(m)}; Ỹ^N) ≥ ∑_j (F(ν_j) - 5)`. -/
noncomputable def concatListDist : (ls : List (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool)))) →
    ProbDist (Fin (ls.map Sigma.fst).sum → Bool)
  | [] => ProbDist.uniform
  | ⟨_, ν⟩ :: rest =>
    (concatDist ν.snd (concatListDist rest)).map (fun x => x)

lemma mutualInfo_zero_block (s₀ : Bool) (P : ProbDist (Fin 0 → Bool)) :
    mutualInfo (channelJointDist s₀ P) = 0 := by
  have h1 := mutualInfo_nonneg (channelJointDist s₀ P)
  have h2 := mutualInfo_channelJointDist_le_n s₀ P
  simp at h2
  linarith

theorem lemma_joining_multi_block (s₀ : Bool)
    (ls : List (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool)))) :
    ∃ P_X : ProbDist (Fin (ls.map Sigma.fst).sum → Bool),
      mutualInfo (channelJointDist s₀ P_X) ≥
        (ls.map (fun p => F_block p.2 - 5)).sum := by
  induction ls using List.reverseRecOn with
  | nil =>
    refine ⟨ProbDist.uniform, ?_⟩
    rw [List.map_nil, List.sum_nil, mutualInfo_zero_block]
    exact le_rfl
  | append_singleton init last ih =>
    obtain ⟨P_init, hP_init⟩ := ih
    have hlen : ((init ++ [last]).map Sigma.fst).sum = (init.map Sigma.fst).sum + last.1 := by
      simp
    have hsum : ((init ++ [last]).map (fun p => F_block p.2 - 5)).sum =
        (init.map (fun p => F_block p.2 - 5)).sum + (F_block last.2 - 5) := by
      simp
    have htwo := lemma_joining_two_blocks s₀ P_init last.2
    let e : (Fin ((init.map Sigma.fst).sum + last.1) → Bool) ≃
        (Fin ((init ++ [last]).map Sigma.fst).sum → Bool) :=
      Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl Bool)
    refine ⟨(concatDist P_init last.2.snd).map e, ?_⟩
    have hMI_eq : ∀ {a b : ℕ} (hab : b = a) (P : ProbDist (Fin a → Bool)),
        mutualInfo (channelJointDist s₀ (P.map (Equiv.arrowCongr (finCongr hab.symm) (Equiv.refl Bool)))) =
        mutualInfo (channelJointDist s₀ P) := by
      intro a b hab P; subst hab
      have hmap_id : P.map (Equiv.arrowCongr (finCongr rfl) (Equiv.refl Bool)) = P := by
        classical
        apply probDist_ext; intro x; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap_id]
    rw [hMI_eq hlen (concatDist P_init last.2.snd), hsum]
    linarith

/-- Superadditivity of `n * C_n(s₀, n) - 5`:
`(n₁ + n₂) C_{n₁+n₂}(s₀) - 5 ≥ (n₁ C_{n₁}(s₀) - 5) + (n₂ C_{n₂}(s₀) - 5)`. -/
lemma C_n_superadd (s₀ : Bool) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ((n₁ + n₂ : ℕ) : ℝ) * C_n s₀ (n₁ + n₂) - 5 ≥
      ((n₁ : ℝ) * C_n s₀ n₁ - 5) + ((n₂ : ℝ) * C_n s₀ n₂ - 5) := by
  -- For any `P₁, P₂`, `I(X₁, X₂; Ỹ^{n₁+n₂}) ≥ I(X₁; Ỹ₁) + F(δ_{s₀} × P₂) - 5 = I(X₁; Ỹ₁) + I(X₂; Ỹ₂) - 5`
  have hpair : ∀ (P₁ : ProbDist (Fin n₁ → Bool)) (P₂ : ProbDist (Fin n₂ → Bool)),
      mutualInfo (channelJointDist s₀ P₁) + mutualInfo (channelJointDist s₀ P₂) - 5 ≤
        ((n₁ + n₂ : ℕ) : ℝ) * C_n s₀ (n₁ + n₂) := by
    intro P₁ P₂
    let δ : ProbDist Bool :=
      { pmf := fun b => if b = s₀ then 1 else 0
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by cases s₀ <;> simp [Fintype.sum_bool] }
    let ν₂ : ProbDist (Bool × (Fin n₂ → Bool)) := δ.prod P₂
    have hν₂_snd : ν₂.snd = P₂ := by
      apply probDist_ext; intro x
      unfold ν₂ ProbDist.snd ProbDist.prod δ; dsimp only
      cases s₀ <;> simp [Fintype.sum_bool]
    have hF_eq : F_block ν₂ = mutualInfo (channelJointDist s₀ P₂) := by
      have hQ : Q_nu ν₂ = (channelJointDist s₀ P₂).snd := by
        classical
        apply probDist_ext; intro y
        have hLHS : (Q_nu ν₂).pmf y = ∑ x : Fin n₂ → Bool, ∑ c : Fin n₂ → Bool,
            if trapdoorOut s₀ x c = y then P₂.pmf x * (coinDist n₂).pmf c else 0 := by
          unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
          rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single s₀]
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single (s₀, x)]
            · simp [ν₂, ProbDist.prod, δ]
            · intro bx _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hne
            apply Finset.sum_eq_zero; intro x _
            apply Finset.sum_eq_zero; intro c _
            apply Finset.sum_eq_zero; intro bx _
            simp [ν₂, ProbDist.prod, δ, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hRHS : (channelJointDist s₀ P₂).snd.pmf y = ∑ x : Fin n₂ → Bool, ∑ c : Fin n₂ → Bool,
            if trapdoorOut s₀ x c = y then P₂.pmf x * (coinDist n₂).pmf c else 0 := by
          unfold channelJointDist ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hRHS]
      have hd : d_nu ν₂ = condEntropy ((channelJointDist s₀ P₂).map Prod.swap) := by
        rw [lemma_belief_inputLaw]
        unfold d_nu ν₂ ProbDist.prod δ; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
        · simp only [↓reduceIte, one_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
        · intro b _ hne
          apply Finset.sum_eq_zero; intro x _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold F_block mutualInfo
      rw [hQ, hd]
      unfold condEntropy
      rw [shannonEntropy_swap, snd_map_swap]
      ring
    have htwo := lemma_joining_two_blocks s₀ P₁ ν₂
    rw [hF_eq, hν₂_snd] at htwo
    have hle := mutualInfo_le_mul_C_n (by omega : 0 < n₁ + n₂) s₀ (concatDist P₁ P₂)
    linarith
  -- Take suprema over `P₁` and `P₂`
  have hS1 : (n₁ : ℝ) * C_n s₀ n₁ =
      sSup { r : ℝ | ∃ P₁ : ProbDist (Fin n₁ → Bool), r = mutualInfo (channelJointDist s₀ P₁) } := by
    unfold C_n
    rw [if_neg (Nat.ne_of_gt hn₁), ← mul_assoc, mul_one_div_cancel (ne_of_gt (Nat.cast_pos.mpr hn₁)), one_mul]
  have hS2 : (n₂ : ℝ) * C_n s₀ n₂ =
      sSup { r : ℝ | ∃ P₂ : ProbDist (Fin n₂ → Bool), r = mutualInfo (channelJointDist s₀ P₂) } := by
    unfold C_n
    rw [if_neg (Nat.ne_of_gt hn₂), ← mul_assoc, mul_one_div_cancel (ne_of_gt (Nat.cast_pos.mpr hn₂)), one_mul]
  rw [hS1, hS2]
  have hne1 : ({ r : ℝ | ∃ P₁ : ProbDist (Fin n₁ → Bool),
      r = mutualInfo (channelJointDist s₀ P₁) }).Nonempty :=
    ⟨mutualInfo (channelJointDist s₀ ProbDist.uniform), ProbDist.uniform, rfl⟩
  have hne2 : ({ r : ℝ | ∃ P₂ : ProbDist (Fin n₂ → Bool),
      r = mutualInfo (channelJointDist s₀ P₂) }).Nonempty :=
    ⟨mutualInfo (channelJointDist s₀ ProbDist.uniform), ProbDist.uniform, rfl⟩
  have h1 : sSup { r : ℝ | ∃ P₁ : ProbDist (Fin n₁ → Bool), r = mutualInfo (channelJointDist s₀ P₁) } ≤
      ((n₁ + n₂ : ℕ) : ℝ) * C_n s₀ (n₁ + n₂) + 5 -
        sSup { r : ℝ | ∃ P₂ : ProbDist (Fin n₂ → Bool), r = mutualInfo (channelJointDist s₀ P₂) } := by
    apply csSup_le hne1
    rintro r₁ ⟨P₁, rfl⟩
    have h2 : sSup { r : ℝ | ∃ P₂ : ProbDist (Fin n₂ → Bool), r = mutualInfo (channelJointDist s₀ P₂) } ≤
        ((n₁ + n₂ : ℕ) : ℝ) * C_n s₀ (n₁ + n₂) + 5 - mutualInfo (channelJointDist s₀ P₁) := by
      apply csSup_le hne2
      rintro r₂ ⟨P₂, rfl⟩
      linarith [hpair P₁ P₂]
    linarith
  linarith

/-- Fekete's lemma for `a_n = n * C_n(s₀, n) - 5`: `C_n(s₀, n) → C_TD` for both `s₀ ∈ {0, 1}`. -/
theorem C_n_tendsto_C_TD (s₀ : Bool) :
    Filter.Tendsto (fun n => C_n s₀ n) Filter.atTop (nhds C_TD) := by
  -- First prove `C_n false n → sup_{k ≥ 1} (k * C_n false k - 5) / k`, then identify with `C_TD = limsup`
  have hsymm : (fun n => C_n s₀ n) = (fun n => C_n false n) := by
    funext n; cases s₀
    · rfl
    · exact (C_n_symm n).symm
  rw [hsymm]
  set a : ℕ → ℝ := fun n => (n : ℝ) * C_n false n - 5
  have hsuper : ∀ {m n : ℕ}, 0 < m → 0 < n → a m + a n ≤ a (m + n) := by
    intro m n hm hn
    exact C_n_superadd false hm hn
  -- Prove by induction: for `q ≥ 1` and `m ≥ 1`, `q * a m ≤ a (q * m)`
  have hmul : ∀ (q m : ℕ), 0 < q → 0 < m → (q : ℝ) * a m ≤ a (q * m) := by
    intro q m hq hm
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have h1 := ih hqpos
        have h2 := hsuper (Nat.mul_pos hqpos hm) hm
        have h3 : (q + 1) * m = q * m + m := by ring
        rw [h3]; push_cast; linarith
  -- For any `m ≥ 1` and `n ≥ m`, writing `n = q * m + r` (`0 ≤ r < m`),
  -- `a n ≥ q * a m - 5` (if `r = 0`, `a n ≥ q * a m`; if `r > 0`, `a n ≥ a (q * m) + a r ≥ q * a m - 5` since `a r ≥ -5`)
  have hliminf : ∀ m : ℕ, 0 < m →
      a m / (m : ℝ) ≤ Filter.liminf (fun n => C_n false n) Filter.atTop := by
    intro m hm
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    apply le_of_forall_pos_le_add
    intro ε hε
    have hgoal : a m / (m : ℝ) - ε ≤ Filter.liminf (fun n => C_n false n) Filter.atTop := by
      apply Filter.le_liminf_of_le (Filter.isBoundedUnder_of ⟨1, fun n => C_n_le_one false n⟩).isCoboundedUnder_ge
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_gt ((|a m| + 5) / ε + (m : ℝ))
      refine ⟨max m N, fun n hn => ?_⟩
      have hmn : m ≤ n := le_trans (le_max_left _ _) hn
      have hNn : N ≤ n := le_trans (le_max_right _ _) hn
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      set q := n / m
      set r := n % m
      have hq_pos : 0 < q := Nat.div_pos hmn hm
      have hqr : q * m + r = n := by rw [mul_comm]; exact Nat.div_add_mod n m
      have hr_lt : r < m := Nat.mod_lt n hm
      have ha_n : (q : ℝ) * a m - 5 ≤ a n := by
        by_cases hr0 : r = 0
        · have hqm : q * m = n := by omega
          rw [← hqm]; linarith [hmul q m hq_pos hm]
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have h1 := hsuper (Nat.mul_pos hq_pos hm) hrpos
          rw [hqr] at h1
          have h2 := hmul q m hq_pos hm
          have har : -5 ≤ a r := by
            unfold a
            have := C_n_nonneg false r
            have : (0 : ℝ) ≤ (r : ℝ) * C_n false r := mul_nonneg (Nat.cast_nonneg r) this
            linarith
          linarith
      -- Now `C_n false n = (a n + 5) / n ≥ (q * a m) / n`
      have hCn : (q : ℝ) * a m / (n : ℝ) ≤ C_n false n := by
        have h1 : (q : ℝ) * a m ≤ (n : ℝ) * C_n false n := by unfold a at ha_n; linarith
        exact (div_le_iff₀ hnr).mpr (by linarith)
      -- Compare `q * a m / n` with `a m / m`:
      -- `a m / m - q * a m / n = (r / (n * m)) * a m ≤ (m / (n * m)) * |a m| = |a m| / n < ε`
      have hdiff : a m / (m : ℝ) - (q : ℝ) * a m / (n : ℝ) ≤ |a m| / (n : ℝ) := by
        have h1 : (n : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
        have h2 : a m / (m : ℝ) - (q : ℝ) * a m / (n : ℝ) = (r : ℝ) / ((n : ℝ) * (m : ℝ)) * a m := by
          have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hmr
          have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hnr
          field_simp [hne_m, hne_n]
          rw [h1]; ring
        rw [h2]
        have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt hr_lt
        calc (r : ℝ) / ((n : ℝ) * (m : ℝ)) * a m
            ≤ (r : ℝ) / ((n : ℝ) * (m : ℝ)) * |a m| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ (m : ℝ) / ((n : ℝ) * (m : ℝ)) * |a m| := by
              gcongr
          _ = |a m| / (n : ℝ) := by
              have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hmr
              field_simp [hne_m]
      have hsmall : |a m| / (n : ℝ) ≤ ε := by
        have h1 : (|a m| + 5) / ε < (n : ℝ) := by
          have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
          linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
        have h2 : |a m| + 5 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
        exact (div_le_iff₀ hnr).mpr (by linarith)
      linarith
    linarith
  -- Therefore `limsup ≤ liminf`! Wait: `a m / m = C_n false m - 5 / m`, so taking `limsup` over `m` gives
  -- `C_TD = limsup C_n false m = limsup (a m / m) ≤ liminf C_n false n`!
  have hlimsup_le_liminf : C_TD ≤ Filter.liminf (fun n => C_n false n) Filter.atTop := by
    unfold C_TD
    apply le_of_forall_pos_le_add
    intro ε hε
    apply Filter.limsup_le_of_le (Filter.isBoundedUnder_of ⟨0, fun n => C_n_nonneg false n⟩).isCoboundedUnder_le
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
    refine ⟨max 1 N, fun m hm => ?_⟩
    have hm1 : 0 < m := by omega
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hNm : N ≤ m := le_trans (le_max_right _ _) hm
    have h5 : 5 / (m : ℝ) ≤ ε := by
      have h1 : 5 / ε < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNm)
      exact (div_le_iff₀ hmr).mpr (by linarith [(div_lt_iff₀ hε).mp h1])
    have hle := hliminf m hm1
    have ham : a m / (m : ℝ) = C_n false m - 5 / (m : ℝ) := by
      unfold a
      have hne : (m : ℝ) ≠ 0 := ne_of_gt hmr
      field_simp [hne]
    rw [ham] at hle
    linarith
  have hbd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => C_n false n) :=
    Filter.isBoundedUnder_of ⟨1, fun n => C_n_le_one false n⟩
  have hbd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => C_n false n) :=
    Filter.isBoundedUnder_of ⟨0, fun n => C_n_nonneg false n⟩
  have hliminf_le_limsup : Filter.liminf (fun n => C_n false n) Filter.atTop ≤ C_TD :=
    Filter.liminf_le_limsup hbd_le hbd_ge
  have heq : Filter.liminf (fun n => C_n false n) Filter.atTop = C_TD :=
    le_antisymm hliminf_le_limsup hlimsup_le_liminf
  exact tendsto_of_le_liminf_of_limsup_le (le_of_eq heq.symm) le_rfl hbd_le hbd_ge

/-- **Lemma 3 (final assertion, `eq:F_upper`):** For every `k ≥ 1` and every law `ν` on `(B, X^k)`,
`F(ν) ≤ k * C_TD + 5`. -/
theorem lemma_joining_F_upper {k : ℕ} (hk : 1 ≤ k) (ν : ProbDist (Bool × (Fin k → Bool))) :
    F_block ν ≤ (k : ℝ) * C_TD + 5 := by
  -- Concatenate `m` i.i.d. copies of `ν`, divide by `m * k`, and let `m → ∞`
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep : ∀ m : ℕ, 0 < m → (F_block ν - 5) / (k : ℝ) ≤ C_n false (m * k) := by
    intro m hm
    let ls : List (Σ j : ℕ, ProbDist (Bool × (Fin j → Bool))) := List.replicate m ⟨k, ν⟩
    obtain ⟨P_X, hP_X⟩ := lemma_joining_multi_block false ls
    have hlen : (ls.map Sigma.fst).sum = m * k := by simp [ls]
    have hsum : (ls.map (fun p => F_block p.2 - 5)).sum = (m : ℝ) * (F_block ν - 5) := by
      simp [ls]
    have hmk : 0 < m * k := Nat.mul_pos hm hk
    have hle := mutualInfo_le_mul_C_n (by omega : 0 < (ls.map Sigma.fst).sum) false P_X
    have hle' : mutualInfo (channelJointDist false P_X) ≤ ((m * k : ℕ) : ℝ) * C_n false (m * k) := by
      rw [← hlen]; exact hle
    rw [hsum] at hP_X
    have hmkr : (0 : ℝ) < ((m * k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 : (m : ℝ) * (F_block ν - 5) ≤ (m : ℝ) * (k : ℝ) * C_n false (m * k) := by
      have hcast : ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) := by push_cast; ring
      rw [hcast] at hle'
      linarith
    have h2 : F_block ν - 5 ≤ (k : ℝ) * C_n false (m * k) := by
      nlinarith
    exact (div_le_iff₀ hkr).mpr (by linarith)
  have htend : Filter.Tendsto (fun m => C_n false (m * k)) Filter.atTop (nhds C_TD) := by
    refine (C_n_tendsto_C_TD false).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun m hm => le_trans hm (Nat.le_mul_of_pos_right m hk)⟩
  have hlim : (F_block ν - 5) / (k : ℝ) ≤ C_TD :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun m hm => hstep m hm⟩)
  have hmul := mul_le_mul_of_nonneg_left hlim (le_of_lt hkr)
  rw [mul_div_cancel₀ _ (ne_of_gt hkr)] at hmul
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
