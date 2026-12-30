import InfoTheory.Bridge.CoverThomas

/-!
# Blackwell's Trapdoor Channel and the Belief Identity (Lemma 1)

This module defines Blackwell's trapdoor channel (also known as the chemical channel)
without feedback, its finite-horizon capacity `C_n(s₀)`, its asymptotic capacity `C_TD`,
and proves **Lemma 1 (Belief identity)** (`lem:belief`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-- Extensionality for `ProbDist`. -/
lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

/-! ### 1. Channel Dynamics -/

/-- One-step trapdoor transition: given box ball `s`, input ball `x`, and fair coin `c`,
returns `(output, next_state)`.
- `c = false` (coin 0): box ball exits (`y = s`), incoming ball stays (`s' = x`).
- `c = true` (coin 1): incoming ball exits (`y = x`), box ball stays (`s' = s`). -/
def trapdoorStep (s x c : Bool) : Bool × Bool :=
  if c then (x, s) else (s, x)

@[simp] lemma trapdoorStep_false (s x : Bool) : trapdoorStep s x false = (s, x) := rfl
@[simp] lemma trapdoorStep_true (s x : Bool) : trapdoorStep s x true = (x, s) := rfl

lemma trapdoorStep_same (x c : Bool) : trapdoorStep x x c = (x, x) := by
  cases c <;> rfl

lemma trapdoorStep_unifilar (s x c : Bool) :
    (trapdoorStep s x c).2 = xor (xor s x) (trapdoorStep s x c).1 := by
  cases s <;> cases x <;> cases c <;> rfl

lemma trapdoorStep_not (s x c : Bool) :
    trapdoorStep (!s) (!x) c = (!((trapdoorStep s x c).1), !((trapdoorStep s x c).2)) := by
  cases s <;> cases x <;> cases c <;> rfl

/-- Sequence of channel states `S_0, S_1, ..., S_n` from initial ball `s₀`,
inputs `x : Fin n → Bool`, and coins `c : Fin n → Bool`. -/
def trapdoorState {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons s₀ (fun t =>
    -- recursive definition via `Fin.induction`
    Fin.induction s₀ (fun i prev => (trapdoorStep prev (x i) (c i)).2) t.succ)

/-- Cleaner recursive state evolution at step `k ≤ n`. -/
def trapdoorStateNat {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) : ℕ → Bool
  | 0 => s₀
  | t + 1 =>
    if h : t < n then
      (trapdoorStep (trapdoorStateNat s₀ x c t) (x ⟨t, h⟩) (c ⟨t, h⟩)).2
    else
      trapdoorStateNat s₀ x c t

/-- State `S_t` for `t : Fin (n + 1)`. -/
def stateAt {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin (n + 1)) : Bool :=
  trapdoorStateNat s₀ x c t.1

/-- Output `Y_t` for `t : Fin n`. -/
def trapdoorOut {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) : Fin n → Bool :=
  fun t => (trapdoorStep (stateAt s₀ x c t.castSucc) (x t) (c t)).1

@[simp] lemma stateAt_zero {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) :
    stateAt s₀ x c 0 = s₀ := rfl

lemma stateAt_succ {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin n) :
    stateAt s₀ x c t.succ = (trapdoorStep (stateAt s₀ x c t.castSucc) (x t) (c t)).2 := by
  simp only [stateAt, Fin.val_succ, trapdoorStateNat, t.isLt, ↓reduceDIte, Fin.val_castSucc]

lemma stateAt_unifilar {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin n) :
    stateAt s₀ x c t.succ = xor (xor (stateAt s₀ x c t.castSucc) (x t)) (trapdoorOut s₀ x c t) := by
  rw [stateAt_succ, trapdoorOut, trapdoorStep_unifilar]

lemma stateAt_not {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin (n + 1)) :
    stateAt (!s₀) (fun i => !(x i)) c t = !(stateAt s₀ x c t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [stateAt_succ, stateAt_succ, ih, trapdoorStep_not]

lemma trapdoorOut_not {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin n) :
    trapdoorOut (!s₀) (fun i => !(x i)) c t = !(trapdoorOut s₀ x c t) := by
  simp only [trapdoorOut, stateAt_not, trapdoorStep_not]

/-- Unifilarity: `S_t` is determined recursively from `(s₀, x, y)`. -/
def stateFromIO {n : ℕ} (s₀ : Bool) (x y : Fin n → Bool) : ℕ → Bool
  | 0 => s₀
  | t + 1 =>
    if h : t < n then
      xor (xor (stateFromIO s₀ x y t) (x ⟨t, h⟩)) (y ⟨t, h⟩)
    else
      stateFromIO s₀ x y t

lemma stateAt_eq_stateFromIO {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin (n + 1)) :
    stateAt s₀ x c t = stateFromIO s₀ x (trapdoorOut s₀ x c) t.1 := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [stateAt_unifilar, ih]
    simp only [Fin.val_succ, stateFromIO, i.isLt, ↓reduceDIte, Fin.val_castSucc]

/-! ### 2. Probability Distributions and Capacity -/

/-- i.i.d. `Bern(1/2)` coin distribution on `Fin n → Bool`. -/
noncomputable def coinDist (n : ℕ) : ProbDist (Fin n → Bool) :=
  ProbDist.uniform

lemma coinDist_pmf (n : ℕ) (c : Fin n → Bool) :
    (coinDist n).pmf c = (1 / 2 : ℝ) ^ n := by
  unfold coinDist ProbDist.uniform
  simp [Fintype.card_fun, Fintype.card_bool, one_div, inv_pow]

/-- Output distribution `W_n(· | s₀, x^n)` given fixed initial ball `s₀` and input `x^n`. -/
noncomputable def channelOutDist {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) :
    ProbDist (Fin n → Bool) :=
  (coinDist n).map (trapdoorOut s₀ x)

/-- Joint `(X^n, Y^n)` distribution for input law `P_X` and initial ball `s₀`. -/
noncomputable def channelJointDist {n : ℕ} (s₀ : Bool) (P_X : ProbDist (Fin n → Bool)) :
    ProbDist ((Fin n → Bool) × (Fin n → Bool)) :=
  (P_X.prod (coinDist n)).map (fun xc => (xc.1, trapdoorOut s₀ xc.1 xc.2))

/-- Joint `((B, X^n), Y^n)` distribution for an entering-ball/input law `ν`. -/
noncomputable def channelJointDistB {n : ℕ} (ν : ProbDist (Bool × (Fin n → Bool))) :
    ProbDist ((Bool × (Fin n → Bool)) × (Fin n → Bool)) :=
  (ν.prod (coinDist n)).map (fun bxc => (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2))

/-- Finite-horizon mutual information rate `C_n(s₀) = (1/n) sup_{P_{X^n}} I(X^n; Y^n)`. -/
noncomputable def C_n (s₀ : Bool) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (1 / (n : ℝ)) * sSup { r : ℝ | ∃ P_X : ProbDist (Fin n → Bool),
      r = mutualInfo (channelJointDist s₀ P_X) }

/-- Asymptotic nonfeedback capacity `C_TD` of Blackwell's trapdoor channel.
We define it as `limsup_{n → ∞} C_n(false, n)` and prove in `Joining.lean` that
`C_n(s₀, n) → C_TD` for both `s₀ = false` and `s₀ = true`. -/
noncomputable def C_TD : ℝ :=
  Filter.limsup (fun n => C_n false n) Filter.atTop

lemma mutualInfo_channelJointDist_le_n {n : ℕ} (s₀ : Bool) (P_X : ProbDist (Fin n → Bool)) :
    mutualInfo (channelJointDist s₀ P_X) ≤ (n : ℝ) := by
  have h1 : mutualInfo (channelJointDist s₀ P_X) ≤ shannonEntropy (channelJointDist s₀ P_X).fst := by
    unfold mutualInfo
    have hcond : 0 ≤ condEntropy (channelJointDist s₀ P_X) := condEntropy_nonneg _
    unfold condEntropy at hcond
    linarith
  have h2 : shannonEntropy (channelJointDist s₀ P_X).fst ≤
      log2 (Fintype.card (Fin n → Bool) : ℝ) := shannonEntropy_le_log2_card _
  have hcard : log2 (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2]
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    exact mul_div_cancel_right₀ (n : ℝ) hlog2
  linarith

lemma mutualInfo_le_mul_C_n {n : ℕ} (hn : 0 < n) (s₀ : Bool) (P_X : ProbDist (Fin n → Bool)) :
    mutualInfo (channelJointDist s₀ P_X) ≤ (n : ℝ) * C_n s₀ n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold C_n
  rw [if_neg hn0]
  have hbdd : BddAbove { r : ℝ | ∃ Q : ProbDist (Fin n → Bool),
      r = mutualInfo (channelJointDist s₀ Q) } := by
    refine ⟨(n : ℝ), ?_⟩
    rintro r ⟨Q, rfl⟩
    exact mutualInfo_channelJointDist_le_n s₀ Q
  have hmem : mutualInfo (channelJointDist s₀ P_X) ∈
      { r : ℝ | ∃ Q : ProbDist (Fin n → Bool), r = mutualInfo (channelJointDist s₀ Q) } :=
    ⟨P_X, rfl⟩
  have hle := le_csSup hbdd hmem
  rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hnr), one_mul]
  exact hle

lemma C_n_nonneg (s₀ : Bool) (n : ℕ) : 0 ≤ C_n s₀ n := by
  by_cases hn : n = 0
  · simp [C_n, hn]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let U : ProbDist (Fin n → Bool) := ProbDist.uniform
    have h := mutualInfo_le_mul_C_n hpos s₀ U
    have hmi := mutualInfo_nonneg (channelJointDist s₀ U)
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
    nlinarith

lemma C_n_le_one (s₀ : Bool) (n : ℕ) : C_n s₀ n ≤ 1 := by
  by_cases hn : n = 0
  · simp [C_n, hn]
  · unfold C_n
    rw [if_neg hn]
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hne : ({ r : ℝ | ∃ Q : ProbDist (Fin n → Bool),
        r = mutualInfo (channelJointDist s₀ Q) }).Nonempty :=
      ⟨mutualInfo (channelJointDist s₀ ProbDist.uniform), ProbDist.uniform, rfl⟩
    have hsup : sSup { r : ℝ | ∃ Q : ProbDist (Fin n → Bool),
        r = mutualInfo (channelJointDist s₀ Q) } ≤ (n : ℝ) := by
      apply csSup_le hne
      rintro r ⟨Q, rfl⟩
      exact mutualInfo_channelJointDist_le_n s₀ Q
    calc (1 / (n : ℝ)) * sSup _ ≤ (1 / (n : ℝ)) * (n : ℝ) := by gcongr
      _ = 1 := one_div_mul_cancel (ne_of_gt hnr)

/-- Bitwise complement bijection on `Fin n → Bool`. -/
def bitFlip (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := fun x i => !(x i)
  invFun := fun x i => !(x i)
  left_inv := fun x => by funext i; simp
  right_inv := fun x => by funext i; simp

lemma bitFlip_invol (n : ℕ) (x : Fin n → Bool) : bitFlip n (bitFlip n x) = x :=
  (bitFlip n).left_inv x

lemma channelJointDist_flip {n : ℕ} (s₀ : Bool) (P_X : ProbDist (Fin n → Bool)) :
    mutualInfo (channelJointDist (!s₀) (P_X.map (bitFlip n))) =
      mutualInfo (channelJointDist s₀ P_X) := by
  classical
  let flip := bitFlip n
  have hmap_flip : ∀ x' : Fin n → Bool, (P_X.map flip).pmf x' = P_X.pmf (flip x') := by
    intro x'; unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (flip x')]
    · rw [if_pos (bitFlip_invol n x')]
    · intro a _ hne
      have : flip a ≠ x' := fun h => hne (by rw [← h, bitFlip_invol])
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjoint : channelJointDist (!s₀) (P_X.map flip) =
      (channelJointDist s₀ P_X).map (Prod.map flip flip) := by
    apply probDist_ext; rintro ⟨x, y⟩
    have hL : (channelJointDist (!s₀) (P_X.map flip)).pmf (x, y) =
        ∑ c : Fin n → Bool, if trapdoorOut (!s₀) x c = y then P_X.pmf (flip x) * (coinDist n).pmf c else 0 := by
      unfold channelJointDist ProbDist.map ProbDist.prod; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hpmf := hmap_flip x
        unfold ProbDist.map at hpmf; dsimp only at hpmf
        rw [hpmf]; simp only [Prod.mk.injEq, true_and]
      · intro x' _ hne; apply Finset.sum_eq_zero; intro c _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ((channelJointDist s₀ P_X).map (Prod.map flip flip)).pmf (x, y) =
        ∑ c : Fin n → Bool, if trapdoorOut (!s₀) x c = y then P_X.pmf (flip x) * (coinDist n).pmf c else 0 := by
      unfold channelJointDist ProbDist.map ProbDist.prod Prod.map; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (flip x)]
      · rw [Finset.sum_eq_single (flip y)]
        · rw [if_pos (Prod.ext (bitFlip_invol n x) (bitFlip_invol n y))]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (flip x)]
          · refine Finset.sum_congr rfl fun c _ => ?_
            have hout : trapdoorOut s₀ (flip x) c = flip y ↔ trapdoorOut (!s₀) x c = y := by
              have hnot : ∀ t, trapdoorOut (!s₀) x c t = !(trapdoorOut s₀ (flip x) c t) := by
                intro t
                have h1 := trapdoorOut_not s₀ (flip x) c t
                have h2 : (fun i => !(flip x i)) = x := bitFlip_invol n x
                rw [h2] at h1; exact h1
              constructor
              · intro h; funext t; rw [hnot t, congrFun h t]; simp [flip, bitFlip]
              · intro h; funext t; have ht := congrFun h t; rw [hnot t] at ht
                change trapdoorOut s₀ (flip x) c t = !(y t)
                rw [← ht, Bool.not_not]
            simp only [Prod.mk.injEq, true_and, hout]
          · intro x' _ hne; apply Finset.sum_eq_zero; intro c _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hne
          have : flip y' ≠ y := fun h => hne (by rw [← h, bitFlip_invol])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne
        apply Finset.sum_eq_zero; intro y' _
        have : flip x' ≠ x := fun h => hne (by rw [← h, bitFlip_invol])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
  rw [hjoint]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
    Equiv.prodCongr flip flip
  have h1 : shannonEntropy ((channelJointDist s₀ P_X).map (Prod.map flip flip)) =
      shannonEntropy (channelJointDist s₀ P_X) :=
    shannonEntropy_map_equiv e _
  have hfst : ((channelJointDist s₀ P_X).map (Prod.map flip flip)).fst =
      (channelJointDist s₀ P_X).fst.map flip := by
    apply probDist_ext; intro x
    unfold ProbDist.fst ProbDist.map; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans (∑ b : Fin n → Bool, if flip a = x then (channelJointDist s₀ P_X).pmf (a, b) else 0)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Prod.map_apply, Finset.sum_eq_single (flip b)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h : flip a = x <;> simp [h]
  have hsnd : ((channelJointDist s₀ P_X).map (Prod.map flip flip)).snd =
      (channelJointDist s₀ P_X).snd.map flip := by
    apply probDist_ext; intro y
    unfold ProbDist.snd ProbDist.map; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    trans (∑ a : Fin n → Bool, if flip b = y then (channelJointDist s₀ P_X).pmf (a, b) else 0)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Prod.map_apply, Finset.sum_eq_single (flip a)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h : flip b = y <;> simp [h]
  unfold mutualInfo
  rw [h1, hfst, hsnd, shannonEntropy_map_equiv flip, shannonEntropy_map_equiv flip]

/-- Complement symmetry: `C_n(0) = C_n(1)` for all `n`. -/
theorem C_n_symm (n : ℕ) : C_n false n = C_n true n := by
  by_cases hn : n = 0
  · simp [C_n, hn]
  · unfold C_n
    simp only [hn, ↓reduceIte]
    congr 1
    apply congrArg sSup
    ext r
    constructor
    · rintro ⟨P_X, rfl⟩
      exact ⟨P_X.map (bitFlip n), (channelJointDist_flip false P_X).symm⟩
    · rintro ⟨P_X, rfl⟩
      exact ⟨P_X.map (bitFlip n), (channelJointDist_flip true P_X).symm⟩

/-! ### 3. Lemma 1: Belief Identity (`lem:belief`) -/

/-- Indicator `{0, 1}` as a real number. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma boolToReal_false : boolToReal false = 0 := rfl
@[simp] lemma boolToReal_true : boolToReal true = 1 := rfl

/-- Deterministic belief recursion: `β_0 = s_0`, `β_t = (β_{t-1} + x_t) / 2`. -/
noncomputable def beliefNat {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) : ℕ → ℝ
  | 0 => boolToReal s₀
  | t + 1 =>
    if h : t < n then
      (beliefNat s₀ x t + boolToReal (x ⟨t, h⟩)) / 2
    else
      beliefNat s₀ x t

noncomputable def belief {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : Fin (n + 1)) : ℝ :=
  beliefNat s₀ x t.1

@[simp] lemma belief_zero {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) :
    belief s₀ x 0 = boolToReal s₀ := rfl

lemma belief_succ {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : Fin n) :
    belief s₀ x t.succ = (belief s₀ x t.castSucc + boolToReal (x t)) / 2 := by
  simp only [belief, Fin.val_succ, beliefNat, t.isLt, ↓reduceDIte, Fin.val_castSucc]

lemma belief_mem_Icc {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : Fin (n + 1)) :
    0 ≤ belief s₀ x t ∧ belief s₀ x t ≤ 1 := by
  induction t using Fin.induction with
  | zero => cases s₀ <;> simp [belief_zero]
  | succ i ih =>
    rw [belief_succ]
    cases x i <;> simp [boolToReal] <;> constructor <;> linarith

/-- Indecomposability: `β_t(1) - β_t(0) = 2^{-t}`. -/
lemma belief_diff {n : ℕ} (x : Fin n → Bool) (t : Fin (n + 1)) :
    belief true x t - belief false x t = (1 / 2 : ℝ) ^ (t : ℕ) := by
  induction t using Fin.induction with
  | zero => simp [belief_zero]
  | succ i ih =>
    rw [belief_succ, belief_succ]
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    rw [pow_succ]
    have : (belief true x i.castSucc + boolToReal (x i)) / 2 -
        (belief false x i.castSucc + boolToReal (x i)) / 2 =
        (belief true x i.castSucc - belief false x i.castSucc) / 2 := by ring
    rw [this, ih]
    ring

/-- State `S_t` depends only on the coins strictly before `t`. -/
lemma stateAt_eq_of_coins_lt {n : ℕ} (s₀ : Bool) (x c₁ c₂ : Fin n → Bool)
    (t : Fin (n + 1)) (h : ∀ i : Fin n, i.1 < t.1 → c₁ i = c₂ i) :
    stateAt s₀ x c₁ t = stateAt s₀ x c₂ t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [stateAt_succ, stateAt_succ]
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hci := h i (Nat.lt_succ_self i.1)
    rw [hprev, hci]

/-- Helper: toggling coin `t` leaves `stateAt ... t.castSucc` unchanged. -/
lemma stateAt_update_self {n : ℕ} (s₀ : Bool) (x c : Fin n → Bool) (t : Fin n) (b : Bool) :
    stateAt s₀ x (Function.update c t b) t.castSucc = stateAt s₀ x c t.castSucc := by
  apply stateAt_eq_of_coins_lt
  intro i hi
  have hne : i ≠ t := fun heq => by subst heq; exact Nat.lt_irrefl _ hi
  simp [Function.update, hne]

/-- **Lemma 1 (part 1):** `Pr(S_t = 1 | X^n = x^n) = β_t`. -/
theorem lemma_belief_prob {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : Fin (n + 1)) :
    (∑ c : Fin n → Bool, if stateAt s₀ x c t = true then (coinDist n).pmf c else 0) =
      belief s₀ x t := by
  induction t using Fin.induction with
  | zero =>
    cases s₀
    · simp [stateAt_zero, belief_zero]
    · simp [stateAt_zero, belief_zero, (coinDist n).sum_one]
  | succ i ih =>
    rw [belief_succ]
    -- Split the sum over `c` by the value of coin `c i` using the involution `update c i (! c i)`
    have hsplit : ∀ f : (Fin n → Bool) → ℝ,
        ∑ c : Fin n → Bool, f c =
          (1 / 2 : ℝ) * ∑ c : Fin n → Bool, (f (Function.update c i false) + f (Function.update c i true)) := by
      intro f
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun c => Function.update c i (!(c i))
          invFun := fun c => Function.update c i (!(c i))
          left_inv := fun c => by funext j; by_cases hji : j = i <;> simp [Function.update, hji]
          right_inv := fun c => by funext j; by_cases hji : j = i <;> simp [Function.update, hji] }
      have h1 : ∑ c : Fin n → Bool, (f c + f (e c)) = 2 * ∑ c : Fin n → Bool, f c := by
        rw [Finset.sum_add_distrib, Fintype.sum_equiv e _ _ (fun _ => rfl)]; ring
      have h2 : ∀ c : Fin n → Bool,
          f c + f (e c) = f (Function.update c i false) + f (Function.update c i true) := by
        intro c
        cases hc : c i
        · have hA : Function.update c i false = c := Function.update_eq_self_iff.mpr hc.symm
          have hB : e c = Function.update c i true := by simp [e, hc]
          rw [hA, hB]
        · have hA : Function.update c i true = c := Function.update_eq_self_iff.mpr hc.symm
          have hB : e c = Function.update c i false := by simp [e, hc]
          rw [hA, hB, add_comm]
      simp_rw [← h2, h1]; ring
    rw [hsplit]
    have hterm : ∀ c : Fin n → Bool,
        (if stateAt s₀ x (Function.update c i false) i.succ = true then (coinDist n).pmf (Function.update c i false) else 0) +
        (if stateAt s₀ x (Function.update c i true) i.succ = true then (coinDist n).pmf (Function.update c i true) else 0) =
        (if x i = true then (coinDist n).pmf c else 0) +
        (if stateAt s₀ x c i.castSucc = true then (coinDist n).pmf c else 0) := by
      intro c
      rw [stateAt_succ, stateAt_succ, stateAt_update_self, stateAt_update_self]
      simp [coinDist_pmf]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ih]
    have hxi : (∑ c : Fin n → Bool, if x i = true then (coinDist n).pmf c else 0) = boolToReal (x i) := by
      cases h : x i
      · simp
      · simp [(coinDist n).sum_one]
    rw [hxi]
    ring

/-- Mismatch probability at step `t` equals `|x_t - β_{t-1}|`. -/
lemma mismatch_prob_eq_abs_sub_belief {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) (t : Fin n) :
    (∑ c : Fin n → Bool, if stateAt s₀ x c t.castSucc ≠ x t then (coinDist n).pmf c else 0) =
      |boolToReal (x t) - belief s₀ x t.castSucc| := by
  have hβ := belief_mem_Icc s₀ x t.castSucc
  have hprob := lemma_belief_prob s₀ x t.castSucc
  cases hx : x t
  · rw [boolToReal_false, zero_sub, abs_neg, abs_of_nonneg hβ.1, ← hprob]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases stateAt s₀ x c t.castSucc <;> simp
  · simp only [boolToReal_true, abs_of_nonneg (sub_nonneg.mpr hβ.2)]
    have hsum := (coinDist n).sum_one
    have hsplit : (∑ c : Fin n → Bool, if stateAt s₀ x c t.castSucc = false then (coinDist n).pmf c else 0) +
        (∑ c : Fin n → Bool, if stateAt s₀ x c t.castSucc = true then (coinDist n).pmf c else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases stateAt s₀ x c t.castSucc <;> simp
    have hne : (∑ c : Fin n → Bool, if stateAt s₀ x c t.castSucc ≠ true then (coinDist n).pmf c else 0) =
        ∑ c : Fin n → Bool, if stateAt s₀ x c t.castSucc = false then (coinDist n).pmf c else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      cases stateAt s₀ x c t.castSucc <;> simp
    rw [hne, ← hprob]; linarith

/-- Explicit formula for the output probability `W_n(y^n | s₀, x^n)`:
it is `2^{-m(y)}` if `y` is reachable (where `m(y)` is the number of mismatch steps `S_{t-1} ≠ x_t`),
and `0` otherwise. -/
def isReachableOut {n : ℕ} (s₀ : Bool) (x y : Fin n → Bool) : Prop :=
  ∀ t : Fin n, stateFromIO s₀ x y t.1 = x t → y t = x t

instance {n : ℕ} (s₀ : Bool) (x y : Fin n → Bool) : Decidable (isReachableOut s₀ x y) := by
  unfold isReachableOut; infer_instance

def mismatchCount {n : ℕ} (s₀ : Bool) (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => stateFromIO s₀ x y t.1 ≠ x t)).card

lemma channelOutDist_pmf {n : ℕ} (s₀ : Bool) (x y : Fin n → Bool) :
    (channelOutDist s₀ x).pmf y =
      if isReachableOut s₀ x y then (1 / 2 : ℝ) ^ (mismatchCount s₀ x y) else 0 := by
  -- Prove by induction on `n`? Even simpler: direct bijection with the coins!
  -- For a reachable `y`, at each `t`:
  --   if `S_{t-1} = x_t`, then `y_t = x_t` for BOTH values of `c_t` (2 choices);
  --   if `S_{t-1} ≠ x_t`, then `y_t = S_{t-1}` forces `c_t = false`, `y_t = x_t` forces `c_t = true` (1 choice).
  -- So the number of coin sequences `c` with `trapdoorOut s₀ x c = y` is `2^{n - mismatchCount}`!
  classical
  unfold channelOutDist ProbDist.map
  simp only [coinDist_pmf]
  by_cases hreach : isReachableOut s₀ x y
  · rw [if_pos hreach]
    have hiff : ∀ c : Fin n → Bool,
        trapdoorOut s₀ x c = y ↔
          ∀ t : Fin n, stateFromIO s₀ x y t.1 ≠ x t → c t = (y t == x t) := by
      intro c
      constructor
      · intro hcy t hne
        have hst : stateAt s₀ x c t.castSucc = stateFromIO s₀ x y t.1 := by
          rw [stateAt_eq_stateFromIO, hcy]; rfl
        have hy : trapdoorOut s₀ x c t = y t := congrFun hcy t
        unfold trapdoorOut at hy
        rw [hst] at hy
        cases hst0 : stateFromIO s₀ x y t.1 <;> cases hx0 : x t <;> cases hc0 : c t <;>
          simp_all [trapdoorStep]
      · intro hc
        -- By induction on `t`, show `stateAt s₀ x c t = stateFromIO s₀ x y t` and `trapdoorOut s₀ x c t = y t`
        have hboth : ∀ k : ℕ, (hk : k ≤ n) → stateAt s₀ x c ⟨k, Nat.lt_succ_of_le hk⟩ = stateFromIO s₀ x y k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have hk' : k < n := Nat.lt_of_succ_le hk
            let t : Fin n := ⟨k, hk'⟩
            have hprev : stateAt s₀ x c t.castSucc = stateFromIO s₀ x y k := ih (Nat.le_of_lt hk')
            have hout : trapdoorOut s₀ x c t = y t := by
              unfold trapdoorOut
              rw [hprev]
              by_cases hne : stateFromIO s₀ x y k ≠ x t
              · have hct := hc t hne
                rw [hct]
                cases hst0 : stateFromIO s₀ x y k <;> cases hx0 : x t <;> cases hy0 : y t <;>
                  simp_all [trapdoorStep]
              · push_neg at hne
                have hy := hreach t hne
                rw [hne, trapdoorStep_same, hy]
            have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = t.succ := rfl
            rw [hsucc, stateAt_unifilar, hprev, hout]
            simp only [stateFromIO, hk', ↓reduceDIte, t]
        funext t
        have hprev : stateAt s₀ x c t.castSucc = stateFromIO s₀ x y t.1 := hboth t.1 (Nat.le_of_lt t.2)
        unfold trapdoorOut
        rw [hprev]
        by_cases hne : stateFromIO s₀ x y t.1 ≠ x t
        · have hct := hc t hne
          rw [hct]
          cases hst0 : stateFromIO s₀ x y t.1 <;> cases hx0 : x t <;> cases hy0 : y t <;>
            simp_all [trapdoorStep]
        · push_neg at hne
          have hy := hreach t hne
          rw [hne, trapdoorStep_same, hy]
    -- Count how many `c : Fin n → Bool` satisfy the condition on `Finset.univ.filter (fun t => stateFromIO ... ≠ x t)`
    let S := Finset.univ.filter (fun t : Fin n => stateFromIO s₀ x y t.1 ≠ x t)
    have hsum : (∑ c : Fin n → Bool, if trapdoorOut s₀ x c = y then (1 / 2 : ℝ) ^ n else 0) =
        ((Finset.univ.filter (fun c : Fin n → Bool => ∀ t ∈ S, c t = (y t == x t))).card : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun c : Fin n → Bool => trapdoorOut s₀ x c = y) =
          Finset.univ.filter (fun c : Fin n → Bool => ∀ t ∈ S, c t = (y t == x t)) := by
        ext c; simp [hiff, S]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    -- The filtered set is in bijection with `(Sᶜ → Bool)`, which has cardinality `2^(n - S.card)`
    have hcard : (Finset.univ.filter (fun c : Fin n → Bool => ∀ t ∈ S, c t = (y t == x t))).card =
        2 ^ (n - S.card) := by
      let e : { c : Fin n → Bool // ∀ t ∈ S, c t = (y t == x t) } ≃ ({ t : Fin n // t ∉ S } → Bool) :=
        { toFun := fun c t => c.1 t.1
          invFun := fun g => ⟨fun t => if h : t ∈ S then (y t == x t) else g ⟨t, h⟩,
            fun t ht => by simp [ht]⟩
          left_inv := fun c => by
            ext t; by_cases ht : t ∈ S <;> simp [ht, c.2]
          right_inv := fun g => by
            funext ⟨t, ht⟩; simp [ht] }
      have h1 : (Finset.univ.filter (fun c : Fin n → Bool => ∀ t ∈ S, c t = (y t == x t))).card =
          Fintype.card { c : Fin n → Bool // ∀ t ∈ S, c t = (y t == x t) } := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      have hsc : Fintype.card { t : Fin n // t ∉ S } = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [hsc]
    rw [hcard]
    have hSle : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    change ((2 ^ (n - S.card) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ S.card
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - S.card) * (1 / 2 : ℝ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hSle]
    rw [hpow, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [if_neg hreach]
    apply Finset.sum_eq_zero
    intro c _
    have hne : trapdoorOut s₀ x c ≠ y := by
      intro heq
      apply hreach
      intro t hst
      have hst' : stateAt s₀ x c t.castSucc = x t := by
        rw [stateAt_eq_stateFromIO, heq]; exact hst
      have hy : y t = trapdoorOut s₀ x c t := (congrFun heq t).symm
      rw [hy, trapdoorOut, hst', trapdoorStep_same]
    simp [hne]

/-- **Lemma 1 (part 2):** `H(Y^n | X^n = x^n) = ∑_t Pr(S_{t-1} ≠ x_t) = ∑_t |x_t - β_{t-1}|`. -/
theorem lemma_belief_condEntropy {n : ℕ} (s₀ : Bool) (x : Fin n → Bool) :
    shannonEntropy (channelOutDist s₀ x) =
      ∑ t : Fin n, |boolToReal (x t) - belief s₀ x t.castSucc| := by
  classical
  have h1 : shannonEntropy (channelOutDist s₀ x) =
      ∑ y : Fin n → Bool, (channelOutDist s₀ x).pmf y * (mismatchCount s₀ x y : ℝ) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [channelOutDist_pmf]
    by_cases hreach : isReachableOut s₀ x y
    · rw [if_pos hreach]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ mismatchCount s₀ x y := by positivity
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos)]
      rw [Real.log_pow, one_div, Real.log_inv]
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog2]
    · simp [hreach, negPLogP]
  rw [h1]
  -- Pull back the expectation from `Y^n` to coins `c : Fin n → Bool`
  have hpull : (∑ y : Fin n → Bool, (channelOutDist s₀ x).pmf y * (mismatchCount s₀ x y : ℝ)) =
      ∑ c : Fin n → Bool, (coinDist n).pmf c * (mismatchCount s₀ x (trapdoorOut s₀ x c) : ℝ) := by
    unfold channelOutDist ProbDist.map
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (trapdoorOut s₀ x c)]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpull]
  -- Expand `mismatchCount` as a sum of indicators over `t : Fin n`
  have hmc : ∀ c : Fin n → Bool,
      (mismatchCount s₀ x (trapdoorOut s₀ x c) : ℝ) =
        ∑ t : Fin n, if stateAt s₀ x c t.castSucc ≠ x t then (1 : ℝ) else 0 := by
    intro c
    unfold mismatchCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [stateAt_eq_stateFromIO, Fin.val_castSucc]
    split_ifs <;> simp
  simp_rw [hmc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mismatch_prob_eq_abs_sub_belief]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

/-- **Lemma 1 (part 3):** For every input law `P_{X^n}`,
`H(Y^n | X^n) = ∑_t Pr(S_{t-1} ≠ X_t)`. -/
theorem lemma_belief_inputLaw {n : ℕ} (s₀ : Bool) (P_X : ProbDist (Fin n → Bool)) :
    condEntropy ((channelJointDist s₀ P_X).map Prod.swap) =
      ∑ t : Fin n, ∑ x : Fin n → Bool, P_X.pmf x *
        |boolToReal (x t) - belief s₀ x t.castSucc| := by
  classical
  -- First express `condEntropy ((channelJointDist s₀ P_X).map Prod.swap)` as `∑ x, P_X(x) * H(Y^n | X^n = x)`
  have hfst : (channelJointDist s₀ P_X).fst = P_X := by
    apply probDist_ext; intro x
    unfold channelJointDist ProbDist.fst ProbDist.map ProbDist.prod
    dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hinner : ∀ x' c, (∑ y : Fin n → Bool,
        if (x', trapdoorOut s₀ x' c) = (x, y) then P_X.pmf x' * (coinDist n).pmf c else 0) =
        if x' = x then P_X.pmf x' * (coinDist n).pmf c else 0 := by
      intro x' c
      rw [Finset.sum_eq_single (trapdoorOut s₀ x' c)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hswap_inner : ∀ x', (∑ y : Fin n → Bool, ∑ c : Fin n → Bool,
        if (x', trapdoorOut s₀ x' c) = (x, y) then P_X.pmf x' * (coinDist n).pmf c else 0) =
        ∑ c : Fin n → Bool, if x' = x then P_X.pmf x' * (coinDist n).pmf c else 0 := by
      intro x'; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => hinner x' c
    simp_rw [hinner]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, ← Finset.mul_sum, (coinDist n).sum_one, mul_one]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpmf : ∀ x y : Fin n → Bool,
      (channelJointDist s₀ P_X).pmf (x, y) = P_X.pmf x * (channelOutDist s₀ x).pmf y := by
    intro x y
    unfold channelJointDist channelOutDist ProbDist.map ProbDist.prod
    dsimp only
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Prod.mk.injEq, true_and]
      split_ifs <;> ring
    · intro x' _ hne
      apply Finset.sum_eq_zero; intro c _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcond : condEntropy ((channelJointDist s₀ P_X).map Prod.swap) =
      ∑ x : Fin n → Bool, P_X.pmf x * shannonEntropy (channelOutDist s₀ x) := by
    unfold condEntropy
    rw [shannonEntropy_swap, snd_map_swap, hfst]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp_rw [hpmf]
    have hsplit : ∀ x : Fin n → Bool,
        ∑ y : Fin n → Bool, negPLogP (P_X.pmf x * (channelOutDist s₀ x).pmf y) =
          negPLogP (P_X.pmf x) + P_X.pmf x * ∑ y : Fin n → Bool, negPLogP ((channelOutDist s₀ x).pmf y) := by
      intro x
      by_cases hx : P_X.pmf x ≤ 0
      · have hx0 : P_X.pmf x = 0 := le_antisymm hx (P_X.nonneg x)
        simp [hx0, negPLogP]
      · have hxpos : 0 < P_X.pmf x := lt_of_not_ge hx
        have hterm : ∀ y : Fin n → Bool,
            negPLogP (P_X.pmf x * (channelOutDist s₀ x).pmf y) =
              (channelOutDist s₀ x).pmf y * negPLogP (P_X.pmf x) +
              P_X.pmf x * negPLogP ((channelOutDist s₀ x).pmf y) := by
          intro y
          by_cases hy : (channelOutDist s₀ x).pmf y ≤ 0
          · have hy0 : (channelOutDist s₀ x).pmf y = 0 := le_antisymm hy ((channelOutDist s₀ x).nonneg y)
            simp [hy0, negPLogP]
          · have hypos : 0 < (channelOutDist s₀ x).pmf y := lt_of_not_ge hy
            have hxypos : 0 < P_X.pmf x * (channelOutDist s₀ x).pmf y := mul_pos hxpos hypos
            unfold negPLogP
            rw [if_neg (not_le.mpr hxypos), if_neg (not_le.mpr hxpos), if_neg (not_le.mpr hypos)]
            rw [log2_mul_pos hxpos hypos]
            ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            (channelOutDist s₀ x).sum_one, one_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    ring
  rw [hcond]
  simp_rw [lemma_belief_condEntropy, Finset.mul_sum]
  rw [Finset.sum_comm]

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
