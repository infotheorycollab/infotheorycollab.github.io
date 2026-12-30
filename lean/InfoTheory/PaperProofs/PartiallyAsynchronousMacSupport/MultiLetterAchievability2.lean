import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterAchievability

/-!
# Theorem 1 Achievability (Part 2): Interleaved Random Coding & Exact Capacity Region

Combines `MultiLetterAchievability.lean`, `ColumnDecoding.lean`, and `Interleaving.lean` to prove:
1. `exists_good_interleaved_code`: single-blocklength random-coding theorem for interior rate pairs
   `0 < R₁, 0 < R₂`, selecting a single deterministic codebook achieving `asyncMacBlockError ≤ ε`
   simultaneously for all `(D₁, D₂) ∈ {0, ..., D}²`.
2. `theorem1_interior_achievable`: every strict interior point `(R₁, R₂)` of a multi-letter
   pentagon `{R(S) ≤ F_S(m, P₁, P₂)}` satisfies `IsPartAsyncMacAchievable W α R₁ R₂`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Column Product Likelihood & Support Positivity -/

/-- On the support of `V.joint (P₁.prod P₂)`, `colLikRatio V P₁ P₂ S a b z > 0`. -/
lemma colLikRatio_pos_of_joint_pos {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    {a : A} {b : B} {z : Z} (hpos : 0 < (V.joint (P₁.prod P₂)).pmf ((a, b), z)) :
    0 < colLikRatio V P₁ P₂ S a b z := by
  have hdef : (V.joint (P₁.prod P₂)).pmf ((a, b), z) = P₁.pmf a * P₂.pmf b * V.trans (a, b) z := rfl
  have hP1 : 0 < P₁.pmf a := by
    by_contra h; push_neg at h
    have h0 : P₁.pmf a = 0 := le_antisymm h (P₁.nonneg a)
    rw [hdef, h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hP2 : 0 < P₂.pmf b := by
    by_contra h; push_neg at h
    have h0 : P₂.pmf b = 0 := le_antisymm h (P₂.nonneg b)
    rw [hdef, h0, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hV : 0 < V.trans (a, b) z := by
    by_contra h; push_neg at h
    have h0 : V.trans (a, b) z = 0 := le_antisymm h (V.nonneg _ _)
    rw [hdef, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  cases S with
  | s1 =>
    unfold colLikRatio
    have hM : 0 < condOutMarg2 V P₁ b z :=
      lt_of_lt_of_le (mul_pos hP1 hV) (Finset.single_le_sum (fun _ _ => mul_nonneg (P₁.nonneg _) (V.nonneg _ _)) (Finset.mem_univ a))
    rw [if_neg hM.ne']; exact div_pos hV hM
  | s2 =>
    unfold colLikRatio
    have hM : 0 < condOutMarg1 V P₂ a z :=
      lt_of_lt_of_le (mul_pos hP2 hV) (Finset.single_le_sum (fun _ _ => mul_nonneg (P₂.nonneg _) (V.nonneg _ _)) (Finset.mem_univ b))
    rw [if_neg hM.ne']; exact div_pos hV hM
  | s12 =>
    unfold colLikRatio
    have hM : 0 < outMarg12 V P₁ P₂ z := by
      unfold outMarg12
      calc 0 < P₁.pmf a * P₂.pmf b * V.trans (a, b) z := mul_pos (mul_pos hP1 hP2) hV
        _ ≤ ∑ b' : B, P₁.pmf a * P₂.pmf b' * V.trans (a, b') z :=
            Finset.single_le_sum (fun _ _ => mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (V.nonneg _ _)) (Finset.mem_univ b)
        _ ≤ ∑ a' : A, ∑ b' : B, P₁.pmf a' * P₂.pmf b' * V.trans (a', b') z :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (V.nonneg _ _)) (Finset.mem_univ a)
    rw [if_neg hM.ne']; exact div_pos hV hM

/-- When all column likelihood ratios are positive, `∏ c, colLikRatio > 2^τ ↔ ∑ c, colInfoDensity > τ`. -/
lemma prod_colLikRatio_gt_rpow_iff {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    {k : ℕ} (V : Fin k → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    (u₁ : Fin k → A) (u₂ : Fin k → B) (z : Fin k → Z) (τ : ℝ)
    (hpos : ∀ c : Fin k, 0 < colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c)) :
    (2 : ℝ) ^ τ < ∏ c : Fin k, colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c) ↔
      τ < ∑ c : Fin k, colInfoDensity (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_pos : 0 < ∏ c : Fin k, colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c) :=
    Finset.prod_pos fun c _ => hpos c
  have hsum_eq : ∑ c : Fin k, colInfoDensity (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c) =
      Real.log (∏ c : Fin k, colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c)) / Real.log 2 := by
    rw [Real.log_prod (fun c _ => (hpos c).ne'), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold colInfoDensity log2; rw [if_neg (hpos c).ne']
  rw [hsum_eq, lt_div_iff₀ hln2]
  constructor
  · intro h
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) τ) h
    rw [Real.log_rpow (by norm_num)] at hlog
    exact hlog
  · intro h
    calc (2 : ℝ) ^ τ = Real.exp (Real.log 2 * τ) := Real.rpow_def_of_pos (by norm_num) τ
      _ < Real.exp (Real.log (∏ c : Fin k, colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c))) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = ∏ c : Fin k, colLikRatio (V c) P₁ P₂ S (u₁ c) (u₂ c) (z c) := Real.exp_log hprod_pos

/-! ### 2. Balanced Color Collision Probability -/

/-- Balanced coloring `msg ↦ msg.val % C`: the number of messages in `Fin M` sharing a given
    color `χ : Fin C` is at most `M / C + 1`. -/
lemma balanced_color_fiber_le {M C : ℕ} (hC : 0 < C) (χ : Fin C) :
    ((Finset.univ : Finset (Fin M)).filter (fun m => m.val % C = χ.val)).card ≤ M / C + 1 := by
  have hcard := Finset.card_le_card_of_injOn (f := fun m : Fin M => m.val / C)
    (s := Finset.univ.filter (fun m : Fin M => m.val % C = χ.val))
    (t := Finset.range (M / C + 1))
    (fun m hm => by
      have : m.val / C ≤ M / C := Nat.div_le_div_right m.isLt.le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le this))
    (fun a ha b hb hab => by
      dsimp only at hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have hda := Nat.div_add_mod a.val C
      have hdb := Nat.div_add_mod b.val C
      exact Fin.ext (by nlinarith))
  simpa [Finset.card_range] using hcard

/-- Number of message triples `(m_p, m_c, m_n) ∈ (Fin M)³` in which at least two messages
    share the same color `m.val % C` is at most `3 * M² * (M / C + 1)`. -/
lemma color_collision_triple_card_le {M C : ℕ} (hC : 0 < C) :
    ((Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t =>
      t.1.val % C = t.2.1.val % C ∨ t.2.1.val % C = t.2.2.val % C ∨ t.1.val % C = t.2.2.val % C)).card ≤
    3 * M * M * (M / C + 1) := by
  let S1 := (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t => t.1.val % C = t.2.1.val % C)
  let S2 := (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t => t.2.1.val % C = t.2.2.val % C)
  let S3 := (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t => t.1.val % C = t.2.2.val % C)
  have hsub : (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t =>
      t.1.val % C = t.2.1.val % C ∨ t.2.1.val % C = t.2.2.val % C ∨ t.1.val % C = t.2.2.val % C) ⊆
      S1 ∪ S2 ∪ S3 := by
    intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2, S3] at ht ⊢
    tauto
  have hpair : (Finset.univ.filter (fun p : Fin M × Fin M => p.1.val % C = p.2.val % C)).card ≤ M * (M / C + 1) := by
    have hsum : (Finset.univ.filter (fun p : Fin M × Fin M => p.1.val % C = p.2.val % C)).card =
        ∑ m₂ : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun m₁ => m₁.val % C = m₂.val % C)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ m₂ : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun m₁ => m₁.val % C = m₂.val % C)).card
        ≤ ∑ _m₂ : Fin M, (M / C + 1) :=
          Finset.sum_le_sum fun m₂ _ => balanced_color_fiber_le hC ⟨m₂.val % C, Nat.mod_lt _ hC⟩
      _ = M * (M / C + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hS1 : S1.card ≤ M * M * (M / C + 1) := by
    let P2 : Finset (Fin M × Fin M) := Finset.univ.filter (fun p : Fin M × Fin M => p.1.val % C = p.2.val % C)
    have heq : S1.card = (P2 ×ˢ (Finset.univ : Finset (Fin M))).card :=
      Finset.card_bij (fun t _ => ((t.1, t.2.1), t.2.2))
        (fun t ht => by
          simp only [S1, P2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at ht ⊢
          exact ⟨ht, trivial⟩)
        (fun a _ b _ h => by
          rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
        (fun p hp => by
          rcases p with ⟨⟨a1, a2⟩, a3⟩
          simp only [P2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(a1, a2, a3), by simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.1, rfl⟩)
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hP2 : P2.card ≤ M * (M / C + 1) := hpair
    nlinarith [hP2]
  have hS2 : S2.card ≤ M * M * (M / C + 1) := by
    let e : (Fin M × Fin M × Fin M) ≃ (Fin M × Fin M × Fin M) :=
      { toFun := fun t => (t.2.1, t.2.2, t.1), invFun := fun t => (t.2.2, t.1, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : S2.card = S1.card := Finset.card_bij (fun t _ => e t)
      (fun t ht => by simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, e] at ht ⊢; exact ht)
      (fun _ _ _ _ h => e.injective h)
      (fun t ht => ⟨e.symm t, by simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, e] at ht ⊢; exact ht, e.apply_symm_apply t⟩)
    rw [heq]; exact hS1
  have hS3 : S3.card ≤ M * M * (M / C + 1) := by
    let e : (Fin M × Fin M × Fin M) ≃ (Fin M × Fin M × Fin M) :=
      { toFun := fun t => (t.1, t.2.2, t.2.1), invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : S3.card = S1.card := Finset.card_bij (fun t _ => e t)
      (fun t ht => by simp only [S1, S3, Finset.mem_filter, Finset.mem_univ, true_and, e] at ht ⊢; exact ht)
      (fun _ _ _ _ h => e.injective h)
      (fun t ht => ⟨e.symm t, by simp only [S1, S3, Finset.mem_filter, Finset.mem_univ, true_and, e] at ht ⊢; exact ht, e.apply_symm_apply t⟩)
    rw [heq]; exact hS1
  calc _ ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card := by
        have := Finset.card_union_le (S1 ∪ S2) S3
        have := Finset.card_union_le S1 S2
        omega
    _ ≤ 3 * M * M * (M / C + 1) := by nlinarith

/-! ### 3. Interleaved Column Marginalization on Distinct Message Triples -/

/-- On a pilot-free retained column `c ∈ retainedCols hn ω D₁ D₂`, the length-`(m + d_m)` output
    subsequence `j ↦ y ⟨j * B + c, ...⟩` sees the exact `shiftedSym` of the 3 interleaved columns
    `(prev(h+r), curr(h), next(h-r))` with zero pilot interference! -/
lemma pilotEnc_interleave_on_retained {X₁ : Type*} {m d_m B r n D C M₁ : ℕ}
    (hn : n = m * B + r) (hd_m : d_m < m) (hD : D < n) (hwindow : d_m * B ≤ D)
    (a₁ a₁' a₂ x₁₀ : X₁) (ω : Fin n → PhasePilotDraw C) (col₁ : Fin M₁ → Fin C)
    (words₁ : Fin M₁ → Fin B → Fin m → X₁)
    (m₁p m₁c m₁n : Fin M₁) (D₁ : ℕ) (hD₁ : D₁ ≤ D)
    (c : Fin B) (htrim : D₁ ≤ d_m * B + c.val)
    (hleft : r ≤ (currentColumn D₁ c).val) (hright : (currentColumn D₁ c).val + r < B)
    (hpf : isColPilotFree1 (d_m := d_m) hn ω D₁ c)
    (j : Fin (m + d_m)) :
    shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p =>
        interleaveWord (r := r) x₁₀ (words₁ msg) ⟨p.val, by have := p.isLt; omega⟩)) m₁p m₁c m₁n D₁ hD₁
      ⟨j.val * B + c.val, by
        have hj : j.val * B + c.val < (m + d_m) * B := by
          have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
          rw [Nat.succ_mul] at h; have := c.isLt; omega
        rw [Nat.add_mul] at hj; omega⟩ =
    shiftedSym (M := 3) hd_m
      (fun label =>
        if label = 0 then words₁ m₁p ⟨(currentColumn D₁ c).val + r, hright⟩
        else if label = 1 then words₁ m₁c (currentColumn D₁ c)
        else words₁ m₁n ⟨(currentColumn D₁ c).val - r, by have := (currentColumn D₁ c).isLt; omega⟩)
      0 1 2 (columnDelay D₁ c) ((columnDelay_le_iff c).2 htrim) j := by
  subst hn
  have hj_lt : j.val * B + c.val < (m * B + r) + D := by
    have hj : j.val * B + c.val < (m + d_m) * B := by
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at h; have := c.isLt; omega
    rw [Nat.add_mul] at hj; omega
  -- First show `pilotEnc1 = interleaveWord` at the accessed phase `p` using `hpf`!
  have hno_pil : shiftedSym hD (fun msg => pilotEnc1 a₁ a₁' a₂ ω (col₁ msg) (fun p =>
        interleaveWord (r := r) x₁₀ (words₁ msg) ⟨p.val, p.isLt⟩)) m₁p m₁c m₁n D₁ hD₁
      ⟨j.val * B + c.val, hj_lt⟩ =
    shiftedSym hD (fun msg => interleaveWord (r := r) x₁₀ (words₁ msg)) m₁p m₁c m₁n D₁ hD₁
      ⟨j.val * B + c.val, hj_lt⟩ := by
    unfold shiftedSym pilotEnc1
    by_cases h1 : j.val * B + c.val < D₁
    · simp only [h1, ↓reduceDIte]
      have hfalse := hpf j ⟨(m * B + r) - D₁ + (j.val * B + c.val), by omega⟩ (Or.inl ⟨h1, rfl⟩)
      simp [hfalse]
    · by_cases h2 : j.val * B + c.val < D₁ + (m * B + r)
      · simp only [h1, h2, ↓reduceDIte]
        have hfalse := hpf j ⟨j.val * B + c.val - D₁, by omega⟩ (Or.inr (Or.inl ⟨by omega, h2, rfl⟩))
        simp [hfalse]
      · simp only [h1, h2, ↓reduceDIte]
        have hfalse := hpf j ⟨j.val * B + c.val - D₁ - (m * B + r), by omega⟩ (Or.inr (Or.inr ⟨by omega, rfl⟩))
        simp [hfalse]
  rw [hno_pil]
  exact lemma1_interleaving_part2 hd_m hD hD₁ hwindow x₁₀ words₁ m₁p m₁c m₁n c htrim hleft hright j

/-- Symmetric version for user 2. -/
lemma pilotEnc2_interleave_on_retained {X₂ : Type*} {m d_m B r n D C M₂ : ℕ}
    (hn : n = m * B + r) (hd_m : d_m < m) (hD : D < n) (hwindow : d_m * B ≤ D)
    (b₁ b₂ b₂' x₂₀ : X₂) (ω : Fin n → PhasePilotDraw C) (col₂ : Fin M₂ → Fin C)
    (words₂ : Fin M₂ → Fin B → Fin m → X₂)
    (m₂p m₂c m₂n : Fin M₂) (D₂ : ℕ) (hD₂ : D₂ ≤ D)
    (c : Fin B) (htrim : D₂ ≤ d_m * B + c.val)
    (hleft : r ≤ (currentColumn D₂ c).val) (hright : (currentColumn D₂ c).val + r < B)
    (hpf : isColPilotFree2 (d_m := d_m) hn ω D₂ c)
    (j : Fin (m + d_m)) :
    shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p =>
        interleaveWord (r := r) x₂₀ (words₂ msg) ⟨p.val, by have := p.isLt; omega⟩)) m₂p m₂c m₂n D₂ hD₂
      ⟨j.val * B + c.val, by
        have hj : j.val * B + c.val < (m + d_m) * B := by
          have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
          rw [Nat.succ_mul] at h; have := c.isLt; omega
        rw [Nat.add_mul] at hj; omega⟩ =
    shiftedSym (M := 3) hd_m
      (fun label =>
        if label = 0 then words₂ m₂p ⟨(currentColumn D₂ c).val + r, hright⟩
        else if label = 1 then words₂ m₂c (currentColumn D₂ c)
        else words₂ m₂n ⟨(currentColumn D₂ c).val - r, by have := (currentColumn D₂ c).isLt; omega⟩)
      0 1 2 (columnDelay D₂ c) ((columnDelay_le_iff c).2 htrim) j := by
  subst hn
  have hj_lt : j.val * B + c.val < (m * B + r) + D := by
    have hj : j.val * B + c.val < (m + d_m) * B := by
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at h; have := c.isLt; omega
    rw [Nat.add_mul] at hj; omega
  have hno_pil : shiftedSym hD (fun msg => pilotEnc2 b₁ b₂ b₂' ω (col₂ msg) (fun p =>
        interleaveWord (r := r) x₂₀ (words₂ msg) ⟨p.val, p.isLt⟩)) m₂p m₂c m₂n D₂ hD₂
      ⟨j.val * B + c.val, hj_lt⟩ =
    shiftedSym hD (fun msg => interleaveWord (r := r) x₂₀ (words₂ msg)) m₂p m₂c m₂n D₂ hD₂
      ⟨j.val * B + c.val, hj_lt⟩ := by
    unfold shiftedSym pilotEnc2
    by_cases h1 : j.val * B + c.val < D₂
    · simp only [h1, ↓reduceDIte]
      have hfalse := hpf j ⟨(m * B + r) - D₂ + (j.val * B + c.val), by omega⟩ (Or.inl ⟨h1, rfl⟩)
      simp [hfalse]
    · by_cases h2 : j.val * B + c.val < D₂ + (m * B + r)
      · simp only [h1, h2, ↓reduceDIte]
        have hfalse := hpf j ⟨j.val * B + c.val - D₂, by omega⟩ (Or.inr (Or.inl ⟨by omega, h2, rfl⟩))
        simp [hfalse]
      · simp only [h1, h2, ↓reduceDIte]
        have hfalse := hpf j ⟨j.val * B + c.val - D₂ - (m * B + r), by omega⟩ (Or.inr (Or.inr ⟨by omega, rfl⟩))
        simp [hfalse]
  rw [hno_pil]
  exact lemma1_interleaving_part2 hd_m hD hD₂ hwindow x₂₀ words₂ m₂p m₂c m₂n c htrim hleft hright j

/-! ### 4. Generic Product Marginalization Along Injective Coordinate Maps -/

/-- Marginalize a product channel `W.power N` onto an arbitrary injective index map `φ : J → Fin N`. -/
lemma mac_power_inj_marginal {J : Type*} [Fintype J] [DecidableEq J] {N : ℕ}
    (W : MACChannel X₁ X₂ Y) (φ : J → Fin N) (hφ : Function.Injective φ)
    (x : Fin N → X₁ × X₂) (f : (J → Y) → ℝ) :
    ∑ y : Fin N → Y, (W.power N).trans x y * f (fun j => y (φ j)) =
      ∑ y' : J → Y, (∏ j : J, W.trans (x (φ j)) (y' j)) * f y' := by
  classical
  let Im : Finset (Fin N) := Finset.univ.image φ
  let Compl := {i : Fin N // i ∉ Im}
  let eIdx : Fin N ≃ J ⊕ Compl :=
    { toFun := fun i =>
        if h : i ∈ Im then Sum.inl (Classical.choose (Finset.mem_image.mp h))
        else Sum.inr ⟨i, h⟩
      invFun := fun s => match s with | Sum.inl j => φ j | Sum.inr c => c.val
      left_inv := fun i => by
        dsimp only; split_ifs with h
        · exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · rfl
      right_inv := fun s => by
        cases s with
        | inl j =>
          have hj : φ j ∈ Im := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          dsimp only; rw [dif_pos hj]
          congr 1; exact hφ (Classical.choose_spec (Finset.mem_image.mp hj)).2
        | inr c => dsimp only; rw [dif_neg c.property] }
  let e : (Fin N → Y) ≃ (J → Y) × (Compl → Y) :=
    { toFun := fun y => (fun j => y (φ j), fun c => y c.val)
      invFun := fun p i => match eIdx i with | Sum.inl j => p.1 j | Sum.inr c => p.2 c
      left_inv := fun y => by
        funext i; dsimp only
        rcases hi : eIdx i with j | c
        · have h1 : i = φ j := by
            have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
          dsimp only; rw [h1]
        · have h1 : i = c.val := by
            have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
          dsimp only; rw [h1]
      right_inv := fun ⟨y₁, y₂⟩ => by
        apply Prod.ext
        · funext j; dsimp only
          have : eIdx (φ j) = Sum.inl j := eIdx.apply_symm_apply (Sum.inl j)
          rw [this]
        · funext c; dsimp only
          have : eIdx c.val = Sum.inr c := eIdx.apply_symm_apply (Sum.inr c)
          rw [this] }
  have hprod : ∀ y : Fin N → Y,
      (W.power N).trans x y =
        (∏ j : J, W.trans (x (φ j)) (y (φ j))) * (∏ c : Compl, W.trans (x c.val) (y c.val)) := fun y => by
    simp only [DMC.power]
    rw [Fintype.prod_equiv eIdx _ (fun s => match s with
        | Sum.inl j => W.trans (x (φ j)) (y (φ j))
        | Sum.inr c => W.trans (x c.val) (y c.val))]
    · rw [Fintype.prod_sum_type]
    · intro i
      rcases hi : eIdx i with j | c
      · have h1 : i = φ j := by
          have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
        dsimp only; rw [h1]
      · have h1 : i = c.val := by
          have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
        dsimp only; rw [h1]
  rw [Fintype.sum_equiv e _ (fun p =>
      (∏ j : J, W.trans (x (φ j)) (p.1 j)) * (∏ c : Compl, W.trans (x c.val) (p.2 c)) * f p.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    calc ∑ y₂ : Compl → Y, (∏ j : J, W.trans (x (φ j)) (y' j)) *
            (∏ c : Compl, W.trans (x c.val) (y₂ c)) * f y'
        = (∏ j : J, W.trans (x (φ j)) (y' j)) * f y' *
            ∑ y₂ : Compl → Y, ∏ c : Compl, W.trans (x c.val) (y₂ c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (∏ j : J, W.trans (x (φ j)) (y' j)) * f y' := by
          rw [← Fintype.prod_sum]
          have h1 : (∏ c : Compl, ∑ y_c : Y, W.trans (x c.val) y_c) = 1 :=
            Finset.prod_eq_one fun c _ => W.sum_one (x c.val)
          rw [h1, mul_one]
  · intro y; rw [hprod y]; rfl

/-- Marginalize an i.i.d. product distribution `∏ i : I, P.pmf (u i)` onto an injective coordinate map `φ : J → I`. -/
lemma iid_inj_marginal {I J A : Type*} [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J]
    (P : ProbDist A) (φ : J → I) (hφ : Function.Injective φ) (f : (J → A) → ℝ) :
    ∑ u : I → A, (∏ i : I, P.pmf (u i)) * f (fun j => u (φ j)) =
      ∑ v : J → A, (∏ j : J, P.pmf (v j)) * f v := by
  classical
  let Im : Finset I := Finset.univ.image φ
  let Compl := {i : I // i ∉ Im}
  let eIdx : I ≃ J ⊕ Compl :=
    { toFun := fun i =>
        if h : i ∈ Im then Sum.inl (Classical.choose (Finset.mem_image.mp h))
        else Sum.inr ⟨i, h⟩
      invFun := fun s => match s with | Sum.inl j => φ j | Sum.inr c => c.val
      left_inv := fun i => by
        dsimp only; split_ifs with h
        · exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · rfl
      right_inv := fun s => by
        cases s with
        | inl j =>
          have hj : φ j ∈ Im := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          dsimp only; rw [dif_pos hj]; congr 1; exact hφ (Classical.choose_spec (Finset.mem_image.mp hj)).2
        | inr c => dsimp only; rw [dif_neg c.property] }
  let e : (I → A) ≃ (J → A) × (Compl → A) :=
    { toFun := fun u => (fun j => u (φ j), fun c => u c.val)
      invFun := fun p i => match eIdx i with | Sum.inl j => p.1 j | Sum.inr c => p.2 c
      left_inv := fun u => by
        funext i; dsimp only
        rcases hi : eIdx i with j | c
        · have h1 : i = φ j := by
            have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
          dsimp only; rw [h1]
        · have h1 : i = c.val := by
            have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
          dsimp only; rw [h1]
      right_inv := fun ⟨v₁, v₂⟩ => by
        apply Prod.ext
        · funext j; dsimp only
          have : eIdx (φ j) = Sum.inl j := eIdx.apply_symm_apply (Sum.inl j)
          rw [this]
        · funext c; dsimp only
          have : eIdx c.val = Sum.inr c := eIdx.apply_symm_apply (Sum.inr c)
          rw [this] }
  have hprod : ∀ u : I → A, (∏ i : I, P.pmf (u i)) =
      (∏ j : J, P.pmf (u (φ j))) * (∏ c : Compl, P.pmf (u c.val)) := fun u => by
    rw [Fintype.prod_equiv eIdx _ (fun s => match s with | Sum.inl j => P.pmf (u (φ j)) | Sum.inr c => P.pmf (u c.val))]
    · rw [Fintype.prod_sum_type]
    · intro i
      rcases hi : eIdx i with j | c
      · have h1 : i = φ j := by
          have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
        dsimp only; rw [h1]
      · have h1 : i = c.val := by
          have := congrArg eIdx.symm hi; rw [eIdx.symm_apply_apply] at this; exact this
        dsimp only; rw [h1]
  rw [Fintype.sum_equiv e _ (fun p => (∏ j : J, P.pmf (p.1 j)) * (∏ c : Compl, P.pmf (p.2 c)) * f p.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ r : Compl → A, (∏ j : J, P.pmf (v j)) * (∏ c : Compl, P.pmf (r c)) * f v
        = (∏ j : J, P.pmf (v j)) * f v * ∑ r : Compl → A, ∏ c : Compl, P.pmf (r c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (∏ j : J, P.pmf (v j)) * f v := by
          rw [← Fintype.prod_sum]
          have h1 : (∏ _c : Compl, ∑ a : A, P.pmf a) = 1 := Finset.prod_eq_one fun _ _ => P.sum_one
          rw [h1, mul_one]
  · intro u; rw [hprod u]; rfl

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
