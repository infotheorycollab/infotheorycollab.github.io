import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.SchurOpt
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearMinimax

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 5.1: Heavy-Coset Quotient, Augmented-Entropy Pair Cover,
    and Conditioned-Hash Exponential Bound for Binary Linear 3-LDCs (Lemma 9 & Theorem 3) -/

/-- Binary linear code `C(x)_j = ⟨x, g_j⟩ mod 2` from generator columns `g_j ∈ F_2^k`. -/
def linCode {k n : ℕ} (g : Fin n → (Fin k → ZMod 2)) (x : Fin k → Bool) (j : Fin n) : Bool :=
  decide ((∑ i : Fin k, (if x i then (1 : ZMod 2) else 0) * g j i) = 1)

/-- Conditioned-hash curve `F(a) = 1 - 3a + 6a^2 - 4 T(a)`. -/
noncomputable def linF (a : ℝ) : ℝ :=
  1 - 3 * a + 6 * a ^ 2 - 4 * schurT a

/-- Critical threshold `δ_* = 1 / √24 ≈ 0.204124`. -/
noncomputable def deltaStar : ℝ := 1 / Real.sqrt 24

/-- Linear adaptive threshold `P_lin(δ) = F(min(δ, δ_*))`. -/
noncomputable def Plin (δ : ℝ) : ℝ := linF (min δ deltaStar)

/-! #### Analytical properties of `Plin` -/

lemma deltaStar_bounds : (1 : ℝ) / 5 < deltaStar ∧ deltaStar < 1 / 4 := by
  unfold deltaStar
  have hpos : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hpos, one_mul, one_mul]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [div_lt_div_iff₀ hpos (by norm_num), one_mul, one_mul]
    rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma schurT_ge_three_quarters_sq {a : ℝ} (ha0 : 0 < a) :
    (3 : ℝ) / 4 * a ^ 2 ≤ schurT a := by
  unfold schurT
  rw [if_neg (not_le.mpr ha0)]
  have hp := pDyadic_pos ha0
  nlinarith [sq_nonneg (3 * a - 4 * pDyadic a)]

lemma linF_on_eighth_to_deltaStar {a : ℝ} (ha1 : 1 / 8 ≤ a) (ha2 : a ≤ 1 / 4) :
    linF a = 3 / 4 - 6 * a ^ 2 := by
  unfold linF
  have hT := schurT_eq_of_dyadic_decomp (a := a) (p := 1 / 8) ⟨-3, by norm_num⟩ ha1 (by linarith)
  rw [hT]; ring

theorem Plin_eq_half_of_ge {δ : ℝ} (hδ : deltaStar ≤ δ) : Plin δ = 1 / 2 := by
  unfold Plin
  rw [min_eq_right hδ]
  have hb := deltaStar_bounds
  rw [linF_on_eighth_to_deltaStar (by linarith) hb.2.le]
  unfold deltaStar
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num

theorem Plin_at_fifth : Plin (1 / 5) = 51 / 100 := by
  unfold Plin
  have hb := deltaStar_bounds
  rw [min_eq_left hb.1.le, linF_on_eighth_to_deltaStar (by norm_num) (by norm_num)]
  norm_num

theorem Plin_lt_Pgm {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : Plin δ < Pgm δ := by
  by_cases hle : δ ≤ deltaStar
  · unfold Plin linF Pgm
    rw [min_eq_left hle]
    have hT := schurT_ge_three_quarters_sq hδ0
    have hcube : δ ^ 3 < (3 / 4 : ℝ) * δ ^ 2 := by
      have : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      nlinarith
    have hgm : (1 + (1 - 2 * δ) ^ 3) / 2 = 1 - 3 * δ + 6 * δ ^ 2 - 4 * δ ^ 3 := by ring
    rw [hgm]; linarith
  · push Not at hle
    rw [Plin_eq_half_of_ge hle.le]
    unfold Pgm
    have : 0 < (1 - 2 * δ) ^ 3 := pow_pos (by linarith) 3
    linarith

lemma linF_ge_half {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ deltaStar) : 1 / 2 ≤ linF a := by
  have hds := deltaStar_bounds
  by_cases h8 : 1 / 8 ≤ a
  · rw [linF_on_eighth_to_deltaStar h8 (by linarith)]
    have hsq : a ^ 2 ≤ deltaStar ^ 2 := sq_le_sq' (by linarith) ha1
    have hds2 : deltaStar ^ 2 = 1 / 24 := by
      unfold deltaStar; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
    linarith
  · push Not at h8
    -- On [0, 1/8], schurT a ≤ a^2, so linF a ≥ 1 - 3a + 2 a^2 ≥ 1 - 3/8 > 1/2
    unfold linF
    have hTle : schurT a ≤ a ^ 2 := by
      by_cases ha0' : a = 0
      · subst ha0'; simp [schurT]
      · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
        unfold schurT; rw [if_neg (not_le.mpr hap)]
        have hb := pDyadic_bounds hap
        nlinarith
    nlinarith

lemma Plin_continuousOn : ContinuousOn Plin (Set.Ici 0) := by
  -- linF is Lipschitz (hence continuous) on [0, 1], since schurT is 3-Lipschitz on [0, 1]!
  have hT_cont : ContinuousOn schurT (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / 3, by linarith, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := schurT_lipschitz hy.1 hy.2 hx.1 hx.2
    linarith
  have hF_cont : ContinuousOn linF (Set.Icc 0 1) := by
    unfold linF
    exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).sub (continuousOn_const.mul hT_cont))
  unfold Plin
  have hmin_cont : ContinuousOn (fun δ : ℝ => min δ deltaStar) (Set.Ici 0) :=
    (continuous_id.min continuous_const).continuousOn
  have hmaps : Set.MapsTo (fun δ : ℝ => min δ deltaStar) (Set.Ici 0) (Set.Icc 0 1) := by
    intro δ hδ
    have hds := deltaStar_bounds
    exact ⟨le_min hδ (by linarith), (min_le_right _ _).trans (by linarith)⟩
  exact hF_cont.comp hmin_cont hmaps

/-! #### Elementary binary entropy inequality `h_2(t) ≥ 2 min(t, 1 - t)` -/

/-- Binary entropy in bits: `h_2(p) = -p log_2 p - (1-p) log_2 (1-p)` (with `0 log 0 = 0`). -/
noncomputable def binEntBit (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p)

/-- Concavity lower bound `h_2(t) ≥ 2 min(t, 1 - t)` for `t ∈ [0, 1]`. -/
lemma binEntBit_ge_two_min {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ binEntBit t := by
  -- By symmetry h_2(t) = h_2(1 - t), assume t ≤ 1/2
  have hsym : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ binEntBit u := by
    intro u hu0 hu1
    by_cases hu0eq : u = 0
    · subst hu0eq; unfold binEntBit; simp
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      -- Use concavity of h_2 on [0, 1/2]: h_2(0) = 0, h_2(1/2) = 1, or directly:
      -- -u log_2 u - (1-u) log_2 (1-u) ≥ 2 u ↔ u log_2(1/(4u)) + (1-u) log_2(1/(1-u)) ≥ 0
      -- Wait: even simpler! By strict concavity of x ↦ -x ln x on [0, ∞):
      -- Mathlib has `Real.concaveOn_neg_mul_log`!
      -- Apply it to `f(x) = -x log x - (1-x) log(1-x)` at `0` and `1/2` with weights `1 - 2u` and `2u`!
      have hconc1 : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => -(x * Real.log x)) :=
        Real.convexOn_mul_log.neg
      have h1 := hconc1.2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
      have h2 := hconc1.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.log_zero, Real.log_one, neg_zero] at h1 h2
      have hmid1 : 2 * u * (1 / 2 : ℝ) = u := by ring
      have hmid2 : (1 - 2 * u) * (1 : ℝ) + 2 * u * (1 / 2 : ℝ) = 1 - u := by ring
      rw [hmid1] at h1; rw [hmid2] at h2
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hloghalf] at h1 h2
      have hsum : 2 * u * Real.log 2 ≤ -(u * Real.log u) - (1 - u) * Real.log (1 - u) := by linarith
      unfold binEntBit Real.logb
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hrhs : -(u * (Real.log u / Real.log 2)) - (1 - u) * (Real.log (1 - u) / Real.log 2) =
          (-(u * Real.log u) - (1 - u) * Real.log (1 - u)) / Real.log 2 := by ring
      rw [hrhs, le_div_iff₀ hlog2]
      exact hsum
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]; exact hsym t ht0 ht
  · push Not at ht
    rw [min_eq_right (by linarith)]
    have h1 := hsym (1 - t) (by linarith) (by linarith)
    unfold binEntBit at h1 ⊢
    have hsub : 1 - (1 - t) = t := by ring
    rw [hsub] at h1
    linarith

/-! #### Lemma 9: Heavy-Coset Quotient and Augmented-Entropy Pair Cover -/

/-- Shannon entropy in bits of a finite random variable `X : α → β` under uniform law on `α`. -/
noncomputable def unifEntropyBit {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : α → β) : ℝ :=
  -∑ b : β,
    let p : ℝ := ((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)
    p * Real.logb 2 p

/-- Conditional Shannon entropy `H_2(X | Y) = H_2(X, Y) - H_2(Y)` under uniform law on `α`. -/
noncomputable def unifCondEntropyBit {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (X : α → β) (Y : α → γ) : ℝ :=
  unifEntropyBit (fun a => (X a, Y a)) - unifEntropyBit Y

/-- Entropy of any random variable on a nonempty `α` is at most `log_2 |α|`. -/
lemma unifEntropyBit_le_logb_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hα : 0 < Fintype.card α) (X : α → β) :
    unifEntropyBit X ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  unfold unifEntropyBit
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For each b with count c_b ≥ 1, -p_b log_2 p_b = p_b log_2(N / c_b) ≤ p_b log_2 N!
  have hsum_p : ∑ b : β, ((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter,
        Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), Finset.card_univ, div_self hN.ne']
  calc -∑ b : β,
          (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ))
      = ∑ b : β,
          -((((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ))) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ b : β,
          (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (Fintype.card α : ℝ) := by
        apply Finset.sum_le_sum; intro b _
        set c := (Finset.univ.filter fun a : α => X a = b).card
        by_cases hc : c = 0
        · simp [hc]
        · have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)
          have hcp : (0 : ℝ) < (c : ℝ) := by linarith
          rw [Real.logb_div hcp.ne' hN.ne']
          have hlogc : 0 ≤ Real.logb 2 (c : ℝ) := Real.logb_nonneg (by norm_num) hc1
          have hpnn : 0 ≤ (c : ℝ) / (Fintype.card α : ℝ) := div_nonneg hcp.le hN.le
          nlinarith
    _ = Real.logb 2 (Fintype.card α : ℝ) := by rw [← Finset.sum_mul, hsum_p, one_mul]

/-- Explicit formula for conditional entropy `H_2(X | W)` in terms of joint/marginal counts. -/
lemma unifCondEntropyBit_eq {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (hα : 0 < Fintype.card α) (X : α → β) (W : α → ι) :
    unifCondEntropyBit X W =
      -(∑ x : β, ∑ w : ι,
        (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
        Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) /
          ((Finset.univ.filter fun a : α => W a = w).card : ℝ))) := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  unfold unifCondEntropyBit unifEntropyBit
  dsimp only
  rw [Fintype.sum_prod_type]
  have heq_f : ∀ x w, (Finset.univ.filter fun a : α => (X a, W a) = (x, w)) =
      (Finset.univ.filter fun a : α => X a = x ∧ W a = w) := by
    intro x w; ext a; simp [Prod.mk.injEq]
  simp_rw [heq_f]
  have hsum_w : ∀ w : ι,
      ∑ x : β, ((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) =
      ((Finset.univ.filter fun a : α => W a = w).card : ℝ) := by
    classical
    intro w
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro x1 _ x2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.1.symm.trans h2.1)
  rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]
  congr 1
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro w _
  set c2 := (Finset.univ.filter fun a : α => W a = w).card
  by_cases hc2 : c2 = 0
  · have hc1 : ∀ x : β, (Finset.univ.filter fun a : α => X a = x ∧ W a = w).card = 0 := by
      intro x
      have hsub : (Finset.univ.filter fun a : α => X a = x ∧ W a = w) ⊆
          (Finset.univ.filter fun a : α => W a = w) := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
      have := Finset.card_le_card hsub; omega
    simp [hc2, hc1]
  · have hc2p : (0 : ℝ) < (c2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc2)
    have hterm : ∑ x : β,
        (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
        Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (c2 : ℝ)) =
        (∑ x : β,
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ))) -
        ((c2 : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((c2 : ℝ) / (Fintype.card α : ℝ)) := by
      have h1 : ∀ x : β,
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (c2 : ℝ)) =
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) -
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 ((c2 : ℝ) / (Fintype.card α : ℝ)) := by
        intro x
        set c1 := (Finset.univ.filter fun a : α => X a = x ∧ W a = w).card
        by_cases hc1 : c1 = 0
        · simp [hc1]
        · have hc1p : (0 : ℝ) < (c1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc1)
          rw [Real.logb_div hc1p.ne' hc2p.ne', Real.logb_div hc1p.ne' hN.ne', Real.logb_div hc2p.ne' hN.ne']
          ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, hsum_w w]
    rw [hterm]

/-- Conditioning reduces entropy (Gibbs / log-sum inequality):
    if `Z = f ∘ Y`, then `H_2(X | Y) ≤ H_2(X | Z)` (specifically `H_2(X | Y, W) ≤ H_2(X | Y)`). -/
lemma unifCondEntropyBit_mono {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (hα : 0 < Fintype.card α)
    (X : α → β) (Y : α → γ) (f : γ → δ) :
    unifCondEntropyBit X Y ≤ unifCondEntropyBit X (fun a => f (Y a)) := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cXY (x : β) (y : γ) : ℕ := (Finset.univ.filter fun a : α => X a = x ∧ Y a = y).card
  let cY (y : γ) : ℕ := (Finset.univ.filter fun a : α => Y a = y).card
  let cXZ (x : β) (z : δ) : ℕ := (Finset.univ.filter fun a : α => X a = x ∧ f (Y a) = z).card
  let cZ (z : δ) : ℕ := (Finset.univ.filter fun a : α => f (Y a) = z).card
  have hsum_cXY_x : ∀ y : γ, ∑ x : β, cXY x y = cY y := by
    classical
    intro y
    simp only [cXY, cY]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro x1 _ x2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hsum_cXY_y : ∀ x : β, ∀ z : δ, ∑ y ∈ Finset.univ.filter (fun y => f y = z), cXY x y = cXZ x z := by
    classical
    intro x z
    simp only [cXY, cXZ]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hx, hya⟩ => ⟨hx, hya ▸ hy⟩, fun ⟨hx, hfz⟩ => ⟨Y a, hfz, hx, rfl⟩⟩
    · intro y1 _ y2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.2.symm.trans h2.2)
  have hsum_cY_z : ∀ z : δ, ∑ y ∈ Finset.univ.filter (fun y => f y = z), cY y = cZ z := by
    classical
    intro z
    simp only [cY, cZ]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hya⟩ => hya ▸ hy, fun hfz => ⟨Y a, hfz, rfl⟩⟩
    · intro y1 _ y2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [unifCondEntropyBit_eq hα X Y, unifCondEntropyBit_eq hα X (fun a => f (Y a))]
  change -(∑ x : β, ∑ y : γ, ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ))) ≤
      -(∑ x : β, ∑ z : δ, ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)))
  -- Now prove ∑_{x,y} (cXY/N) log_2(cXY/cY) ≥ ∑_{x,z} (cXZ/N) log_2(cXZ/cZ) via ln t ≤ t - 1!
  suffices hdiff : 0 ≤ ∑ x : β, ∑ y : γ,
      ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
      (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) by
    have hsplit_z : ∑ x : β, ∑ y : γ,
        ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
        ∑ x : β, ∑ z : δ,
        ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro z _
      have hconst : ∀ y ∈ Finset.univ.filter (fun y => f y = z),
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)) := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, hsum_cXY_y x z]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    rw [hsplit_z] at hdiff
    change -(∑ x : β, ∑ y : γ, ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ))) ≤
      -(∑ x : β, ∑ z : δ, ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)))
    linarith
  -- Apply -ln(q/p) ≥ 1 - q/p to q/p = (cXZ/cZ) / (cXY/cY) = (cXZ * cY) / (cXY * cZ)
  have hterm : ∀ x : β, ∀ y : γ,
      ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) ≤
      ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
        (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) := by
    intro x y
    by_cases h0 : cXY x y = 0
    · simp only [h0, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) := by positivity
      linarith
    · have hcXYp : (0 : ℝ) < (cXY x y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hcYp : (0 : ℝ) < (cY y : ℝ) := by
        have hle : cXY x y ≤ cY y := by
          rw [← hsum_cXY_x y]; exact Finset.single_le_sum (f := fun x => cXY x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have hcXZp : (0 : ℝ) < (cXZ x (f y) : ℝ) := by
        have hle : cXY x y ≤ cXZ x (f y) := by
          rw [← hsum_cXY_y x (f y)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have hcZp : (0 : ℝ) < (cZ (f y) : ℝ) := by
        have hle : cY y ≤ cZ (f y) := by
          rw [← hsum_cY_z (f y)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact lt_of_lt_of_le hcYp (by exact_mod_cast hle)
      set r : ℝ := ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) / ((cXY x y : ℝ) / (cY y : ℝ))
      have hrp : 0 < r := by positivity
      have hlog := Real.log_le_sub_one_of_pos hrp
      have hlog_eq : Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
          -Real.log r / Real.log 2 := by
        unfold Real.logb
        rw [← sub_div, ← Real.log_div (div_pos hcXYp hcYp).ne' (div_pos hcXZp hcZp).ne',
            ← Real.log_inv, inv_div]
      rw [hlog_eq]
      have h1 : (1 - r) * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) ≤
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * (-Real.log r / Real.log 2) := by
        have hnn : 0 ≤ (cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - r ≤ -Real.log r) hnn
        have hrhs : -Real.log r * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) =
            ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * (-Real.log r / Real.log 2) := by ring
        linarith
      have hlhs : (1 - r) * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) =
          ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) /
          ((Fintype.card α : ℝ) * Real.log 2) := by
        simp only [r]; field_simp [hcXYp.ne', hcYp.ne', hcZp.ne', hN.ne', hlog2.ne']
      linarith
  have hsum_zero : ∑ x : β, ∑ y : γ,
      ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) = 0 := by
    simp_rw [← Finset.sum_div]
    suffices h0 : ∑ x : β, ∑ y : γ, ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) = 0 by
      rw [h0, zero_div]
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_sub_distrib,
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro z _
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => f y = z), (cXY x y : ℝ) = (cXZ x z : ℝ) := by
      rw [← Nat.cast_sum, hsum_cXY_y x z]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y => f y = z), (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) =
        (cXZ x z : ℝ) := by
      have hc : ∀ y ∈ Finset.univ.filter (fun y => f y = z),
          (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) = ((cXZ x z : ℝ) / (cZ z : ℝ)) * (cY y : ℝ) := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]; ring
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ← Nat.cast_sum, hsum_cY_z z]
      by_cases hz : cZ z = 0
      · have hxz : cXZ x z = 0 := by
          have hsub : (Finset.univ.filter fun a : α => X a = x ∧ f (Y a) = z) ⊆
              (Finset.univ.filter fun a : α => f (Y a) = z) := fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          have hle : cXZ x z ≤ cZ z := Finset.card_le_card hsub
          omega
        simp [hz, hxz]
      · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)
    rw [h1, h2, sub_self]
  calc (0 : ℝ) = ∑ x : β, ∑ y : γ,
          ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) :=
        hsum_zero.symm
    _ ≤ ∑ x : β, ∑ y : γ,
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
          (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y

open Classical in
/-- **Lemma 9, Part 1 (Heavy-Coset Quotient)**:
    Given generator columns `g_1, ..., g_n ∈ F_2^k` and `τ > 0`, there exists a subspace
    `W ⊆ F_2^k` of dimension `≤ 1/τ` such that in `F_2^k / W`, every nonzero coset occurs
    strictly fewer than `τ n` times. -/
theorem lem_linear_quotient {k n : ℕ} (hn : 0 < n) (g : Fin n → (Fin k → ZMod 2)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule (ZMod 2) (Fin k → ZMod 2),
      (Module.finrank (ZMod 2) W : ℝ) ≤ 1 / τ ∧
      ∀ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 →
        ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n := by
  have htn : 0 < τ * n := mul_pos hτ (Nat.cast_pos.mpr hn)
  -- Strong induction on the number of columns outside W
  suffices h : ∀ (m : ℕ) (W : Submodule (ZMod 2) (Fin k → ZMod 2)),
      (Finset.univ.filter fun j : Fin n => g j ∉ W).card = m →
      (Module.finrank (ZMod 2) W : ℝ) * (τ * n) ≤ ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) →
      ∃ W' : Submodule (ZMod 2) (Fin k → ZMod 2),
        (Module.finrank (ZMod 2) W' : ℝ) * (τ * n) ≤ (n : ℝ) ∧
        ∀ v : (Fin k → ZMod 2) ⧸ W', v ≠ 0 →
          ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n by
    obtain ⟨W, hdim, hlight⟩ := h (Finset.univ.filter fun j : Fin n => g j ∉ (⊥ : Submodule (ZMod 2) (Fin k → ZMod 2))).card
      ⊥ rfl (by simp)
    refine ⟨W, ?_, hlight⟩
    have h1 : (Module.finrank (ZMod 2) W : ℝ) ≤ (n : ℝ) / (τ * n) := (le_div_iff₀ htn).mpr hdim
    have h2 : (n : ℝ) / (τ * n) = 1 / τ := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn', hτ.ne']
    linarith
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W hm hinv
    by_cases hheavy : ∃ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 ∧
        τ * n ≤ ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ)
    · rcases hheavy with ⟨v, hv0, hvcard⟩
      have hpos_card : 0 < (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card := by
        exact_mod_cast lt_of_lt_of_le htn hvcard
      rcases Finset.card_pos.mp hpos_card with ⟨j0, hj0⟩
      have hgj0_eq : Submodule.Quotient.mk (g j0) = v := (Finset.mem_filter.mp hj0).2
      have hgj0_not : g j0 ∉ W := by
        intro hmem; apply hv0; rw [← hgj0_eq]; exact (Submodule.Quotient.mk_eq_zero W).mpr hmem
      set W1 : Submodule (ZMod 2) (Fin k → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {g j0}
      -- Every j with mk (g j) = v has g j ∉ W and g j ∈ W1!
      have hsub_in : (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v) ⊆
          (Finset.univ.filter fun j : Fin n => g j ∈ W1) \ (Finset.univ.filter fun j : Fin n => g j ∈ W) := by
        intro j hj
        have hjeq : Submodule.Quotient.mk (g j) = v := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ j, ?_⟩, fun h => hv0 (hjeq ▸ (Submodule.Quotient.mk_eq_zero W).mpr h.2)⟩
        have hdiff : g j - g j0 ∈ W := (Submodule.Quotient.eq W).mp (hjeq.trans hgj0_eq.symm)
        have hsum : g j = (g j - g j0) + g j0 := by abel
        rw [hsum]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have hW_le : W ≤ W1 := le_sup_left
      have hcard_inc : (Finset.univ.filter fun j : Fin n => g j ∈ W).card +
          (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card ≤
          (Finset.univ.filter fun j : Fin n => g j ∈ W1).card := by
        have h1 := Finset.card_le_card hsub_in
        have hsubW : (Finset.univ.filter fun j : Fin n => g j ∈ W) ⊆
            (Finset.univ.filter fun j : Fin n => g j ∈ W1) := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hW_le (Finset.mem_filter.mp hj).2⟩
        rw [Finset.card_sdiff_of_subset hsubW] at h1
        have := Finset.card_le_card hsubW
        omega
      have hrank : Module.finrank (ZMod 2) W1 ≤ Module.finrank (ZMod 2) W + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) {g j0})
        have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g j0}) ≤ 1 := by
          have h1 := finrank_span_le_card (R := ZMod 2) ({g j0} : Set (Fin k → ZMod 2))
          simpa using h1
        have hW1 : Module.finrank (ZMod 2) W1 = Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) {g j0}) := rfl
        omega
      have hlt_m : (Finset.univ.filter fun j : Fin n => g j ∉ W1).card < m := by
        have htot1 : (Finset.univ.filter fun j : Fin n => g j ∈ W).card +
            (Finset.univ.filter fun j : Fin n => g j ∉ W).card = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin n => g j ∈ W)
        have htot2 : (Finset.univ.filter fun j : Fin n => g j ∈ W1).card +
            (Finset.univ.filter fun j : Fin n => g j ∉ W1).card = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin n => g j ∈ W1)
        omega
      have hinv1 : (Module.finrank (ZMod 2) W1 : ℝ) * (τ * n) ≤
          ((Finset.univ.filter fun j : Fin n => g j ∈ W1).card : ℝ) := by
        have hr' : (Module.finrank (ZMod 2) W1 : ℝ) ≤ (Module.finrank (ZMod 2) W : ℝ) + 1 := by
          exact_mod_cast hrank
        have hc' : ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) +
            ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) ≤
            ((Finset.univ.filter fun j : Fin n => g j ∈ W1).card : ℝ) := by
          exact_mod_cast hcard_inc
        nlinarith
      exact ih _ hlt_m W1 rfl hinv1
    · push Not at hheavy
      refine ⟨W, ?_, hheavy⟩
      have hle : ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      linarith

/-- `unifEntropyBit` is invariant under post-composition with an equivalence. -/
lemma unifEntropyBit_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (X : α → β) (e : β ≃ γ) :
    unifEntropyBit (e ∘ X) = unifEntropyBit X := by
  unfold unifEntropyBit
  congr 1
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro b _
  have hfilt : (Finset.univ.filter fun a : α => (e ∘ X) a = e b) =
      (Finset.univ.filter fun a : α => X a = b) := by
    ext a; simp [Function.comp]
  rw [hfilt]

/-- `unifEntropyBit` of a map into a `Subsingleton` is `0`. -/
lemma unifEntropyBit_subsingleton {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Subsingleton β] (hα : 0 < Fintype.card α) (X : α → β) :
    unifEntropyBit X = 0 := by
  unfold unifEntropyBit
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero; intro b _
  have hfilt : (Finset.univ.filter fun a : α => X a = b) = Finset.univ := by
    ext a; simp [Subsingleton.elim (X a) b]
  dsimp only
  rw [hfilt, Finset.card_univ, div_self hN, Real.logb_one, mul_zero]

/-- Chain rule for `unifEntropyBit` on `Fin d → ZMod 2`. -/
lemma unifEntropyBit_chain_rule {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {d : ℕ} (L : α → (Fin d → ZMod 2)) :
    ∑ r : Fin d,
      unifCondEntropyBit (fun a => decide (L a r = 1))
        (fun a (j : Fin r.1) => L a ⟨j.1, lt_trans j.2 r.2⟩) =
    unifEntropyBit L := by
  let pref : (m : ℕ) → m ≤ d → α → (Fin m → ZMod 2) :=
    fun m hm a j => L a ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  have hstep : ∀ (r : Fin d),
      unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
      unifEntropyBit (pref (r.1 + 1) r.2) - unifEntropyBit (pref r.1 r.2.le) := by
    intro r
    unfold unifCondEntropyBit
    congr 1
    -- Bijection between `Bool × (Fin r.1 → ZMod 2)` and `Fin (r.1 + 1) → ZMod 2`
    let e : (Bool × (Fin r.1 → ZMod 2)) ≃ (Fin (r.1 + 1) → ZMod 2) :=
      { toFun := fun p j => if hj : j.1 < r.1 then p.2 ⟨j.1, hj⟩ else (if p.1 then 1 else 0)
        invFun := fun f => (decide (f ⟨r.1, Nat.lt_succ_self r.1⟩ = 1),
          fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        left_inv := by
          rintro ⟨b, f⟩
          ext
          · simp only [Nat.lt_irrefl, ↓reduceDIte]
            cases b <;> simp
          · simp
        right_inv := by
          intro f
          ext j
          by_cases hj : j.1 < r.1
          · simp [hj]
          · have hjlt : j.1 < r.1 + 1 := j.2
            have hjeq : j = ⟨r.1, Nat.lt_succ_self r.1⟩ := Fin.ext (by dsimp; omega)
            subst hjeq
            simp only [Nat.lt_irrefl, ↓reduceDIte]
            have hz : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
            exact hz _ }
    have hcomp : pref (r.1 + 1) r.2 = e ∘ (fun a => (decide (L a r = 1), pref r.1 r.2.le a)) := by
      ext a j
      simp only [Function.comp, e, Equiv.coe_fn_mk, pref]
      by_cases hj : j.1 < r.1
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have hjlt : j.1 < r.1 + 1 := j.2
        have hjeq : (⟨j.1, lt_of_lt_of_le j.2 r.2⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
        rw [hjeq]
        have hz : ∀ z : ZMod 2, z = (if decide (z = 1) = true then (1 : ZMod 2) else 0) := by decide
        exact hz _
    rw [hcomp, unifEntropyBit_comp_equiv]
  -- Telescope via Fin.sum_univ_eq_sum_range
  let F : ℕ → ℝ := fun m => if hm : m ≤ d then unifEntropyBit (pref m hm) else 0
  have hsum : ∑ r : Fin d, unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
      ∑ m ∈ Finset.range d, (F (m + 1) - F m) := by
    have hrew : ∑ r : Fin d, unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
        ∑ r : Fin d, (if hr : r.1 < d then unifCondEntropyBit (fun a => decide (L a ⟨r.1, hr⟩ = 1)) (pref r.1 hr.le) else 0) := by
      apply Finset.sum_congr rfl; intro r _
      simp only [r.2, ↓reduceDIte]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun m =>
      if hm : m < d then unifCondEntropyBit (fun a => decide (L a ⟨m, hm⟩ = 1)) (pref m hm.le) else 0)]
    apply Finset.sum_congr rfl; intro m hm
    have hmd : m < d := Finset.mem_range.mp hm
    simp only [hmd, ↓reduceDIte, hstep ⟨m, hmd⟩, F, Nat.succ_le_of_lt hmd, hmd.le]
  rw [hsum, Finset.sum_range_sub]
  simp only [F, le_refl, Nat.zero_le, ↓reduceDIte]
  rw [unifEntropyBit_subsingleton hα (pref 0 (Nat.zero_le d)), sub_zero]

/-- Sum of leave-one-out conditional entropies is bounded by the joint entropy `H_2(L)`. -/
lemma unifCondEntropyBit_sum_update_le {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {d : ℕ} (L : α → (Fin d → ZMod 2)) :
    ∑ r : Fin d, unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) ≤
    unifEntropyBit L := by
  rw [← unifEntropyBit_chain_rule hα L]
  apply Finset.sum_le_sum; intro r _
  let proj : (Fin d → ZMod 2) → (Fin r.1 → ZMod 2) := fun v j => v ⟨j.1, lt_trans j.2 r.2⟩
  have hcomp : (fun p (j : Fin r.1) => L p ⟨j.1, lt_trans j.2 r.2⟩) =
      fun p => proj (Function.update (L p) r 0) := by
    ext p j
    have hne : (⟨j.1, lt_trans j.2 r.2⟩ : Fin d) ≠ r := by
      intro h; have := congr_arg Fin.val h; exact Nat.ne_of_lt j.2 this
    simp [proj, Function.update_of_ne hne]
  rw [hcomp]
  exact unifCondEntropyBit_mono hα (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) proj

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma linearIndepOn_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : V} (hv : v ≠ 0) : LinearIndepOn (ZMod 2) id ({v} : Set V) := by
  classical
  rw [linearIndepOn_iff']
  intro s g hsub hsum i hi
  have hiv : i = v := Set.mem_singleton_iff.mp (hsub hi)
  subst hiv
  have hs_eq : s = {i} := by
    ext x; constructor
    · intro hx; exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub hx))
    · intro hx; rw [Finset.mem_singleton.mp hx]; exact hi
  rw [hs_eq, Finset.sum_singleton] at hsum
  rcases zmod2_cases (g i) with h0 | h1
  · exact h0
  · rw [h1, one_smul] at hsum; exact absurd hsum hv

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Lemma 9, Part 2 (Augmented-Entropy Pair Cover)**:
    Given `g_1, ..., g_n ∈ F_2^k` (`n ≥ 1`), `τ, γ > 0`, and `k > 1/τ + 2 log_2(2n) / γ`,
    there exist a subspace `W ⊆ F_2^k` of dimension `≤ 1/τ` with every nonzero coset in `F_2^k / W`
    occurring `< τ n` times, a coordinate `i : Fin k` whose standard basis vector `e_i` has nonzero
    projection `b` in `F_2^k / W`, and a set `S ⊆ Fin n` with `|S| < γ n / 2` such that among
    `j ∉ S`, no projected label equals `b` and no two projected labels sum to `b`. -/
theorem lem_linear_cover {k n : ℕ} (hn : 0 < n) (g : Fin n → (Fin k → ZMod 2))
    {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hk : 1 / τ + 2 * Real.logb 2 (2 * n) / γ < (k : ℝ)) :
    ∃ (W : Submodule (ZMod 2) (Fin k → ZMod 2)) (i : Fin k) (S : Finset (Fin n)),
      (Module.finrank (ZMod 2) W : ℝ) ≤ 1 / τ ∧
      (∀ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 →
        ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n) ∧
      (Submodule.Quotient.mk (Pi.single i (1 : ZMod 2)) : (Fin k → ZMod 2) ⧸ W) ≠ 0 ∧
      (S.card : ℝ) < γ * n / 2 ∧
      (∀ j : Fin n, j ∉ S →
        (Submodule.Quotient.mk (g j) : (Fin k → ZMod 2) ⧸ W) ≠
        Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))) ∧
      (∀ j1 j2 : Fin n, j1 ∉ S → j2 ∉ S →
        (Submodule.Quotient.mk (g j1) : (Fin k → ZMod 2) ⧸ W) +
        Submodule.Quotient.mk (g j2) ≠
        Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))) := by
  obtain ⟨W, hWdim, hWlight⟩ := lem_linear_quotient hn g hτ
  let V0 := (Fin k → ZMod 2) ⧸ W
  set d := Module.finrank (ZMod 2) V0
  have hd_eq : d + Module.finrank (ZMod 2) W = k := by
    have h := Submodule.finrank_quotient_add_finrank W
    simpa [V0, d, Module.finrank_pi] using h
  have hd_gt : 2 * Real.logb 2 (2 * n) / γ < (d : ℝ) := by
    have hkd : (d : ℝ) + (Module.finrank (ZMod 2) W : ℝ) = (k : ℝ) := by exact_mod_cast hd_eq
    linarith
  have hlog_pos : 0 < Real.logb 2 (2 * n) := by
    apply Real.logb_pos (by norm_num)
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd_gt
    exact_mod_cast this
  -- Extract a basis of V0 from the projected standard basis vectors
  let projE : Fin k → V0 := fun i => Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))
  have hspan_top : Submodule.span (ZMod 2) (Set.range projE) = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W v
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change Submodule.mkQ W x ∈ Submodule.span (ZMod 2) (Set.range projE)
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range projE)
  have hs_top : Submodule.span (ZMod 2) s = ⊤ := hs_span.trans hspan_top
  let B0 : Module.Basis s (ZMod 2) V0 := Module.Basis.mk hs_ind (by simpa [Subtype.range_coe] using le_of_eq hs_top.symm)
  have hcard_s : Fintype.card s = d := by
    have := Module.finrank_eq_card_basis B0
    omega
  let es : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let B : Module.Basis (Fin d) (ZMod 2) V0 := B0.reindex es.symm
  have hB_in_range : ∀ r : Fin d, ∃ i : Fin k, projE i = B r := by
    intro r
    have hmem : (es r : V0) ∈ Set.range projE := hs_sub (es r).2
    rcases hmem with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simpa [B, B0, Module.Basis.reindex_apply, Equiv.symm_symm] using hi
  -- Augmented positions Fin n ⊕ Fin n (card 2n)
  let L : Fin n ⊕ Fin n → (Fin d → ZMod 2) := fun p =>
    match p with
    | Sum.inl j => B.repr (Submodule.Quotient.mk (g j))
    | Sum.inr _ => 0
  let a : (Fin d → ZMod 2) → ℕ := fun u =>
    (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u).card
  -- For each r : Fin d, define the cover set S_r ⊆ Fin n and count C_r
  let S_of (r : Fin d) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n =>
      let u := L (Sum.inl j)
      let u0 := Function.update u r 0
      if a u0 < a (u0 + Pi.single r 1) then u r = 0 else u r = 1
  -- Key property 1: S_of r covers 1- and 2-position representations of B r
  have hS_no1 : ∀ (r : Fin d) (j : Fin n), j ∉ S_of r →
      (Submodule.Quotient.mk (g j) : V0) ≠ B r := by
    intro r j hj heq
    apply hj
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and]
    have hL : L (Sum.inl j) = Pi.single r 1 := by
      simp only [L, heq, B.repr_self]; ext t; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hu0 : Function.update (L (Sum.inl j)) r 0 = 0 := by
      rw [hL]; ext t; by_cases htr : t = r <;> simp [htr, Pi.single_apply]
    have ha0 : n ≤ a 0 := by
      have hsub : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) ⊆
          Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨j', _, rfl⟩
        simp [L]
      calc n = (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
        _ ≤ a 0 := Finset.card_le_card hsub
    have ha1 : a (Pi.single r 1) ≤ n := by
      have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = Pi.single r 1) ⊆
          Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
        intro p hp
        rcases p with j' | j'
        · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
        · exfalso
          have h0 := (Finset.mem_filter.mp hp).2
          have := congr_fun h0 r
          simp [L, Pi.single_apply] at this
      calc a (Pi.single r 1) ≤ (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card :=
            Finset.card_le_card hsub
        _ = n := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hnotlt : ¬ (a 0 < a (0 + Pi.single r 1)) := by rw [zero_add]; omega
    rw [hu0, if_neg hnotlt, hL, Pi.single_eq_same]
  have hS_no2 : ∀ (r : Fin d) (j1 j2 : Fin n), j1 ∉ S_of r → j2 ∉ S_of r →
      (Submodule.Quotient.mk (g j1) : V0) + Submodule.Quotient.mk (g j2) ≠ B r := by
    intro r j1 j2 hj1 hj2 heq
    have hsumL : L (Sum.inl j1) + L (Sum.inl j2) = Pi.single r 1 := by
      have hrepr : B.repr ((Submodule.Quotient.mk (g j1) : V0) + Submodule.Quotient.mk (g j2)) =
          B.repr (B r) := congr_arg B.repr heq
      rw [map_add, B.repr_self] at hrepr
      ext t
      have ht := Finsupp.ext_iff.mp hrepr t
      simpa [L, Finsupp.single_apply, Pi.single_apply, eq_comm] using ht
    have hu0_eq : Function.update (L (Sum.inl j1)) r 0 = Function.update (L (Sum.inl j2)) r 0 := by
      ext t
      by_cases htr : t = r
      · simp [htr]
      · simp only [Function.update_of_ne htr]
        have ht := congr_fun hsumL t
        simp only [Pi.add_apply, Pi.single_eq_of_ne htr] at ht
        -- In ZMod 2, a + b = 0 ↔ a = b
        rcases zmod2_cases (L (Sum.inl j1) t) with h1 | h1 <;>
          rcases zmod2_cases (L (Sum.inl j2) t) with h2 | h2 <;> simp [h1, h2] at ht ⊢
    have hr_sum : L (Sum.inl j1) r + L (Sum.inl j2) r = 1 := by
      simpa [Pi.single_eq_same] using congr_fun hsumL r
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rw [← hu0_eq] at hj2
    split_ifs at hj1 hj2 with hlt
    · rcases zmod2_cases (L (Sum.inl j1) r) with h1 | h1 <;>
        rcases zmod2_cases (L (Sum.inl j2) r) with h2 | h2 <;> simp [h1, h2] at hj1 hj2 hr_sum
    · rcases zmod2_cases (L (Sum.inl j1) r) with h1 | h1 <;>
        rcases zmod2_cases (L (Sum.inl j2) r) with h2 | h2 <;> simp [h1, h2] at hj1 hj2 hr_sum
  -- Key property 2: |S_of r| = ∑_{u : u r = 0} min (a u) (a (u + e_r))
  let U0 (r : Fin d) : Finset (Fin d → ZMod 2) := Finset.univ.filter fun u => u r = 0
  have hS_card : ∀ r : Fin d,
      (S_of r).card = ∑ u ∈ U0 r, min (a u) (a (u + Pi.single r 1)) := by
    intro r
    have hsplit : (S_of r).card = ∑ u ∈ U0 r,
        (Finset.univ.filter fun j : Fin n =>
          Function.update (L (Sum.inl j)) r 0 = u ∧
          (if a u < a (u + Pi.single r 1) then L (Sum.inl j) r = 0 else L (Sum.inl j) r = 1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [S_of, U0, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨Function.update (L (Sum.inl j)) r 0, by simp, rfl, h⟩,
               fun ⟨u, _, hu, h⟩ => hu ▸ h⟩
      · intro u1 _ u2 _ hne
        exact Finset.disjoint_filter.mpr fun j _ h1 h2 => hne (h1.1.symm.trans h2.1)
    rw [hsplit]
    apply Finset.sum_congr rfl; intro u hu
    have hur : u r = 0 := (Finset.mem_filter.mp hu).2
    -- Helper: for any v ≠ 0, physical count equals augmented count a v
    have hphys : ∀ v : Fin d → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun j : Fin n => L (Sum.inl j) = v).card = a v := by
      intro v hv
      simp only [a]
      have hcard_img := Finset.card_image_of_injective
        (Finset.univ.filter fun j : Fin n => L (Sum.inl j) = v)
        (Sum.inl_injective (α := Fin n) (β := Fin n))
      rw [← hcard_img]
      congr 1; ext p
      rcases p with j | j
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq]
        exact ⟨fun ⟨j', hj', heq⟩ => heq ▸ hj', fun h => ⟨j, h, rfl⟩⟩
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          reduceCtorEq, and_false, exists_false, false_iff]
        intro h; exact hv h.symm
    by_cases hlt : a u < a (u + Pi.single r 1)
    · simp_rw [if_pos hlt]
      rw [min_eq_left hlt.le]
      have hu_ne : u ≠ 0 := by
        intro hu0; subst hu0
        have ha0 : n ≤ a 0 := by
          have hsub : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) ⊆
              Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨j', _, rfl⟩; simp [L]
          calc n = (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card := by
                rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
            _ ≤ a 0 := Finset.card_le_card hsub
        have ha1 : a (0 + Pi.single r 1) ≤ n := by
          have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 + Pi.single r 1) ⊆
              Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
            intro p hp
            rcases p with j' | j'
            · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
            · exfalso; have h0 := (Finset.mem_filter.mp hp).2
              have := congr_fun h0 r; simp [L, Pi.single_apply] at this
          calc a (0 + Pi.single r 1) ≤ (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card :=
                Finset.card_le_card hsub
            _ = n := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hphys u hu_ne]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hup, hjr⟩
        ext t
        by_cases htr : t = r
        · rw [htr, hjr, hur]
        · have := congr_fun hup t; simpa [Function.update_of_ne htr] using this
      · intro heq; rw [heq]; refine ⟨?_, hur⟩
        ext t; by_cases htr : t = r <;> simp [htr, hur]
    · simp_rw [if_neg hlt]
      rw [min_eq_right (le_of_not_gt hlt)]
      have hu1_ne : u + Pi.single r 1 ≠ 0 := by
        intro h; have := congr_fun h r; simp [hur, Pi.single_eq_same] at this
      rw [← hphys (u + Pi.single r 1) hu1_ne]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hup, hjr⟩
        ext t
        by_cases htr : t = r
        · simp [htr, hjr, hur, Pi.single_eq_same]
        · have := congr_fun hup t; simp [Function.update_of_ne htr, Pi.single_eq_of_ne htr] at this ⊢; exact this
      · intro heq; rw [heq]
        refine ⟨?_, by simp [hur, Pi.single_eq_same]⟩
        ext t; by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
  -- Key property 3: Entropy upper bound (S_of r).card ≤ n * H_2(L_r | L_{-r})
  have hCard_ent : ∀ r : Fin d,
      ((S_of r).card : ℝ) ≤
        (n : ℝ) * unifCondEntropyBit (fun p => decide (L p r = 1))
          (fun p => Function.update (L p) r 0) := by
    intro r
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hcard_alpha : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    -- Compute H_2(L_r | L_{-r}) as weighted average of binEntBit
    let Lr : Fin n ⊕ Fin n → Bool := fun p => decide (L p r = 1)
    let Lrest : Fin n ⊕ Fin n → (Fin d → ZMod 2) := fun p => Function.update (L p) r 0
    have hcond_bin : unifCondEntropyBit Lr Lrest =
        ∑ u ∈ U0 r,
          (((a u + a (u + Pi.single r 1) : ℕ) : ℝ) / (2 * n : ℝ)) *
          binEntBit ((a u : ℝ) / ((a u + a (u + Pi.single r 1) : ℕ) : ℝ)) := by
      unfold unifCondEntropyBit unifEntropyBit
      rw [Fintype.sum_prod_type]
      simp only [hcard_alpha, Nat.cast_mul, Nat.cast_ofNat]
      -- For u ∉ U0 r, Lrest p = u is impossible!
      have hrest_zero : ∀ u : Fin d → ZMod 2, u ∉ U0 r →
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u).card = 0 := by
        intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ heq
        apply hu; simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and]
        have := congr_fun heq r; simp [Lrest] at this; exact this.symm
      have hrest_eq : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u).card = a u + a (u + Pi.single r 1) := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        have hdisj : Disjoint (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u)
            (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u + Pi.single r 1) := by
          apply Finset.disjoint_filter.mpr; intro p _ h1 h2
          have := congr_fun (h1.symm.trans h2) r; simp [hur, Pi.single_eq_same] at this
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq
          rcases zmod2_cases (L p r) with hz | hz
          · left; ext t; by_cases htr : t = r
            · simp [htr, hur, hz]
            · have := congr_fun heq t; simpa [Lrest, Function.update_of_ne htr] using this
          · right; ext t; by_cases htr : t = r
            · simp [htr, hur, hz, Pi.single_eq_same]
            · have := congr_fun heq t; simpa [Lrest, Function.update_of_ne htr, Pi.single_eq_of_ne htr] using this
        · simp only [Lrest]
          rintro (h | h) <;> rw [h] <;> ext t <;> by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
      have hpair_false : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (false, u)).card = a u := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Lr, Lrest, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hneq, hup⟩
          ext t; by_cases htr : t = r
          · rw [htr, hur]; rcases zmod2_cases (L p r) with hz | hz <;> simp [hz] at hneq ⊢
          · have := congr_fun hup t; simpa [Function.update_of_ne htr] using this
        · intro h; rw [h]; refine ⟨by simp [hur], ?_⟩
          ext t; by_cases htr : t = r <;> simp [htr, hur]
      have hpair_true : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (true, u)).card = a (u + Pi.single r 1) := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Lr, Lrest, decide_eq_true_eq]
        constructor
        · rintro ⟨heq, hup⟩
          ext t; by_cases htr : t = r
          · simp [htr, heq, hur, Pi.single_eq_same]
          · have := congr_fun hup t; simpa [Function.update_of_ne htr, Pi.single_eq_of_ne htr] using this
        · intro h; rw [h]; refine ⟨by simp [hur, Pi.single_eq_same], ?_⟩
          ext t; by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
      -- Simplify sums over Bool and restrict u to U0 r
      rw [Fintype.sum_bool, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_add_distrib]
      have hrestrict1 : ∀ f : (Fin d → ZMod 2) → ℝ, (∀ u ∉ U0 r, f u = 0) →
          ∑ u : Fin d → ZMod 2, f u = ∑ u ∈ U0 r, f u := by
        intro f hf
        rw [← Finset.sum_subset (Finset.subset_univ (U0 r))]
        intro u _ hu; exact hf u hu
      have hpair_zero : ∀ (b : Bool) (u : Fin d → ZMod 2), u ∉ U0 r →
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (b, u)).card = 0 := by
        intro b u hu
        have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (b, u)) ⊆
            (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u) := fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp ⊢; exact hp.2
        have := Finset.card_le_card hsub; have := hrest_zero u hu; omega
      rw [hrestrict1 _ (fun u hu => by rw [hrest_zero u hu]; simp),
          hrestrict1 _ (fun u hu => by rw [hpair_zero true u hu, hpair_zero false u hu]; simp),
          ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u hu
      rw [hrest_eq u hu, hpair_true u hu, hpair_false u hu]
      set c0 := a u
      set c1 := a (u + Pi.single r 1)
      by_cases hc : c0 + c1 = 0
      · have h0 : c0 = 0 := by omega
        have h1 : c1 = 0 := by omega
        simp [h0, h1, binEntBit]
      · have hcp : (0 : ℝ) < ((c0 + c1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        have hsum_c : ((c0 + c1 : ℕ) : ℝ) = (c0 : ℝ) + (c1 : ℝ) := Nat.cast_add c0 c1
        have hcp' : (c0 : ℝ) + (c1 : ℝ) ≠ 0 := by rw [← hsum_c]; exact hcp.ne'
        have h1sub : 1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
          rw [hsum_c]; field_simp [hcp']; ring
        unfold binEntBit
        rw [h1sub]
        have hterm0 : ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c0 : ℝ) / (2 * n : ℝ)) =
            ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) +
            ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) := by
          by_cases hc0 : c0 = 0
          · simp [hc0]
          · have hc0p : (0 : ℝ) < (c0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
            rw [Real.logb_div hc0p.ne' h2n_pos.ne', Real.logb_div hc0p.ne' hcp.ne',
                Real.logb_div hcp.ne' h2n_pos.ne']; ring
        have hterm1 : ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c1 : ℝ) / (2 * n : ℝ)) =
            ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) +
            ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) := by
          by_cases hc1 : c1 = 0
          · simp [hc1]
          · have hc1p : (0 : ℝ) < (c1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc1)
            rw [Real.logb_div hc1p.ne' h2n_pos.ne', Real.logb_div hc1p.ne' hcp.ne',
                Real.logb_div hcp.ne' h2n_pos.ne']; ring
        rw [hterm0, hterm1, hsum_c]
        field_simp [hcp.ne', h2n_pos.ne']
        ring
    rw [hS_card r, Nat.cast_sum, hcond_bin, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    set c0 := a u
    set c1 := a (u + Pi.single r 1)
    by_cases hc : c0 + c1 = 0
    · have h0 : c0 = 0 := by omega
      have h1 : c1 = 0 := by omega
      simp [h0, h1, binEntBit]
    · have hcp : (0 : ℝ) < ((c0 + c1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have ht0 : 0 ≤ (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by positivity
      have ht1 : (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hcp]; exact_mod_cast Nat.le_add_right c0 c1
      have hbin := binEntBit_ge_two_min ht0 ht1
      have hmin_eq : 2 * min ((c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) (1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) =
          2 * (min c0 c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
        have hcp' : (c0 : ℝ) + (c1 : ℝ) ≠ 0 := by rw [← Nat.cast_add]; exact hcp.ne'
        have h1sub : 1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
          rw [Nat.cast_add]; field_simp [hcp']; ring
        rw [h1sub, min_div_div_right hcp.le, ← Nat.cast_min, mul_div_assoc]
      rw [hmin_eq] at hbin
      have hcoef : (n : ℝ) * (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) = ((c0 + c1 : ℕ) : ℝ) / 2 := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn']
      rw [← mul_assoc, hcoef]
      have h1 := mul_le_mul_of_nonneg_left hbin (by positivity : (0 : ℝ) ≤ ((c0 + c1 : ℕ) : ℝ) / 2)
      have hlhs : ((c0 + c1 : ℕ) : ℝ) / 2 * (2 * (min c0 c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) =
          (min c0 c1 : ℝ) := by
        field_simp [hcp.ne']
      rw [hlhs] at h1
      simpa only [Nat.cast_min] using h1
  -- Sum over r : Fin d using conditioning monotonicity + chain rule
  have hα_pos : 0 < Fintype.card (Fin n ⊕ Fin n) := by simp; omega
  have hsum_S : ∑ r : Fin d, ((S_of r).card : ℝ) ≤ (n : ℝ) * Real.logb 2 (2 * n) := by
    calc ∑ r : Fin d, ((S_of r).card : ℝ)
        ≤ ∑ r : Fin d, (n : ℝ) *
            unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) :=
          Finset.sum_le_sum fun r _ => hCard_ent r
      _ = (n : ℝ) * ∑ r : Fin d,
            unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * unifEntropyBit L :=
          mul_le_mul_of_nonneg_left (unifCondEntropyBit_sum_update_le hα_pos L) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * Real.logb 2 (2 * n) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
          have hle := unifEntropyBit_le_logb_card hα_pos L
          have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by simp; ring
          rwa [hcard] at hle
  -- Pigeonhole: some r : Fin d has (S_of r).card < γ * n / 2
  have hsum_lt : ∑ r : Fin d, ((S_of r).card : ℝ) < ∑ _r : Fin d, (γ * n / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (n : ℝ) * Real.logb 2 (2 * n) < (d : ℝ) * (γ * n / 2) := by
      have h2 := (div_lt_iff₀ hγ).mp hd_gt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      nlinarith
    linarith
  obtain ⟨r, _, hr_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨i, hi⟩ := hB_in_range r
  refine ⟨W, i, S_of r, hWdim, hWlight, ?_, hr_lt, ?_, ?_⟩
  · change projE i ≠ 0; rw [hi]; exact B.ne_zero r
  · intro j hj; change Submodule.Quotient.mk (g j) ≠ projE i; rw [hi]; exact hS_no1 r j hj
  · intro j1 j2 hj1 hj2; change Submodule.Quotient.mk (g j1) + Submodule.Quotient.mk (g j2) ≠ projE i; rw [hi]; exact hS_no2 r j1 j2 hj1 hj2

/-! #### Helper lemmas for Theorem 3 (Conditioned Linear Hash Adversary) -/

/-- Product Bernoulli weight over `V → Bool`. -/
def prodBernWeight {V : Type*} [Fintype V] (p : V → ℝ) (B : V → Bool) : ℝ :=
  ∏ v : V, if B v then p v else 1 - p v

lemma prodBernWeight_nonneg {V : Type*} [Fintype V] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (B : V → Bool) : 0 ≤ prodBernWeight p B := by
  apply Finset.prod_nonneg; intro v _
  cases B v <;> simp <;> linarith [hp v]

lemma sum_prodBernWeight_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (T : Finset V) (g : V → Bool → ℝ) :
    ∑ B : V → Bool, prodBernWeight p B * (∏ v ∈ T, g v (B v)) =
    ∏ v ∈ T, (p v * g v true + (1 - p v) * g v false) := by
  let h : V → Bool → ℝ := fun v b =>
    (if b then p v else 1 - p v) * (if v ∈ T then g v b else 1)
  have hrew : ∀ B : V → Bool,
      prodBernWeight p B * (∏ v ∈ T, g v (B v)) = ∏ v : V, h v (B v) := by
    intro B
    unfold prodBernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · apply Finset.prod_congr rfl; intro v hv; simp [hv]
    · intro v _ hv; simp [hv]
  simp_rw [hrew]
  rw [← Fintype.prod_sum]
  rw [← Finset.prod_subset (Finset.subset_univ T)]
  · apply Finset.prod_congr rfl; intro v hv
    rw [Fintype.sum_bool]; simp [h, hv]
  · intro v _ hv
    rw [Fintype.sum_bool]; simp [h, hv]

lemma sum_prodBernWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    ∑ B : V → Bool, prodBernWeight p B = 1 := by
  simpa using sum_prodBernWeight_mul_prod p ∅ (fun _ _ => 1)

/-- Uniform average of a nonzero linear evaluation over `ZMod 2` is `0`. -/
lemma sum_dual_bitSign_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype (V →ₗ[ZMod 2] ZMod 2)]
    {v : V} (hv : v ≠ 0) :
    ∑ φ : V →ₗ[ZMod 2] ZMod 2, bitSign (decide (φ v = 1)) = 0 := by
  classical
  -- Construct a linear functional ψ with ψ v = 1
  have hlin : LinearIndepOn (ZMod 2) id ({v} : Set V) := linearIndepOn_singleton_zmod2 hv
  let B := Module.Basis.extend hlin
  have hv_mem : v ∈ hlin.extend (Set.subset_univ _) := hlin.subset_extend (Set.subset_univ _) (Set.mem_singleton v)
  let ψ : V →ₗ[ZMod 2] ZMod 2 := B.coord ⟨v, hv_mem⟩
  have hψv : ψ v = 1 := by
    calc ψ v = ψ (B ⟨v, hv_mem⟩) := by simp [B]
      _ = 1 := by simp [ψ, Module.Basis.coord_apply, B.repr_self]
  -- Bijection φ ↦ φ + ψ negates bitSign (decide (φ v = 1))
  let e : (V →ₗ[ZMod 2] ZMod 2) ≃ (V →ₗ[ZMod 2] ZMod 2) := Equiv.addRight ψ
  have hneg : ∑ φ : V →ₗ[ZMod 2] ZMod 2, bitSign (decide (φ v = 1)) =
      -(∑ φ : V →ₗ[ZMod 2] ZMod 2, bitSign (decide (φ v = 1))) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro φ _
    simp only [e, Equiv.coe_addRight, LinearMap.add_apply, hψv]
    rcases zmod2_cases (φ v) with hz | hz <;> simp [hz, bitSign]
  linarith

/-- Surjective linear map between finite modules has uniform fibers, so averaging `F ∘ L`
    over the domain equals averaging `F` over the codomain. -/
lemma avg_comp_surjective_linearMap {A B : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
    [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]
    (L : A →ₗ[ZMod 2] B) (hsurj : Function.Surjective L) (F : B → ℝ) :
    (∑ a : A, F (L a)) / (Fintype.card A : ℝ) = (∑ b : B, F b) / (Fintype.card B : ℝ) := by
  classical
  have hcardB : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcardA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  -- Every fiber L⁻¹(b) has the same cardinality as ker L
  have hfiber : ∀ b : B, (Finset.univ.filter fun a : A => L a = b).card =
      (Finset.univ.filter fun a : A => L a = 0).card := by
    intro b
    obtain ⟨a0, ha0⟩ := hsurj b
    apply Finset.card_bij (fun a _ => a - a0)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_sub, ha, ha0, sub_self]
    · intro a1 _ a2 _ h; exact sub_left_injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨k + a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hk, ha0, zero_add]⟩,
        add_sub_cancel_right k a0⟩
  set K := (Finset.univ.filter fun a : A => L a = 0).card
  have hA_eq : Fintype.card A = Fintype.card B * K := by
    have hsum : ∑ b : B, (Finset.univ.filter fun a : A => L a = b).card = Fintype.card A := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := L)
    rw [← hsum]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum_F : ∑ a : A, F (L a) = (K : ℝ) * ∑ b : B, F b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : A => L a = b), F (L a) = F b := fun a ha => by
      rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber b]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h0 : (0 : A) ∈ Finset.univ.filter fun a : A => L a = 0 := by simp
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  rw [hsum_F, hA_eq, Nat.cast_mul]
  have hBne : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcardB.ne'
  field_simp [hKpos.ne', hBne]

/-- For a nonzero `u : V`, evaluation `H ↦ H u` on `V →ₗ[ZMod 2] W` is surjective. -/
lemma eval_surjective_of_ne_zero {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {u : V} (hu : u ≠ 0) :
    Function.Surjective (fun H : V →ₗ[ZMod 2] W => H u) := by
  classical
  intro w
  have hlin : LinearIndepOn (ZMod 2) id ({u} : Set V) := linearIndepOn_singleton_zmod2 hu
  let B := Module.Basis.extend hlin
  have hu_mem : u ∈ hlin.extend (Set.subset_univ _) := hlin.subset_extend (Set.subset_univ _) (Set.mem_singleton u)
  refine ⟨B.constr (ZMod 2) (fun x => if x.1 = u then w else 0), ?_⟩
  calc B.constr (ZMod 2) (fun x => if x.1 = u then w else 0) u
      = B.constr (ZMod 2) (fun x => if x.1 = u then w else 0) (B ⟨u, hu_mem⟩) := by simp [B]
    _ = w := by rw [Module.Basis.constr_basis]; simp

/-- For distinct nonzero `u1, u2 : V` over `ZMod 2`, joint evaluation `H ↦ (H u1, H u2)` is surjective. -/
lemma eval_pair_surjective_of_distinct_nonzero {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {u1 u2 : V} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hne : u1 ≠ u2) :
    Function.Surjective (fun H : V →ₗ[ZMod 2] W => (H u1, H u2)) := by
  classical
  intro ⟨w1, w2⟩
  let f : Bool → V := fun b => if b then u2 else u1
  have hlin : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_bool] at hc
    simp only [f, ↓reduceIte, Bool.false_eq_true] at hc
    intro b
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (c false) with hcf | hcf <;> rcases h01 (c true) with hct | hct
    · cases b <;> assumption
    · simp [hcf, hct] at hc; exact absurd hc hu2
    · simp [hcf, hct] at hc; exact absurd hc hu1
    · simp [hcf, hct] at hc
      have heq : u2 = u1 := by
        have hadd : u2 + u1 = 0 := hc
        have h2 : u1 + u1 = 0 := by
          rw [← two_smul (ZMod 2) u1]
          change (0 : ZMod 2) • u1 = 0
          simp
        calc u2 = u2 + (u1 + u1) := by rw [h2, add_zero]
          _ = (u2 + u1) + u1 := by abel
          _ = u1 := by rw [hadd, zero_add]
      exact absurd heq.symm hne
  have hset : LinearIndepOn (ZMod 2) id ({u1, u2} : Set V) := by
    have hinj : Function.Injective f := by
      intro b1 b2 h; cases b1 <;> cases b2 <;> simp [f] at h ⊢
      · exact hne h
      · exact hne h.symm
    have hrange : Set.range f = ({u1, u2} : Set V) := by
      ext x; simp [f, eq_comm, or_comm]
    rw [← hrange]
    have h1 := hlin.comp (Equiv.ofInjective f hinj).symm (Equiv.injective _)
    have h2 : f ∘ (Equiv.ofInjective f hinj).symm = ((↑) : Set.range f → V) := by
      ext ⟨y, b, rfl⟩; simp [Equiv.ofInjective_symm_apply]
    rwa [h2] at h1
  let B := Module.Basis.extend hset
  have hu1_mem : u1 ∈ hset.extend (Set.subset_univ _) := hset.subset_extend (Set.subset_univ _) (Set.mem_insert u1 {u2})
  have hu2_mem : u2 ∈ hset.extend (Set.subset_univ _) := hset.subset_extend (Set.subset_univ _) (Set.mem_insert_of_mem u1 rfl)
  refine ⟨B.constr (ZMod 2) (fun x => if x.1 = u1 then w1 else if x.1 = u2 then w2 else 0), ?_⟩
  ext1
  · calc B.constr (ZMod 2) (fun x => if x.1 = u1 then w1 else if x.1 = u2 then w2 else 0) u1
        = B.constr (ZMod 2) (fun x => if x.1 = u1 then w1 else if x.1 = u2 then w2 else 0) (B ⟨u1, hu1_mem⟩) := by simp [B]
      _ = w1 := by rw [Module.Basis.constr_basis]; simp
  · calc B.constr (ZMod 2) (fun x => if x.1 = u1 then w1 else if x.1 = u2 then w2 else 0) u2
        = B.constr (ZMod 2) (fun x => if x.1 = u1 then w1 else if x.1 = u2 then w2 else 0) (B ⟨u2, hu2_mem⟩) := by simp [B]
      _ = w2 := by rw [Module.Basis.constr_basis]; simp [hne.symm]

set_option maxHeartbeats 1600000 in
/-- **Theorem 3 (Conditioned-Hash Exponential Bound for Binary Linear Adaptive 3-LDCs)**:
    For any binary linear code `C : F_2^k → F_2^n` (`k, n ≥ 1`) with an adaptive randomized
    3-query decoder achieving worst-case correctness `≥ s` at corruption radius `δ ∈ (0, 1/2)`,
    and every `0 < ρ < δ` with `Δ := s - Plin ρ > 0`, `γ := δ - ρ`:
    `k ≤ 2 / (Δ γ^2) + 2 log_2(2n) / γ`. -/
theorem thm_linear_hash
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (g : Fin n → (Fin k → ZMod 2))
    (dec : RandAdaptiveDecoder k n 3)
    {δ s ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hLDC : AdaptiveLDC (linCode g) dec δ s)
    (hρ0 : 0 < ρ) (hρδ : ρ < δ)
    (hΔ : 0 < s - Plin ρ) :
    (k : ℝ) ≤ 2 / ((s - Plin ρ) * (δ - ρ) ^ 2) + 2 * Real.logb 2 (2 * n) / (δ - ρ) := by
  classical
  set Δ := s - Plin ρ
  set γ := δ - ρ
  have hγ : 0 < γ := sub_pos.mpr hρδ
  set τ := Δ * γ ^ 2 / 2
  have hτ : 0 < τ := by positivity
  by_contra hk_not
  push Not at hk_not
  have hk_gt : 1 / τ + 2 * Real.logb 2 (2 * n) / γ < (k : ℝ) := by
    have hinv : 1 / τ = 2 / (Δ * γ ^ 2) := by unfold τ; field_simp [hΔ.ne', hγ.ne']
    linarith
  -- Step 1: Heavy-coset quotient and pair cover (Lemma 9)
  obtain ⟨W, i, S, hWdim, hWlight, hb_ne, hScard, hno1, hno2⟩ :=
    lem_linear_cover hn g hτ hγ hk_gt
  let V0 := (Fin k → ZMod 2) ⧸ W
  let proj : Fin n → V0 := fun j => Submodule.Quotient.mk (g j)
  let b : V0 := Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))
  -- Quotient V1 = V0 / span {b} so H ∘ π automatically satisfies H(b) = 0
  let π : V0 →ₗ[ZMod 2] (V0 ⧸ Submodule.span (ZMod 2) {b}) := Submodule.mkQ _
  let V1 := V0 ⧸ Submodule.span (ZMod 2) {b}
  -- Active labels and multiplicities
  let isActive : V0 → Prop := fun v => v ≠ 0 ∧ ∃ j : Fin n, j ∉ S ∧ proj j = v
  let m : V0 → ℕ := fun v => (Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j = v).card
  have hm_lt : ∀ v : V0, isActive v → (m v : ℝ) < τ * n := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j = v) ⊆
        (Finset.univ.filter fun j : Fin n => proj j = v) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hWlight v hv.1)
  have hm_zero_of_not : ∀ v : V0, ¬ isActive v → v ≠ 0 → m v = 0 := by
    intro v hna hv0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; exact hna ⟨hv0, j, h⟩
  have hact_ne_b : ∀ v : V0, isActive v → v ≠ b := by
    rintro v ⟨_, j, hjS, rfl⟩; exact hno1 j hjS
  have hact_sum_ne_b : ∀ v w : V0, isActive v → isActive w → v + w ≠ b := by
    rintro v w ⟨_, j1, hj1, rfl⟩ ⟨_, j2, hj2, rfl⟩; exact hno2 j1 j2 hj1 hj2
  have hπ_ne_zero : ∀ v : V0, isActive v → π v ≠ 0 := by
    intro v hv h0
    have hmem : v ∈ Submodule.span (ZMod 2) {b} := (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rcases zmod2_cases c with rfl | rfl
    · simp at hc; exact hv.1 hc.symm
    · simp at hc; exact hact_ne_b v hv hc.symm
  have hπ_ne_of_ne : ∀ v w : V0, isActive v → isActive w → v ≠ w → π v ≠ π w := by
    intro v w hv hw hvw heq
    have hsub0 : π (v - w) = 0 := by rw [map_sub, heq, sub_self]
    have hmem : v - w ∈ Submodule.span (ZMod 2) {b} := (Submodule.Quotient.mk_eq_zero _).mp hsub0
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    -- In a ZMod 2 module, v - w = v + w
    have hsub_add : v - w = v + w := by
      have h2w : w + w = 0 := by
        rw [← two_smul (ZMod 2) w]
        change (0 : ZMod 2) • w = 0
        simp
      calc v - w = v - w + (w + w) := by rw [h2w, add_zero]
        _ = v + w := by abel
    rcases zmod2_cases c with rfl | rfl
    · simp at hc; exact hvw (sub_eq_zero.mp hc.symm)
    · simp only [one_smul] at hc; rw [hsub_add] at hc; exact hact_sum_ne_b v w hv hw hc.symm
  -- Step 2: Set α = min ρ deltaStar ∈ (0, deltaStar], dimension d ≥ 3, two-point function f
  set α := min ρ deltaStar
  have hds := deltaStar_bounds
  have hα0 : 0 < α := lt_min hρ0 (by linarith)
  have hα_le_ds : α ≤ deltaStar := min_le_right _ _
  have hα_le_ρ : α ≤ ρ := min_le_left _ _
  have hα_lt_quarter : α < 1 / 4 := lt_of_le_of_lt hα_le_ds hds.2
  have hp_pos : 0 < pDyadic α := pDyadic_pos hα0
  have hp_bds := pDyadic_bounds hα0
  -- Express pDyadic α = (2 : ℝ)^(-d) with d ≥ 3
  set m_int : ℤ := ⌊Real.logb 2 α⌋
  have hp_eq_zpow : pDyadic α = (2 : ℝ) ^ m_int := by
    unfold pDyadic
    rw [if_neg (not_le.mpr hα0), one_div, Real.logb_inv, Int.ceil_neg, neg_neg]
  have hm_le : m_int ≤ -3 := by
    -- α < 1/4 → logb 2 α < -2 → ⌊logb 2 α⌋ ≤ -3
    have hlog : Real.logb 2 α < -2 := by
      have h1 : Real.logb 2 α < Real.logb 2 (1 / 4) :=
        Real.logb_lt_logb (by norm_num) hα0 hα_lt_quarter
      have h2 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
        have : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
        rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    have hfl : (m_int : ℝ) ≤ Real.logb 2 α := Int.floor_le _
    have hlt : (m_int : ℝ) < -2 := lt_of_le_of_lt hfl hlog
    have hlt_int : m_int < -2 := by exact_mod_cast hlt
    omega
  set d : ℕ := (-m_int).toNat
  have hd_eq : (d : ℤ) = -m_int := Int.toNat_of_nonneg (by omega)
  have hd_ge3 : 3 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have h2d_eq : (2 : ℝ) ^ d = 1 / pDyadic α := by
    rw [hp_eq_zpow, one_div, ← zpow_neg, ← hd_eq, zpow_natCast]
  have hp_eq_inv : pDyadic α = 1 / (2 : ℝ) ^ d := by
    rw [h2d_eq, one_div_one_div]
  let t0 : Fin d → ZMod 2 := Pi.single ⟨0, hd_pos⟩ 1
  have ht0_ne : t0 ≠ 0 := by
    intro h; have := congr_fun h ⟨0, hd_pos⟩; simp [t0] at this
  let f : (Fin d → ZMod 2) → ℝ := fun u =>
    if u = 0 then 1 else if u = t0 then (α - pDyadic α) / pDyadic α else 0
  have hf_bds : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := by
    intro u; simp only [f]
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · constructor
      · exact div_nonneg (by linarith) hp_pos.le
      · rw [div_le_one hp_pos]; linarith
    · exact ⟨le_refl 0, by norm_num⟩
  have hcard_fd : (Fintype.card (Fin d → ZMod 2) : ℝ) = (2 : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  have hf_mean : (∑ u : Fin d → ZMod 2, f u) / (Fintype.card (Fin d → ZMod 2) : ℝ) = α := by
    have hsum : ∑ u : Fin d → ZMod 2, f u = 1 + (α - pDyadic α) / pDyadic α := by
      have hsub : ({0, t0} : Finset (Fin d → ZMod 2)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair ht0_ne.symm]
        simp [f, ht0_ne]
      · intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [f, hu.1, hu.2]
    rw [hsum, hcard_fd, h2d_eq]
    field_simp [hp_pos.ne']
    ring
  have hf_triple : (∑ p : (Fin d → ZMod 2) × (Fin d → ZMod 2), f p.1 * f p.2 * f (p.1 + p.2)) /
      (Fintype.card ((Fin d → ZMod 2) × (Fin d → ZMod 2)) : ℝ) = schurT α := by
    -- Only (0,0), (0,t0), (t0,0), (t0,t0) have f u * f v * f (u + v) ≠ 0!
    set q := (α - pDyadic α) / pDyadic α
    have hsum : ∑ p : (Fin d → ZMod 2) × (Fin d → ZMod 2), f p.1 * f p.2 * f (p.1 + p.2) =
        1 + 3 * q ^ 2 := by
      let S4 : Finset ((Fin d → ZMod 2) × (Fin d → ZMod 2)) := {(0, 0), (0, t0), (t0, 0), (t0, t0)}
      rw [← Finset.sum_subset (Finset.subset_univ S4)]
      · have h00 : (0, 0) ∉ ({(0, t0), (t0, 0), (t0, t0)} : Finset _) := by
          simp [ht0_ne.symm]
        have h0t : (0, t0) ∉ ({(t0, 0), (t0, t0)} : Finset _) := by
          simp [ht0_ne.symm]
        have ht0 : (t0, 0) ∉ ({(t0, t0)} : Finset _) := by
          simp [ht0_ne.symm]
        have ht0_add : t0 + t0 = 0 := by ext r; simp [t0, CharTwo.add_self_eq_zero]
        simp only [S4, Finset.sum_insert h00, Finset.sum_insert h0t, Finset.sum_insert ht0,
          Finset.sum_singleton]
        simp only [f, ↓reduceIte, ht0_ne, zero_add, add_zero, ht0_add]
        ring
      · intro p _ hp
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        by_cases h1 : p.1 = 0 ∨ p.1 = t0
        · by_cases h2 : p.2 = 0 ∨ p.2 = t0
          · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (Prod.ext h1 h2) hp.1
            · exact absurd (Prod.ext h1 h2) hp.2.1
            · exact absurd (Prod.ext h1 h2) hp.2.2.1
            · exact absurd (Prod.ext h1 h2) hp.2.2.2
          · push Not at h2; simp [f, h2.1, h2.2]
        · push Not at h1; simp [f, h1.1, h1.2]
    rw [hsum, Fintype.card_prod, Nat.cast_mul, hcard_fd, h2d_eq]
    unfold schurT
    rw [if_neg (not_le.mpr hα0)]
    simp only [q]
    field_simp [hp_pos.ne']
  -- Step 3: Hash distribution H : V1 →ₗ[ZMod 2] (Fin d → ZMod 2) and product Bernoulli flips
  let Hash := V1 →ₗ[ZMod 2] (Fin d → ZMod 2)
  haveI : Finite Hash := Finite.of_injective (fun H : Hash => (H : V1 → Fin d → ZMod 2)) DFunLike.coe_injective
  haveI : Fintype Hash := Fintype.ofFinite Hash
  let pH (H : Hash) (v : V0) : ℝ := if isActive v then f (H (π v)) else 0
  have hpH_bds : ∀ H v, 0 ≤ pH H v ∧ pH H v ≤ 1 := by
    intro H v; simp only [pH]; split_ifs
    · exact hf_bds _
    · exact ⟨le_refl 0, by norm_num⟩
  have hH_card_pos : (0 : ℝ) < (Fintype.card Hash : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Hash)⟩)
  -- Marginal mean of pH H v is α for active v
  have hpH_mean : ∀ v : V0, isActive v →
      (∑ H : Hash, pH H v) / (Fintype.card Hash : ℝ) = α := by
    intro v hv
    simp only [pH, if_pos hv]
    let ev : Hash →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun H => H (π v), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective ev := eval_surjective_of_ne_zero (hπ_ne_zero v hv)
    change (∑ H : Hash, f (ev H)) / (Fintype.card Hash : ℝ) = α
    rw [avg_comp_surjective_linearMap ev hsurj f, hf_mean]
  -- Pairwise product mean of pH H v * pH H w is α^2 for distinct active v, w
  have hpH_pair : ∀ v w : V0, isActive v → isActive w → v ≠ w →
      (∑ H : Hash, pH H v * pH H w) / (Fintype.card Hash : ℝ) = α ^ 2 := by
    intro v w hv hw hne
    simp only [pH, if_pos hv, if_pos hw]
    let ev : Hash →ₗ[ZMod 2] ((Fin d → ZMod 2) × (Fin d → ZMod 2)) :=
      { toFun := fun H => (H (π v), H (π w)),
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective ev :=
      eval_pair_surjective_of_distinct_nonzero (hπ_ne_zero v hv) (hπ_ne_zero w hw) (hπ_ne_of_ne v w hv hw hne)
    change (∑ H : Hash, (fun p : (Fin d → ZMod 2) × (Fin d → ZMod 2) => f p.1 * f p.2) (ev H)) / (Fintype.card Hash : ℝ) = α ^ 2
    rw [avg_comp_surjective_linearMap ev hsurj (fun p => f p.1 * f p.2)]
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    have hfact : ∑ u : Fin d → ZMod 2, ∑ u' : Fin d → ZMod 2, f u * f u' =
        (∑ u : Fin d → ZMod 2, f u) * (∑ u' : Fin d → ZMod 2, f u') := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    rw [hfact, mul_div_mul_comm, hf_mean, sq]
  -- Triple product mean for active v1 + v2 + v3 = b
  have hpH_triple : ∀ v1 v2 v3 : V0, isActive v1 → isActive v2 → isActive v3 →
      v1 + v2 + v3 = b →
      (∑ H : Hash, pH H v1 * pH H v2 * pH H v3) / (Fintype.card Hash : ℝ) = schurT α := by
    intro v1 v2 v3 hv1 hv2 hv3 hsum
    have hne12 : v1 ≠ v2 := by
      rintro rfl
      have h2v : v1 + v1 = 0 := by rw [← two_smul (ZMod 2) v1]; change (0 : ZMod 2) • v1 = 0; simp
      rw [h2v, zero_add] at hsum
      exact hact_ne_b v3 hv3 hsum
    have hπ3 : π v3 = π v1 + π v2 := by
      have hπb : π b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton b))
      have h0 : π v1 + π v2 + π v3 = 0 := by rw [← map_add, ← map_add, hsum, hπb]
      have h2 : π v3 + π v3 = 0 := by rw [← two_smul (ZMod 2) (π v3)]; change (0 : ZMod 2) • (π v3) = 0; simp
      calc π v3 = π v3 + 0 := (add_zero _).symm
        _ = π v3 + (π v1 + π v2 + π v3) := by rw [h0]
        _ = (π v1 + π v2) + (π v3 + π v3) := by abel
        _ = π v1 + π v2 := by rw [h2, add_zero]
    simp only [pH, if_pos hv1, if_pos hv2, if_pos hv3, hπ3, map_add]
    let ev : Hash →ₗ[ZMod 2] ((Fin d → ZMod 2) × (Fin d → ZMod 2)) :=
      { toFun := fun H => (H (π v1), H (π v2)),
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective ev :=
      eval_pair_surjective_of_distinct_nonzero (hπ_ne_zero v1 hv1) (hπ_ne_zero v2 hv2)
        (hπ_ne_of_ne v1 v2 hv1 hv2 hne12)
    change (∑ H : Hash, (fun p : (Fin d → ZMod 2) × (Fin d → ZMod 2) => f p.1 * f p.2 * f (p.1 + p.2)) (ev H)) /
        (Fintype.card Hash : ℝ) = schurT α
    rw [avg_comp_surjective_linearMap ev hsurj (fun p => f p.1 * f p.2 * f (p.1 + p.2)), hf_triple]
  -- Step 4: Chebyshev concentration for K(B) = ∑_{v active} m(v) * 1_{B v}
  let K (B : V0 → Bool) : ℝ := ∑ v : V0, if isActive v then (m v : ℝ) * (if B v then 1 else 0) else 0
  let Msum : ℝ := ∑ v : V0, if isActive v then (m v : ℝ) else 0
  have hMsum_le : Msum ≤ (n : ℝ) := by
    have hnat : (∑ v : V0, if isActive v then m v else 0) ≤ n := by
      calc ∑ v : V0, (if isActive v then m v else 0)
          ≤ ∑ v : V0, m v := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
        _ = (Finset.univ.filter fun j : Fin n => j ∉ S).card := by
            have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ.filter fun j : Fin n => j ∉ S)
              (t := Finset.univ) (g := proj)
            simpa [m, Finset.filter_filter] using h
        _ ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hcast : Msum = ((∑ v : V0, if isActive v then m v else 0 : ℕ) : ℝ) := by
      simp only [Msum, Nat.cast_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
    rw [hcast]; exact_mod_cast hnat
  have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun v _ => by
    by_cases hv : isActive v
    · rw [if_pos hv]; exact Nat.cast_nonneg _
    · rw [if_neg hv]
  have hEK : (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * K B) / (Fintype.card Hash : ℝ) =
      α * Msum := by
    have hinner : ∀ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * K B =
        ∑ v : V0, if isActive v then (m v : ℝ) * pH H v else 0 := by
      intro H
      simp only [K, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : isActive v
      · simp_rw [if_pos hv]
        have h1 := sum_prodBernWeight_mul_prod (pH H) {v} (fun _ b => if b then (1 : ℝ) else 0)
        simp only [Finset.prod_singleton, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at h1
        have h2 : ∑ B : V0 → Bool, prodBernWeight (pH H) B * ((m v : ℝ) * (if B v then 1 else 0)) =
            (m v : ℝ) * ∑ B : V0 → Bool, prodBernWeight (pH H) B * (if B v then 1 else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; ring
        rw [h2, h1]
      · simp [hv]
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [Msum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    by_cases hv : isActive v
    · simp_rw [if_pos hv]
      rw [← Finset.mul_sum, mul_div_assoc, hpH_mean v hv]; ring
    · simp [hv]
  -- Second moment / variance of K: E[(K - α Msum)^2] = α (1 - α) ∑_{v active} m_v^2
  have hVarK : (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2) /
      (Fintype.card Hash : ℝ) ≤ τ * (n : ℝ) ^ 2 / 4 := by
    have hEK2 : (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B) ^ 2) / (Fintype.card Hash : ℝ) =
        α * (1 - α) * (∑ v : V0, if isActive v then (m v : ℝ) ^ 2 else 0) + (α * Msum) ^ 2 := by
      have hinner : ∀ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B) ^ 2 =
          ∑ v : V0, ∑ w : V0,
            if isActive v ∧ isActive w then
              (m v : ℝ) * (m w : ℝ) * (if v = w then pH H v else pH H v * pH H w)
            else 0 := by
        intro H
        have hsq : ∀ B : V0 → Bool, (K B) ^ 2 =
            ∑ v : V0, ∑ w : V0,
              if isActive v ∧ isActive w then
                (m v : ℝ) * (m w : ℝ) * ((if B v then (1 : ℝ) else 0) * (if B w then 1 else 0))
              else 0 := by
          intro B; rw [sq]; simp only [K, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
          by_cases hv : isActive v <;> by_cases hw : isActive w <;>
            simp only [hv, hw, and_self, and_true, and_false, false_and, ↓reduceIte, mul_zero, zero_mul] <;> ring
        simp_rw [hsq, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        by_cases hvw : isActive v ∧ isActive w
        · simp_rw [if_pos hvw]
          by_cases heq : v = w
          · subst heq
            rw [if_pos rfl]
            have h1 := sum_prodBernWeight_mul_prod (pH H) {v} (fun _ b => if b then (1 : ℝ) else 0)
            simp only [Finset.prod_singleton, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at h1
            have h2 : ∑ B : V0 → Bool, prodBernWeight (pH H) B *
                ((m v : ℝ) * (m v : ℝ) * ((if B v then (1 : ℝ) else 0) * (if B v then 1 else 0))) =
                (m v : ℝ) * (m v : ℝ) * ∑ B : V0 → Bool, prodBernWeight (pH H) B * (if B v then 1 else 0) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; cases B v <;> simp <;> ring
            rw [h2, h1]
          · rw [if_neg heq]
            have h1 := sum_prodBernWeight_mul_prod (pH H) {v, w} (fun _ b => if b then (1 : ℝ) else 0)
            simp only [Finset.prod_pair heq, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at h1
            have h2 : ∑ B : V0 → Bool, prodBernWeight (pH H) B *
                ((m v : ℝ) * (m w : ℝ) * ((if B v then (1 : ℝ) else 0) * (if B w then 1 else 0))) =
                (m v : ℝ) * (m w : ℝ) * ∑ B : V0 → Bool, prodBernWeight (pH H) B *
                  ((if B v then (1 : ℝ) else 0) * (if B w then 1 else 0)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; ring
            rw [h2, h1]
        · simp [hvw]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hswap : ∑ v : V0, ∑ H : Hash, ∑ w : V0,
          (if isActive v ∧ isActive w then
            (m v : ℝ) * (m w : ℝ) * (if v = w then pH H v else pH H v * pH H w) else 0) =
          ∑ v : V0, ∑ w : V0, ∑ H : Hash,
          (if isActive v ∧ isActive w then
            (m v : ℝ) * (m w : ℝ) * (if v = w then pH H v else pH H v * pH H w) else 0) := by
        apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
      rw [hswap, Finset.sum_div]
      have heval : ∑ v : V0, (∑ w : V0, ∑ H : Hash,
          (if isActive v ∧ isActive w then
            (m v : ℝ) * (m w : ℝ) * (if v = w then pH H v else pH H v * pH H w) else 0)) / (Fintype.card Hash : ℝ) =
          ∑ v : V0, ∑ w : V0,
            if isActive v ∧ isActive w then
              (m v : ℝ) * (m w : ℝ) * (if v = w then α else α ^ 2) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro w _
        split_ifs with hvw heq
        · subst heq; rw [← Finset.mul_sum, mul_div_assoc, hpH_mean v hvw.1]
        · rw [← Finset.mul_sum, mul_div_assoc, hpH_pair v w hvw.1 hvw.2 heq]
        · simp
      rw [heval]
      have hMsq : (α * Msum) ^ 2 = ∑ v : V0, ∑ w : V0,
          if isActive v ∧ isActive w then (m v : ℝ) * (m w : ℝ) * α ^ 2 else 0 := by
        rw [mul_pow, sq (Msum)]; simp only [Msum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        by_cases hv : isActive v <;> by_cases hw : isActive w <;> simp [hv, hw] <;> ring
      rw [hMsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      have hdiag : (if isActive v then α * (1 - α) * (m v : ℝ) ^ 2 else 0) =
          ∑ w : V0, if isActive v ∧ isActive w then
            (if v = w then (m v : ℝ) * (m w : ℝ) * (α - α ^ 2) else 0) else 0 := by
        rw [Finset.sum_eq_single v]
        · by_cases hv : isActive v <;> simp [hv] <;> ring
        · intro w _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ v) h
      have hleft : α * (1 - α) * (if isActive v then (m v : ℝ) ^ 2 else 0) =
          if isActive v then α * (1 - α) * (m v : ℝ) ^ 2 else 0 := by split_ifs <;> ring
      rw [hleft, hdiag, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w _
      split_ifs <;> ring
    have hexpand : (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2) /
        (Fintype.card Hash : ℝ) =
        (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B) ^ 2) / (Fintype.card Hash : ℝ) -
        (α * Msum) ^ 2 := by
      have h1 : ∀ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2 =
          (∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B) ^ 2) -
          2 * (α * Msum) * (∑ B : V0 → Bool, prodBernWeight (pH H) B * K B) +
          (α * Msum) ^ 2 := by
        intro H
        have hr : ∀ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2 =
            prodBernWeight (pH H) B * (K B) ^ 2 -
            2 * (α * Msum) * (prodBernWeight (pH H) B * K B) +
            (α * Msum) ^ 2 * prodBernWeight (pH H) B := fun B => by ring
        simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_prodBernWeight, mul_one]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [add_div, sub_div, mul_div_assoc, hEK, mul_div_cancel_left₀ _ hH_card_pos.ne']
      ring
    rw [hexpand, hEK2, add_sub_cancel_right]
    have hα1 : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hmsq : ∑ v : V0, (if isActive v then (m v : ℝ) ^ 2 else 0) ≤ τ * (n : ℝ) * Msum := by
      simp only [Msum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      split_ifs with hv
      · have hmv := hm_lt v hv
        have hmv_nn : (0 : ℝ) ≤ (m v : ℝ) := Nat.cast_nonneg _
        nlinarith only [hmv, hmv_nn]
      · simp
    have hnn : 0 ≤ ∑ v : V0, if isActive v then (m v : ℝ) ^ 2 else 0 :=
      Finset.sum_nonneg fun v _ => by
        by_cases hv : isActive v
        · rw [if_pos hv]; exact sq_nonneg _
        · rw [if_neg hv]
    have hαnn : 0 ≤ α * (1 - α) := mul_nonneg hα0.le (by linarith only [hα_lt_quarter])
    have h1 : α * (1 - α) * (∑ v : V0, if isActive v then (m v : ℝ) ^ 2 else 0) ≤
        α * (1 - α) * (τ * (n : ℝ) * Msum) := mul_le_mul_of_nonneg_left hmsq hαnn
    have h2 : α * (1 - α) * (τ * (n : ℝ) * Msum) ≤ (1 / 4) * (τ * (n : ℝ) * Msum) :=
      mul_le_mul_of_nonneg_right hα1 (mul_nonneg (mul_nonneg hτ.le (Nat.cast_nonneg n)) hMsum_nn)
    have h3 : (1 / 4) * (τ * (n : ℝ) * Msum) ≤ (1 / 4) * (τ * (n : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMsum_le (mul_nonneg hτ.le (Nat.cast_nonneg n))) (by norm_num)
    have h4 : (1 / 4) * (τ * (n : ℝ) * (n : ℝ)) = τ * (n : ℝ) ^ 2 / 4 := by ring
    linarith only [h1, h2, h3, h4]
  -- Chebyshev tail: P_{H,B}(K B > (ρ + γ/2) n) ≤ Δ / 2
  have hTail : (∑ H : Hash, ∑ B : V0 → Bool,
      prodBernWeight (pH H) B * (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
      (Fintype.card Hash : ℝ) ≤ Δ / 2 := by
    have hdist : 0 < γ * (n : ℝ) / 2 := by positivity
    have hpt : ∀ B : V0 → Bool,
        (γ * (n : ℝ) / 2) ^ 2 * (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0) ≤
        (K B - α * Msum) ^ 2 := by
      intro B; split_ifs with hK
      · rw [mul_one]
        have hmean_le : α * Msum ≤ ρ * (n : ℝ) :=
          mul_le_mul hα_le_ρ hMsum_le hMsum_nn hρ0.le
        have hdiff : γ * (n : ℝ) / 2 ≤ K B - α * Msum := by linarith only [hK, hmean_le]
        nlinarith only [hdiff, hdist]
      · rw [mul_zero]; exact sq_nonneg _
    have hsum_le : (γ * (n : ℝ) / 2) ^ 2 *
        ((∑ H : Hash, ∑ B : V0 → Bool,
          prodBernWeight (pH H) B * (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
          (Fintype.card Hash : ℝ)) ≤
        (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2) /
        (Fintype.card Hash : ℝ) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hH_card_pos.le
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro H _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro B _
      have hw := prodBernWeight_nonneg (hpH_bds H) B
      have h1 := mul_le_mul_of_nonneg_left (hpt B) hw
      linarith
    have hdiv : (τ * (n : ℝ) ^ 2 / 4) / (γ * (n : ℝ) / 2) ^ 2 = Δ / 2 := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      unfold τ; field_simp [hn', hγ.ne']; ring
    have hsq_pos : 0 < (γ * (n : ℝ) / 2) ^ 2 := sq_pos_of_pos hdist
    calc (∑ H : Hash, ∑ B : V0 → Bool,
            prodBernWeight (pH H) B * (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
            (Fintype.card Hash : ℝ)
        ≤ ((∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (K B - α * Msum) ^ 2) /
            (Fintype.card Hash : ℝ)) / (γ * (n : ℝ) / 2) ^ 2 := (le_div_iff₀' hsq_pos).mpr hsum_le
      _ ≤ (τ * (n : ℝ) ^ 2 / 4) / (γ * (n : ℝ) / 2) ^ 2 := div_le_div_of_nonneg_right hVarK hsq_pos.le
      _ = Δ / 2 := hdiv
  -- Step 5: Construct message x_φ and unrepaired corrupted word Y(φ, B)
  let Dual := V0 →ₗ[ZMod 2] ZMod 2
  haveI : Finite Dual := Finite.of_injective (fun φ : Dual => (φ : V0 → ZMod 2)) DFunLike.coe_injective
  haveI : Fintype Dual := Fintype.ofFinite Dual
  have hDual_card_pos : (0 : ℝ) < (Fintype.card Dual : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Dual)⟩)
  let xOf (φ : Dual) : Fin k → Bool := fun t => decide (φ (Submodule.Quotient.mk (Pi.single t 1)) = 1)
  have hxOf_lin : ∀ (φ : Dual) (j : Fin n), linCode g (xOf φ) j = decide (φ (proj j) = 1) := by
    intro φ j
    unfold linCode xOf proj
    have hgj : g j = ∑ t : Fin k, g j t • Pi.single t (1 : ZMod 2) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hφ : φ (Submodule.Quotient.mk (g j)) =
        ∑ t : Fin k, (if decide (φ (Submodule.Quotient.mk (Pi.single t 1)) = 1) then (1 : ZMod 2) else 0) * g j t := by
      change φ (Submodule.mkQ W (g j)) = _
      conv_lhs => rw [hgj]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      have hterm : φ (Submodule.mkQ W (Pi.single t (1 : ZMod 2))) =
          if decide (φ (Submodule.Quotient.mk (Pi.single t (1 : ZMod 2))) = 1) = true then 1 else 0 := by
        change φ (Submodule.Quotient.mk (Pi.single t (1 : ZMod 2))) = _
        rcases zmod2_cases (φ (Submodule.Quotient.mk (Pi.single t (1 : ZMod 2)))) with hz | hz <;>
          rw [hz] <;> decide
      rw [hterm]
    rw [hφ]
  have hxOf_i : ∀ φ : Dual, xOf φ i = decide (φ b = 1) := fun _ => rfl
  let Y (φ : Dual) (B : V0 → Bool) : Fin n → Bool := fun j =>
    if j ∈ S ∨ proj j = 0 then false else xor (decide (φ (proj j) = 1)) (B (proj j))
  -- Hamming distance bound on {K B ≤ (ρ + γ/2) n}
  have hHam : ∀ (φ : Dual) (B : V0 → Bool), K B ≤ (ρ + γ / 2) * n →
      (hammingDist (linCode g (xOf φ)) (Y φ B) : ℝ) ≤ δ * n := by
    intro φ B hK
    have hsub : (Finset.univ.filter fun j : Fin n => linCode g (xOf φ) j ≠ Y φ B j) ⊆
        S ∪ (Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_cases hjS : j ∈ S
      · left; exact hjS
      · right; refine ⟨hjS, ?_, ?_⟩
        · intro h0
          rw [hxOf_lin] at hj; simp [Y, hjS, h0] at hj
        · by_contra hBf
          have hB : B (proj j) = false := Bool.eq_false_iff.mpr hBf
          rw [hxOf_lin] at hj
          by_cases h0 : proj j = 0 <;> simp [Y, hjS, hB, h0] at hj
    have hcard_act : ((Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true).card : ℝ) =
        K B := by
      simp only [K]
      have hfib : (Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true).card =
          ∑ v : V0, if isActive v then (if B v then m v else 0) else 0 := by
        have hff := Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true)
          (t := Finset.univ) (g := proj)
        rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hff
        rw [← hff]
        apply Finset.sum_congr rfl; intro v _
        split_ifs with hv hBv
        · simp only [m]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hjS, _, _⟩, rfl⟩; exact ⟨hjS, rfl⟩
          · rintro ⟨hjS, rfl⟩; exact ⟨⟨hjS, hv.1, hBv⟩, rfl⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hjeq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hjeq] at hj; exact hBv hj.2.2
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hjeq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hv ⟨hjeq ▸ hj.2.1, j, hj.1, hjeq⟩
      rw [hfib, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp
    have hdist_le : (hammingDist (linCode g (xOf φ)) (Y φ B) : ℝ) ≤ (S.card : ℝ) + K B := by
      unfold hammingDist
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le S (Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true)
      have h3 : ((Finset.univ.filter fun j : Fin n => linCode g (xOf φ) j ≠ Y φ B j).card : ℝ) ≤
          (S.card : ℝ) + ((Finset.univ.filter fun j : Fin n => j ∉ S ∧ proj j ≠ 0 ∧ B (proj j) = true).card : ℝ) := by
        exact_mod_cast le_trans h1 h2
      linarith
    have hδeq : ρ + γ / 2 + γ / 2 = δ := by unfold γ; ring
    nlinarith
  -- Step 6: Lower bound on average decoding success ≥ s - Δ/2
  have hSucc_lb : s - Δ / 2 ≤
      (∑ ω : dec.Ω, dec.weight i ω *
        (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
          prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0))) /
      ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) := by
    have hpt : ∀ (H : Hash) (B : V0 → Bool) (φ : Dual),
        s - (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0) ≤
        dec.successProb i (Y φ B) (xOf φ i) := by
      intro H B φ
      by_cases hK : (ρ + γ / 2) * n < K B
      · rw [if_pos hK]
        have hs1 : s ≤ 1 := by
          have h0 := hLDC i (xOf φ) (linCode g (xOf φ)) (by unfold hammingDist; simp; positivity)
          have hle1 : dec.successProb i (linCode g (xOf φ)) (xOf φ i) ≤ 1 := by
            unfold RandAdaptiveDecoder.successProb
            calc ∑ ω : dec.Ω, dec.weight i ω * (if (dec.tree i ω).eval (linCode g (xOf φ)) = xOf φ i then 1 else 0)
                ≤ ∑ ω : dec.Ω, dec.weight i ω * 1 := by
                  apply Finset.sum_le_sum; intro ω _
                  apply mul_le_mul_of_nonneg_left _ (dec.weight_nonneg i ω); split_ifs <;> norm_num
              _ = 1 := by simp [dec.weight_sum]
          linarith
        have hnn : 0 ≤ dec.successProb i (Y φ B) (xOf φ i) := by
          unfold RandAdaptiveDecoder.successProb
          exact Finset.sum_nonneg fun ω _ => mul_nonneg (dec.weight_nonneg i ω) (by split_ifs <;> norm_num)
        linarith
      · rw [if_neg hK, sub_zero]
        have hsym : hammingDist (Y φ B) (linCode g (xOf φ)) = hammingDist (linCode g (xOf φ)) (Y φ B) := by
          unfold hammingDist; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_comm
        exact hLDC i (xOf φ) (Y φ B) (by rw [hsym]; exact hHam φ B (le_of_not_gt hK))
    -- Average hpt over H, B, φ
    have havg : (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
        prodBernWeight (pH H) B * (s - if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
        ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) ≤
        (∑ ω : dec.Ω, dec.weight i ω *
          (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
            prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0))) /
        ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) := by
      have hrhs_eq : (∑ ω : dec.Ω, dec.weight i ω *
          (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
            prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0))) =
          ∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
            prodBernWeight (pH H) B * dec.successProb i (Y φ B) (xOf φ i) := by
        simp only [RandAdaptiveDecoder.successProb]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro H _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro B _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro φ _
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [hrhs_eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum; intro H _
      apply Finset.sum_le_sum; intro B _
      apply Finset.sum_le_sum; intro φ _
      exact mul_le_mul_of_nonneg_left (hpt H B φ) (prodBernWeight_nonneg (hpH_bds H) B)
    have hlhs_eq : (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
        prodBernWeight (pH H) B * (s - if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
        ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) =
        s - (∑ H : Hash, ∑ B : V0 → Bool,
          prodBernWeight (pH H) B * (if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) /
          (Fintype.card Hash : ℝ) := by
      have hconst_φ : ∀ H B, ∑ _φ : Dual,
          prodBernWeight (pH H) B * (s - if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0) =
          (Fintype.card Dual : ℝ) * (prodBernWeight (pH H) B * (s - if (ρ + γ / 2) * n < K B then (1 : ℝ) else 0)) := by
        intro H B; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [hconst_φ, ← Finset.mul_sum]
      rw [mul_comm (Fintype.card Dual : ℝ), mul_div_mul_right _ _ hDual_card_pos.ne']
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prodBernWeight,
        one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hH_card_pos.ne']
    linarith
  -- Step 7: Upper bound on decoding success ≤ Plin ρ via structural induction on DecisionTree
  set β : ℝ := 2 * Plin ρ - 1
  have hβ_nn : 0 ≤ β := by
    have hge := linF_ge_half hα0.le hα_le_ds
    have : Plin ρ = linF α := rfl
    linarith
  have hβ_formula : β = 1 - 6 * α + 12 * α ^ 2 - 8 * schurT α := by
    change 2 * linF α - 1 = _; unfold linF; ring
  -- Structural induction on any decision tree t with seen.card + t.depth ≤ 3
  have htree_adv : ∀ (t : DecisionTree n) (seen : Finset V0) (val : V0 → Bool),
      (∀ v ∈ seen, isActive v) →
      seen.card + t.depth ≤ 3 →
      |(∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
          prodBernWeight (pH H) B *
          (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
          bitSign (xOf φ i) * bitSign (t.eval (Y φ B))) /
        ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))| ≤
      β / (2 : ℝ) ^ seen.card := by
    intro t
    induction t with
    | leaf out =>
      intro seen val hseen_act hcard_le
      simp only [DecisionTree.eval, DecisionTree.depth, add_zero] at hcard_le ⊢
      -- Expand indicator 1_{∀ v ∈ seen, Y_v = val v} = 2^{-|seen|} ∑_{U ⊆ seen} (∏_{v ∈ U} bitSign(val v)) (∏_{v ∈ U} Y_v)
      have hind : ∀ (φ : Dual) (B : V0 → Bool),
          (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) =
          (∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
            (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v))) / (2 : ℝ) ^ seen.card := by
        intro φ B
        have hprod : (∏ v ∈ seen, (1 + bitSign (val v) * (bitSign (decide (φ v = 1)) * bitSign (B v)))) =
            (2 : ℝ) ^ seen.card * (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) := by
          by_cases hall : ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v
          · rw [if_pos hall, mul_one]
            have h2 : ∀ v ∈ seen, 1 + bitSign (val v) * (bitSign (decide (φ v = 1)) * bitSign (B v)) = (2 : ℝ) := by
              intro v hv
              have heq := hall v hv
              cases h1 : decide (φ v = 1) <;> cases h2 : B v <;> rw [h1, h2] at heq <;>
                rw [← heq] <;> simp [bitSign] <;> norm_num
            rw [Finset.prod_congr rfl h2, Finset.prod_const]
          · rw [if_neg hall, mul_zero]
            push Not at hall
            rcases hall with ⟨v, hv, hneq⟩
            apply Finset.prod_eq_zero hv
            cases h1 : decide (φ v = 1) <;> cases h2 : B v <;> cases h3 : val v <;>
              rw [h1, h2, h3] at hneq <;> simp [bitSign] at hneq ⊢ <;> norm_num
        rw [Finset.prod_one_add] at hprod
        have hexp : ∑ U ∈ seen.powerset, ∏ v ∈ U, bitSign (val v) * (bitSign (decide (φ v = 1)) * bitSign (B v)) =
            ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) * (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v)) := by
          apply Finset.sum_congr rfl; intro U _; exact Finset.prod_mul_distrib
        rw [← hexp, hprod, mul_div_cancel_left₀ _ (by positivity)]
      -- Average over φ first: only U with ∑_{v ∈ U} v = b survives!
      have hφ_eval : ∀ (B : V0 → Bool) (U : Finset V0),
          (∑ φ : Dual, bitSign (xOf φ i) * (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v))) /
          (Fintype.card Dual : ℝ) =
          if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0 := by
        intro B U
        have hfactor : ∀ φ : Dual,
            bitSign (xOf φ i) * (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v)) =
            (∏ v ∈ U, bitSign (B v)) * bitSign (decide (φ (b + ∑ v ∈ U, v) = 1)) := by
          intro φ
          rw [Finset.prod_mul_distrib, hxOf_i]
          have hprod_φ : bitSign (decide (φ b = 1)) * (∏ v ∈ U, bitSign (decide (φ v = 1))) =
              bitSign (decide (φ (b + ∑ v ∈ U, v) = 1)) := by
            have hlin : ∀ (S' : Finset V0) (w : V0),
                bitSign (decide (φ w = 1)) * (∏ v ∈ S', bitSign (decide (φ v = 1))) =
                bitSign (decide (φ (w + ∑ v ∈ S', v) = 1)) := by
              intro S'
              induction S' using Finset.induction_on with
              | empty => intro w; simp
              | @insert a s' ha ih =>
                intro w
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ← add_assoc, ← mul_assoc]
                have hpair : bitSign (decide (φ w = 1)) * bitSign (decide (φ a = 1)) =
                    bitSign (decide (φ (w + a) = 1)) := by
                  rw [map_add]
                  rcases zmod2_cases (φ w) with hw | hw <;> rcases zmod2_cases (φ a) with ha | ha <;>
                    simp [hw, ha, bitSign]
                rw [hpair, ih (w + a)]
            exact hlin U b
          calc bitSign (decide (φ b = 1)) * ((∏ v ∈ U, bitSign (decide (φ v = 1))) * (∏ v ∈ U, bitSign (B v)))
              = (∏ v ∈ U, bitSign (B v)) * (bitSign (decide (φ b = 1)) * (∏ v ∈ U, bitSign (decide (φ v = 1)))) := by ring
            _ = (∏ v ∈ U, bitSign (B v)) * bitSign (decide (φ (b + ∑ v ∈ U, v) = 1)) := by rw [hprod_φ]
        simp_rw [hfactor, ← Finset.mul_sum, mul_div_assoc]
        split_ifs with h0
        · simp_rw [h0, map_zero]
          have hdec : decide ((0 : ZMod 2) = 1) = false := by decide
          rw [hdec, bitSign_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              div_self hDual_card_pos.ne', mul_one]
        · rw [sum_dual_bitSign_eq_zero h0, zero_div, mul_zero]
      -- For U ⊆ seen, b + ∑_{v ∈ U} v = 0 implies U.card = 3, so U = seen!
      have hU_only_seen : ∀ U ∈ seen.powerset, b + ∑ v ∈ U, v = 0 → U = seen ∧ U.card = 3 := by
        intro U hU hsum0
        have hUsub : U ⊆ seen := Finset.mem_powerset.mp hU
        have hUcard : U.card ≤ 3 := (Finset.card_le_card hUsub).trans hcard_le
        have hsum_eq_b : ∑ v ∈ U, v = b := by
          have h2b : b + b = 0 := by rw [← two_smul (ZMod 2) b]; change (0 : ZMod 2) • b = 0; simp
          calc ∑ v ∈ U, v = b + (b + ∑ v ∈ U, v) := by rw [← add_assoc, h2b, zero_add]
            _ = b := by rw [hsum0, add_zero]
        have h3 : U.card = 3 := by
          by_contra hne3
          have hle2 : U.card ≤ 2 := by omega
          interval_cases hUc : U.card
          · rw [Finset.card_eq_zero.mp hUc, Finset.sum_empty] at hsum_eq_b
            exact hb_ne hsum_eq_b.symm
          · rcases Finset.card_eq_one.mp hUc with ⟨v, rfl⟩
            rw [Finset.sum_singleton] at hsum_eq_b
            exact hact_ne_b v (hseen_act v (hUsub (Finset.mem_singleton_self v))) hsum_eq_b
          · rcases Finset.card_eq_two.mp hUc with ⟨v1, v2, hne, rfl⟩
            rw [Finset.sum_pair hne] at hsum_eq_b
            exact hact_sum_ne_b v1 v2
              (hseen_act v1 (hUsub (Finset.mem_insert_self v1 {v2})))
              (hseen_act v2 (hUsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))))
              hsum_eq_b
        exact ⟨Finset.eq_of_subset_of_card_le hUsub (by omega), h3⟩
      -- Put everything together for the leaf case
      have hleaf_eq : (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
          prodBernWeight (pH H) B *
          (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
          bitSign (xOf φ i) * bitSign out) / ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) =
          bitSign out * (∑ U ∈ seen.powerset,
            (∏ v ∈ U, bitSign (val v)) *
            (if b + ∑ v ∈ U, v = 0 then
              (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v))) /
              (Fintype.card Hash : ℝ)
            else 0)) / (2 : ℝ) ^ seen.card := by
        -- Expand indicator, pull bitSign out and ∑ U outside
        have hstep1 : ∀ H B, (∑ φ : Dual,
            prodBernWeight (pH H) B *
            (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
            bitSign (xOf φ i) * bitSign out) / (Fintype.card Dual : ℝ) =
            bitSign out * prodBernWeight (pH H) B *
            (∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
              (if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0)) / (2 : ℝ) ^ seen.card := by
          intro H B
          have hrew : ∀ φ : Dual,
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign out =
              bitSign out * prodBernWeight (pH H) B / (2 : ℝ) ^ seen.card *
              (∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
                (bitSign (xOf φ i) * (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v)))) := by
            intro φ; rw [hind φ B, Finset.mul_sum]; rw [Finset.sum_div]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro U _; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [Finset.sum_comm, mul_div_assoc, Finset.sum_div]
          have hinner : ∑ U ∈ seen.powerset,
              (∑ φ : Dual, (∏ v ∈ U, bitSign (val v)) *
                (bitSign (xOf φ i) * (∏ v ∈ U, bitSign (decide (φ v = 1)) * bitSign (B v)))) / (Fintype.card Dual : ℝ) =
              ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0) := by
            apply Finset.sum_congr rfl; intro U _
            rw [← Finset.mul_sum, mul_div_assoc, hφ_eval B U]
          rw [hinner]; ring
        rw [mul_comm (Fintype.card Hash : ℝ) (Fintype.card Dual : ℝ), ← div_div]
        have hdiv_step : (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
            prodBernWeight (pH H) B *
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign out) / (Fintype.card Dual : ℝ) =
            (∑ H : Hash, ∑ B : V0 → Bool,
              bitSign out * prodBernWeight (pH H) B *
              ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0)) / (2 : ℝ) ^ seen.card := by
          rw [Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro H _
          rw [Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro B _
          exact hstep1 H B
        rw [hdiv_step, div_right_comm]
        have hpull : (∑ H : Hash, ∑ B : V0 → Bool,
            bitSign out * prodBernWeight (pH H) B *
            ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
              (if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0)) / (Fintype.card Hash : ℝ) =
            bitSign out * ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
              (if b + ∑ v ∈ U, v = 0 then
                (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v))) /
                (Fintype.card Hash : ℝ)
              else 0) := by
          have hr : ∀ H B, bitSign out * prodBernWeight (pH H) B *
              ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then ∏ v ∈ U, bitSign (B v) else 0) =
              bitSign out * ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v)) else 0) := by
            intro H B; rw [mul_assoc, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro U _
            split_ifs <;> ring
          simp_rw [hr, ← Finset.mul_sum, mul_div_assoc]
          apply congrArg (bitSign out * ·)
          rw [Finset.sum_comm]
          have hswap2 : ∑ B : V0 → Bool, ∑ H : Hash, ∑ U ∈ seen.powerset,
              (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v)) else 0) =
              ∑ U ∈ seen.powerset, ∑ H : Hash, ∑ B : V0 → Bool,
              (∏ v ∈ U, bitSign (val v)) *
                (if b + ∑ v ∈ U, v = 0 then prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v)) else 0) := by
            have h1 : ∀ B : V0 → Bool, ∑ H : Hash, ∑ U ∈ seen.powerset,
                (∏ v ∈ U, bitSign (val v)) *
                  (if b + ∑ v ∈ U, v = 0 then prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v)) else 0) =
                ∑ U ∈ seen.powerset, ∑ H : Hash,
                (∏ v ∈ U, bitSign (val v)) *
                  (if b + ∑ v ∈ U, v = 0 then prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v)) else 0) :=
              fun _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro U _
            exact Finset.sum_comm
          rw [hswap2, Finset.sum_div]
          apply Finset.sum_congr rfl; intro U _
          simp_rw [← Finset.mul_sum]
          rw [mul_div_assoc]
          apply congrArg ((∏ v ∈ U, bitSign (val v)) * ·)
          split_ifs
          · rfl
          · simp
        rw [hpull]
      rw [hleaf_eq]
      by_cases hsum_b : b + ∑ v ∈ seen, v = 0
      · -- Only U = seen contributes!
        have honly : ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
            (if b + ∑ v ∈ U, v = 0 then
              (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v))) /
              (Fintype.card Hash : ℝ) else 0) =
            (∏ v ∈ seen, bitSign (val v)) *
            ((∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ seen, bitSign (B v))) /
              (Fintype.card Hash : ℝ)) := by
          rw [Finset.sum_eq_single seen]
          · rw [if_pos hsum_b]
          · intro U hU hne
            split_ifs with h0
            · exact absurd (hU_only_seen U hU h0).1 hne
            · simp
          · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl seen)) h
        rw [honly]
        have hcard3 : seen.card = 3 := (hU_only_seen seen (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hsum_b).2
        rcases Finset.card_eq_three.mp hcard3 with ⟨v1, v2, v3, h12, h13, h23, hseen_eq⟩
        have hv1 : isActive v1 := hseen_act v1 (by rw [hseen_eq]; simp)
        have hv2 : isActive v2 := hseen_act v2 (by rw [hseen_eq]; simp)
        have hv3 : isActive v3 := hseen_act v3 (by rw [hseen_eq]; simp)
        have h123_sum : v1 + v2 + v3 = b := by
          have h2b : b + b = 0 := by rw [← two_smul (ZMod 2) b]; change (0 : ZMod 2) • b = 0; simp
          rw [hseen_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum_b
          calc v1 + v2 + v3 = b + (b + (v1 + (v2 + v3))) := by rw [← add_assoc, h2b, zero_add]; abel
            _ = b := by rw [hsum_b, add_zero]
        -- Compute E_{H,B}[∏_{v ∈ seen} bitSign (B v)] = β
        have hE_beta : (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ seen, bitSign (B v))) /
            (Fintype.card Hash : ℝ) = β := by
          have hinner : ∀ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ seen, bitSign (B v)) =
              (1 - 2 * pH H v1) * (1 - 2 * pH H v2) * (1 - 2 * pH H v3) := by
            intro H
            rw [sum_prodBernWeight_mul_prod (pH H) seen (fun _ b => bitSign b)]
            rw [hseen_eq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
            simp only [bitSign_true, bitSign_false]; ring
          simp_rw [hinner]
          have hexp : ∀ H : Hash, (1 - 2 * pH H v1) * (1 - 2 * pH H v2) * (1 - 2 * pH H v3) =
              1 - 2 * pH H v1 - 2 * pH H v2 - 2 * pH H v3 +
              4 * (pH H v1 * pH H v2) + 4 * (pH H v1 * pH H v3) + 4 * (pH H v2 * pH H v3) -
              8 * (pH H v1 * pH H v2 * pH H v3) := fun H => by ring
          simp_rw [hexp]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [sub_div, add_div, add_div, add_div, sub_div, sub_div, sub_div, div_self hH_card_pos.ne']
          simp_rw [mul_div_assoc]
          rw [hpH_mean v1 hv1, hpH_mean v2 hv2, hpH_mean v3 hv3,
              hpH_pair v1 v2 hv1 hv2 h12, hpH_pair v1 v3 hv1 hv3 h13, hpH_pair v2 v3 hv2 hv3 h23,
              hpH_triple v1 v2 v3 hv1 hv2 hv3 h123_sum, hβ_formula]
          ring
        rw [hE_beta, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ seen.card),
            abs_of_nonneg hβ_nn]
        have hout_abs : |bitSign out| = 1 := by cases out <;> simp [bitSign]
        have hval_abs : |∏ v ∈ seen, bitSign (val v)| = 1 := by
          rw [Finset.abs_prod]
          have h1 : ∀ v ∈ seen, |bitSign (val v)| = 1 := fun v _ => by cases val v <;> simp [bitSign]
          rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
        rw [hout_abs, hval_abs, one_mul, one_mul]
      · -- No U ∈ seen.powerset has b + ∑_{v ∈ U} v = 0, so the sum is 0!
        have hzero : ∑ U ∈ seen.powerset, (∏ v ∈ U, bitSign (val v)) *
            (if b + ∑ v ∈ U, v = 0 then
              (∑ H : Hash, ∑ B : V0 → Bool, prodBernWeight (pH H) B * (∏ v ∈ U, bitSign (B v))) /
              (Fintype.card Hash : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro U hU
          split_ifs with h0
          · have hEq := (hU_only_seen U hU h0).1; subst hEq; exact absurd h0 hsum_b
          · simp
        rw [hzero, mul_zero, zero_div, abs_zero]
        exact div_nonneg hβ_nn (by positivity)
    | query j lo hi ih_lo ih_hi =>
      intro seen val hseen_act hcard_le
      have hlo_d : seen.card + lo.depth ≤ 3 := by
        simp only [DecisionTree.depth] at hcard_le; omega
      have hhi_d : seen.card + hi.depth ≤ 3 := by
        simp only [DecisionTree.depth] at hcard_le; omega
      by_cases hconst : j ∈ S ∨ proj j = 0
      · -- Y φ B j = false deterministically
        have heval : ∀ φ B, (DecisionTree.query j lo hi).eval (Y φ B) = lo.eval (Y φ B) := by
          intro φ B; simp only [DecisionTree.eval, Y, if_pos hconst, Bool.false_eq_true, ↓reduceIte]
        simp_rw [heval]
        exact ih_lo seen val hseen_act hlo_d
      · push Not at hconst
        have hv_act : isActive (proj j) := ⟨hconst.2, j, hconst.1, rfl⟩
        by_cases hmem : proj j ∈ seen
        · -- Repeated active label: value is already fixed to val (proj j) on the event!
          have heval : ∀ φ B,
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((DecisionTree.query j lo hi).eval (Y φ B)) =
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((if val (proj j) then hi else lo).eval (Y φ B)) := by
            intro φ B
            by_cases hall : ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v
            · rw [if_pos hall]
              have hj_eq : Y φ B j = val (proj j) := by
                simp only [Y, hconst.1, hconst.2, or_self, ↓reduceIte]
                exact hall (proj j) hmem
              simp only [DecisionTree.eval, hj_eq]
              cases val (proj j) <;> simp
            · rw [if_neg hall]; simp
          have hrew : ∀ H B φ,
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((DecisionTree.query j lo hi).eval (Y φ B)) =
              prodBernWeight (pH H) B *
              ((if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((if val (proj j) then hi else lo).eval (Y φ B))) := by
            intro H B φ; rw [← heval φ B]; ring
          simp_rw [hrew]
          have hrew2 : ∀ H B φ,
              prodBernWeight (pH H) B *
              ((if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((if val (proj j) then hi else lo).eval (Y φ B))) =
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((if val (proj j) then hi else lo).eval (Y φ B)) := fun _ _ _ => by ring
          simp_rw [hrew2]
          cases val (proj j)
          · exact ih_lo seen val hseen_act hlo_d
          · exact ih_hi seen val hseen_act hhi_d
        · -- Fresh active label: split into Y_j = false and Y_j = true
          set seen' := insert (proj j) seen
          have hseen'_card : seen'.card = seen.card + 1 := Finset.card_insert_of_notMem hmem
          have hseen'_act : ∀ v ∈ seen', isActive v := by
            intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hv_act
            · exact hseen_act v hv'
          have hlo_d' : seen'.card + lo.depth ≤ 3 := by
            simp only [DecisionTree.depth] at hcard_le; omega
          have hhi_d' : seen'.card + hi.depth ≤ 3 := by
            simp only [DecisionTree.depth] at hcard_le; omega
          let val0 := Function.update val (proj j) false
          let val1 := Function.update val (proj j) true
          have hsplit : ∀ H B φ,
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign ((DecisionTree.query j lo hi).eval (Y φ B)) =
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val0 v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign (lo.eval (Y φ B)) +
              prodBernWeight (pH H) B *
              (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val1 v then (1 : ℝ) else 0) *
              bitSign (xOf φ i) * bitSign (hi.eval (Y φ B)) := by
            intro H B φ
            have hYj : Y φ B j = xor (decide (φ (proj j) = 1)) (B (proj j)) := by
              simp [Y, hconst.1, hconst.2]
            have h0_iff : (∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val0 v) ↔
                (xor (decide (φ (proj j) = 1)) (B (proj j)) = false ∧
                 ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v) := by
              simp only [seen', Finset.mem_insert, forall_eq_or_imp, val0, Function.update_self]
              constructor
              · rintro ⟨h1, h2⟩; refine ⟨h1, fun v hv => ?_⟩
                have hne : v ≠ proj j := fun heq => hmem (heq ▸ hv)
                simpa [Function.update_of_ne hne] using h2 v hv
              · rintro ⟨h1, h2⟩; refine ⟨h1, fun v hv => ?_⟩
                have hne : v ≠ proj j := fun heq => hmem (heq ▸ hv)
                simpa [Function.update_of_ne hne] using h2 v hv
            have h1_iff : (∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val1 v) ↔
                (xor (decide (φ (proj j) = 1)) (B (proj j)) = true ∧
                 ∀ v ∈ seen, xor (decide (φ v = 1)) (B v) = val v) := by
              simp only [seen', Finset.mem_insert, forall_eq_or_imp, val1, Function.update_self]
              constructor
              · rintro ⟨h1, h2⟩; refine ⟨h1, fun v hv => ?_⟩
                have hne : v ≠ proj j := fun heq => hmem (heq ▸ hv)
                simpa [Function.update_of_ne hne] using h2 v hv
              · rintro ⟨h1, h2⟩; refine ⟨h1, fun v hv => ?_⟩
                have hne : v ≠ proj j := fun heq => hmem (heq ▸ hv)
                simpa [Function.update_of_ne hne] using h2 v hv
            simp only [h0_iff, h1_iff, DecisionTree.eval, hYj]
            cases xor (decide (φ (proj j) = 1)) (B (proj j)) <;> simp
          simp_rw [hsplit, Finset.sum_add_distrib, add_div]
          have h1 := ih_lo seen' val0 hseen'_act hlo_d'
          have h2 := ih_hi seen' val1 hseen'_act hhi_d'
          calc |(∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
                  prodBernWeight (pH H) B *
                  (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val0 v then (1 : ℝ) else 0) *
                  bitSign (xOf φ i) * bitSign (lo.eval (Y φ B))) /
                ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) +
                (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
                  prodBernWeight (pH H) B *
                  (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val1 v then (1 : ℝ) else 0) *
                  bitSign (xOf φ i) * bitSign (hi.eval (Y φ B))) /
                ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))|
              ≤ |(∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
                  prodBernWeight (pH H) B *
                  (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val0 v then (1 : ℝ) else 0) *
                  bitSign (xOf φ i) * bitSign (lo.eval (Y φ B))) /
                ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))| +
                |(∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
                  prodBernWeight (pH H) B *
                  (if ∀ v ∈ seen', xor (decide (φ v = 1)) (B v) = val1 v then (1 : ℝ) else 0) *
                  bitSign (xOf φ i) * bitSign (hi.eval (Y φ B))) /
                ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))| := abs_add_le _ _
            _ ≤ β / (2 : ℝ) ^ seen'.card + β / (2 : ℝ) ^ seen'.card := add_le_add h1 h2
            _ = β / (2 : ℝ) ^ seen.card := by rw [hseen'_card, pow_succ]; ring
  -- Apply htree_adv with seen = ∅ to each dec.tree i ω and average over ω
  have hSucc_ub : (∑ ω : dec.Ω, dec.weight i ω *
      (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
        prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0))) /
      ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) ≤ Plin ρ := by
    have hper_ω : ∀ ω : dec.Ω,
        (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
          prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0)) /
        ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) ≤ Plin ρ := by
      intro ω
      have h1 := htree_adv (dec.tree i ω) ∅ (fun _ => false) (by simp) (by simpa using dec.depth_le i ω)
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one,
        Finset.card_empty, pow_zero, div_one] at h1
      have hcorr : (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
          prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0)) /
          ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ)) =
          (1 + (∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
            prodBernWeight (pH H) B * bitSign (xOf φ i) * bitSign ((dec.tree i ω).eval (Y φ B))) /
            ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))) / 2 := by
        have hbit : ∀ a b : Bool, (if a = b then (1 : ℝ) else 0) = (1 + bitSign b * bitSign a) / 2 := by
          intro a b; cases a <;> cases b <;> simp [bitSign] <;> norm_num
        simp_rw [hbit]
        have hr : ∀ H B φ, prodBernWeight (pH H) B * ((1 + bitSign (xOf φ i) * bitSign ((dec.tree i ω).eval (Y φ B))) / 2) =
            (prodBernWeight (pH H) B + prodBernWeight (pH H) B * bitSign (xOf φ i) * bitSign ((dec.tree i ω).eval (Y φ B))) / 2 :=
          fun _ _ _ => by ring
        simp_rw [hr, ← Finset.sum_div, Finset.sum_add_distrib]
        have htot : ∑ H : Hash, ∑ B : V0 → Bool, ∑ _φ : Dual, prodBernWeight (pH H) B =
            (Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            sum_prodBernWeight, mul_one]
        rw [htot, div_div, mul_comm 2, ← div_div, add_div,
            div_self (mul_pos hH_card_pos hDual_card_pos).ne']
      rw [hcorr]
      have hle := (abs_le.mp h1).2
      linarith
    rw [Finset.sum_div]
    calc ∑ ω : dec.Ω, (dec.weight i ω *
            ∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
              prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0)) /
            ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))
        = ∑ ω : dec.Ω, dec.weight i ω *
            ((∑ H : Hash, ∑ B : V0 → Bool, ∑ φ : Dual,
              prodBernWeight (pH H) B * (if (dec.tree i ω).eval (Y φ B) = xOf φ i then (1 : ℝ) else 0)) /
            ((Fintype.card Hash : ℝ) * (Fintype.card Dual : ℝ))) := by
          apply Finset.sum_congr rfl; intro ω _; rw [mul_div_assoc]
      _ ≤ ∑ ω : dec.Ω, dec.weight i ω * Plin ρ :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hper_ω ω) (dec.weight_nonneg i ω)
      _ = Plin ρ := by rw [← Finset.sum_mul, dec.weight_sum, one_mul]
  -- Contradiction: s - Δ/2 ≤ Plin ρ = s - Δ with Δ > 0!
  linarith

/-- **Theorem 3 Asymptotic Corollary**: For every fixed `δ ∈ (0, 1/2)` and `s > Plin δ`,
    there exist constants `c > 0` and `k_0` such that every binary linear adaptive 3-LDC
    with `k ≥ k_0` satisfies `n ≥ 2^(c * k)`. -/
theorem thm_linear_hash_asymp {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : Plin δ < s) :
    ∃ (c : ℝ) (k0 : ℕ), 0 < c ∧
      ∀ {k n : ℕ} (hk : k0 ≤ k) (hn : 0 < n)
        (g : Fin n → (Fin k → ZMod 2)) (dec : RandAdaptiveDecoder k n 3),
        AdaptiveLDC (linCode g) dec δ s → (2 : ℝ) ^ (c * k) ≤ (n : ℝ) := by
  -- By continuity of Plin on [0, ∞), pick ρ ∈ (0, δ) with Plin ρ < s
  have hcont : ContinuousWithinAt Plin (Set.Ici 0) δ :=
    Plin_continuousOn δ (Set.mem_Ici.mpr hδ0.le)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨ε, hε, hball⟩ := hcont (s - Plin δ) (sub_pos.mpr hs)
  set ρ := max (δ / 2) (δ - ε / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρδ : ρ < δ := max_lt (by linarith) (by linarith)
  have hdist : dist ρ δ < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : δ - ε / 2 ≤ ρ := le_max_right _ _
    linarith
  have hPlin_lt : Plin ρ < s := by
    have h1 := hball (Set.mem_Ici.mpr hρ0.le) hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  set Δ := s - Plin ρ
  have hΔ : 0 < Δ := sub_pos.mpr hPlin_lt
  set γ := δ - ρ
  have hγ : 0 < γ := sub_pos.mpr hρδ
  set C0 := 2 / (Δ * γ ^ 2) + 2 / γ
  set c := γ / 4
  have hc : 0 < c := by positivity
  set k0 := max 1 (Nat.ceil (2 * C0) + 1)
  refine ⟨c, k0, hc, fun {k n} hk hn g dec hLDC => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity : 0 < 1) ((le_max_left _ _).trans hk)
  have hbound := thm_linear_hash hk_pos hn g dec hδ0 hδ1 hLDC hρ0 hρδ hΔ
  have hk_ge : 2 * C0 ≤ (k : ℝ) := by
    have h1 : Nat.ceil (2 * C0) ≤ k := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlog_ge : c * (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hlog2n : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr hn.ne'), Real.logb_self_eq_one (by norm_num)]
    rw [hlog2n] at hbound
    have h1 : (k : ℝ) ≤ C0 + 2 * Real.logb 2 (n : ℝ) / γ := by
      have : 2 * (1 + Real.logb 2 (n : ℝ)) / γ = 2 / γ + 2 * Real.logb 2 (n : ℝ) / γ := by ring
      linarith
    have h2 : (k : ℝ) / 2 ≤ 2 * Real.logb 2 (n : ℝ) / γ := by linarith
    have h3 : (k : ℝ) / 2 * γ ≤ 2 * Real.logb 2 (n : ℝ) := (le_div_iff₀ hγ).mp h2
    have h4 : c * (k : ℝ) = (k : ℝ) / 2 * γ / 2 := by simp only [c]; ring
    linarith
  have h2pow : (2 : ℝ) ^ (c * (k : ℝ)) ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge
  rwa [Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn)] at h2pow

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
