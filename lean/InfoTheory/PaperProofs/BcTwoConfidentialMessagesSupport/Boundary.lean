import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Binary
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.CitedInstance
import InfoTheory.Bridge.ChannelAchievability

/-!
Two checks of the cited achievability theorem on channels whose second receiver is blind.

* `lmsyInnerBound_blind`: the cited inclusion holds for every channel to receiver 1, by the channel
  coding theorem.
* `lmsyInnerBound_achievable_false`: the stronger reading, in which boundary pairs of the inner
  bound are achievable themselves, is false. For the erasure channel with erasure probability `1/2`
  the pair `(1/2, 0)` is in the inner bound, but every code of rate at least `1/2` has error
  probability at least `1/16`, whatever its blocklength.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge Filter Topology

variable {X Y Y₁ Y₂ T S₁ S₂ : Type} [Fintype X] [Fintype Y] [Fintype Y₁] [Fintype Y₂] [Fintype T]
  [Fintype S₁] [Fintype S₂]

/-- The reading without closure: every pair of the inner bound is achievable. It is false. -/
def LMSYInnerBoundExact : Prop :=
  ∀ (X Y₁ Y₂ : Type) [Fintype X] [Fintype Y₁] [Fintype Y₂] (W : BroadcastChannel X Y₁ Y₂)
    (R : ℝ × ℝ), R ∈ lmsyInner W → Achievable W R

/-! ### Error probability of receiver 1 -/

/-- Joint law of the first message and the first output. -/
lemma msg_out_pmf (C : BroadcastChannel T S₁ S₂) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (c : Code T S₁ S₂ M₁ M₂) (m : Fin M₁) (y : S₁) :
    ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1)).pmf (m, y) =
      ∑ m₂, ((M₁ : ℝ) * M₂)⁻¹ * ∑ x, c.enc.trans (m, m₂) x * (marg1 C).trans x y := by
  classical
  have e : ∀ m₂, ∑ z, ((M₁ : ℝ) * M₂)⁻¹ * ∑ x, c.enc.trans (m, m₂) x * C.trans x (y, z) =
      ((M₁ : ℝ) * M₂)⁻¹ * ∑ x, c.enc.trans (m, m₂) x * (marg1 C).trans x y := by
    intro m₂
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [marg1, Finset.mul_sum]
  simp only [← e, ProbDist.map, codeLaw, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp [Finset.sum_ite_irrel]

/-- If every input produces an output in `G` with probability `g`, and output `y` has probability at
most `a y` for every input, then the error probability is at least `g - (Σ_G a)/M₁`. -/
lemma errProb₁_ge (C : BroadcastChannel T S₁ S₂) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (c : Code T S₁ S₂ M₁ M₂) (G : Finset S₁) {a : S₁ → ℝ} {g : ℝ}
    (ha : ∀ x y, (marg1 C).trans x y ≤ a y) (hg : ∀ x, ∑ y ∈ G, (marg1 C).trans x y = g) :
    g - (∑ y ∈ G, a y) / M₁ ≤ errProb₁ C h₁ h₂ c := by
  classical
  have p1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
  have p2 : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
  have p0 : (0 : ℝ) ≤ ((M₁ : ℝ) * M₂)⁻¹ := by positivity
  set Q := (codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1) with hQ
  have q : ∀ m y, Q.pmf (m, y) = _ := msg_out_pmf C h₁ h₂ c
  have total : ∑ y ∈ G, ∑ m, Q.pmf (m, y) = g := by
    rw [Finset.sum_comm]
    have : ∀ m, ∑ y ∈ G, Q.pmf (m, y) = (M₁ : ℝ)⁻¹ * g := by
      intro m
      simp only [q]
      rw [Finset.sum_comm]
      have e : ∀ m₂, ∑ y ∈ G, ((M₁ : ℝ) * M₂)⁻¹ * ∑ x, c.enc.trans (m, m₂) x * (marg1 C).trans x y =
          ((M₁ : ℝ) * M₂)⁻¹ * g := by
        intro m₂
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum, hg, ← Finset.sum_mul, c.enc.sum_one, one_mul]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have right : ∀ y, Q.pmf (c.dec₁ y, y) ≤ a y / M₁ := by
    intro y
    rw [q]
    calc _ ≤ ∑ _m₂ : Fin M₂, ((M₁ : ℝ) * M₂)⁻¹ * a y := by
          refine Finset.sum_le_sum fun m₂ _ => mul_le_mul_of_nonneg_left ?_ p0
          calc _ ≤ ∑ x, c.enc.trans (c.dec₁ y, m₂) x * a y := Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (ha x y) (c.enc.nonneg _ _)
            _ = a y := by rw [← Finset.sum_mul, c.enc.sum_one, one_mul]
      _ = a y / M₁ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have err : errProb₁ C h₁ h₂ c = ∑ y, ∑ m, if c.dec₁ y ≠ m then Q.pmf (m, y) else 0 := by
    unfold errProb₁ estErrorProb
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases h : c.dec₁ y = m <;> simp [h, hQ]
  have col : ∀ y, (∑ m, if c.dec₁ y ≠ m then Q.pmf (m, y) else 0) =
      ∑ m, Q.pmf (m, y) - Q.pmf (c.dec₁ y, y) := by
    intro y
    have : ∀ m, (if c.dec₁ y ≠ m then Q.pmf (m, y) else 0) =
        Q.pmf (m, y) - if c.dec₁ y = m then Q.pmf (m, y) else 0 := by
      intro m; by_cases h : c.dec₁ y = m <;> simp [h]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc g - (∑ y ∈ G, a y) / M₁ = ∑ y ∈ G, (∑ m, Q.pmf (m, y) - a y / M₁) := by
        rw [Finset.sum_sub_distrib, total, Finset.sum_div]
    _ ≤ ∑ y ∈ G, ∑ m, if c.dec₁ y ≠ m then Q.pmf (m, y) else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [col]; linarith [right y]
    _ ≤ errProb₁ C h₁ h₂ c := by
        rw [err]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
        exact Finset.sum_nonneg fun m _ => by split_ifs; exacts [Q.nonneg _, le_rfl]

/-! ### Erasure patterns -/

/-- Number of unerased positions. -/
def cnt {n : ℕ} (s : Fin n → Bool) : ℕ := ∑ i, if s i then 1 else 0

lemma cnt_not {n : ℕ} (s : Fin n → Bool) : cnt (fun i => !s i) + cnt s = n := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  have : ∀ i, ((if (!s i) = true then 1 else 0) + if s i = true then 1 else 0) = 1 := by
    intro i; cases s i <;> simp
  rw [Finset.sum_congr rfl fun i _ => this i]; simp

lemma cnt_flip {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    cnt (Function.update s i (!s i)) ≠ cnt s := by
  unfold cnt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if s j = true then 1 else 0) (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, (if Function.update s i (!s i) j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if s j = true then 1 else 0 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  cases s i <;> simp

/-- At least a quarter of the patterns have fewer than half of the positions unerased. -/
lemma low_card {n : ℕ} (hn : 0 < n) :
    2 ^ n ≤ 4 * (Finset.univ.filter fun s : Fin n → Bool => 2 * cnt s < n).card := by
  classical
  set L := Finset.univ.filter fun s : Fin n → Bool => 2 * cnt s < n with hL
  set H := Finset.univ.filter fun s : Fin n → Bool => n < 2 * cnt s with hH
  set E := Finset.univ.filter fun s : Fin n → Bool => 2 * cnt s = n with hE
  have a : H.card ≤ L.card := by
    refine Finset.card_le_card_of_injOn (fun s i => !s i) (fun s hs => ?_) fun s _ t _ h => ?_
    · have h1 := (Finset.mem_filter.mp hs).2
      have h2 := cnt_not s
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only at h1 ⊢; omega⟩
    · funext i; have := congrFun h i; simpa using this
  have b : E.card ≤ (L ∪ H).card := by
    refine Finset.card_le_card_of_injOn (fun s => Function.update s ⟨0, hn⟩ (!s ⟨0, hn⟩))
      (fun s hs => ?_) fun s _ t _ h => ?_
    · have h1 := (Finset.mem_filter.mp hs).2
      have h2 := cnt_flip ⟨0, hn⟩ s
      rcases lt_or_gt_of_ne h2 with k | k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    · funext i
      have := congrFun h i
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simpa using this
      · simpa [Function.update_of_ne hi] using this
  have u : (Finset.univ : Finset (Fin n → Bool)) = E ∪ (L ∪ H) := by
    ext s
    simp only [hE, hL, hH, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have t : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have c1 := Finset.card_union_le E (L ∪ H)
  have c2 := Finset.card_union_le L H
  rw [← u, t] at c1
  omega

/-- The erasure channel with erasure probability `1/2`. -/
def halfBec : DMC Bool (Option Bool) := bec (1 / 2) (by norm_num) (by norm_num)

lemma halfBec_none (b : Bool) : halfBec.trans b none = 1 / 2 := rfl

lemma halfBec_some (b c : Bool) : halfBec.trans b (some c) = if b = c then 1 / 2 else 0 := by
  change (if b = c then (1 : ℝ) - 1 / 2 else 0) = _
  norm_num

lemma halfBec_one (b : Bool) (z : Option Bool) : halfBec.trans b z ≤ 1 / 2 := by
  cases z with
  | none => exact le_rfl
  | some c => rw [halfBec_some]; split_ifs <;> norm_num

lemma halfBec_supp (b : Bool) (z : Option Bool) (h : halfBec.trans b z ≠ 0) :
    (if z.isSome then some b else none) = z := by
  cases z with
  | none => rfl
  | some c =>
    rw [halfBec_some] at h
    have : b = c := by by_contra k; exact h (if_neg k)
    simp [this]

lemma halfBec_two (z : Option Bool) :
    ∑ b, halfBec.trans b z = (1 / 2 : ℝ) ^ (if z.isSome then 1 else 0) := by
  cases z with
  | none => rw [Fintype.sum_bool, halfBec_none, halfBec_none]; norm_num
  | some c => rw [Fintype.sum_bool, halfBec_some, halfBec_some]; cases c <;> norm_num

lemma halfBec_le (n : ℕ) (x : Fin n → Bool) (y : Fin n → Option Bool) :
    (halfBec.power n).trans x y ≤ (1 / 2 : ℝ) ^ n := by
  have : ∀ i, halfBec.trans (x i) (y i) ≤ 1 / 2 := fun i => halfBec_one _ _
  calc ∏ i, halfBec.trans (x i) (y i) ≤ ∏ _i : Fin n, (1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => halfBec.nonneg _ _) fun i _ => this i
    _ = _ := by simp

/-- Unerased positions of an output. -/
def pat {n : ℕ} (y : Fin n → Option Bool) : Fin n → Bool := fun i => (y i).isSome

/-- The erasure pattern is uniform and independent of the input. -/
lemma halfBec_pattern (n : ℕ) (x : Fin n → Bool) (F : (Fin n → Bool) → ℝ) :
    ∑ y, F (pat y) * (halfBec.power n).trans x y = (1 / 2 : ℝ) ^ n * ∑ s, F s := by
  classical
  rw [Finset.mul_sum]
  symm
  let e : (Fin n → Bool) → (Fin n → Option Bool) := fun s i => if s i then some (x i) else none
  have pe : ∀ s, pat (e s) = s := by
    intro s; funext i; simp only [pat, e]; cases s i <;> simp
  refine Fintype.sum_of_injective e (fun s t h => by rw [← pe s, ← pe t, h]) _ _ ?_ ?_
  · intro y hy
    have : ∃ i, halfBec.trans (x i) (y i) = 0 := by
      by_contra hc
      push Not at hc
      refine hy ⟨pat y, funext fun i => ?_⟩
      exact halfBec_supp _ _ (hc i)
    obtain ⟨i, hi⟩ := this
    have : (halfBec.power n).trans x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this, mul_zero]
  · intro s
    rw [pe, mul_comm]
    congr 1
    have : ∀ i, halfBec.trans (x i) (e s i) = 1 / 2 := by
      intro i
      cases h : s i
      · simp only [e, h]; exact halfBec_none _
      · simp only [e, h, ite_true]; rw [halfBec_some, if_pos rfl]
    simp only [DMC.power, this]; simp

/-- Summed over all inputs, an output with `k` unerased positions has weight `2^{-k}`. -/
lemma halfBec_col (n : ℕ) (y : Fin n → Option Bool) :
    ∑ x, (halfBec.power n).trans x y = (1 / 2 : ℝ) ^ cnt (pat y) := by
  simp only [DMC.power]
  rw [← Fintype.prod_sum (fun i b => halfBec.trans b (y i))]
  unfold cnt
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => halfBec_two (y i)

/-! ### The counterexample -/

/-- Receiver 1 sees the erasure channel; receiver 2 sees a constant. -/
def halfBecBC : BroadcastChannel Bool (Option Bool) Unit where
  trans := fun x y => halfBec.trans x y.1
  nonneg := fun x y => halfBec.nonneg _ _
  sum_one := fun x => by
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact halfBec.sum_one x

lemma marg1_halfBecBC : marg1 halfBecBC = halfBec :=
  dmc_ext fun x y => by simp [marg1, halfBecBC]

/-- Every code whose first message set has at least `2^{n/2}` elements has error probability at
least `1/16` at receiver 1. -/
theorem halfBec_error {n : ℕ} (hn : 0 < n) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (c : Code (Fin n → Bool) (Fin n → Option Bool) (Fin n → Unit) M₁ M₂)
    (hM : (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) ≤ M₁) :
    1 / 16 ≤ errProb₁ (blockBC halfBecBC n) h₁ h₂ c := by
  classical
  set A := halfBec.power n with hA
  have m1 : marg1 (blockBC halfBecBC n) = A := by rw [marg1_blockBC, marg1_halfBecBC]
  set G := Finset.univ.filter fun y : Fin n → Option Bool => 2 * cnt (pat y) < n with hG
  set l : ℝ := ((Finset.univ.filter fun s : Fin n → Bool => 2 * cnt s < n).card : ℝ) with hl
  set g : ℝ := (1 / 2 : ℝ) ^ n * l with hgdef
  have pn : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have two : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have g4 : 1 / 4 ≤ g := by
    have : ((2 ^ n : ℕ) : ℝ) ≤ ((4 * (Finset.univ.filter fun s : Fin n → Bool =>
      2 * cnt s < n).card : ℕ) : ℝ) := Nat.cast_le.mpr (low_card hn)
    push_cast at this
    have := mul_le_mul_of_nonneg_left this pn.le
    rw [two] at this
    rw [hgdef]; linarith
  have hg : ∀ x, ∑ y ∈ G, A.trans x y = g := by
    intro x
    have := halfBec_pattern n x fun s => if 2 * cnt s < n then 1 else 0
    rw [Finset.sum_boole] at this
    rw [hgdef, hl, ← this, hG, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hA]
  have key := errProb₁_ge (blockBC halfBecBC n) h₁ h₂ c G (a := fun _ => (1 / 2 : ℝ) ^ n) (g := g)
    (by rw [m1]; exact halfBec_le n) (by rw [m1]; exact hg)
  have Mpos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr h₁
  have small : ∀ y ∈ G, (1 : ℝ) ≤ (1 / 2 : ℝ) ^ cnt (pat y) * (3 / 4 * M₁) := by
    intro y hy
    have hc := (Finset.mem_filter.mp hy).2
    set k := cnt (pat y)
    have r0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos two_pos _
    have r1 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * (2 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 2 := by
      rw [← Real.rpow_add two_pos, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
        Real.rpow_neg_one]; norm_num
    have r2 : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by nlinarith
    have hk : (k : ℝ) ≤ n * (1 / 2) + -(1 / 2) := by
      have : ((2 * k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hc
      push_cast at this; linarith
    have e : (2 : ℝ) ^ k ≤ 3 / 4 * M₁ := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 2) + -(1 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hk
        _ = (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) * (2 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_add two_pos _ _
        _ ≤ M₁ * (3 / 4) := mul_le_mul hM r2 r0.le Mpos.le
        _ = _ := mul_comm _ _
    have := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
    rwa [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow] at this
  have count : (G.card : ℝ) ≤ 3 / 4 * M₁ * (2 ^ n * g) := by
    calc (G.card : ℝ) = ∑ _y ∈ G, (1 : ℝ) := by simp
      _ ≤ ∑ y ∈ G, (1 / 2 : ℝ) ^ cnt (pat y) * (3 / 4 * M₁) := Finset.sum_le_sum small
      _ = 3 / 4 * M₁ * ∑ y ∈ G, ∑ x, A.trans x y := by
          rw [← Finset.sum_mul, mul_comm]
          simp only [hA, halfBec_col]
      _ = 3 / 4 * M₁ * (2 ^ n * g) := by
          rw [Finset.sum_comm]
          simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have last : (∑ _y ∈ G, (1 / 2 : ℝ) ^ n) / M₁ ≤ 3 / 4 * g := by
    rw [div_le_iff₀ Mpos, Finset.sum_const, nsmul_eq_mul]
    calc (G.card : ℝ) * (1 / 2) ^ n ≤ 3 / 4 * M₁ * (2 ^ n * g) * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_right count pn.le
      _ = 3 / 4 * g * M₁ * ((1 / 2) ^ n * 2 ^ n) := by ring
      _ = _ := by rw [two, mul_one]
  linarith

/-- The pair `(1/2, 0)` is not achievable. -/
theorem halfBec_not_achievable : ¬ Achievable halfBecBC (1 / 2, 0) := by
  rintro ⟨_, _, h⟩
  obtain ⟨n, hn, M₁, M₂, h₁, h₂, c, k1, _, e1, _⟩ := h (1 / 17) (by norm_num)
  have := halfBec_error hn h₁ h₂ c k1
  linarith

/-- The pair `(1/2, 0)` is in the inner bound. -/
theorem halfBec_mem_inner : ((1 / 2 : ℝ), (0 : ℝ)) ∈ lmsyInner halfBecBC := by
  classical
  have n2 : negPLogP (1 / 2) = 1 / 2 := by
    rw [negPLogP_eq_mul (by norm_num), log2, one_div, Real.log_inv, neg_div,
      div_self (Real.log_pos one_lt_two).ne']; norm_num
  have n4 : negPLogP (1 / 4) = 1 / 2 := by
    have := negPLogP_mul (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
    rw [n2, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at this
    rw [this]; norm_num
  have v : ig (marg1 halfBecBC) (marg2 halfBecBC) (bv (1 / 2)) = 1 / 2 := by
    rw [marg1_halfBecBC]
    unfold ig gam ent out marg2 halfBecBC halfBec bec bv
    simp only [Fintype.sum_bool, Fintype.sum_option, Pi.single_apply, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [ite_true, Bool.false_eq_true, reduceCtorEq, ite_false, mul_one, mul_zero, zero_mul,
      one_mul, add_zero, zero_add]
    norm_num [n2, n4, nl_zero, nl_one]
  have k := ig_le_cs1 halfBecBC (bv_nonneg (q := 1 / 2) (by norm_num) (by norm_num))
  rw [v, bv_mass, mul_one] at k
  rw [lmsyInner_eq]
  exact InnerH.mono (cs_mem_inner (marg1 halfBecBC) (marg2 halfBecBC)) (by norm_num) le_rfl k le_rfl

/-- **The reading without closure is false.** -/
theorem lmsyInnerBound_achievable_false : ¬ LMSYInnerBoundExact := fun h =>
  halfBec_not_achievable (h _ _ _ halfBecBC _ halfBec_mem_inner)

/-! ### Channels with a blind second receiver -/

/-- A code for the channel to receiver 1 is a code with one dummy message for receiver 2. -/
def oneCode {n M : ℕ} (enc : Fin M → Fin n → X) (dec : (Fin n → Y₁) → Fin M) :
    Code (Fin n → X) (Fin n → Y₁) (Fin n → Unit) M 1 where
  enc :=
    { trans := fun m x => by classical exact if x = enc m.1 then 1 else 0
      nonneg := fun m x => by split_ifs <;> norm_num
      sum_one := fun m => by simp }
  dec₁ := dec
  dec₂ := fun _ => 0

/-- Rates achievable over the channel to receiver 1 are achievable when receiver 2 is blind. -/
lemma achievable_blind (W : BroadcastChannel X Y₁ Unit) {R r : ℝ} (h : IsDmcAchievableRate (marg1 W) R)
    (r0 : 0 ≤ r) (hr : r = 0 ∨ r < R) : Achievable W (r, 0) := by
  classical
  refine ⟨r0, le_rfl, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (R - r))
  set n := max (max N k) 1
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hh := hN n ((le_max_left N k).trans (le_max_left _ _))
  dsimp only at hh
  generalize hMd : max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) = M at hh
  obtain ⟨enc, dec, he⟩ := hh
  have hM : 0 < M := by rw [← hMd]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have k1 : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (M : ℝ) := by
    rcases hr with z | hlt
    · rw [z, mul_zero, Real.rpow_zero]; exact_mod_cast hM
    · have d : 0 < R - r := sub_pos.mpr hlt
      have kn : (k : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N k).trans (le_max_left _ _))
      have one : 1 ≤ (n : ℝ) * (R - r) := by
        have := mul_le_mul_of_nonneg_right (hk.trans kn) d.le
        rwa [one_div, inv_mul_cancel₀ d.ne'] at this
      have b1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
        Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) r0)
      have b2 : 2 * (2 : ℝ) ^ ((n : ℝ) * r) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        calc 2 * (2 : ℝ) ^ ((n : ℝ) * r) = (2 : ℝ) ^ (1 + (n : ℝ) * r) := by
              rw [Real.rpow_add two_pos, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have b3 := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))
      have b4 : ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℕ) : ℝ) ≤ M := by
        rw [← hMd]; exact Nat.cast_le.mpr (le_max_right _ _)
      linarith
  have k2 : (2 : ℝ) ^ ((n : ℝ) * 0) ≤ ((1 : ℕ) : ℝ) := by norm_num
  set c := oneCode enc dec
  have e1 : errProb₁ (blockBC W n) hM one_pos c ≤ ε := by
    refine le_trans (le_of_eq ?_) he
    unfold errProb₁ estErrorProb dmcAvgError
    rw [if_neg hM.ne', Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [msg_out_pmf, marg1_blockBC]
    simp only [c, oneCode, Finset.univ_unique, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.cast_one, mul_one, one_div, mul_ite, mul_zero]
  have e2 : errProb₂ (blockBC W n) hM one_pos c ≤ ε := by
    refine le_trans (le_of_eq ?_) hε.le
    unfold errProb₂ estErrorProb
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [if_neg]
    simp only [ne_eq, not_not]
    exact Subsingleton.elim _ _
  obtain ⟨q1, q2⟩ := equiv_of_leak (blockBC W n) hM one_pos c k1 k2
  have l1 : leak₁ (blockBC W n) hM one_pos c ≤ 0 := by
    have e : leak₁ (blockBC W n) hM one_pos c = _ :=
      minf_eq (codeLaw (blockBC W n) hM one_pos c) (fun t => t.1.1) (fun t => t.2.2)
    have a := Hf_le (codeLaw (blockBC W n) hM one_pos c) (fun t => (t.1.1, t.2.2)) (fun p => p.1)
    have b : Hf (codeLaw (blockBC W n) hM one_pos c) (fun t => t.2.2) ≤ 0 := by
      have := shannonEntropy_le_log2_card ((codeLaw (blockBC W n) hM one_pos c).map fun t => t.2.2)
      simpa [Hf, log2] using this
    rw [e]; linarith
  have l2 : leak₂ (blockBC W n) hM one_pos c ≤ 0 := by
    have e : leak₂ (blockBC W n) hM one_pos c = _ :=
      minf_eq (codeLaw (blockBC W n) hM one_pos c) (fun t => t.1.2) (fun t => t.2.1)
    have a := Hf_le (codeLaw (blockBC W n) hM one_pos c) (fun t => (t.1.2, t.2.1)) (fun p => p.2)
    have b : Hf (codeLaw (blockBC W n) hM one_pos c) (fun t => t.1.2) ≤ 0 := by
      rw [Hf_msg2]; simp [log2]
    rw [e]; linarith
  have ε0 : (0 : ℝ) ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε.le
  exact ⟨n, hn, M, 1, hM, one_pos, c, k1, k2, e1, e2, (q1.trans l1).trans ε0, (q2.trans l2).trans ε0⟩

/-- **The cited theorem holds whenever receiver 2 is blind**, for an arbitrary, possibly noisy,
channel to receiver 1. -/
theorem lmsyInnerBound_blind [Nonempty X] (W : BroadcastChannel X Y₁ Unit) :
    ∀ R ∈ lmsyInner W, R ∈ secrecyCapacity W := by
  intro R hR
  have b0 : ∀ P, mutualInfo ((marg2 W).joint P) = 0 := by
    intro P
    refine le_antisymm ?_ (mutualInfo_nonneg _)
    have a := shannonEntropy_le_log2_card ((marg2 W).joint P).snd
    have b := Hf_le ((marg2 W).joint P) (fun t => t) Prod.fst
    have c : shannonEntropy ((marg2 W).joint P).fst ≤ shannonEntropy ((marg2 W).joint P) := by
      rw [fst_eq_map]
      have i : ((marg2 W).joint P).map (fun t => t) = (marg2 W).joint P :=
        ProbDist_ext fun a => by
          simp only [ProbDist.map]
          rw [Finset.sum_eq_single a (by intro b _ hb; exact if_neg hb) (by simp)]; simp
      unfold Hf at b; rwa [i] at b
    have d : log2 ((Fintype.card Unit : ℕ) : ℝ) = 0 := by simp [log2]
    rw [d] at a
    unfold mutualInfo; linarith
  have mc : MoreCapable W := fun P => by unfold gX; rw [b0, sub_zero]; exact mutualInfo_nonneg _
  obtain ⟨⟨⟨P, hP⟩, _⟩, _, width⟩ := moreCapable_caps mc
  have cap : cs1 W ≤ (marg1 W).capacity := by
    rw [← hP]; unfold gX; rw [b0, sub_zero]; exact dmc_mutualInfo_le_capacity (marg1 W) P
  have ho : R ∈ lmsyOuter W := by
    rw [lmsyOuter_eq]; rw [lmsyInner_eq] at hR; exact InnerH.subset_outer _ _ hR
  have s := (outer_sum_le ho).trans (width.trans cap)
  have z2 : R.2 = 0 := by
    obtain ⟨_, h2, U, V₁, V₂, _, _, _, Q, _, _, h4⟩ := hR
    have a2 : iV2Y2 Q W ≤ _ := cmi_le _ _ _ _
    have b1 : 0 ≤ iV1V2 Q W := cmi_nonneg _ _ _ _
    have b3 : 0 ≤ iV2Y1c Q W := cmi_nonneg _ _ _ _
    have c2 : log2 (Fintype.card Unit) = 0 := by simp [log2]
    rw [c2] at a2
    exact le_antisymm (by linarith) h2
  have h1 := hR.1
  have eR : R = (R.1, 0) := Prod.ext rfl z2
  rw [z2, add_zero] at s
  rcases h1.eq_or_lt with z | pos
  · rw [eR, ← z]
    exact subset_closure (achievable_blind W (isDmcAchievableRate_zero _) le_rfl (Or.inl rfl))
  · rw [eR]
    have hc : Continuous fun t : ℝ => (t, (0 : ℝ)) := by fun_prop
    have m : R.1 ∈ closure (Set.Ico 0 R.1) := by
      rw [closure_Ico pos.ne]; exact ⟨pos.le, le_rfl⟩
    refine map_mem_closure (f := fun t : ℝ => (t, (0 : ℝ))) hc m fun t ht => ?_
    obtain ⟨r, r1, r2⟩ := exists_between (ht.2.trans_le s)
    exact achievable_blind W (shannon_channel_coding_achievability _ r (ht.1.trans r1.le) r2) ht.1
      (Or.inr r1)

/-- The pair `(1/2, 0)` of the erasure channel is a limit of achievable pairs. -/
theorem halfBec_mem_capacity : ((1 / 2 : ℝ), (0 : ℝ)) ∈ secrecyCapacity halfBecBC :=
  lmsyInnerBound_blind halfBecBC _ halfBec_mem_inner

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
