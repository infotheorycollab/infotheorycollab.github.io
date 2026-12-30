import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Disc

/-!
# Determinism of the entropy-regularized Bellman step

`splitting_ge` is the paper's determinism lemma for an arbitrary (countable) reproduction alphabet:
among all joint laws of a binary state and a reproduction symbol, the entropy of the symbol plus a
symmetric concave posterior cost is minimized either by revealing the state or by holding.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

lemma negMulLog_add_negMulLog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    negMulLog a + negMulLog b = negMulLog (a + b) + (a + b) * binEntropy (a / (a + b)) := by
  have hs : 0 < a + b := by positivity
  have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1]
  unfold negMulLog
  rw [log_div ha.ne' hs.ne', log_div hb.ne' hs.ne']
  field_simp
  ring

/-- One symbol: concavity along the mixture of the three extreme points. -/
lemma splitting_term {W : ℝ → ℝ} (hW : ConcaveOn ℝ (Set.Icc 0 1) W) (h10 : W 1 = W 0)
    {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    u * v * (negMulLog (a + b) + (a + b) * W (a / (a + b)))
      + (u * (1 - v)) * (negMulLog a + a * W 0) + ((1 - u) * v) * (negMulLog b + b * W 0)
    ≤ negMulLog (u * a + v * b) + (u * a + v * b) * W (u * a / (u * a + v * b)) := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have w1 : 0 ≤ u * v := by positivity
  have w2 : 0 ≤ u * (1 - v) := mul_nonneg hu0 (by linarith)
  have w3 : 0 ≤ (1 - u) * v := mul_nonneg (by linarith) hv0
  have w4 : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (by linarith) (by linarith)
  -- entropy part
  have e1 : u * v * negMulLog (a + b) + (u * (1 - v)) * negMulLog a + ((1 - u) * v) * negMulLog b
      ≤ negMulLog (u * a + v * b) := by
    have h := concaveOn_negMulLog.le_map_sum (t := (Finset.univ : Finset (Fin 4)))
      (w := ![u * v, u * (1 - v), (1 - u) * v, (1 - u) * (1 - v)]) (p := ![a + b, a, b, 0])
      (by intro i _; fin_cases i <;> simpa using by assumption)
      (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; fin_cases i <;> simp <;> positivity)
    simp only [Fin.sum_univ_four, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      negMulLog_zero, mul_zero, add_zero, Matrix.cons_val] at h
    refine h.trans (le_of_eq ?_)
    congr 1; ring
  -- posterior part
  have e2 : u * v * ((a + b) * W (a / (a + b))) + (u * (1 - v)) * (a * W 0)
      + ((1 - u) * v) * (b * W 0) ≤ (u * a + v * b) * W (u * a / (u * a + v * b)) := by
    rcases eq_or_lt_of_le (show 0 ≤ u * a + v * b by positivity) with hm | hm
    · have hua : u * a = 0 := by nlinarith [mul_nonneg hu0 ha, mul_nonneg hv0 hb]
      have hvb : v * b = 0 := by nlinarith [mul_nonneg hu0 ha, mul_nonneg hv0 hb]
      rw [← hm]
      have t1 : u * v * ((a + b) * W (a / (a + b))) = 0 := by
        have : u * v * (a + b) = 0 := by
          calc u * v * (a + b) = v * (u * a) + u * (v * b) := by ring
            _ = 0 := by rw [hua, hvb]; ring
        rw [← mul_assoc, this, zero_mul]
      have t2 : (u * (1 - v)) * (a * W 0) = 0 := by
        calc (u * (1 - v)) * (a * W 0) = (u * a) * ((1 - v) * W 0) := by ring
          _ = 0 := by rw [hua]; ring
      have t3 : ((1 - u) * v) * (b * W 0) = 0 := by
        calc ((1 - u) * v) * (b * W 0) = (v * b) * ((1 - u) * W 0) := by ring
          _ = 0 := by rw [hvb]; ring
      rw [t1, t2, t3]; simp
    · set m := u * a + v * b with hmdef
      have hab : 0 ≤ a / (a + b) ∧ a / (a + b) ≤ 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have h := hW.le_map_sum (t := (Finset.univ : Finset (Fin 3)))
        (w := ![u * v * (a + b) / m, u * (1 - v) * a / m, (1 - u) * v * b / m])
        (p := ![a / (a + b), 1, 0])
        (by intro i _; fin_cases i <;> simp <;> positivity)
        (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
          rw [← add_div, ← add_div, div_eq_one_iff_eq hm.ne']; rw [hmdef]; ring)
        (by intro i _; fin_cases i <;> simp <;> first | exact hab | skip)
      simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
        Matrix.cons_val, h10] at h
      have e : u * v * (a + b) / m * (a / (a + b)) + u * (1 - v) * a / m = u * a / m := by
        rcases eq_or_lt_of_le (show 0 ≤ a + b by positivity) with h0 | h0
        · have : a = 0 := by linarith
          simp [this]
        · field_simp; ring
      rw [e] at h
      have h' := mul_le_mul_of_nonneg_left h hm.le
      refine le_trans (le_of_eq ?_) h'
      field_simp
  nlinarith [e1, e2]

/-- **Determinism lemma, homogeneous form.** `a, b` are the masses of the two source states, and
`u k`, `v k` the conditional probabilities of the reproduction symbol `k` given each state. -/
theorem splitting_ge {ι : Type*} {W : ℝ → ℝ} (hW : ConcaveOn ℝ (Set.Icc 0 1) W) (h10 : W 1 = W 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : ι → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hu : HasSum u 1) (hv : HasSum v 1)
    {c : ℝ} (hc1 : (a + b) * c ≤ (a + b) * (binEntropy (a / (a + b)) + W 0))
    (hc2 : (a + b) * c ≤ (a + b) * W (a / (a + b)))
    {F : ι → ℝ} (hF0 : ∀ k, 0 ≤ F k)
    (hF : ∀ k, negMulLog (u k * a + v k * b)
      + (u k * a + v k * b) * W (u k * a / (u k * a + v k * b)) ≤ F k) :
    ENNReal.ofReal (negMulLog (a + b) + (a + b) * c) ≤ ∑' k, ENNReal.ofReal (F k) := by
  by_cases hsum : Summable F
  swap
  · have : ∑' k, ENNReal.ofReal (F k) = ∞ := by
      by_contra hne
      refine hsum ((ENNReal.summable_toReal hne).congr fun k => ?_)
      exact ENNReal.toReal_ofReal (hF0 k)
    rw [this]; exact le_top
  rw [← ENNReal.ofReal_tsum_of_nonneg hF0 hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu1 : ∀ k, u k ≤ 1 := fun k => hu.tsum_eq ▸ hu.summable.le_tsum k fun j _ => hu0 j
  have hv1 : ∀ k, v k ≤ 1 := fun k => hv.tsum_eq ▸ hv.summable.le_tsum k fun j _ => hv0 j
  have huv : Summable fun k => u k * v k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hu0 k) (hv0 k))
      (fun k => mul_le_of_le_one_right (hu0 k) (hv1 k)) hu.summable
  set σ := ∑' k, u k * v k with hσ
  have hσ0 : 0 ≤ σ := tsum_nonneg fun k => mul_nonneg (hu0 k) (hv0 k)
  have hσ1 : σ ≤ 1 := by
    rw [← hu.tsum_eq]
    exact huv.tsum_le_tsum (fun k => mul_le_of_le_one_right (hu0 k) (hv1 k)) hu.summable
  set A := negMulLog (a + b) + (a + b) * W (a / (a + b))
  set B := negMulLog a + a * W 0
  set C := negMulLog b + b * W 0
  have hs : HasSum (fun k => u k * v k * A + (u k - u k * v k) * B + (v k - u k * v k) * C)
      (σ * A + (1 - σ) * B + (1 - σ) * C) :=
    ((huv.hasSum.mul_right A).add ((hu.sub huv.hasSum).mul_right B)).add
      ((hv.sub huv.hasSum).mul_right C)
  have hle : σ * A + (1 - σ) * B + (1 - σ) * C ≤ ∑' k, F k := by
    refine hasSum_le (fun k => ?_) hs hsum.hasSum
    refine le_trans (le_of_eq ?_) ((splitting_term hW h10 ha hb ⟨hu0 k, hu1 k⟩ ⟨hv0 k, hv1 k⟩).trans
      (hF k))
    ring
  refine le_trans ?_ hle
  have hBC : negMulLog (a + b) + (a + b) * c ≤ B + C := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · simp only [B, C, ← h0, zero_add, zero_mul, negMulLog_zero] at hc1 ⊢
      simp only [zero_div, binEntropy_zero, zero_add] at hc1
      linarith
    rcases eq_or_lt_of_le hb with h1 | h1
    · simp only [B, C, ← h1, add_zero, zero_mul, negMulLog_zero] at hc1 ⊢
      rw [div_self h0.ne', binEntropy_one, zero_add] at hc1
      linarith
    · have := negMulLog_add_negMulLog h0 h1
      simp only [B, C]
      nlinarith
  have hA : negMulLog (a + b) + (a + b) * c ≤ A := by simp only [A]; linarith
  nlinarith

/-! ### The supersolution -/

/-- Paper's `p_k = (1 - q^k)/2`. -/
noncomputable def pk (p : ℝ) (k : ℕ) : ℝ := (1 - (1 - 2 * p) ^ k) / 2

/-- Expected Hamming error over one period-`k` reveal-and-hold cycle. -/
noncomputable def cycErr (p : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, pk p j

/-- `j` Markov steps applied to the predictive probability `x`. -/
noncomputable def stepIter (p : ℝ) (j : ℕ) (x : ℝ) : ℝ := 1 / 2 - (1 / 2 - x) * (1 - 2 * p) ^ j

/-- Cost of holding for `m` steps and then revealing, relative to `γ` per held step. -/
noncomputable def holdCost (p lam gam : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  binEntropy (stepIter p m x) + lam * ∑ j ∈ Finset.range m, stepIter p j x - m * gam

/-- The value function at predictive probability `x`. -/
noncomputable def valJ (p lam gam : ℝ) (x : ℝ) : ℝ := ⨅ m : ℕ, holdCost p lam gam m (min x (1 - x))

section
variable {p lam gam : ℝ}

lemma stepIter_zero_right (j : ℕ) : stepIter p j 0 = pk p j := by unfold stepIter pk; ring

lemma stepIter_zero_left (x : ℝ) : stepIter p 0 x = x := by unfold stepIter; ring

lemma stepIter_step (j : ℕ) (x : ℝ) :
    stepIter p j (x * (1 - p) + (1 - x) * p) = stepIter p (j + 1) x := by
  unfold stepIter; ring

lemma stepIter_mem (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    stepIter p j x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h1 : 0 ≤ (1 - 2 * p) ^ j := pow_nonneg (by linarith) _
  have h2 : (1 - 2 * p) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 ≤ (1 / 2 - x) * (1 - 2 * p) ^ j := mul_nonneg (by linarith [hx.2]) h1
  have h4 : (1 / 2 - x) * (1 - 2 * p) ^ j ≤ (1 / 2 - x) * 1 :=
    mul_le_mul_of_nonneg_left h2 (by linarith [hx.2])
  unfold stepIter
  constructor <;> linarith [hx.1]

lemma stepIter_mono (hp2 : p ≤ 1 / 2) (j : ℕ) : Monotone (stepIter p j) := by
  intro x y hxy
  have h1 : 0 ≤ (1 - 2 * p) ^ j := pow_nonneg (by linarith) _
  unfold stepIter
  nlinarith

lemma holdCost_mono (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (m : ℕ) :
    MonotoneOn (holdCost p lam gam m) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  unfold holdCost
  have h1 : binEntropy (stepIter p m x) ≤ binEntropy (stepIter p m y) := by
    refine binEntropy_strictMonoOn.monotoneOn ?_ ?_ (stepIter_mono hp2 m hxy)
    · simpa using stepIter_mem hp hp2 m hx
    · simpa using stepIter_mem hp hp2 m hy
  have h2 : ∑ j ∈ Finset.range m, stepIter p j x ≤ ∑ j ∈ Finset.range m, stepIter p j y :=
    Finset.sum_le_sum fun j _ => stepIter_mono hp2 j hxy
  have := mul_le_mul_of_nonneg_left h2 hl
  linarith

lemma holdCost_zero_arg (m : ℕ) :
    holdCost p lam gam m 0 = binEntropy (pk p m) + lam * cycErr p m - m * gam := by
  unfold holdCost cycErr
  simp_rw [stepIter_zero_right]

lemma min_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : min x (1 - x) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  constructor
  · exact le_min hx.1 (by linarith [hx.2])
  · rcases le_total x (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

/-- The hypothesis on `(λ, γ)`: `γ` lies below the Lagrangian of every periodic coder. -/
def SubLagrangian (p lam gam : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m * gam ≤ binEntropy (pk p m) + lam * cycErr p m

lemma holdCost_nonneg (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ holdCost p lam gam m x := by
  refine le_trans ?_ (holdCost_mono (gam := gam) hp hp2 hl m ⟨le_rfl, by norm_num⟩ hx hx.1)
  rw [holdCost_zero_arg]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp [pk, cycErr]
  · linarith [h m h0]

lemma valJ_bddBelow (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range fun m : ℕ => holdCost p lam gam m (min x (1 - x))) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact holdCost_nonneg hp hp2 hl h m (min_mem hx)⟩

lemma valJ_nonneg (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ valJ p lam gam x :=
  le_ciInf fun m => holdCost_nonneg hp hp2 hl h m (min_mem hx)

lemma binEntropy_min (x : ℝ) : binEntropy (min x (1 - x)) = binEntropy x := by
  rcases min_choice x (1 - x) with h | h <;> rw [h]
  exact binEntropy_one_sub x

lemma valJ_le_entropy (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : valJ p lam gam x ≤ binEntropy x := by
  refine (ciInf_le (valJ_bddBelow hp hp2 hl h hx) 0).trans (le_of_eq ?_)
  simp [holdCost, stepIter_zero_left, binEntropy_min]

/-- Posterior cost after an action: distortion plus cost-to-go, minus `γ`. -/
noncomputable def postW (p lam gam : ℝ) (b : ℝ) : ℝ :=
  lam * min b (1 - b) + valJ p lam gam (b * (1 - p) + (1 - b) * p) - gam

lemma step_mem (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    b * (1 - p) + (1 - b) * p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hb
  constructor
  · nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - p), mul_nonneg (by linarith : 0 ≤ 1 - b) hp]
  · nlinarith [mul_nonneg h0 hp, mul_nonneg (by linarith : 0 ≤ 1 - b) (by linarith : 0 ≤ 1 - p)]

lemma min_step (hp2 : p ≤ 1 / 2) (b : ℝ) :
    min (b * (1 - p) + (1 - b) * p) (1 - (b * (1 - p) + (1 - b) * p))
      = min b (1 - b) * (1 - p) + (1 - min b (1 - b)) * p := by
  rcases le_total b (1 - b) with h | h
  · rw [min_eq_left h, min_eq_left]; nlinarith
  · rw [min_eq_right h, min_eq_right]
    · ring
    · nlinarith

/-- The posterior cost is the infimum of the hold costs with one more step. -/
lemma postW_eq (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    postW p lam gam b = ⨅ m : ℕ, holdCost p lam gam (m + 1) (min b (1 - b)) := by
  have hbd := valJ_bddBelow hp hp2 hl h (step_mem hp hp2 hb)
  have key : ∀ m : ℕ, holdCost p lam gam (m + 1) (min b (1 - b))
      = (lam * min b (1 - b) - gam) + holdCost p lam gam m
        (min (b * (1 - p) + (1 - b) * p) (1 - (b * (1 - p) + (1 - b) * p))) := by
    intro m
    rw [min_step hp2]
    unfold holdCost
    rw [stepIter_step, Finset.sum_range_succ', stepIter_zero_left]
    simp_rw [stepIter_step]
    push_cast; ring
  simp_rw [key]
  rw [← add_ciInf hbd]
  unfold postW valJ
  ring

lemma postW_bdd (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range fun m : ℕ => holdCost p lam gam (m + 1) (min b (1 - b))) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact holdCost_nonneg hp hp2 hl h _ (min_mem hb)⟩

lemma postW_nonneg (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ postW p lam gam b := by
  rw [postW_eq hp hp2 hl h hb]
  exact le_ciInf fun m => holdCost_nonneg hp hp2 hl h _ (min_mem hb)

lemma postW_symm (b : ℝ) : postW p lam gam (1 - b) = postW p lam gam b := by
  unfold postW valJ
  have e1 : min (1 - b) (1 - (1 - b)) = min b (1 - b) := by rw [sub_sub_cancel, min_comm]
  have e2 : min ((1 - b) * (1 - p) + (1 - (1 - b)) * p) (1 - ((1 - b) * (1 - p) + (1 - (1 - b)) * p))
      = min (b * (1 - p) + (1 - b) * p) (1 - (b * (1 - p) + (1 - b) * p)) := by
    rw [min_comm]; congr 1 <;> ring
  rw [e1, e2]

/-- Bellman inequality, holding branch. -/
lemma valJ_le_postW (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : valJ p lam gam b ≤ postW p lam gam b := by
  rw [postW_eq hp hp2 hl h hb]
  exact le_ciInf fun m => ciInf_le (valJ_bddBelow hp hp2 hl h hb) (m + 1)

/-- Bellman inequality, revealing branch. -/
lemma valJ_le_reveal (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    valJ p lam gam b ≤ binEntropy b + postW p lam gam 0 := by
  have := valJ_le_entropy hp hp2 hl h hb
  have := postW_nonneg hp hp2 hl h (b := 0) ⟨le_rfl, zero_le_one⟩
  linarith

lemma holdCost_concave (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (m : ℕ) :
    ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (holdCost p lam gam m) := by
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have hlin : ∀ j, stepIter p j (s • x + t • y) = s • stepIter p j x + t • stepIter p j y := by
    intro j
    unfold stepIter
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring
  have h1 : s • binEntropy (stepIter p m x) + t • binEntropy (stepIter p m y)
      ≤ binEntropy (stepIter p m (s • x + t • y)) := by
    rw [hlin]
    have half : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl (by norm_num)
    exact strictConcave_binEntropy.concaveOn.2 (half (stepIter_mem hp hp2 m hx))
      (half (stepIter_mem hp hp2 m hy)) hs ht hst
  unfold holdCost
  simp_rw [hlin]
  rw [Finset.sum_add_distrib]
  simp only [smul_eq_mul, ← Finset.mul_sum] at h1 ⊢
  have : (m : ℝ) * gam = s * (m * gam) + t * (m * gam) := by rw [← add_mul, hst, one_mul]
  have hlm : stepIter p m (s * x + t * y) = s * stepIter p m x + t * stepIter p m y := by
    simpa only [smul_eq_mul] using hlin m
  rw [hlm] at h1
  nlinarith

lemma postW_concave (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam) (h : SubLagrangian p lam gam) :
    ConcaveOn ℝ (Set.Icc 0 1) (postW p lam gam) := by
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have hz := convex_Icc (0 : ℝ) 1 hx hy hs ht hst
  rw [postW_eq hp hp2 hl h hx, postW_eq hp hp2 hl h hy, postW_eq hp hp2 hl h hz]
  refine le_ciInf fun m => ?_
  have hmx := min_mem hx
  have hmy := min_mem hy
  have h1 : s • (⨅ m : ℕ, holdCost p lam gam (m + 1) (min x (1 - x)))
      ≤ s • holdCost p lam gam (m + 1) (min x (1 - x)) :=
    smul_le_smul_of_nonneg_left (ciInf_le (postW_bdd hp hp2 hl h hx) m) hs
  have h2 : t • (⨅ m : ℕ, holdCost p lam gam (m + 1) (min y (1 - y)))
      ≤ t • holdCost p lam gam (m + 1) (min y (1 - y)) :=
    smul_le_smul_of_nonneg_left (ciInf_le (postW_bdd hp hp2 hl h hy) m) ht
  refine (add_le_add h1 h2).trans (((holdCost_concave hp hp2 hl (m + 1)).2 hmx hmy hs ht hst).trans ?_)
  refine holdCost_mono hp hp2 hl (m + 1) (convex_Icc _ _ hmx hmy hs ht hst) (min_mem hz) ?_
  simp only [smul_eq_mul]
  have a1 := mul_le_mul_of_nonneg_left (min_le_left x (1 - x)) hs
  have a2 := mul_le_mul_of_nonneg_left (min_le_right x (1 - x)) hs
  have a3 := mul_le_mul_of_nonneg_left (min_le_left y (1 - y)) ht
  have a4 := mul_le_mul_of_nonneg_left (min_le_right y (1 - y)) ht
  refine le_min (by linarith) ?_
  nlinarith

end

end InfoTheory.PaperProofs.CausalRdGaussMarkov
