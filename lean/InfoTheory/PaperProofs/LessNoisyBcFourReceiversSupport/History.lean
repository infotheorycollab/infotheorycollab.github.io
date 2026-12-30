import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Basic

/-! Comparison of output histories for a general functional, and the chain rule. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z T D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype D]

lemma sum_cons {M : Type} [AddCommMonoid M] {n : ℕ} (g : (Fin (n+1) → Y) → M) :
    ∑ y, g y = ∑ b, ∑ t : Fin n → Y, g (Fin.cons b t) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Y).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_snoc {M : Type} [AddCommMonoid M] {n : ℕ} (g : (Fin (n+1) → Y) → M) :
    ∑ y, g y = ∑ t : Fin n → Y, ∑ b, g (Fin.snoc t b) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Y).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

lemma power_cons (A : DMC X Y) {n : ℕ} (a : X) (s : Fin n → X) (b : Y) (t : Fin n → Y) :
    (A.power (n+1)).trans (Fin.cons a s) (Fin.cons b t) = A.trans a b * (A.power n).trans s t := by
  simp [DMC.power, Fin.prod_univ_succ]

lemma power_snoc (A : DMC X Y) {n : ℕ} (s : Fin n → X) (a : X) (t : Fin n → Y) (b : Y) :
    (A.power (n+1)).trans (Fin.snoc s a) (Fin.snoc t b) = (A.power n).trans s t * A.trans a b := by
  simp [DMC.power, Fin.prod_univ_castSucc]

/-- The current-letter vector on the event that the past output is `y`. -/
def cond (A : DMC X Y) (n : ℕ) (q : (Fin n → X) → X → ℝ) (y : Fin n → Y) : X → ℝ :=
  ∑ s, (A.power n).trans s y • q s

/-- `E F(P(X_i | B, Y^{i-1}))` in unnormalized form. -/
def Hist (F : (X → ℝ) → ℝ) (A : DMC X Y) (n : ℕ) (q : (Fin n → X) → X → ℝ) : ℝ :=
  ∑ y, F (cond A n q y)

lemma cond_nonneg (A : DMC X Y) {n : ℕ} {q : (Fin n → X) → X → ℝ} (hq : ∀ s, 0 ≤ q s)
    (y : Fin n → Y) : 0 ≤ cond A n q y :=
  Finset.sum_nonneg fun s _ => smul_nonneg ((A.power n).nonneg s y) (hq s)

lemma cond_sum (A : DMC X Y) {n : ℕ} (q : D → (Fin n → X) → X → ℝ) (y : Fin n → Y) :
    cond A n (∑ d, q d) y = ∑ d, cond A n (q d) y := by
  unfold cond
  simp only [Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

lemma cond_total (A : DMC X Y) {n : ℕ} (q : (Fin n → X) → X → ℝ) :
    ∑ y, cond A n q y = ∑ s, q s := by
  unfold cond
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, (A.power n).sum_one, one_smul]

lemma push_comb {S : Type} [Fintype S] (A : DMC X Y) (c : S → ℝ) (w : S → X → T → ℝ) (y : Y) :
    ∑ s, c s • push A (w s) y = push A (fun a => ∑ s, c s • w s a) y := by
  unfold push
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma cond_cons (A : DMC X Y) {n : ℕ} (q : (Fin (n+1) → X) → X → ℝ) (b : Y) (t : Fin n → Y) :
    cond A (n+1) q (Fin.cons b t) = cond A n (fun s => push A (fun a => q (Fin.cons a s)) b) t := by
  unfold cond
  rw [sum_cons, Finset.sum_comm]
  simp only [power_cons, push, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- **History comparison.** If `A` dominates `B` for `F` in one letter, then the whole
`A`-history leaves less `F` than the whole `B`-history. -/
theorem hist_mono {F : (X → ℝ) → ℝ} {A : DMC X Y} {B : DMC X Z} (h : Dom F A B) :
    ∀ (n : ℕ) (q : (Fin n → X) → X → ℝ), (∀ s, 0 ≤ q s) → Hist F A n q ≤ Hist F B n q := by
  intro n
  induction n with
  | zero =>
    intro q _
    simp [Hist, cond, DMC.power]
  | succ n ih =>
    intro q hq
    have e {V : Type} [Fintype V] (E : DMC X V) : Hist F E (n+1) q =
        ∑ b, Hist F E n (fun s => push E (fun a => q (Fin.cons a s)) b) := by
      unfold Hist
      rw [sum_cons]
      simp only [cond_cons]
    rw [e, e]
    refine (Finset.sum_le_sum fun b _ =>
      ih _ fun s => push_nonneg A (fun a => hq (Fin.cons a s)) b).trans ?_
    unfold Hist
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Z))]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold cond
    simp only [push_comb]
    exact h _ fun a => Finset.sum_nonneg fun s _ =>
      smul_nonneg ((B.power n).nonneg s t) (hq _)

/-- Past and current letters of a block vector. -/
def cur {n : ℕ} (q : (Fin (n+1) → X) → ℝ) (s : Fin n → X) (a : X) : ℝ := q (Fin.snoc s a)

/-- Marginal on the past letters. -/
def past {n : ℕ} (q : (Fin (n+1) → X) → ℝ) (s : Fin n → X) : ℝ := ∑ a, q (Fin.snoc s a)

lemma cur_sum {n : ℕ} (q : D → (Fin (n+1) → X) → ℝ) : cur (∑ d, q d) = ∑ d, cur (q d) := by
  funext s a; simp [cur, Finset.sum_apply]

lemma past_sum {n : ℕ} (q : D → (Fin (n+1) → X) → ℝ) : past (∑ d, q d) = ∑ d, past (q d) := by
  funext s; simp only [past, Finset.sum_apply]; exact Finset.sum_comm

/-- Chain rule for the profile of a memoryless block channel. -/
theorem prof_succ (A : DMC X Y) {n : ℕ} (q : (Fin (n+1) → X) → ℝ) :
    prof (A.power (n+1)) q = prof (A.power n) (past q) + Hist (prof A) A n (cur q) := by
  have h1 (t : Fin n → Y) (b : Y) : out (A.power (n+1)) q (Fin.snoc t b) =
      out A (cond A n (cur q) t) b := by
    unfold out cond
    rw [sum_snoc, Finset.sum_comm]
    simp only [power_snoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, cur]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 (t : Fin n → Y) : ∑ a, cond A n (cur q) t a = out (A.power n) (past q) t := by
    unfold out cond past cur
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 (s : Fin n → X) (a : X) :
      ∑ t : Fin n → Y, ∑ b, negPLogP ((A.power n).trans s t * A.trans a b) =
      ∑ b, negPLogP (A.trans a b) + ∑ t, negPLogP ((A.power n).trans s t) := by
    simp only [fun t : Fin n → Y => sum_ph_mul ((A.power n).nonneg s t) (A.nonneg a), A.sum_one,
      one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, (A.power n).sum_one]
  have h4 (a : X) : ∑ t : Fin n → Y, cond A n (cur q) t a = ∑ s : Fin n → X, q (Fin.snoc s a) := by
    rw [← Finset.sum_apply, cond_total, Finset.sum_apply]
    rfl
  have h5 : ∑ t : Fin n → Y, ∑ a, cond A n (cur q) t a * ∑ b, negPLogP (A.trans a b) =
      ∑ s : Fin n → X, ∑ a, q (Fin.snoc s a) * ∑ b, negPLogP (A.trans a b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h4]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n → X))]
    simp only [← Finset.sum_mul]
  unfold Hist prof
  rw [sum_snoc, sum_snoc (g := q),
    sum_snoc (g := fun x => q x * ∑ y, negPLogP ((A.power (n+1)).trans x y))]
  simp only [h1, h2, fun x : Fin (n+1) → X => sum_snoc (fun y => negPLogP ((A.power (n+1)).trans x y)),
    power_snoc, h3, Finset.sum_sub_distrib, h5, mul_add, Finset.sum_add_distrib]
  have h6 : ∑ s : Fin n → X, past q s * ∑ t, negPLogP ((A.power n).trans s t) =
      ∑ s : Fin n → X, ∑ a, q (Fin.snoc s a) * ∑ t, negPLogP ((A.power n).trans s t) := by
    simp only [past, Finset.sum_mul]
  rw [h6]
  simp only [past]
  ring

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
