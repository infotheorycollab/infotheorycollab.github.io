import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.CoverThomas

/-! # De Bruijn Dual Bound for the Ising Channel (Lemma 1)

Formalizes Lemma 1 of the Ising channel capacity bracket manuscript:
1. For every `m ≥ 1`, positive order-`m` Markov test kernel `Q`, and potential
   `φ : (Fin (m + 1) → Bool) → ℝ`, the `n`-letter mutual information of the Ising channel
   satisfies `I(X₁ⁿ; Y₁ⁿ) ≤ (n - m) * bmax Q φ + m + span φ`, hence
   `limsup_{n → ∞} (1/n) max_{P} I(X₁ⁿ; Y₁ⁿ) ≤ bmax Q φ`.
2. Moreover, `min_φ bmax Q φ = ρ(Q)`, the maximum cycle mean of `r_Q` on the
   de Bruijn graph `G_m`, so `limsup_{n → ∞} (1/n) max_{P} I(X₁ⁿ; Y₁ⁿ) ≤ ρ(Q)`.
-/

namespace InfoTheory.PaperProofs.IsingChannelCapacityBracket

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

/-! ## Ising Channel Model -/

/-- Single-step transition probability `W(y | a, b)` of the Ising channel at `p = 1/2`. -/
noncomputable def isingStep (a b y : Bool) : ℝ :=
  if a = b then (if y = b then 1 else 0) else (1 / 2 : ℝ)

lemma isingStep_nonneg (a b y : Bool) : 0 ≤ isingStep a b y := by
  unfold isingStep
  split_ifs <;> positivity

lemma isingStep_le_one (a b y : Bool) : isingStep a b y ≤ 1 := by
  unfold isingStep
  split_ifs <;> norm_num

lemma isingStep_sum_one (a b : Bool) : ∑ y : Bool, isingStep a b y = 1 := by
  cases a <;> cases b <;> simp [isingStep] <;> norm_num

lemma isingStep_entropy (a b : Bool) :
    ∑ y : Bool, negPLogP (isingStep a b y) = if a = b then 0 else 1 := by
  cases a <;> cases b <;>
    simp [isingStep, negPLogP, log2, Real.log_one, Real.log_inv] <;> norm_num

/-- Prepend initial bit `x0` to an `n`-bit input sequence `x : Fin n → Bool`. -/
def extInput {n : ℕ} (x0 : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons x0 x

@[simp] lemma extInput_zero {n : ℕ} (x0 : Bool) (x : Fin n → Bool) :
    extInput x0 x 0 = x0 := rfl

@[simp] lemma extInput_succ {n : ℕ} (x0 : Bool) (x : Fin n → Bool) (i : Fin n) :
    extInput x0 x i.succ = x i := rfl

/-- Block transition probability `P(Y₁ⁿ = y | X₀ = x0, X₁ⁿ = x)` for the Ising channel. -/
noncomputable def isingBlockProb {n : ℕ} (x0 : Bool) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, isingStep (extInput x0 x i.castSucc) (extInput x0 x i.succ) (y i)

lemma isingBlockProb_nonneg {n : ℕ} (x0 : Bool) (x y : Fin n → Bool) :
    0 ≤ isingBlockProb x0 x y :=
  Finset.prod_nonneg fun i _ => isingStep_nonneg _ _ _

lemma isingBlockProb_sum_one {n : ℕ} (x0 : Bool) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, isingBlockProb x0 x y = 1 := by
  unfold isingBlockProb
  rw [← Fintype.prod_sum (fun (i : Fin n) (yi : Bool) =>
    isingStep (extInput x0 x i.castSucc) (extInput x0 x i.succ) yi)]
  exact Finset.prod_eq_one fun i _ => isingStep_sum_one _ _

/-- Conditional output distribution `P_{Y₁ⁿ | X₀ = x0, X₁ⁿ = x}`. -/
noncomputable def isingCondDist {n : ℕ} (x0 : Bool) (x : Fin n → Bool) :
    ProbDist (Fin n → Bool) where
  pmf := isingBlockProb x0 x
  nonneg := isingBlockProb_nonneg x0 x
  sum_one := isingBlockProb_sum_one x0 x

/-- Joint distribution of `(X₁ⁿ, Y₁ⁿ)` for input law `P` and initial bit `x0`. -/
noncomputable def isingJointDist {n : ℕ} (x0 : Bool) (P : ProbDist (Fin n → Bool)) :
    ProbDist ((Fin n → Bool) × (Fin n → Bool)) where
  pmf := fun p => P.pmf p.1 * isingBlockProb x0 p.1 p.2
  nonneg := fun p => mul_nonneg (P.nonneg p.1) (isingBlockProb_nonneg x0 p.1 p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, isingBlockProb_sum_one, mul_one, P.sum_one]

private lemma probDist_eq {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

lemma isingJointDist_fst {n : ℕ} (x0 : Bool) (P : ProbDist (Fin n → Bool)) :
    (isingJointDist x0 P).fst = P := by
  apply probDist_eq; intro x
  simp [ProbDist.fst, isingJointDist, ← Finset.mul_sum, isingBlockProb_sum_one]

/-- Exact conditional entropy formula `H(Y₁ⁿ | X₀ = x0, X₁ⁿ = x) = ∑ 1[x_{t-1} ≠ x_t]`. -/
lemma isingCondDist_entropy {n : ℕ} (x0 : Bool) (x : Fin n → Bool) :
    shannonEntropy (isingCondDist x0 x) =
      ∑ i : Fin n, if extInput x0 x i.castSucc = extInput x0 x i.succ then (0 : ℝ) else 1 := by
  induction n generalizing x0 with
  | zero =>
    simp [shannonEntropy, isingCondDist, isingBlockProb, negPLogP, log2, Real.log_one]
  | succ n ih =>
    let xTail : Fin n → Bool := fun i => x i.succ
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun y => (y 0, fun i => y i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    let P0 : ProbDist Bool :=
      { pmf := isingStep x0 (x 0)
        nonneg := isingStep_nonneg x0 (x 0)
        sum_one := isingStep_sum_one x0 (x 0) }
    have hcons : Fin.cons (x 0) xTail = x := Fin.cons_self_tail x
    have hmap : (isingCondDist x0 x).map e = P0.prod (isingCondDist (x 0) xTail) := by
      apply probDist_eq; rintro ⟨y0, yTail⟩
      rw [ProbDist.map]
      simp only [ProbDist.prod, isingCondDist, P0]
      rw [Finset.sum_eq_single (Fin.cons y0 yTail)]
      · simp [e, isingBlockProb, Fin.prod_univ_succ, extInput, hcons, xTail]
      · intro y _ hy
        rw [if_neg]
        intro heq
        apply hy
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        ext i; cases i using Fin.cases
        · exact h1
        · exact congr_fun h2 _
      · intro h; exact absurd (Finset.mem_univ _) h
    have hent : shannonEntropy (isingCondDist x0 x) =
        shannonEntropy P0 + shannonEntropy (isingCondDist (x 0) xTail) := by
      rw [← shannonEntropy_map_equiv e, hmap, shannonEntropy_prod]
    rw [hent, ih (x 0) xTail, Fin.sum_univ_succ]
    congr 1
    · exact isingStep_entropy x0 (x 0)
    · apply Finset.sum_congr rfl; intro i _
      simp [extInput, hcons, xTail]

/-- Maximum `n`-letter mutual information of the Ising channel with initial bit `x0`. -/
noncomputable def isingBlockMaxMI (x0 : Bool) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ P : ProbDist (Fin n → Bool), r = mutualInfo (isingJointDist x0 P) }

/-- Upper capacity `limsup (1/n) max_P I(X₁ⁿ; Y₁ⁿ)` in bits per channel use. -/
noncomputable def isingCapacityUpper (x0 : Bool) : ℝ :=
  limsup (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) atTop

/-- Lower capacity `liminf (1/n) max_P I(X₁ⁿ; Y₁ⁿ)` in bits per channel use. -/
noncomputable def isingCapacityLower (x0 : Bool) : ℝ :=
  liminf (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) atTop

lemma mutualInfo_isingJointDist_le (x0 : Bool) {n : ℕ} (P : ProbDist (Fin n → Bool)) :
    mutualInfo (isingJointDist x0 P) ≤ (n : ℝ) := by
  have hc := condEntropy_nonneg (isingJointDist x0 P)
  unfold mutualInfo condEntropy at *
  have h1 : shannonEntropy (isingJointDist x0 P).fst + shannonEntropy (isingJointDist x0 P).snd -
      shannonEntropy (isingJointDist x0 P) ≤ shannonEntropy (isingJointDist x0 P).fst := by linarith
  have h2 : shannonEntropy (isingJointDist x0 P).fst ≤ log2 (Fintype.card (Fin n → Bool)) :=
    shannonEntropy_le_log2_card _
  have hcard : log2 (Fintype.card (Fin n → Bool)) = (n : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  linarith

lemma isingBlockMaxMI_bddAbove (x0 : Bool) (n : ℕ) :
    BddAbove { r : ℝ | ∃ P : ProbDist (Fin n → Bool), r = mutualInfo (isingJointDist x0 P) } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨P, rfl⟩
  exact mutualInfo_isingJointDist_le x0 P

lemma isingBlockMaxMI_nonempty (x0 : Bool) (n : ℕ) :
    { r : ℝ | ∃ P : ProbDist (Fin n → Bool), r = mutualInfo (isingJointDist x0 P) }.Nonempty := by
  let P0 : ProbDist (Fin n → Bool) :=
    { pmf := fun x => if x = (fun _ => false) then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by simp }
  exact ⟨_, P0, rfl⟩

lemma isingBlockMaxMI_nonneg (x0 : Bool) (n : ℕ) : 0 ≤ isingBlockMaxMI x0 n := by
  obtain ⟨r, P, rfl⟩ := isingBlockMaxMI_nonempty x0 n
  exact le_trans (mutualInfo_nonneg _) (le_csSup (isingBlockMaxMI_bddAbove x0 n) ⟨P, rfl⟩)

lemma isingBlockMaxMI_le (x0 : Bool) (n : ℕ) : isingBlockMaxMI x0 n ≤ (n : ℝ) := by
  apply csSup_le (isingBlockMaxMI_nonempty x0 n)
  rintro r ⟨P, rfl⟩
  exact mutualInfo_isingJointDist_le x0 P

/-! ## Order-`m` Test Kernels and De Bruijn Graph -/

/-- A strictly positive order-`m` Markov test kernel `Q(y | c)` on `{0,1}`. -/
structure TestKernel (m : ℕ) where
  prob : (Fin m → Bool) → Bool → ℝ
  pos : ∀ c y, 0 < prob c y
  sum_one : ∀ c, ∑ y : Bool, prob c y = 1

/-- Output-window probability `∏_{t=1}^{m+1} W(y_t | w_t, w_{t+1})` for window `w ∈ {0,1}^{m+2}`. -/
noncomputable def windowOutputProb {m : ℕ} (w : Fin (m + 2) → Bool) (y : Fin (m + 1) → Bool) : ℝ :=
  ∏ t : Fin (m + 1), isingStep (w t.castSucc) (w t.succ) (y t)

lemma windowOutputProb_nonneg {m : ℕ} (w : Fin (m + 2) → Bool) (y : Fin (m + 1) → Bool) :
    0 ≤ windowOutputProb w y :=
  Finset.prod_nonneg fun t _ => isingStep_nonneg _ _ _

lemma windowOutputProb_sum_one {m : ℕ} (w : Fin (m + 2) → Bool) :
    ∑ y : Fin (m + 1) → Bool, windowOutputProb w y = 1 := by
  unfold windowOutputProb
  rw [← Fintype.prod_sum (fun (t : Fin (m + 1)) (yt : Bool) =>
    isingStep (w t.castSucc) (w t.succ) yt)]
  exact Finset.prod_eq_one fun t _ => isingStep_sum_one _ _

/-- De Bruijn edge reward `r_Q(w)` of eq. (reward) in the paper. -/
noncomputable def windowReward {m : ℕ} (Q : TestKernel m) (w : Fin (m + 2) → Bool) : ℝ :=
  (∑ y : Fin (m + 1) → Bool,
    windowOutputProb w y * (-log2 (Q.prob (fun j : Fin m => y j.castSucc) (y (Fin.last m)))))
  - (if w ⟨m, by omega⟩ = w ⟨m + 1, by omega⟩ then (0 : ℝ) else 1)

/-- Source vertex `w₁^{m+1}` of edge `w` in `G_m`. -/
def edgeSrc {m : ℕ} (w : Fin (m + 2) → Bool) : Fin (m + 1) → Bool :=
  fun j => w j.castSucc

/-- Target vertex `w₂^{m+2}` of edge `w` in `G_m`. -/
def edgeDst {m : ℕ} (w : Fin (m + 2) → Bool) : Fin (m + 1) → Bool :=
  fun j => w j.succ

/-- Potential-adjusted maximum edge reward `bmax(Q, φ)` of Lemma 1. -/
noncomputable def bmax {m : ℕ} (Q : TestKernel m) (φ : (Fin (m + 1) → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin (m + 2) → Bool =>
    windowReward Q w + φ (edgeSrc w) - φ (edgeDst w)

lemma le_bmax {m : ℕ} (Q : TestKernel m) (φ : (Fin (m + 1) → Bool) → ℝ) (w : Fin (m + 2) → Bool) :
    windowReward Q w + φ (edgeSrc w) - φ (edgeDst w) ≤ bmax Q φ :=
  Finset.le_sup' (f := fun w => windowReward Q w + φ (edgeSrc w) - φ (edgeDst w)) (Finset.mem_univ w)

/-- Potential span `max φ - min φ`. -/
noncomputable def potentialSpan {m : ℕ} (φ : (Fin (m + 1) → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty φ - Finset.univ.inf' Finset.univ_nonempty φ

lemma potential_sub_le_span {m : ℕ} (φ : (Fin (m + 1) → Bool) → ℝ)
    (u v : Fin (m + 1) → Bool) : φ u - φ v ≤ potentialSpan φ := by
  unfold potentialSpan
  have h1 : φ u ≤ Finset.univ.sup' Finset.univ_nonempty φ :=
    Finset.le_sup' (f := φ) (Finset.mem_univ u)
  have h2 : Finset.univ.inf' Finset.univ_nonempty φ ≤ φ v :=
    Finset.inf'_le (f := φ) (Finset.mem_univ v)
  linarith

/-! ## Order-`m` Output Test Distribution `Qⁿ` and Dual Inequality -/

/-- Auxiliary test distribution `Qⁿ(y₁ⁿ) = 2^{-m} ∏_{t=m+1}^n Q(y_t | y_{t-m}^{t-1})`. -/
noncomputable def testBlockProb {m n : ℕ} (hm : m ≤ n) (Q : TestKernel m)
    (y : Fin n → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * ∏ t : Fin (n - m),
    Q.prob (fun j : Fin m => y ⟨t.val + j.val, by omega⟩) (y ⟨t.val + m, by omega⟩)

lemma testBlockProb_pos {m n : ℕ} (hm : m ≤ n) (Q : TestKernel m) (y : Fin n → Bool) :
    0 < testBlockProb hm Q y := by
  unfold testBlockProb
  apply mul_pos
  · positivity
  · exact Finset.prod_pos fun t _ => Q.pos _ _

lemma testBlockProb_sum_one {m n : ℕ} (hm : m ≤ n) (Q : TestKernel m) :
    ∑ y : Fin n → Bool, testBlockProb hm Q y = 1 := by
  -- Induct on `d = n - m`
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    have hempty : IsEmpty (Fin (m + 0 - m)) := ⟨fun t => by have := t.isLt; omega⟩
    have hprod : ∀ y : Fin (m + 0) → Bool, testBlockProb hm Q y = (2 : ℝ)⁻¹ ^ m := fun y => by
      simp [testBlockProb]
    simp_rw [hprod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  | succ d ih =>
    let e : (Fin (m + (d + 1)) → Bool) ≃ (Fin (m + d) → Bool) × Bool :=
      { toFun := fun y => (fun i => y ⟨i.val, by omega⟩, y ⟨m + d, by omega⟩)
        invFun := fun p i => if h : i.val < m + d then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun y => by
          ext i
          by_cases h : i.val < m + d
          · simp [h]
          · have hiLt : i.val < m + (d + 1) := i.isLt
            have hi : i = ⟨m + d, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [hi]
        right_inv := fun p => by
          ext i
          · simp [i.isLt]
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (yPre : Fin (m + d) → Bool) (yLast : Bool),
        testBlockProb (by omega : m ≤ m + (d + 1)) Q (e.symm (yPre, yLast)) =
          testBlockProb (by omega : m ≤ m + d) Q yPre *
            Q.prob (fun j : Fin m => yPre ⟨d + j.val, by omega⟩) yLast := by
      intro yPre yLast
      unfold testBlockProb
      have hsub1 : m + (d + 1) - m = d + 1 := by omega
      have hsub2 : m + d - m = d := by omega
      rw [mul_assoc]
      congr 1
      rw [← Equiv.prod_comp (finCongr hsub1.symm)]
      rw [Fin.prod_univ_castSucc]
      rw [← Equiv.prod_comp (finCongr hsub2.symm)]
      congr 1
      · apply Finset.prod_congr rfl
        intro t _
        have hlt1 : ∀ j : Fin m, t.val + j.val < m + d := fun j => by omega
        have hlt2 : t.val + m < m + d := by omega
        congr 1
        · ext j; simp [e, hlt1 j]
        · simp [e, hlt2]
      · have hlt1 : ∀ j : Fin m, d + j.val < m + d := fun j => by omega
        have hnot : ¬ (d + m < m + d) := by omega
        congr 1
        · ext j; simp [e, hlt1 j]
        · simp [e, hnot]
    simp_rw [hstep, ← Finset.mul_sum, Q.sum_one, mul_one]
    exact ih (by omega)

/-- Test probability distribution `Qⁿ` on `{0,1}ⁿ`. -/
noncomputable def testBlockDist {m n : ℕ} (hm : m ≤ n) (Q : TestKernel m) :
    ProbDist (Fin n → Bool) where
  pmf := testBlockProb hm Q
  nonneg := fun y => (testBlockProb_pos hm Q y).le
  sum_one := testBlockProb_sum_one hm Q

/-- Key dual inequality: `I(X; Y) ≤ max_x D(P_{Y|x} ‖ Q)` for any positive test distribution `Q`. -/
lemma mutualInfo_le_sum_klDivergence {n : ℕ} (x0 : Bool) (P : ProbDist (Fin n → Bool))
    (Q : ProbDist (Fin n → Bool)) (hQ : ∀ y, 0 < Q.pmf y) :
    mutualInfo (isingJointDist x0 P) ≤
      ∑ x : Fin n → Bool, P.pmf x * klDivergence (isingCondDist x0 x) Q := by
  let J := isingJointDist x0 P
  have hPY_ac : AbsCont J.snd Q := fun y hy => absurd hy (hQ y).ne'
  have hD_nonneg : 0 ≤ klDivergence J.snd Q := klDivergence_nonneg J.snd Q hPY_ac
  suffices h_eq : mutualInfo J =
      (∑ x : Fin n → Bool, P.pmf x * klDivergence (isingCondDist x0 x) Q) -
        klDivergence J.snd Q by linarith
  -- Expand both sides directly using log2
  have h1 : mutualInfo J = shannonEntropy J.snd -
      ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (isingCondDist x0 x) := by
    unfold mutualInfo
    have hfst : J.fst = P := isingJointDist_fst x0 P
    have hHjoint : shannonEntropy J =
        shannonEntropy P + ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (isingCondDist x0 x) := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : Fin n → Bool,
          ∑ y : Fin n → Bool, negPLogP (J.pmf (x, y)) =
            negPLogP (P.pmf x) + P.pmf x * ∑ y : Fin n → Bool, negPLogP (isingBlockProb x0 x y) := by
        intro x
        by_cases hPx : P.pmf x = 0
        · simp [J, isingJointDist, hPx, negPLogP]
        · have hPx_pos : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hPx)
          have hsum_y : ∀ y : Fin n → Bool,
              negPLogP (P.pmf x * isingBlockProb x0 x y) =
                isingBlockProb x0 x y * negPLogP (P.pmf x) +
                  P.pmf x * negPLogP (isingBlockProb x0 x y) := by
            intro y
            by_cases hW : isingBlockProb x0 x y = 0
            · simp [hW, negPLogP]
            · have hW_pos : 0 < isingBlockProb x0 x y :=
                lt_of_le_of_ne (isingBlockProb_nonneg x0 x y) (Ne.symm hW)
              have hmul_pos : 0 < P.pmf x * isingBlockProb x0 x y := mul_pos hPx_pos hW_pos
              simp only [negPLogP, not_le.mpr hmul_pos, not_le.mpr hPx_pos, not_le.mpr hW_pos,
                ↓reduceIte, log2]
              rw [Real.log_mul hPx_pos.ne' hW_pos.ne']
              ring
          simp_rw [J, isingJointDist, hsum_y, Finset.sum_add_distrib, ← Finset.sum_mul,
            isingBlockProb_sum_one, one_mul, ← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, isingCondDist]
    rw [hfst, hHjoint]; ring
  have hkl_exp : ∀ (R : ProbDist (Fin n → Bool)),
      klDivergence R Q =
        (∑ y : Fin n → Bool, R.pmf y * (-log2 (Q.pmf y))) - shannonEntropy R := by
    intro R
    unfold klDivergence shannonEntropy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hR : R.pmf y ≤ 0
    · have hR0 : R.pmf y = 0 := le_antisymm hR (R.nonneg y)
      simp [hR, hR0, negPLogP]
    · have hR_pos : 0 < R.pmf y := not_le.mp hR
      simp only [hR, ↓reduceIte, negPLogP, log2]
      rw [Real.log_div hR_pos.ne' (hQ y).ne']
      ring
  rw [h1, hkl_exp J.snd]
  simp_rw [hkl_exp (isingCondDist x0 _)]
  have hcross : ∑ x : Fin n → Bool, P.pmf x *
        ∑ y : Fin n → Bool, (isingCondDist x0 x).pmf y * (-log2 (Q.pmf y)) =
      ∑ y : Fin n → Bool, J.snd.pmf y * (-log2 (Q.pmf y)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [ProbDist.snd, J, isingJointDist, isingCondDist]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hcross]
  ring

/-- Marginalization of `isingBlockProb` onto a contiguous window of length `m + 1`. -/
lemma sum_isingBlockProb_window {m n : ℕ} (hm : m ≤ n) (x0 : Bool) (x : Fin n → Bool)
    (t : Fin (n - m)) (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ y : Fin n → Bool, isingBlockProb x0 x y *
        f (fun j : Fin (m + 1) => y ⟨t.val + j.val, by omega⟩) =
      ∑ yw : Fin (m + 1) → Bool,
        windowOutputProb (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) yw *
          f yw := by
  -- Split `Fin n` into indices inside `[t, t + m]` and outside `[t, t + m]`
  let inside : Finset (Fin n) := Finset.univ.filter fun i => t.val ≤ i.val ∧ i.val ≤ t.val + m
  let outside : Finset (Fin n) := insideᶜ
  let w : Fin (m + 2) → Bool := fun j => extInput x0 x ⟨t.val + j.val, by omega⟩
  -- Equivalence `Fin (m + 1) ≃ inside`
  let eIn : Fin (m + 1) ≃ { i : Fin n // i ∈ inside } :=
    { toFun := fun j => ⟨⟨t.val + j.val, by omega⟩, by simp [inside]; omega⟩
      invFun := fun i => ⟨i.1.val - t.val, by
        have hi := (Finset.mem_filter.mp i.2).2; omega⟩
      left_inv := fun j => Fin.ext (by simp)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have hi := (Finset.mem_filter.mp i.2).2; dsimp; omega)) }
  let eSplit : (Fin n → Bool) ≃ (Fin (m + 1) → Bool) × ({ i : Fin n // i ∈ outside } → Bool) :=
    { toFun := fun y => (fun j => y (eIn j).1, fun i => y i.1)
      invFun := fun p i =>
        if h : i ∈ inside then p.1 (eIn.symm ⟨i, h⟩)
        else p.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun y => by
        ext i; by_cases h : i ∈ inside
        · simp [h]
        · simp [h]
      right_inv := fun p => by
        ext j
        · simp [(eIn j).2]
        · have hnot : j.1 ∉ inside := Finset.mem_compl.mp j.2
          simp [hnot] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro yw _
  have hfactor : ∀ (yOut : { i : Fin n // i ∈ outside } → Bool),
      isingBlockProb x0 x (eSplit.symm (yw, yOut)) =
        windowOutputProb w yw *
          ∏ i : { i : Fin n // i ∈ outside },
            isingStep (extInput x0 x i.1.castSucc) (extInput x0 x i.1.succ) (yOut i) := by
    intro yOut
    unfold isingBlockProb windowOutputProb
    rw [← Finset.prod_mul_prod_compl inside]
    congr 1
    · rw [← Finset.prod_coe_sort inside]
      rw [← Equiv.prod_comp eIn]
      apply Finset.prod_congr rfl
      intro j _
      have hmem : (eIn j).1 ∈ inside := (eIn j).2
      have hval : eSplit.symm (yw, yOut) (eIn j).1 = yw j := by simp [eSplit, hmem]
      rw [hval]
      simp only [w, eIn, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.val_succ]
      congr 2
    · rw [← Finset.prod_coe_sort outside]
      apply Finset.prod_congr rfl
      intro i _
      have hnot : i.1 ∉ inside := Finset.mem_compl.mp i.2
      simp [eSplit, hnot]
  simp_rw [hfactor]
  have hre : ∀ (yOut : { i : Fin n // i ∈ outside } → Bool),
      eSplit.symm (yw, yOut) = eSplit.symm (yw, yOut) := fun _ => rfl
  have hf_eq : ∀ (yOut : { i : Fin n // i ∈ outside } → Bool),
      (fun j : Fin (m + 1) => eSplit.symm (yw, yOut) ⟨t.val + j.val, by omega⟩) = yw := by
    intro yOut; ext j
    have hmem : (⟨t.val + j.val, by omega⟩ : Fin n) ∈ inside := by simp [inside]; omega
    have hsub : (⟨⟨t.val + j.val, by omega⟩, hmem⟩ : { i : Fin n // i ∈ inside }) = eIn j := rfl
    simp [eSplit, hmem, hsub]
  simp_rw [hf_eq]
  have hsum_out :
      ∑ yOut : { i : Fin n // i ∈ outside } → Bool,
        windowOutputProb w yw *
          (∏ i : { i : Fin n // i ∈ outside },
            isingStep (extInput x0 x i.1.castSucc) (extInput x0 x i.1.succ) (yOut i)) * f yw =
      windowOutputProb w yw * f yw *
        ∑ yOut : { i : Fin n // i ∈ outside } → Bool,
          ∏ i : { i : Fin n // i ∈ outside },
            isingStep (extInput x0 x i.1.castSucc) (extInput x0 x i.1.succ) (yOut i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro yOut _; ring
  rw [hsum_out]
  have hone :
      ∑ yOut : { i : Fin n // i ∈ outside } → Bool,
        ∏ i : { i : Fin n // i ∈ outside },
          isingStep (extInput x0 x i.1.castSucc) (extInput x0 x i.1.succ) (yOut i) = 1 := by
    rw [← Fintype.prod_sum (fun (i : { i : Fin n // i ∈ outside }) (yi : Bool) =>
      isingStep (extInput x0 x i.1.castSucc) (extInput x0 x i.1.succ) yi)]
    exact Finset.prod_eq_one fun i _ => isingStep_sum_one _ _
  rw [hone, mul_one]

/-- Exact KL-divergence bound for a single input word `x₁ⁿ` against `Qⁿ`. -/
lemma klDivergence_isingCondDist_testBlockDist {m n : ℕ} (hm : m ≤ n)
    (Q : TestKernel m) (φ : (Fin (m + 1) → Bool) → ℝ) (x0 : Bool) (x : Fin n → Bool) :
    klDivergence (isingCondDist x0 x) (testBlockDist hm Q) ≤
      ((n - m : ℕ) : ℝ) * bmax Q φ + (m : ℝ) + potentialSpan φ := by
  have hQpos : ∀ y, 0 < (testBlockDist hm Q).pmf y := testBlockProb_pos hm Q
  have hkl_exp : klDivergence (isingCondDist x0 x) (testBlockDist hm Q) =
      (∑ y : Fin n → Bool, isingBlockProb x0 x y * (-log2 (testBlockProb hm Q y))) -
        shannonEntropy (isingCondDist x0 x) := by
    unfold klDivergence shannonEntropy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hR : isingBlockProb x0 x y ≤ 0
    · have hR0 : isingBlockProb x0 x y = 0 := le_antisymm hR (isingBlockProb_nonneg x0 x y)
      simp [isingCondDist, hR0, negPLogP]
    · have hR_pos : 0 < isingBlockProb x0 x y := not_le.mp hR
      simp only [isingCondDist, testBlockDist, hR, ↓reduceIte, negPLogP, log2]
      rw [Real.log_div hR_pos.ne' (testBlockProb_pos hm Q y).ne']
      ring
  rw [hkl_exp, isingCondDist_entropy]
  -- Expand `-log2 (testBlockProb hm Q y)`
  have hlog : ∀ y : Fin n → Bool,
      -log2 (testBlockProb hm Q y) =
        (m : ℝ) + ∑ t : Fin (n - m),
          -log2 (Q.prob (fun j : Fin m => y ⟨t.val + j.val, by omega⟩) (y ⟨t.val + m, by omega⟩)) := by
    intro y
    unfold testBlockProb log2
    have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
    have h2 : (0 : ℝ) < ∏ t : Fin (n - m),
        Q.prob (fun j : Fin m => y ⟨t.val + j.val, by omega⟩) (y ⟨t.val + m, by omega⟩) :=
      Finset.prod_pos fun t _ => Q.pos _ _
    rw [Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_inv,
      Real.log_prod fun t _ => (Q.pos _ _).ne']
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [add_div, neg_add, Finset.sum_div, ← Finset.sum_neg_distrib]
    have hfirst : -((m : ℝ) * -Real.log 2 / Real.log 2) = (m : ℝ) := by
      field_simp [hlog2_ne]
    rw [hfirst]
  simp_rw [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, isingBlockProb_sum_one, one_mul]
  -- Swap sum over `y` and `t`
  have hswap :
      (∑ y : Fin n → Bool, isingBlockProb x0 x y *
        ∑ t : Fin (n - m), -log2 (Q.prob (fun j : Fin m => y ⟨t.val + j.val, by omega⟩)
          (y ⟨t.val + m, by omega⟩))) =
      ∑ t : Fin (n - m), ∑ yw : Fin (m + 1) → Bool,
        windowOutputProb (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) yw *
          (-log2 (Q.prob (fun j : Fin m => yw j.castSucc) (yw (Fin.last m)))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    exact sum_isingBlockProb_window hm x0 x t
      (fun yw => -log2 (Q.prob (fun j : Fin m => yw j.castSucc) (yw (Fin.last m))))
  rw [hswap]
  -- Split the flip sum `∑_{i : Fin n}` into first `m` terms (`≥ 0`) and last `n - m` terms
  have hflips :
      (∑ t : Fin (n - m), if extInput x0 x ⟨t.val + m, by omega⟩ =
          extInput x0 x ⟨t.val + m + 1, by omega⟩ then (0 : ℝ) else 1) ≤
      ∑ i : Fin n, if extInput x0 x i.castSucc = extInput x0 x i.succ then (0 : ℝ) else 1 := by
    let f : Fin (n - m) ↪ Fin n :=
      ⟨fun t => ⟨t.val + m, by omega⟩, fun a b hab => Fin.ext (by
        have := congr_arg Fin.val hab; dsimp at this; omega)⟩
    have hmap :
        (∑ t : Fin (n - m), if extInput x0 x ⟨t.val + m, by omega⟩ =
            extInput x0 x ⟨t.val + m + 1, by omega⟩ then (0 : ℝ) else 1) =
        ∑ i ∈ Finset.univ.map f,
          if extInput x0 x i.castSucc = extInput x0 x i.succ then (0 : ℝ) else 1 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> norm_num
  -- Combine into `∑ t, windowReward Q (w t)`
  have hrew :
      (∑ t : Fin (n - m), ∑ yw : Fin (m + 1) → Bool,
        windowOutputProb (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) yw *
          (-log2 (Q.prob (fun j : Fin m => yw j.castSucc) (yw (Fin.last m))))) -
      (∑ t : Fin (n - m), if extInput x0 x ⟨t.val + m, by omega⟩ =
          extInput x0 x ⟨t.val + m + 1, by omega⟩ then (0 : ℝ) else 1) =
      ∑ t : Fin (n - m), windowReward Q (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold windowReward
    rfl
  -- Telescope potential `φ` along the walk `v_0, v_1, ..., v_{n-m}`
  let v : ℕ → (Fin (m + 1) → Bool) := fun k j =>
    if h : k + j.val < n + 1 then extInput x0 x ⟨k + j.val, h⟩ else false
  have htel :
      ∑ t : Fin (n - m), windowReward Q (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) ≤
        ((n - m : ℕ) : ℝ) * bmax Q φ + (φ (v (n - m)) - φ (v 0)) := by
    have hstep : ∀ t : Fin (n - m),
        windowReward Q (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩) ≤
          bmax Q φ + (φ (v (t.val + 1)) - φ (v t.val)) := by
      intro t
      let wt : Fin (m + 2) → Bool := fun j => extInput x0 x ⟨t.val + j.val, by omega⟩
      have hsrc : edgeSrc wt = v t.val := by
        ext j
        have hlt : t.val + j.val < n + 1 := by omega
        simp only [edgeSrc, wt, v, hlt, ↓reduceDIte, Fin.val_castSucc]
      have hdst : edgeDst wt = v (t.val + 1) := by
        ext j
        have hlt : t.val + 1 + j.val < n + 1 := by omega
        simp only [edgeDst, wt, v, hlt, ↓reduceDIte, Fin.val_succ]
        congr 1; ext; dsimp; omega
      have hb := le_bmax Q φ wt
      rw [hsrc, hdst] at hb
      linarith
    calc ∑ t : Fin (n - m), windowReward Q (fun j : Fin (m + 2) => extInput x0 x ⟨t.val + j.val, by omega⟩)
        ≤ ∑ t : Fin (n - m), (bmax Q φ + (φ (v (t.val + 1)) - φ (v t.val))) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = ((n - m : ℕ) : ℝ) * bmax Q φ + ∑ t : Fin (n - m), (φ (v (t.val + 1)) - φ (v t.val)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n - m : ℕ) : ℝ) * bmax Q φ + (φ (v (n - m)) - φ (v 0)) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun k => φ (v (k + 1)) - φ (v k)) (n - m)]
          exact Finset.sum_range_sub (fun k => φ (v k)) (n - m)
  have hspan := potential_sub_le_span φ (v (n - m)) (v 0)
  linarith

/-- **Lemma 1 (finite-blocklength form):** For every `m ≤ n`, positive order-`m` kernel `Q`,
    potential `φ`, and input law `P`, `I(X₁ⁿ; Y₁ⁿ) ≤ (n - m) bmax(Q, φ) + m + span φ`. -/
theorem ising_debruijn_dual_finite {m n : ℕ} (hm : m ≤ n) (Q : TestKernel m)
    (φ : (Fin (m + 1) → Bool) → ℝ) (x0 : Bool) (P : ProbDist (Fin n → Bool)) :
    mutualInfo (isingJointDist x0 P) ≤
      ((n - m : ℕ) : ℝ) * bmax Q φ + (m : ℝ) + potentialSpan φ := by
  calc mutualInfo (isingJointDist x0 P)
      ≤ ∑ x : Fin n → Bool, P.pmf x * klDivergence (isingCondDist x0 x) (testBlockDist hm Q) :=
        mutualInfo_le_sum_klDivergence x0 P (testBlockDist hm Q) (testBlockProb_pos hm Q)
    _ ≤ ∑ x : Fin n → Bool, P.pmf x * (((n - m : ℕ) : ℝ) * bmax Q φ + (m : ℝ) + potentialSpan φ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (klDivergence_isingCondDist_testBlockDist hm Q φ x0 x) (P.nonneg x)
    _ = ((n - m : ℕ) : ℝ) * bmax Q φ + (m : ℝ) + potentialSpan φ := by
        rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- **Lemma 1 (part 1):** `C_Ising ≤ bmax(Q, φ)` (proved for the `limsup` capacity). -/
theorem ising_debruijn_dual_limsup {m : ℕ} (Q : TestKernel m)
    (φ : (Fin (m + 1) → Bool) → ℝ) (x0 : Bool) :
    isingCapacityUpper x0 ≤ bmax Q φ := by
  unfold isingCapacityUpper
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) := by
    refine ⟨0, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    exact div_nonneg (isingBlockMaxMI_nonneg x0 n) (Nat.cast_nonneg n)
  have hbound : ∀ᶠ n : ℕ in atTop,
      isingBlockMaxMI x0 n / (n : ℝ) ≤
        bmax Q φ + ((m : ℝ) * (1 - bmax Q φ) + potentialSpan φ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmax : isingBlockMaxMI x0 n ≤ ((n - m : ℕ) : ℝ) * bmax Q φ + (m : ℝ) + potentialSpan φ := by
      apply csSup_le (isingBlockMaxMI_nonempty x0 n)
      rintro r ⟨P, rfl⟩
      exact ising_debruijn_dual_finite hmn Q φ x0 P
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
    rw [hcast] at hmax
    rw [div_le_iff₀ hn_pos]
    calc isingBlockMaxMI x0 n
        ≤ ((n : ℝ) - (m : ℝ)) * bmax Q φ + (m : ℝ) + potentialSpan φ := hmax
      _ = (bmax Q φ + ((m : ℝ) * (1 - bmax Q φ) + potentialSpan φ) / (n : ℝ)) * (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
  have hlim : Tendsto (fun n : ℕ => bmax Q φ + ((m : ℝ) * (1 - bmax Q φ) + potentialSpan φ) / (n : ℝ))
      atTop (𝓝 (bmax Q φ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  calc limsup (fun n : ℕ => isingBlockMaxMI x0 n / (n : ℝ)) atTop
      ≤ limsup (fun n : ℕ => bmax Q φ + ((m : ℝ) * (1 - bmax Q φ) + potentialSpan φ) / (n : ℝ)) atTop :=
        limsup_le_limsup hbound hbdd.isCoboundedUnder_le hlim.isBoundedUnder_le
    _ = bmax Q φ := hlim.limsup_eq

/-! ## Maximum Cycle Mean and Longest-Path Potential (Lemma 1, part 2) -/

/-- A directed cycle of length `L ≥ 1` in the de Bruijn graph `G_m`. -/
def IsDeBruijnCycle {m L : ℕ} (hL : 0 < L) (c : Fin L → (Fin (m + 2) → Bool)) : Prop :=
  ∀ i : Fin L, edgeDst (c i) = edgeSrc (c ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩)

/-- Maximum cycle mean `ρ(Q)` of `r_Q` on `G_m`. -/
noncomputable def maxCycleMean {m : ℕ} (Q : TestKernel m) : ℝ :=
  sSup { r : ℝ | ∃ (L : ℕ) (hL : 0 < L) (c : Fin L → (Fin (m + 2) → Bool)),
    IsDeBruijnCycle hL c ∧ r = (∑ i : Fin L, windowReward Q (c i)) / (L : ℝ) }

lemma maxCycleMean_nonempty {m : ℕ} (Q : TestKernel m) :
    { r : ℝ | ∃ (L : ℕ) (hL : 0 < L) (c : Fin L → (Fin (m + 2) → Bool)),
      IsDeBruijnCycle hL c ∧ r = (∑ i : Fin L, windowReward Q (c i)) / (L : ℝ) }.Nonempty := by
  refine ⟨windowReward Q (fun _ => false), 1, Nat.one_pos, fun _ => (fun _ => false), ?_, ?_⟩
  · intro i; ext j; rfl
  · simp

lemma maxCycleMean_le_bmax {m : ℕ} (Q : TestKernel m) (φ : (Fin (m + 1) → Bool) → ℝ) :
    maxCycleMean Q ≤ bmax Q φ := by
  apply csSup_le (maxCycleMean_nonempty Q)
  rintro r ⟨L, hL, c, hc, rfl⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hL_pos]
  have hsum : ∑ i : Fin L, windowReward Q (c i) =
      ∑ i : Fin L, (windowReward Q (c i) + φ (edgeSrc (c i)) - φ (edgeDst (c i))) := by
    have htel : ∑ i : Fin L, (φ (edgeSrc (c i)) - φ (edgeDst (c i))) = 0 := by
      have hshift : ∑ i : Fin L, φ (edgeDst (c i)) = ∑ i : Fin L, φ (edgeSrc (c i)) := by
        let σ : Fin L ≃ Fin L :=
          { toFun := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
            invFun := fun i => ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ hL⟩
            left_inv := fun i => Fin.ext (by
              dsimp
              have hi := i.isLt
              rw [Nat.mod_add_mod]
              have : i.val + 1 + (L - 1) = i.val + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
            right_inv := fun i => Fin.ext (by
              dsimp
              have hi := i.isLt
              rw [Nat.mod_add_mod]
              have : i.val + (L - 1) + 1 = i.val + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
        calc ∑ i : Fin L, φ (edgeDst (c i))
            = ∑ i : Fin L, φ (edgeSrc (c (σ i))) := Finset.sum_congr rfl fun i _ => by rw [hc i]; rfl
          _ = ∑ i : Fin L, φ (edgeSrc (c i)) := Equiv.sum_comp σ (fun i => φ (edgeSrc (c i)))
      rw [Finset.sum_sub_distrib, hshift, sub_self]
    have hsplit : ∑ i : Fin L, (windowReward Q (c i) + φ (edgeSrc (c i)) - φ (edgeDst (c i))) =
        (∑ i : Fin L, windowReward Q (c i)) +
          ∑ i : Fin L, (φ (edgeSrc (c i)) - φ (edgeDst (c i))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsplit, htel, add_zero]
  rw [hsum]
  calc ∑ i : Fin L, (windowReward Q (c i) + φ (edgeSrc (c i)) - φ (edgeDst (c i)))
      ≤ ∑ _i : Fin L, bmax Q φ := Finset.sum_le_sum fun i _ => le_bmax Q φ (c i)
    _ = bmax Q φ * (L : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma maxCycleMean_bddAbove {m : ℕ} (Q : TestKernel m) :
    BddAbove { r : ℝ | ∃ (L : ℕ) (hL : 0 < L) (c : Fin L → (Fin (m + 2) → Bool)),
      IsDeBruijnCycle hL c ∧ r = (∑ i : Fin L, windowReward Q (c i)) / (L : ℝ) } := by
  refine ⟨bmax Q (fun _ => 0), ?_⟩
  rintro r ⟨L, hL, c, hc, rfl⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hL_pos]
  calc ∑ i : Fin L, windowReward Q (c i)
      ≤ ∑ _i : Fin L, bmax Q (fun _ => 0) :=
        Finset.sum_le_sum fun i _ => by simpa using le_bmax Q (fun _ => 0) (c i)
    _ = bmax Q (fun _ => 0) * (L : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- A directed walk of length `k` in `G_m` ending at vertex `v`. -/
structure WalkTo (m k : ℕ) (v : Fin (m + 1) → Bool) where
  verts : Fin (k + 1) → (Fin (m + 1) → Bool)
  edges : Fin k → (Fin (m + 2) → Bool)
  src_eq : ∀ i : Fin k, edgeSrc (edges i) = verts i.castSucc
  dst_eq : ∀ i : Fin k, edgeDst (edges i) = verts i.succ
  end_eq : verts (Fin.last k) = v

/-- Shifted weight of a walk under `r_Q - ρ(Q)`. -/
noncomputable def walkWeight {m k : ℕ} (Q : TestKernel m) {v : Fin (m + 1) → Bool}
    (W : WalkTo m k v) : ℝ :=
  ∑ i : Fin k, (windowReward Q (W.edges i) - maxCycleMean Q)

/-- Every walk of length `k` has shifted weight bounded by some walk of length `< 2^{m+1}`
    ending at the same vertex (by removing nonpositive-weight cycles). -/
lemma exists_short_walk_ge {m : ℕ} (Q : TestKernel m) :
    ∀ (k : ℕ) (v : Fin (m + 1) → Bool) (W : WalkTo m k v),
      ∃ (k' : ℕ) (_ : k' < Fintype.card (Fin (m + 1) → Bool)) (W' : WalkTo m k' v),
        walkWeight Q W ≤ walkWeight Q W' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v W
    by_cases hk : k < Fintype.card (Fin (m + 1) → Bool)
    · exact ⟨k, hk, W, le_rfl⟩
    · -- Pigeonhole: `k + 1 > card V`, so `W.verts` repeats a vertex `a < b`
      have hcard : Fintype.card (Fin (m + 1) → Bool) < Fintype.card (Fin (k + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨a, b, hab_ne, hveq⟩ := Fintype.exists_ne_map_eq_of_card_lt W.verts hcard
      wlog hab : a < b generalizing a b
      · exact this b a hab_ne.symm hveq.symm (lt_of_le_of_ne (le_of_not_gt hab) hab_ne.symm)
      -- Extract the cycle `a .. b` of length `L = b - a > 0`
      let L : ℕ := b.val - a.val
      have hL : 0 < L := by omega
      let cyc : Fin L → (Fin (m + 2) → Bool) := fun i => W.edges ⟨a.val + i.val, by omega⟩
      have hcyc : IsDeBruijnCycle hL cyc := by
        intro i
        dsimp [cyc]
        rw [W.dst_eq ⟨a.val + i.val, by omega⟩]
        by_cases hlast : i.val + 1 < L
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod]
          rw [W.src_eq ⟨a.val + (i.val + 1), by omega⟩]
          congr 1
        · have hiL : i.val + 1 = L := by omega
          have hmod : (i.val + 1) % L = 0 := by rw [hiL, Nat.mod_self]
          simp only [hmod, add_zero]
          rw [W.src_eq ⟨a.val, by omega⟩]
          have hb_idx : (⟨a.val + i.val, by omega⟩ : Fin k).succ = b := Fin.ext (by dsimp; omega)
          rw [hb_idx]
          exact hveq.symm
      have hcyc_nonpos : ∑ i : Fin L, (windowReward Q (cyc i) - maxCycleMean Q) ≤ 0 := by
        have hmean : (∑ i : Fin L, windowReward Q (cyc i)) / (L : ℝ) ≤ maxCycleMean Q :=
          le_csSup (maxCycleMean_bddAbove Q) ⟨L, hL, cyc, hcyc, rfl⟩
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        rw [div_le_iff₀ hL_pos] at hmean
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linarith
      -- Splice out the cycle `a .. b` to get a strictly shorter walk of length `k - L < k`
      let k1 : ℕ := k - L
      have hk1 : k1 < k := by omega
      let W1 : WalkTo m k1 v :=
        { verts := fun j =>
            if h : j.val < a.val then W.verts ⟨j.val, by omega⟩
            else W.verts ⟨j.val + L, by omega⟩
          edges := fun j =>
            if h : j.val < a.val then W.edges ⟨j.val, by omega⟩
            else W.edges ⟨j.val + L, by omega⟩
          src_eq := fun j => by
            dsimp
            split_ifs with h1
            · rw [W.src_eq]; rfl
            · rw [W.src_eq]; rfl
          dst_eq := fun j => by
            dsimp
            by_cases h1 : j.val < a.val
            · rw [dif_pos h1, W.dst_eq]
              by_cases h2 : j.val + 1 < a.val
              · rw [dif_pos h2]; rfl
              · rw [dif_neg h2]
                have hja : (⟨j.val, by omega⟩ : Fin k).succ = a := Fin.ext (by dsimp; omega)
                have hjb : (⟨j.val + 1 + L, by omega⟩ : Fin (k + 1)) = b := Fin.ext (by dsimp; omega)
                rw [hja, hjb, hveq]
            · rw [dif_neg h1, W.dst_eq]
              have h2 : ¬ (j.val + 1 < a.val) := by omega
              rw [dif_neg h2]
              congr 1; ext; dsimp; omega
          end_eq := by
            dsimp
            by_cases h1 : k1 < a.val
            · omega
            · rw [dif_neg h1]
              have hlast : (⟨k1 + L, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
              rw [hlast, W.end_eq] }
      have hsplit : walkWeight Q W =
          walkWeight Q W1 + ∑ i : Fin L, (windowReward Q (cyc i) - maxCycleMean Q) := by
        unfold walkWeight
        -- Partition `Fin k` into `[0, a)`, `[a, b)`, `[b, k)`
        let g : ℕ → ℝ := fun j =>
          if h : j < k then windowReward Q (W.edges ⟨j, h⟩) - maxCycleMean Q else 0
        have hW : ∑ i : Fin k, (windowReward Q (W.edges i) - maxCycleMean Q) =
            ∑ j ∈ Finset.range k, g j := by
          have h1 : ∑ i : Fin k, (windowReward Q (W.edges i) - maxCycleMean Q) =
              ∑ i : Fin k, g i.val := Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
          rw [h1, Fin.sum_univ_eq_sum_range]
        have hW1 : ∑ i : Fin k1, (windowReward Q (W1.edges i) - maxCycleMean Q) =
            (∑ j ∈ Finset.range a.val, g j) + ∑ j ∈ Finset.range (k - b.val), g (b.val + j) := by
          let g1 : ℕ → ℝ := fun j =>
            if h : j < k1 then windowReward Q (W1.edges ⟨j, h⟩) - maxCycleMean Q else 0
          have h1 : ∑ i : Fin k1, (windowReward Q (W1.edges i) - maxCycleMean Q) =
              ∑ i : Fin k1, g1 i.val := Finset.sum_congr rfl fun i _ => by simp [g1, i.isLt]
          rw [h1, Fin.sum_univ_eq_sum_range]
          have hk1_eq : k1 = a.val + (k - b.val) := by omega
          rw [hk1_eq, Finset.sum_range_add]
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            have hja : j < a.val := Finset.mem_range.mp hj
            have hjk1 : j < k1 := by omega
            have hjk : j < k := by omega
            simp [g1, W1, g, hja, hjk1, hjk]
          · apply Finset.sum_congr rfl
            intro j hj
            have hjb : j < k - b.val := Finset.mem_range.mp hj
            have hnot : ¬ (a.val + j < a.val) := by omega
            have hjk1 : a.val + j < k1 := by omega
            have hjk : b.val + j < k := by omega
            have heq : a.val + j + L = b.val + j := by omega
            simp only [g1, W1, g, hnot, ↓reduceDIte, hjk1, hjk]
            congr 3; exact Fin.ext heq
        have hC : ∑ i : Fin L, (windowReward Q (cyc i) - maxCycleMean Q) =
            ∑ j ∈ Finset.range L, g (a.val + j) := by
          have h1 : ∑ i : Fin L, (windowReward Q (cyc i) - maxCycleMean Q) =
              ∑ i : Fin L, g (a.val + i.val) := Finset.sum_congr rfl fun i _ => by
            have hlt : a.val + i.val < k := by omega
            simp [cyc, g, hlt]
          rw [h1]
          exact Fin.sum_univ_eq_sum_range (fun j => g (a.val + j)) L
        rw [hW, hW1, hC]
        have hk_eq : k = (a.val + L) + (k - b.val) := by omega
        have hb_eq : a.val + L = b.val := by omega
        conv_lhs => rw [hk_eq, Finset.sum_range_add, Finset.sum_range_add, hb_eq]
        ring
      have hle : walkWeight Q W ≤ walkWeight Q W1 := by linarith
      obtain ⟨k', hk', W', hW'⟩ := ih k1 hk1 v W1
      exact ⟨k', hk', W', le_trans hle hW'⟩

/-- Existence of a longest-path potential `φ` achieving `bmax(Q, φ) ≤ ρ(Q)` (Lemma 1, part 2). -/
theorem exists_potential_bmax_le_maxCycleMean {m : ℕ} (Q : TestKernel m) :
    ∃ φ : (Fin (m + 1) → Bool) → ℝ, bmax Q φ ≤ maxCycleMean Q := by
  let N := Fintype.card (Fin (m + 1) → Bool)
  -- Define `ψ v` as the supremum of shifted weights of walks of length `< N` ending at `v`
  let S (v : Fin (m + 1) → Bool) : Set ℝ :=
    { r : ℝ | ∃ (k : ℕ) (_ : k < N) (W : WalkTo m k v), r = walkWeight Q W }
  have hSne : ∀ v, (S v).Nonempty := fun v => by
    have hNpos : 0 < N := Fintype.card_pos
    let W0 : WalkTo m 0 v :=
      { verts := fun _ => v
        edges := Fin.elim0
        src_eq := fun i => Fin.elim0 i
        dst_eq := fun i => Fin.elim0 i
        end_eq := rfl }
    exact ⟨0, 0, hNpos, W0, by simp [walkWeight]⟩
  have hSbdd : ∀ v, BddAbove (S v) := fun v => by
    let M := max (bmax Q (fun _ => 0) - maxCycleMean Q) 0
    refine ⟨(N : ℝ) * M, ?_⟩
    rintro r ⟨k, hk, W, rfl⟩
    have hstep : ∀ i : Fin k, windowReward Q (W.edges i) - maxCycleMean Q ≤ M := fun i => by
      have hb : windowReward Q (W.edges i) ≤ bmax Q (fun _ => 0) := by
        simpa using le_bmax Q (fun _ => 0) (W.edges i)
      exact le_trans (sub_le_sub_right hb _) (le_max_left _ _)
    calc walkWeight Q W
        ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ => hstep i
      _ = (k : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (le_max_right _ _)
  let ψ : (Fin (m + 1) → Bool) → ℝ := fun v => sSup (S v)
  refine ⟨ψ, ?_⟩
  unfold bmax
  rw [Finset.sup'_le_iff]
  intro w _
  -- Need: `windowReward Q w + ψ (edgeSrc w) - ψ (edgeDst w) ≤ maxCycleMean Q`,
  -- i.e. `ψ (edgeSrc w) + (windowReward Q w - maxCycleMean Q) ≤ ψ (edgeDst w)`
  suffices h : ψ (edgeSrc w) ≤ ψ (edgeDst w) - (windowReward Q w - maxCycleMean Q) by linarith
  apply csSup_le (hSne (edgeSrc w))
  rintro r ⟨k, hk, W, rfl⟩
  -- Extend walk `W` (ending at `edgeSrc w`) by edge `w` to get a walk of length `k + 1` ending at `edgeDst w`
  let Wext : WalkTo m (k + 1) (edgeDst w) :=
    { verts := Fin.snoc W.verts (edgeDst w)
      edges := Fin.snoc W.edges w
      src_eq := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc, W.end_eq]
        · intro j; simp [Fin.snoc, W.src_eq j]
      dst_eq := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j
          rw [Fin.snoc_castSucc, W.dst_eq j]
          have hlt : j.castSucc.succ.val < k + 1 := j.succ.isLt
          simp only [Fin.snoc, dif_pos hlt]
          congr 1
      end_eq := by simp [Fin.snoc] }
  have hWext : walkWeight Q Wext = walkWeight Q W + (windowReward Q w - maxCycleMean Q) := by
    unfold walkWeight
    rw [Fin.sum_univ_castSucc]
    simp [Wext, Fin.snoc]
  obtain ⟨k', hk', W', hW'⟩ := exists_short_walk_ge Q (k + 1) (edgeDst w) Wext
  have hle : walkWeight Q W' ≤ ψ (edgeDst w) :=
    le_csSup (hSbdd (edgeDst w)) ⟨k', hk', W', rfl⟩
  linarith

/-- **Lemma 1 (complete statement):** `C_Ising ≤ bmax(Q, φ)` for every potential `φ`, and
    `min_φ bmax(Q, φ) = ρ(Q)`, hence `C_Ising ≤ ρ(Q)`. -/
theorem lemma1_debruijn_dual_bound {m : ℕ} (Q : TestKernel m) (x0 : Bool) :
    (∀ φ : (Fin (m + 1) → Bool) → ℝ, isingCapacityUpper x0 ≤ bmax Q φ) ∧
    (∀ φ : (Fin (m + 1) → Bool) → ℝ, maxCycleMean Q ≤ bmax Q φ) ∧
    (∃ φ : (Fin (m + 1) → Bool) → ℝ, bmax Q φ = maxCycleMean Q) ∧
    isingCapacityUpper x0 ≤ maxCycleMean Q := by
  obtain ⟨φ₀, hφ₀⟩ := exists_potential_bmax_le_maxCycleMean Q
  have heq : bmax Q φ₀ = maxCycleMean Q := le_antisymm hφ₀ (maxCycleMean_le_bmax Q φ₀)
  refine ⟨fun φ => ising_debruijn_dual_limsup Q φ x0,
          fun φ => maxCycleMean_le_bmax Q φ,
          ⟨φ₀, heq⟩, ?_⟩
  rw [← heq]
  exact ising_debruijn_dual_limsup Q φ₀ x0

end InfoTheory.PaperProofs.IsingChannelCapacityBracket
