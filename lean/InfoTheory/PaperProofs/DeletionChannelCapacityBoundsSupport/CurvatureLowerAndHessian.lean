import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Curvature
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MaximizerSymmetry
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.EnvelopeHessian

/-!
# Theorem 7, Parts 2b and 4: Small-Survival Lower Bound and Fixed-Block Second Derivative

Formalizes the remaining two parts of Theorem 7 (`thm:small-survival`):
1. Part 2b (`thm_small_survival_lower`): uniform exponential lower bound
   `c_small * t^2 * 2^{-a_n / t} ≤ J n (t / n) - B_const n (t / n)`
   for all `n ≥ 2` and `t ∈ (0, 1/2]`, with `c_small = 2^{-37/4}`.
2. Part 4 (`thm_small_survival_hessian`): for every fixed `n ≥ 2`,
   `J_n` is twice continuously differentiable on `(0, 1)`,
   `lim_{p ↓ 0} J_n''(p) = -n(n - 1)`, and `J_n / n` is strictly concave near zero.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators ContDiff
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Part 2b: Balanced 4-word test input and uniform lower bound -/

/-- Balanced prefix word `x₀ ∈ {0, 1}^n` with `⌊n/2⌋` ones followed by `⌈n/2⌉` zeros. -/
def balWord (n : ℕ) : Word n := fun i => decide (i.1 < n / 2)

/-- Complement of a binary word. -/
def compWord {n : ℕ} (x : Word n) : Word n := fun i => !(x i)

/-- Constant all-zeros word `0^n`. -/
def zeroWord (n : ℕ) : Word n := fun _ => false

/-- Constant all-ones word `1^n`. -/
def oneWord (n : ℕ) : Word n := fun _ => true

lemma balWord_distinct {n : ℕ} (hn : 2 ≤ n) :
    zeroWord n ≠ oneWord n ∧
    zeroWord n ≠ balWord n ∧
    zeroWord n ≠ compWord (balWord n) ∧
    oneWord n ≠ balWord n ∧
    oneWord n ≠ compWord (balWord n) ∧
    balWord n ≠ compWord (balWord n) := by
  have h0 : (0 : ℕ) < n := by omega
  have hlast : n - 1 < n := by omega
  have hb0 : balWord n ⟨0, h0⟩ = true := by simp [balWord]; omega
  have hbl : balWord n ⟨n - 1, hlast⟩ = false := by simp [balWord]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun h ⟨0, h0⟩; simp [zeroWord, oneWord] at this
  · intro h; have := congr_fun h ⟨0, h0⟩; simp [zeroWord, hb0] at this
  · intro h; have := congr_fun h ⟨n - 1, hlast⟩; simp [zeroWord, compWord, hbl] at this
  · intro h; have := congr_fun h ⟨n - 1, hlast⟩; simp [oneWord, hbl] at this
  · intro h; have := congr_fun h ⟨0, h0⟩; simp [oneWord, compWord, hb0] at this
  · intro h; have := congr_fun h ⟨0, h0⟩; simp [compWord, hb0] at this

/-- Constant-codebook input distribution putting `1/2` on `0^n` and `1/2` on `1^n`. -/
noncomputable def constTwoDist (n : ℕ) (hn : 1 ≤ n) : ProbDist (Word n) where
  pmf x := if x = zeroWord n ∨ x = oneWord n then (1 / 2 : ℝ) else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    classical
    have hne : zeroWord n ≠ oneWord n := by
      intro h; have := congr_fun h ⟨0, by omega⟩; simp [zeroWord, oneWord] at this
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun x : Word n => x = zeroWord n ∨ x = oneWord n) =
        {zeroWord n, oneWord n} := by
      ext x; simp
    rw [hfilt, Finset.sum_pair hne]; norm_num

/-- Balanced nonconstant pair distribution putting `1/2` on `balWord n` and `1/2` on `compWord (balWord n)`. -/
noncomputable def balPairDist (n : ℕ) (hn : 2 ≤ n) : ProbDist (Word n) where
  pmf x := if x = balWord n ∨ x = compWord (balWord n) then (1 / 2 : ℝ) else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    classical
    have hne : balWord n ≠ compWord (balWord n) := (balWord_distinct hn).2.2.2.2.2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun x : Word n => x = balWord n ∨ x = compWord (balWord n)) =
        {balWord n, compWord (balWord n)} := by
      ext x; simp
    rw [hfilt, Finset.sum_pair hne]; norm_num

/-- Four-word test distribution: `(1 - α)/2` on each of `{0^n, 1^n}`, `α/2` on each of `{x₀, x̄₀}`. -/
noncomputable def balTestDist (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbDist (Word n) :=
  mixDist (1 - α) (by linarith) (by linarith) (constTwoDist n (by omega)) (balPairDist n hn)

lemma balTestDist_pmf {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : Word n) :
    (balTestDist n hn α hα0 hα1).pmf x =
      (if x = zeroWord n ∨ x = oneWord n then (1 - α) / 2 else 0) +
      (if x = balWord n ∨ x = compWord (balWord n) then α / 2 else 0) := by
  simp only [balTestDist, mixDist, constTwoDist, balPairDist, sub_sub_cancel]
  split_ifs <;> ring

/-- Exact subsequence count of `[b]` in `List.ofFn x` equals the count of positions with `x i = b`. -/
lemma subseqCount_singleton (l : List Bool) (b : Bool) :
    subseqCount l [b] = l.count b := by
  induction l with
  | nil => simp [subseqCount]
  | cons a tl ih =>
    simp only [subseqCount, List.count_cons, ih]
    by_cases h : a = b
    · subst h; simp [subseqCount]
    · simp [h, beq_false_of_ne h]

lemma fixedLenMI_zero {n : ℕ} (P : ProbDist (Word n)) :
    fixedLenMI P 0 (Nat.zero_le n) = 0 := by
  unfold fixedLenMI
  have hle : (fixedLenChannel n 0 (Nat.zero_le n)).mutualInfo P ≤
      shannonEntropy ((fixedLenChannel n 0 (Nat.zero_le n)).joint P).snd := by
    rw [mutualInfo_eq_entropy_output_sub]
    have hnn : 0 ≤ ∑ x : Word n, P.pmf x *
        ∑ y : Fin 0 → Bool, negPLogP ((fixedLenChannel n 0 (Nat.zero_le n)).trans x y) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x)
        (Finset.sum_nonneg fun y _ => negPLogP_nonneg
          ((Finset.single_le_sum (fun y' _ => (fixedLenChannel n 0 _).nonneg x y') (Finset.mem_univ y)).trans_eq
            ((fixedLenChannel n 0 _).sum_one x)))
    linarith
  have hH0 : shannonEntropy ((fixedLenChannel n 0 (Nat.zero_le n)).joint P).snd ≤ 0 := by
    have := shannonEntropy_le_log2_card ((fixedLenChannel n 0 (Nat.zero_le n)).joint P).snd
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    rw [hcard] at this; simpa [log2] using this
  unfold DMC.mutualInfo at hle ⊢
  linarith [mutualInfo_nonneg ((fixedLenChannel n 0 (Nat.zero_le n)).joint P)]

lemma deletionChannelMI_eq_sum_fixedLenMI {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ProbDist (Word n)) :
    deletionChannelMI (1 - p) n P =
      ∑ k : Fin (n + 1), (binomDist n p hp0 hp1).pmf k * fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) := by
  rw [bernstein_decomp hp0 hp1 P]
  refine Finset.sum_congr rfl fun k _ => by rw [binomDist_pmf]

lemma choose_two_cast {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hmul : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hmulR : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((2 * Nat.choose n 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at h1
    simpa using h1
  linarith

lemma sum_negPLogP_le_mul_log2_card {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, negPLogP (f a) ≤ (∑ a ∈ s, f a) * log2 (s.card : ℝ) + negPLogP (∑ a ∈ s, f a) := by
  set S := ∑ a ∈ s, f a
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  by_cases hS0 : S = 0
  · have hfa0 : ∀ a ∈ s, f a = 0 := fun a ha =>
      le_antisymm (by
        have hle := Finset.single_le_sum hf ha
        linarith) (hf a ha)
    have hsum0 : ∑ a ∈ s, negPLogP (f a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hfa0 a ha]; simp [negPLogP]
    rw [hsum0, hS0]; simp [negPLogP]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hs_pos : (0 : ℝ) < s.card := by
      by_contra h; push_neg at h
      have h0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast h))
      exact hS0 (by dsimp [S]; rw [h0, Finset.sum_empty])
    have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    -- Use log(x) ≤ x - 1 on x = S / (s.card * f a) for each a ∈ s with f a > 0!
    have hterm : ∀ a ∈ s, negPLogP (f a) ≤
        f a * log2 (s.card : ℝ) - f a * log2 S + (S / (s.card : ℝ) - f a) / Real.log 2 := fun a ha => by
      by_cases hfa : f a = 0
      · rw [hfa]; simp [negPLogP]; positivity
      · have hfap : 0 < f a := lt_of_le_of_ne (hf a ha) (Ne.symm hfa)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hS_pos (mul_pos hs_pos hfap))
        have hmul := mul_le_mul_of_nonneg_left hlog hfap.le
        have hlog_eq : Real.log (S / ((s.card : ℝ) * f a)) =
            Real.log S - Real.log (s.card : ℝ) - Real.log (f a) := by
          rw [Real.log_div hS_pos.ne' (mul_pos hs_pos hfap).ne',
              Real.log_mul hs_pos.ne' hfap.ne']; ring
        have hmul_eq : f a * (S / ((s.card : ℝ) * f a) - 1) = S / (s.card : ℝ) - f a := by
          field_simp [hs_pos.ne', hfap.ne']
        rw [hlog_eq, hmul_eq] at hmul
        have hdiv := div_le_div_of_nonneg_right hmul hln2.le
        unfold negPLogP log2; rw [if_neg (not_le.mpr hfap)]
        have hlhs : -(f a * (Real.log (f a) / Real.log 2)) -
            (f a * (Real.log (s.card : ℝ) / Real.log 2) - f a * (Real.log S / Real.log 2)) =
            f a * (Real.log S - Real.log (s.card : ℝ) - Real.log (f a)) / Real.log 2 := by ring
        linarith
    have hsum := Finset.sum_le_sum hterm
    have hcancel : ∑ a ∈ s, (S / (s.card : ℝ) - f a) / Real.log 2 = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ hs_pos.ne', sub_self, zero_div]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hcancel, add_zero] at hsum
    have hnegS : negPLogP S = -(S * log2 S) := by unfold negPLogP; rw [if_neg (not_le.mpr hS_pos)]; ring
    linarith

lemma subseqCount_const_self (k n : ℕ) (b : Bool) :
    subseqCount (List.replicate n b) (List.replicate k b) = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [subseqCount]
    | succ k => simp [List.replicate_succ, subseqCount]
  | succ n ih =>
    cases k with
    | zero => simp [subseqCount]
    | succ k =>
      simp only [List.replicate_succ, subseqCount, ↓reduceIte, Nat.choose_succ_succ]
      rw [ih k, ← List.replicate_succ, ih (k + 1)]; ring

lemma subseqCount_replicate_ne (n : ℕ) (b : Bool) {y : List Bool} (hy : ∃ c ∈ y, c ≠ b) :
    subseqCount (List.replicate n b) y = 0 := by
  induction n generalizing y with
  | zero =>
    cases y with
    | nil => obtain ⟨c, hc, _⟩ := hy; simp at hc
    | cons a ys => simp [subseqCount]
  | succ n ih =>
    cases y with
    | nil => obtain ⟨c, hc, _⟩ := hy; simp at hc
    | cons a ys =>
      simp only [List.replicate_succ, subseqCount]
      by_cases hab : b = a
      · subst hab
        have hys : ∃ c ∈ ys, c ≠ b := by
          obtain ⟨c, hc, hcb⟩ := hy
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact absurd rfl hcb
          · exact ⟨c, hmem, hcb⟩
        rw [if_pos rfl, ih hys, ih hy]
      · rw [if_neg hab, ih hy]

lemma list_ofFn_zeroWord (n : ℕ) : List.ofFn (zeroWord n) = List.replicate n false := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp [zeroWord]

lemma list_ofFn_oneWord (n : ℕ) : List.ofFn (oneWord n) = List.replicate n true := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp [oneWord]

lemma list_ofFn_balWord (n : ℕ) :
    List.ofFn (balWord n) = List.replicate (n / 2) true ++ List.replicate (n - n / 2) false := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_ofFn, balWord, List.getElem_append, List.length_replicate]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma list_ofFn_compBalWord (n : ℕ) :
    List.ofFn (compWord (balWord n)) = List.replicate (n / 2) false ++ List.replicate (n - n / 2) true := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_ofFn, compWord, balWord, List.getElem_append, List.length_replicate]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Exact `fixedLenMI` of `constTwoDist n` is `1` for every `1 ≤ k ≤ n`. -/
lemma fixedLenMI_constTwoDist {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fixedLenMI (constTwoDist n (by omega)) k hkn = 1 := by
  classical
  have hne_w : zeroWord n ≠ oneWord n := by
    intro h; have := congr_fun h ⟨0, by omega⟩; simp [zeroWord, oneWord] at this
  have hne_y : zeroWord k ≠ oneWord k := by
    intro h; have := congr_fun h ⟨0, by omega⟩; simp [zeroWord, oneWord] at this
  have hchoose : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hrow0 : ∀ y : Fin k → Bool,
      (fixedLenChannel n k hkn).trans (zeroWord n) y = if y = zeroWord k then 1 else 0 := fun y => by
    simp only [fixedLenChannel, list_ofFn_zeroWord]
    by_cases hy : y = zeroWord k
    · subst hy; rw [if_pos rfl, list_ofFn_zeroWord, subseqCount_const_self, div_self hchoose.ne']
    · rw [if_neg hy]
      have hex : ∃ c ∈ List.ofFn y, c ≠ false := by
        by_contra hall; push_neg at hall
        apply hy; funext i
        exact hall (y i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [subseqCount_replicate_ne n false hex]; simp
  have hrow1 : ∀ y : Fin k → Bool,
      (fixedLenChannel n k hkn).trans (oneWord n) y = if y = oneWord k then 1 else 0 := fun y => by
    simp only [fixedLenChannel, list_ofFn_oneWord]
    by_cases hy : y = oneWord k
    · subst hy; rw [if_pos rfl, list_ofFn_oneWord, subseqCount_const_self, div_self hchoose.ne']
    · rw [if_neg hy]
      have hex : ∃ c ∈ List.ofFn y, c ≠ true := by
        by_contra hall; push_neg at hall
        apply hy; funext i
        exact hall (y i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [subseqCount_replicate_ne n true hex]; simp
  have hsnd : ∀ y : Fin k → Bool,
      ((fixedLenChannel n k hkn).joint (constTwoDist n (by omega))).snd.pmf y =
      if y = zeroWord k ∨ y = oneWord k then (1 / 2 : ℝ) else 0 := fun y => by
    simp only [ProbDist.snd, DMC.joint, constTwoDist]
    rw [Finset.sum_eq_add (zeroWord n) (oneWord n) hne_w]
    · simp only [true_or, or_true, ↓reduceIte, hrow0, hrow1]
      by_cases hy0 : y = zeroWord k
      · subst hy0; simp [hne_y]
      · by_cases hy1 : y = oneWord k
        · subst hy1; simp [hne_y.symm]
        · simp [hy0, hy1]
    · intro x _ hx; simp [hx.1, hx.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold fixedLenMI
  rw [mutualInfo_eq_entropy_output_sub]
  have hHY : shannonEntropy ((fixedLenChannel n k hkn).joint (constTwoDist n (by omega))).snd = 1 := by
    unfold shannonEntropy
    simp_rw [hsnd]
    rw [Finset.sum_eq_add (zeroWord k) (oneWord k) hne_y]
    · simp only [true_or, or_true, ↓reduceIte, negPLogP]
      norm_num [log2]
      have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hl]; field_simp [(Real.log_pos one_lt_two).ne']; ring
    · intro y _ hy; simp [hy.1, hy.2, negPLogP]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHcond : ∑ x : Word n, (constTwoDist n (by omega)).pmf x *
      ∑ y : Fin k → Bool, negPLogP ((fixedLenChannel n k hkn).trans x y) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    by_cases hx0 : x = zeroWord n
    · subst hx0; apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro y _
      simp only [hrow0]
      split_ifs <;> simp [negPLogP, log2]
    · by_cases hx1 : x = oneWord n
      · subst hx1; apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero; intro y _
        simp only [hrow1]
        split_ifs <;> simp [negPLogP, log2]
      · apply mul_eq_zero_of_left; simp [constTwoDist, hx0, hx1]
  rw [hHY, hHcond]; ring

/-- For every `k ≥ 1`, `fixedLenMI (balTestDist n hn α) k ≥ 1 - α` by concavity of mutual information! -/
lemma fixedLenMI_balTestDist_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ fixedLenMI (balTestDist n hn α hα0 hα1) k hkn := by
  have hconc := dmc_mutualInfo_concave (fixedLenChannel n k hkn) (show 0 ≤ 1 - α by linarith)
    (show 1 - α ≤ 1 by linarith) (constTwoDist n (by omega)) (balPairDist n hn)
  have h1 : fixedLenMI (constTwoDist n (by omega)) k hkn = 1 := fixedLenMI_constTwoDist hk1 hkn
  have h2 : 0 ≤ fixedLenMI (balPairDist n hn) k hkn := mutualInfo_nonneg _
  change _ ≤ (fixedLenChannel n k hkn).mutualInfo (balTestDist n hn α hα0 hα1)
  unfold balTestDist
  have h1' : (fixedLenChannel n k hkn).mutualInfo (constTwoDist n (by omega)) = 1 := h1
  have h2' : 0 ≤ (fixedLenChannel n k hkn).mutualInfo (balPairDist n hn) := h2
  nlinarith

/-- Helper: `subseqCount (replicate a true ++ replicate b false)` on 2-bit strings. -/
lemma subseqCount_blocks_two (a b : ℕ) :
    subseqCount (List.replicate a true ++ List.replicate b false) [true, false] = a * b ∧
    subseqCount (List.replicate a true ++ List.replicate b false) [false, true] = 0 ∧
    subseqCount (List.replicate a true ++ List.replicate b false) [true, true] = Nat.choose a 2 ∧
    subseqCount (List.replicate a true ++ List.replicate b false) [false, false] = Nat.choose b 2 := by
  have htf : ∀ a b, subseqCount (List.replicate a true ++ List.replicate b false) [true, false] = a * b := by
    intro a; induction a with
    | zero => intro b; simpa using subseqCount_replicate_ne b false ⟨true, by simp, by decide⟩
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, ↓reduceIte]
      rw [ih b, subseqCount_singleton, List.count_append, List.count_replicate, List.count_replicate]
      simp; ring
  have hft : ∀ a b, subseqCount (List.replicate a true ++ List.replicate b false) [false, true] = 0 := by
    intro a; induction a with
    | zero => intro b; simpa using subseqCount_replicate_ne b false ⟨true, by simp, by decide⟩
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, Bool.true_eq_false, ↓reduceIte]
      exact ih b
  have htt : ∀ a b, subseqCount (List.replicate a true ++ List.replicate b false) [true, true] = Nat.choose a 2 := by
    intro a; induction a with
    | zero => intro b; simpa using subseqCount_replicate_ne b false ⟨true, by simp, by decide⟩
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, ↓reduceIte]
      rw [ih b, subseqCount_singleton, List.count_append, List.count_replicate, List.count_replicate]
      simp [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hff : ∀ a b, subseqCount (List.replicate a true ++ List.replicate b false) [false, false] = Nat.choose b 2 := by
    intro a; induction a with
    | zero =>
      intro b; simpa using subseqCount_const_self 2 b false
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, Bool.true_eq_false, ↓reduceIte]
      exact ih b
  exact ⟨htf a b, hft a b, htt a b, hff a b⟩

lemma subseqCount_comp_blocks_two (a b : ℕ) :
    subseqCount (List.replicate a false ++ List.replicate b true) [false, true] = a * b ∧
    subseqCount (List.replicate a false ++ List.replicate b true) [true, false] = 0 := by
  have hft : ∀ a b, subseqCount (List.replicate a false ++ List.replicate b true) [false, true] = a * b := by
    intro a; induction a with
    | zero => intro b; simpa using subseqCount_replicate_ne b true ⟨false, by simp, by decide⟩
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, ↓reduceIte]
      rw [ih b, subseqCount_singleton, List.count_append, List.count_replicate, List.count_replicate]
      simp; ring
  have htf : ∀ a b, subseqCount (List.replicate a false ++ List.replicate b true) [true, false] = 0 := by
    intro a; induction a with
    | zero => intro b; simpa using subseqCount_replicate_ne b true ⟨false, by simp, by decide⟩
    | succ a ih =>
      intro b
      simp only [List.replicate_succ, List.cons_append, subseqCount, Bool.false_eq_true, ↓reduceIte]
      exact ih b
  exact ⟨hft a b, htf a b⟩

/-- Exact `fixedLenMI` at `k = 1` for `balTestDist`: `I_1 = 1 - α h_2(⌊n/2⌋ / n)`. -/
lemma fixedLenMI_balTestDist_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fixedLenMI (balTestDist n hn α hα0 hα1) 1 (by omega) =
      1 - α * binaryEntropy (((n / 2 : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  let P := balTestDist n hn α hα0 hα1
  let W := fixedLenChannel n 1 (by omega)
  let q : ℝ := ((n / 2 : ℕ) : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1mq : 1 - q = (((n - n / 2 : ℕ) : ℝ)) / (n : ℝ) := by
    dsimp only [q]
    rw [Nat.cast_sub (Nat.div_le_self n 2)]
    field_simp [hn_pos.ne']
  have hchoose1 : (Nat.choose n 1 : ℝ) = n := by simp [Nat.choose_one_right]
  have hdist := balWord_distinct hn
  -- Compute row probabilities for each of the 4 words on y = 0^1, 1^1
  have hrow_z : ∀ y : Fin 1 → Bool, W.trans (zeroWord n) y = if y 0 = false then 1 else 0 := fun y => by
    simp only [W, fixedLenChannel, list_ofFn_zeroWord, hchoose1]
    have hof : List.ofFn y = [y 0] := by simp [List.ofFn_succ]
    rw [hof, subseqCount_singleton, List.count_replicate]
    cases y 0 <;> simp [hn_pos.ne']
  have hrow_o : ∀ y : Fin 1 → Bool, W.trans (oneWord n) y = if y 0 = true then 1 else 0 := fun y => by
    simp only [W, fixedLenChannel, list_ofFn_oneWord, hchoose1]
    have hof : List.ofFn y = [y 0] := by simp [List.ofFn_succ]
    rw [hof, subseqCount_singleton, List.count_replicate]
    cases y 0 <;> simp [hn_pos.ne']
  have hrow_b : ∀ y : Fin 1 → Bool, W.trans (balWord n) y = if y 0 = true then q else 1 - q := fun y => by
    simp only [W, fixedLenChannel, list_ofFn_balWord, hchoose1]
    have hof : List.ofFn y = [y 0] := by simp [List.ofFn_succ]
    rw [hof, subseqCount_singleton, List.count_append, List.count_replicate, List.count_replicate]
    cases y 0
    · simp [h1mq]
    · simp [q]
  have hrow_c : ∀ y : Fin 1 → Bool, W.trans (compWord (balWord n)) y = if y 0 = true then 1 - q else q := fun y => by
    simp only [W, fixedLenChannel, list_ofFn_compBalWord, hchoose1]
    have hof : List.ofFn y = [y 0] := by simp [List.ofFn_succ]
    rw [hof, subseqCount_singleton, List.count_append, List.count_replicate, List.count_replicate]
    cases y 0
    · simp [q]
    · simp [h1mq]
  -- Marginal output distribution is uniform (1/2, 1/2)
  have hsnd : ∀ y : Fin 1 → Bool, (W.joint P).snd.pmf y = 1 / 2 := fun y => by
    simp only [ProbDist.snd, DMC.joint]
    have hS : (Finset.univ : Finset (Word n)) =
        {zeroWord n, oneWord n, balWord n, compWord (balWord n)} ∪
        (Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)}) := by
      ext x; by_cases h : x ∈ ({zeroWord n, oneWord n, balWord n, compWord (balWord n)} : Finset (Word n)) <;> simp [h]
    rw [hS, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ x ∈ Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)},
        P.pmf x * W.trans x y = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hx
      rw [balTestDist_pmf hn hα0 hα1 x]
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    rw [hrest, add_zero]
    rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.2.2]), Finset.sum_singleton]
    simp only [P, balTestDist_pmf hn hα0 hα1, hdist.1, hdist.2.1, hdist.2.2.1,
      hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2,
      hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm,
      hdist.2.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.symm,
      or_true, true_or, or_false, false_or, ↓reduceIte, add_zero, zero_add,
      hrow_z, hrow_o, hrow_b, hrow_c]
    cases y 0 <;> simp <;> ring
  -- Output entropy = 1
  have hHY : shannonEntropy (W.joint P).snd = 1 := by
    unfold shannonEntropy
    simp_rw [hsnd]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [pow_one, nsmul_eq_mul, Nat.cast_ofNat, negPLogP]
    norm_num [log2]
    rw [one_div, Real.log_inv]; field_simp [(Real.log_pos one_lt_two).ne']
  -- Conditional entropy = α * binaryEntropy q
  have hrowH_z : shannonEntropy (dmcRow W (zeroWord n)) = 0 := by
    unfold shannonEntropy
    apply Finset.sum_eq_zero; intro y _
    simp only [dmcRow, hrow_z]; split_ifs <;> simp [negPLogP, log2]
  have hrowH_o : shannonEntropy (dmcRow W (oneWord n)) = 0 := by
    unfold shannonEntropy
    apply Finset.sum_eq_zero; intro y _
    simp only [dmcRow, hrow_o]; split_ifs <;> simp [negPLogP, log2]
  have hrowH_b : shannonEntropy (dmcRow W (balWord n)) = binaryEntropy q := by
    unfold shannonEntropy binaryEntropy
    have hne : zeroWord 1 ≠ oneWord 1 := by intro h; have := congr_fun h 0; simp [zeroWord, oneWord] at this
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {zeroWord 1, oneWord 1} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hy : y 0
      · left; funext i; fin_cases i; exact hy
      · right; funext i; fin_cases i; exact hy
    rw [huniv, Finset.sum_pair hne]
    simp only [dmcRow, hrow_b, zeroWord, oneWord, Bool.false_eq_true, ↓reduceIte]
    have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
    have hq1 : q < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
    simp only [negPLogP, not_le.mpr hq0, not_le.mpr (by linarith : 0 < 1 - q), ↓reduceIte]; ring
  have hrowH_c : shannonEntropy (dmcRow W (compWord (balWord n))) = binaryEntropy q := by
    unfold shannonEntropy binaryEntropy
    have hne : zeroWord 1 ≠ oneWord 1 := by intro h; have := congr_fun h 0; simp [zeroWord, oneWord] at this
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {zeroWord 1, oneWord 1} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hy : y 0
      · left; funext i; fin_cases i; exact hy
      · right; funext i; fin_cases i; exact hy
    rw [huniv, Finset.sum_pair hne]
    simp only [dmcRow, hrow_c, zeroWord, oneWord, Bool.false_eq_true, ↓reduceIte]
  have hHcond : ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow W x) = α * binaryEntropy q := by
    have hS : (Finset.univ : Finset (Word n)) =
        {zeroWord n, oneWord n, balWord n, compWord (balWord n)} ∪
        (Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)}) := by
      ext x; by_cases h : x ∈ ({zeroWord n, oneWord n, balWord n, compWord (balWord n)} : Finset (Word n)) <;> simp [h]
    rw [hS, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ x ∈ Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)},
        P.pmf x * shannonEntropy (dmcRow W x) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hx
      rw [balTestDist_pmf hn hα0 hα1 x]
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    rw [hrest, add_zero]
    rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.2.2]), Finset.sum_singleton]
    rw [hrowH_z, hrowH_o, hrowH_b, hrowH_c]
    simp only [P, balTestDist_pmf hn hα0 hα1, hdist.1, hdist.2.1, hdist.2.2.1,
      hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2,
      hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm,
      hdist.2.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.symm,
      or_true, true_or, or_false, false_or, ↓reduceIte, add_zero, zero_add]
    ring
  have hcond_eq : shannonEntropy (W.joint P) - shannonEntropy P =
      ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow W x) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Word n,
        ∑ y : Fin 1 → Bool, negPLogP ((W.joint P).pmf (x, y)) =
        negPLogP (P.pmf x) + P.pmf x * ∑ y, negPLogP ((dmcRow W x).pmf y) := fun x => by
      have ht : ∀ y, negPLogP ((W.joint P).pmf (x, y)) =
          (dmcRow W x).pmf y * negPLogP (P.pmf x) + P.pmf x * negPLogP ((dmcRow W x).pmf y) := fun y =>
        negPLogP_mul_eq (P.nonneg x) (W.nonneg x y)
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, (dmcRow W x).sum_one, one_mul, ← Finset.mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib]; ring
  have hfst : (W.joint P).fst = P := by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, W.sum_one, mul_one]
  unfold fixedLenMI DMC.mutualInfo mutualInfo
  change shannonEntropy (W.joint P).fst + shannonEntropy (W.joint P).snd - shannonEntropy (W.joint P) = _
  rw [hfst, hHY]
  linarith

/-- Lower bound on `fixedLenMI` at `k = 2` for `balTestDist`:
`I_2 ≥ 1 + h_2(α g) - 2 α` where `g = 2 n q (1 - q) / (n - 1)`. -/
lemma fixedLenMI_balTestDist_two {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let q : ℝ := ((n / 2 : ℕ) : ℝ) / (n : ℝ)
    let g : ℝ := 2 * (n : ℝ) * q * (1 - q) / ((n : ℝ) - 1)
    1 + binaryEntropy (α * g) - 2 * α ≤ fixedLenMI (balTestDist n hn α hα0 hα1) 2 hn := by
  classical
  intro q g
  let P := balTestDist n hn α hα0 hα1
  let W := fixedLenChannel n 2 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hchoose2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_cast hn
  have hg_eq : ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (Nat.choose n 2 : ℝ) = g := by
    dsimp only [g, q]
    rw [hchoose2, Nat.cast_sub (Nat.div_le_self n 2)]
    field_simp [hn_pos.ne', hnm1_pos.ne']
  have hg_pos : 0 < g := by
    rw [← hg_eq]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos hn))
  have hg_le1 : g ≤ 1 := by
    rw [← hg_eq, div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hn))]
    have hle : (n / 2) * (n - n / 2) ≤ Nat.choose n 2 := by
      have h1 := Nat.choose_two_right n
      rw [h1]
      have h2 : 2 * ((n / 2) * (n - n / 2)) ≤ n * (n - 1) := by
        set k := n / 2
        have hk1 : 1 ≤ k := by omega
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        rcases hmod with hm | hm
        · have hn_eq : n = 2 * k := by omega
          have hsub1 : n - k = k := by omega
          have hsub2 : n - 1 = 2 * k - 1 := by omega
          rw [hsub1, hsub2, hn_eq]
          zify [hk1, show 1 ≤ 2 * k by omega]; nlinarith
        · have hn_eq : n = 2 * k + 1 := by omega
          have hsub1 : n - k = k + 1 := by omega
          have hsub2 : n - 1 = 2 * k := by omega
          rw [hsub1, hsub2, hn_eq]; nlinarith
      omega
    exact_mod_cast hle
  -- Define the 4 outputs of Fin 2 → Bool
  let y00 : Fin 2 → Bool := fun _ => false
  let y11 : Fin 2 → Bool := fun _ => true
  let y10 : Fin 2 → Bool := fun i => decide (i.1 = 0)
  let y01 : Fin 2 → Bool := fun i => decide (i.1 = 1)
  have hof00 : List.ofFn y00 = [false, false] := by decide
  have hof11 : List.ofFn y11 = [true, true] := by decide
  have hof10 : List.ofFn y10 = [true, false] := by decide
  have hof01 : List.ofFn y01 = [false, true] := by decide
  have hdist := balWord_distinct hn
  have hchoose_pos : (0 : ℝ) < Nat.choose n 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  -- Helper for summing over the 4 words in support of P
  have hsum4 : ∀ f : Word n → ℝ,
      ∑ x : Word n, P.pmf x * f x =
      ((1 - α) / 2) * f (zeroWord n) + ((1 - α) / 2) * f (oneWord n) +
      (α / 2) * f (balWord n) + (α / 2) * f (compWord (balWord n)) := fun f => by
    have hS : (Finset.univ : Finset (Word n)) =
        {zeroWord n, oneWord n, balWord n, compWord (balWord n)} ∪
        (Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)}) := by
      ext x; by_cases h : x ∈ ({zeroWord n, oneWord n, balWord n, compWord (balWord n)} : Finset (Word n)) <;> simp [h]
    rw [hS, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ x ∈ Finset.univ \ {zeroWord n, oneWord n, balWord n, compWord (balWord n)},
        P.pmf x * f x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hx
      rw [balTestDist_pmf hn hα0 hα1 x]
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    rw [hrest, add_zero]
    rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.sum_insert (by simp [hdist.2.2.2.2.2]), Finset.sum_singleton]
    simp only [P, balTestDist_pmf hn hα0 hα1, hdist.1, hdist.2.1, hdist.2.2.1,
      hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2,
      hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm,
      hdist.2.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.symm,
      or_true, true_or, or_false, false_or, ↓reduceIte, add_zero, zero_add]
    ring
  -- Compute P_Y on y10 and y01
  have hPY10 : (W.joint P).snd.pmf y10 = α * g / 2 := by
    simp only [ProbDist.snd, DMC.joint]
    rw [hsum4]
    have hz : W.trans (zeroWord n) y10 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_zeroWord, hof10]
      rw [subseqCount_replicate_ne n false ⟨true, by simp, by decide⟩]; simp
    have ho : W.trans (oneWord n) y10 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_oneWord, hof10]
      rw [subseqCount_replicate_ne n true ⟨false, by simp, by decide⟩]; simp
    have hb : W.trans (balWord n) y10 = g := by
      simp only [W, fixedLenChannel, list_ofFn_balWord, hof10, (subseqCount_blocks_two (n / 2) (n - n / 2)).1]
      rw [Nat.cast_mul]; exact hg_eq
    have hc : W.trans (compWord (balWord n)) y10 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_compBalWord, hof10, (subseqCount_comp_blocks_two (n / 2) (n - n / 2)).2]
      simp
    rw [hz, ho, hb, hc]; ring
  have hPY01 : (W.joint P).snd.pmf y01 = α * g / 2 := by
    simp only [ProbDist.snd, DMC.joint]
    rw [hsum4]
    have hz : W.trans (zeroWord n) y01 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_zeroWord, hof01]
      rw [subseqCount_replicate_ne n false ⟨true, by simp, by decide⟩]; simp
    have ho : W.trans (oneWord n) y01 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_oneWord, hof01]
      rw [subseqCount_replicate_ne n true ⟨false, by simp, by decide⟩]; simp
    have hb : W.trans (balWord n) y01 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_balWord, hof01, (subseqCount_blocks_two (n / 2) (n - n / 2)).2.1]
      simp
    have hc : W.trans (compWord (balWord n)) y01 = g := by
      simp only [W, fixedLenChannel, list_ofFn_compBalWord, hof01, (subseqCount_comp_blocks_two (n / 2) (n - n / 2)).1]
      rw [Nat.cast_mul]; exact hg_eq
    rw [hz, ho, hb, hc]; ring
  -- Also P_Y(y00) = P_Y(y11) by symmetry, and sum of all 4 is 1, so both equal (1 - α g) / 2!
  have hsub_comp : ∀ l : List Bool, subseqCount (l.map (!·)) [false, false] = subseqCount l [true, true] ∧
      subseqCount (l.map (!·)) [true, true] = subseqCount l [false, false] := by
    intro l
    have hgen : ∀ (l y : List Bool), subseqCount (l.map (!·)) (y.map (!·)) = subseqCount l y := by
      intro l; induction l with
      | nil => intro y; cases y <;> simp [subseqCount]
      | cons a tl ih =>
        intro y; cases y with
        | nil => simp [subseqCount]
        | cons b ys =>
          simp only [List.map_cons, subseqCount]
          have hiff : (!a) = (!b) ↔ a = b := Bool.not_inj_iff
          by_cases h : a = b
          · rw [if_pos (hiff.mpr h), if_pos h, ih ys, ← List.map_cons, ih (b :: ys)]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, ← List.map_cons, ih (b :: ys)]
    exact ⟨by simpa using hgen l [true, true], by simpa using hgen l [false, false]⟩
  have hPY00_eq_11 : (W.joint P).snd.pmf y00 = (W.joint P).snd.pmf y11 := by
    simp only [ProbDist.snd, DMC.joint]
    rw [hsum4, hsum4]
    have hz0 : W.trans (zeroWord n) y00 = 1 := by
      simp only [W, fixedLenChannel, list_ofFn_zeroWord, hof00]
      have := subseqCount_const_self 2 n false; simpa [hchoose_pos.ne'] using congr_arg (fun m : ℕ => (m : ℝ) / (Nat.choose n 2 : ℝ)) this
    have hz1 : W.trans (zeroWord n) y11 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_zeroWord, hof11]
      rw [subseqCount_replicate_ne n false ⟨true, by simp, by decide⟩]; simp
    have ho0 : W.trans (oneWord n) y00 = 0 := by
      simp only [W, fixedLenChannel, list_ofFn_oneWord, hof00]
      rw [subseqCount_replicate_ne n true ⟨false, by simp, by decide⟩]; simp
    have ho1 : W.trans (oneWord n) y11 = 1 := by
      simp only [W, fixedLenChannel, list_ofFn_oneWord, hof11]
      have := subseqCount_const_self 2 n true; simpa [hchoose_pos.ne'] using congr_arg (fun m : ℕ => (m : ℝ) / (Nat.choose n 2 : ℝ)) this
    have hmap : List.ofFn (compWord (balWord n)) = (List.ofFn (balWord n)).map (!·) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [compWord]
    have hbc1 : W.trans (compWord (balWord n)) y00 = W.trans (balWord n) y11 := by
      simp only [W, fixedLenChannel, hmap, hof00, hof11, (hsub_comp _).1]
    have hbc2 : W.trans (compWord (balWord n)) y11 = W.trans (balWord n) y00 := by
      simp only [W, fixedLenChannel, hmap, hof00, hof11, (hsub_comp _).2]
    rw [hz0, hz1, ho0, ho1, hbc1, hbc2]; ring
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) = {y00, y11, y10, y01} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : y 0 <;> cases h1 : y 1
    · left; funext i; fin_cases i <;> simp [y00, h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [y01, h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [y10, h0, h1]
    · right; left; funext i; fin_cases i <;> simp [y11, h0, h1]
  have hsum_y : (W.joint P).snd.pmf y00 + (W.joint P).snd.pmf y11 +
      (W.joint P).snd.pmf y10 + (W.joint P).snd.pmf y01 = 1 := by
    have h1 := (W.joint P).snd.sum_one
    rw [huniv2] at h1
    have hd1 : y00 ∉ ({y11, y10, y01} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by simpa [y00, y11] using congr_fun h 0,
             fun h => by simpa [y00, y10] using congr_fun h 0,
             fun h => by simpa [y00, y01] using congr_fun h 1⟩
    have hd2 : y11 ∉ ({y10, y01} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by simpa [y11, y10] using congr_fun h 1,
             fun h => by simpa [y11, y01] using congr_fun h 0⟩
    have hd3 : y10 ≠ y01 := fun h => by simpa [y10, y01] using congr_fun h 0
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3] at h1
    linarith
  have hPY00 : (W.joint P).snd.pmf y00 = (1 - α * g) / 2 := by linarith
  have hPY11 : (W.joint P).snd.pmf y11 = (1 - α * g) / 2 := by linarith
  -- Compute output entropy H(Y) = 1 + binaryEntropy (α * g)
  have hHY : shannonEntropy (W.joint P).snd = 1 + binaryEntropy (α * g) := by
    unfold shannonEntropy
    rw [huniv2]
    have hd1 : y00 ∉ ({y11, y10, y01} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by simpa [y00, y11] using congr_fun h 0,
             fun h => by simpa [y00, y10] using congr_fun h 0,
             fun h => by simpa [y00, y01] using congr_fun h 1⟩
    have hd2 : y11 ∉ ({y10, y01} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by simpa [y11, y10] using congr_fun h 1,
             fun h => by simpa [y11, y01] using congr_fun h 0⟩
    have hd3 : y10 ≠ y01 := fun h => by simpa [y10, y01] using congr_fun h 0
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3,
        hPY00, hPY11, hPY10, hPY01]
    have hhalf : ∀ u : ℝ, 0 ≤ u → 2 * negPLogP (u / 2) = u + negPLogP u := fun u hu => by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp [negPLogP]
      · have hu2 : 0 < u / 2 := by linarith
        simp only [negPLogP, not_le.mpr hu_pos, not_le.mpr hu2, ↓reduceIte, log2]
        rw [Real.log_div hu_pos.ne' two_ne_zero]
        field_simp [(Real.log_pos one_lt_two).ne']; ring
    have hag0 : 0 ≤ α * g := mul_nonneg hα0 hg_pos.le
    have hag1 : 0 ≤ 1 - α * g := by nlinarith
    have h1 := hhalf (1 - α * g) hag1
    have h2 := hhalf (α * g) hag0
    have hbin : binaryEntropy (α * g) = negPLogP (α * g) + negPLogP (1 - α * g) := by
      unfold binaryEntropy negPLogP
      by_cases h0 : α * g = 0
      · simp [h0, log2]
      · by_cases h1' : α * g = 1
        · simp [h1', log2]
        · have hp0 : 0 < α * g := lt_of_le_of_ne hag0 (Ne.symm h0)
          have hp1 : 0 < 1 - α * g := lt_of_le_of_ne hag1 (fun h => h1' (by linarith))
          simp [not_le.mpr hp0, not_le.mpr hp1]
    linarith
  -- Conditional entropy ≤ 2 * α
  have hrowH_z : shannonEntropy (dmcRow W (zeroWord n)) = 0 := by
    unfold shannonEntropy
    apply Finset.sum_eq_zero; intro y _
    simp only [dmcRow, W, fixedLenChannel, list_ofFn_zeroWord]
    by_cases hy : y = y00
    · subst hy; rw [hof00]
      have := subseqCount_const_self 2 n false
      simpa [negPLogP, log2, hchoose_pos.ne'] using congr_arg (fun m : ℕ => negPLogP ((m : ℝ) / (Nat.choose n 2 : ℝ))) this
    · have hex : ∃ c ∈ List.ofFn y, c ≠ false := by
        by_contra hall; push_neg at hall
        apply hy; funext i; exact hall (y i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [subseqCount_replicate_ne n false hex]; simp [negPLogP]
  have hrowH_o : shannonEntropy (dmcRow W (oneWord n)) = 0 := by
    unfold shannonEntropy
    apply Finset.sum_eq_zero; intro y _
    simp only [dmcRow, W, fixedLenChannel, list_ofFn_oneWord]
    by_cases hy : y = y11
    · subst hy; rw [hof11]
      have := subseqCount_const_self 2 n true
      simpa [negPLogP, log2, hchoose_pos.ne'] using congr_arg (fun m : ℕ => negPLogP ((m : ℝ) / (Nat.choose n 2 : ℝ))) this
    · have hex : ∃ c ∈ List.ofFn y, c ≠ true := by
        by_contra hall; push_neg at hall
        apply hy; funext i; exact hall (y i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [subseqCount_replicate_ne n true hex]; simp [negPLogP]
  have hrowH_le2 : ∀ x : Word n, shannonEntropy (dmcRow W x) ≤ 2 := fun x => by
    have hle := shannonEntropy_le_log2_card (dmcRow W x)
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    rw [hcard] at hle
    have hlog4 : log2 4 = 2 := by
      unfold log2; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      field_simp [(Real.log_pos one_lt_two).ne']; norm_num
    linarith
  have hHcond_le : ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow W x) ≤ 2 * α := by
    rw [hsum4, hrowH_z, hrowH_o]
    have hb := hrowH_le2 (balWord n)
    have hc := hrowH_le2 (compWord (balWord n))
    nlinarith
  have hcond_eq : shannonEntropy (W.joint P) - shannonEntropy P =
      ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow W x) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Word n,
        ∑ y : Fin 2 → Bool, negPLogP ((W.joint P).pmf (x, y)) =
        negPLogP (P.pmf x) + P.pmf x * ∑ y, negPLogP ((dmcRow W x).pmf y) := fun x => by
      have ht : ∀ y, negPLogP ((W.joint P).pmf (x, y)) =
          (dmcRow W x).pmf y * negPLogP (P.pmf x) + P.pmf x * negPLogP ((dmcRow W x).pmf y) := fun y =>
        negPLogP_mul_eq (P.nonneg x) (W.nonneg x y)
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, (dmcRow W x).sum_one, one_mul, ← Finset.mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib]; ring
  have hfst : (W.joint P).fst = P := by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, W.sum_one, mul_one]
  unfold fixedLenMI DMC.mutualInfo mutualInfo
  change _ ≤ shannonEntropy (W.joint P).fst + shannonEntropy (W.joint P).snd - shannonEntropy (W.joint P)
  rw [hfst, hHY]
  linarith

/-- Binomial tail bound `Pr(K ≥ 3) ≤ t^3 / 6` for `K ~ Bin(n, t/n)`, `n ≥ 2`, `t ≥ 0`. -/
lemma binom_tail_ge3_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ n) :
    ∑ k : Fin (n + 1), (if 3 ≤ k.1 then (binomDist n (t / (n : ℝ)) (div_nonneg ht0 (Nat.cast_nonneg n))
      ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr ht1)).pmf k else 0) ≤ t ^ 3 / 6 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let p : ℝ := t / (n : ℝ)
  have hp0 : 0 ≤ p := div_nonneg ht0 hn_pos.le
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr ht1
  -- For k ≥ 3, 6 ≤ k * (k - 1) * (k - 2), and ∑ k(k-1)(k-2) P_k = n(n-1)(n-2) p^3 ≤ (n p)^3 = t^3!
  have hle_sum : 6 * ∑ k : Fin (n + 1), (if 3 ≤ k.1 then (binomDist n p hp0 hp1).pmf k else 0) ≤
      ∑ k : Fin (n + 1), ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) * (binomDist n p hp0 hp1).pmf k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 3 ≤ k.1
    · rw [if_pos hk]
      have h6 : (6 : ℝ) ≤ (k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2) := by
        have hk3 : (3 : ℝ) ≤ k.1 := Nat.cast_le.mpr hk
        have h6' : (6 : ℝ) ≤ (k.1 : ℝ) * ((k.1 : ℝ) - 1) := by nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h6 ((binomDist n p hp0 hp1).nonneg k)
    · rw [if_neg hk, mul_zero]
      have hk0 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
      rcases hk0 with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
  have hmom3 : ∑ k : Fin (n + 1), ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) *
      (binomDist n p hp0 hp1).pmf k ≤ t ^ 3 := by
    -- Exact 3rd factorial moment: if n = 2, every term is 0; if n ≥ 3, equals n(n-1)(n-2) p^3 ≤ t^3!
    by_cases hn2 : n = 2
    · subst hn2
      have h0 : ∑ k : Fin 3, ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) *
          (binomDist 2 p hp0 hp1).pmf k = 0 := by
        rw [Fin.sum_univ_three]; norm_num
      rw [h0]; positivity
    · have hn3 : 3 ≤ n := by omega
      -- Sum over k = 3..n: k(k-1)(k-2) * C(n, k) = n(n-1)(n-2) * C(n-3, k-3)
      have hfact : ∀ k : Fin (n + 1),
          ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) * (binomDist n p hp0 hp1).pmf k =
          if 3 ≤ k.1 then
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 *
              ((Nat.choose (n - 3) (k.1 - 3) : ℝ) * p ^ (k.1 - 3) * (1 - p) ^ ((n - 3) - (k.1 - 3)))
          else 0 := fun k => by
        by_cases hk : 3 ≤ k.1
        · rw [if_pos hk, binomDist_pmf]
          have hbin : k.1 * (k.1 - 1) * (k.1 - 2) * Nat.choose n k.1 =
              n * (n - 1) * (n - 2) * Nat.choose (n - 3) (k.1 - 3) := by
            have h1 := Nat.choose_mul_succ_eq (n - 1) (k.1 - 1)
            have h2 : n * Nat.choose (n - 1) (k.1 - 1) = k.1 * Nat.choose n k.1 := by
              have := Nat.add_one_mul_choose_eq (n - 1) (k.1 - 1)
              have hn1 : n - 1 + 1 = n := by omega
              have hk1 : k.1 - 1 + 1 = k.1 := by omega
              rw [hn1, hk1] at this; linarith
            have h3 : (n - 1) * Nat.choose (n - 2) (k.1 - 2) = (k.1 - 1) * Nat.choose (n - 1) (k.1 - 1) := by
              have := Nat.add_one_mul_choose_eq (n - 2) (k.1 - 2)
              have hn1 : n - 2 + 1 = n - 1 := by omega
              have hk1 : k.1 - 2 + 1 = k.1 - 1 := by omega
              rw [hn1, hk1] at this; linarith
            have h4 : (n - 2) * Nat.choose (n - 3) (k.1 - 3) = (k.1 - 2) * Nat.choose (n - 2) (k.1 - 2) := by
              have := Nat.add_one_mul_choose_eq (n - 3) (k.1 - 3)
              have hn1 : n - 3 + 1 = n - 2 := by omega
              have hk1 : k.1 - 3 + 1 = k.1 - 2 := by omega
              rw [hn1, hk1] at this; linarith
            calc k.1 * (k.1 - 1) * (k.1 - 2) * Nat.choose n k.1
                = (k.1 - 1) * (k.1 - 2) * (k.1 * Nat.choose n k.1) := by ring
              _ = (k.1 - 1) * (k.1 - 2) * (n * Nat.choose (n - 1) (k.1 - 1)) := by rw [← h2]
              _ = n * (k.1 - 2) * ((k.1 - 1) * Nat.choose (n - 1) (k.1 - 1)) := by ring
              _ = n * (k.1 - 2) * ((n - 1) * Nat.choose (n - 2) (k.1 - 2)) := by rw [← h3]
              _ = n * (n - 1) * ((k.1 - 2) * Nat.choose (n - 2) (k.1 - 2)) := by ring
              _ = n * (n - 1) * ((n - 2) * Nat.choose (n - 3) (k.1 - 3)) := by rw [← h4]
              _ = n * (n - 1) * (n - 2) * Nat.choose (n - 3) (k.1 - 3) := by ring
          have hbinR : ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) * (Nat.choose n k.1 : ℝ) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (Nat.choose (n - 3) (k.1 - 3) : ℝ) := by
            have hc : ((k.1 * (k.1 - 1) * (k.1 - 2) * Nat.choose n k.1 : ℕ) : ℝ) =
                ((n * (n - 1) * (n - 2) * Nat.choose (n - 3) (k.1 - 3) : ℕ) : ℝ) := by exact_mod_cast hbin
            simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k.1), Nat.cast_sub (by omega : 2 ≤ k.1),
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one, Nat.cast_ofNat] at hc
            exact hc
          have hpow : p ^ k.1 = p ^ 3 * p ^ (k.1 - 3) := by
            rw [← pow_add, show 3 + (k.1 - 3) = k.1 by omega]
          have hexp : n - k.1 = (n - 3) - (k.1 - 3) := by omega
          rw [hexp, hpow]
          calc ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) *
                ((Nat.choose n k.1 : ℝ) * (p ^ 3 * p ^ (k.1 - 3)) * (1 - p) ^ ((n - 3) - (k.1 - 3)))
              = (((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) * (Nat.choose n k.1 : ℝ)) *
                  p ^ 3 * p ^ (k.1 - 3) * (1 - p) ^ ((n - 3) - (k.1 - 3)) := by ring
            _ = ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (Nat.choose (n - 3) (k.1 - 3) : ℝ)) *
                  p ^ 3 * p ^ (k.1 - 3) * (1 - p) ^ ((n - 3) - (k.1 - 3)) := by rw [hbinR]
            _ = _ := by ring
        · rw [if_neg hk]
          have hk0 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
          rcases hk0 with h0 | h1 | h2
          · simp [h0]
          · simp [h1]
          · simp [h2]
      simp_rw [hfact]
      have hsum_eq :
          ∑ k : Fin (n + 1), (if 3 ≤ k.1 then
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 *
              ((Nat.choose (n - 3) (k.1 - 3) : ℝ) * p ^ (k.1 - 3) * (1 - p) ^ ((n - 3) - (k.1 - 3)))
          else 0) =
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 *
            ∑ j : Fin (n - 3 + 1), (binomDist (n - 3) p hp0 hp1).pmf j := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        symm
        refine Finset.sum_nbij'
          (fun j : Fin (n - 3 + 1) => (⟨j.1 + 3, by omega⟩ : Fin (n + 1)))
          (fun k : Fin (n + 1) => if h : 3 ≤ k.1 then (⟨k.1 - 3, by omega⟩ : Fin (n - 3 + 1)) else ⟨0, by omega⟩)
          (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun _ _ => Finset.mem_univ _)
          (fun j _ => by simp)
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [dif_pos hk]; exact Fin.ext (by dsimp; omega))
          (fun j _ => by rw [binomDist_pmf]; simp)
      rw [hsum_eq, (binomDist (n - 3) p hp0 hp1).sum_one, mul_one]
      have hnp : (n : ℝ) * p = t := mul_div_cancel₀ t hn_pos.ne'
      have hle : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
        have hn3R : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
        nlinarith
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3
          ≤ (n : ℝ) ^ 3 * p ^ 3 := mul_le_mul_of_nonneg_right hle (pow_nonneg hp0 3)
        _ = ((n : ℝ) * p) ^ 3 := by ring
        _ = t ^ 3 := by rw [hnp]
  linarith

set_option maxHeartbeats 400000 in
/-- **Theorem 7, Part 2 (Lower Bound):** For all `n ≥ 2` and `t ∈ (0, 1/2]`,
`c_small * t^2 * 2^{-a_n / t} ≤ J n (t / n) - B_const n (t / n)`
where `c_small = 2^{-37/4}`. -/
theorem thm_small_survival_lower {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    c_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) ≤
      J n (t / (n : ℝ)) - B_const n (t / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2R : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let p : ℝ := t / (n : ℝ)
  have hp0 : 0 < p := div_pos ht0 hn_pos
  have hp_le_half : p ≤ 1 / 4 := by
    dsimp only [p]; rw [div_le_iff₀ hn_pos]; linarith
  have hp1 : p ≤ 1 := by linarith
  let q : ℝ := ((n / 2 : ℕ) : ℝ) / (n : ℝ)
  let g : ℝ := 2 * (n : ℝ) * q * (1 - q) / ((n : ℝ) - 1)
  -- Basic bounds on q, q(1-q), g, and a_n = h_2(q) / (q(1-q))
  have hq_lo : (1 / 3 : ℝ) ≤ q := by
    dsimp only [q]; rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have hnat : n ≤ 3 * (n / 2) := by omega
    have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hq_hi : q ≤ 1 / 2 := by
    dsimp only [q]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hnat : 2 * (n / 2) ≤ n := by omega
    have : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnat
    linarith
  have hq_prod_lo : (2 / 9 : ℝ) ≤ q * (1 - q) := by nlinarith
  have hg_lo : (4 / 9 : ℝ) ≤ g := by
    dsimp only [g]
    rw [le_div_iff₀ hnm1_pos]
    nlinarith
  have hg_pos : 0 < g := by linarith
  have han_eq : balanceConst n hn = binaryEntropy q / (q * (1 - q)) := by
    rcases Nat.even_or_odd n with he | ho
    · rw [thm_small_survival_an.2.1 n hn he]
      have hqhalf : q = 1 / 2 := by
        obtain ⟨m, rfl⟩ := he
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [q]; have : (m + m) / 2 = m := by omega
        rw [this]; push_cast; field_simp [hm0]; ring
      rw [hqhalf]
      have hh : binaryEntropy (1 / 2 : ℝ) = 1 := by
        unfold binaryEntropy negPLogP log2
        norm_num
        rw [one_div, Real.log_inv]; field_simp [(Real.log_pos one_lt_two).ne']; ring
      rw [hh]; norm_num
    · have hn3 : 3 ≤ n := by obtain ⟨m, rfl⟩ := ho; omega
      rw [(thm_small_survival_an.2.2 n hn3 ho).1]
      have hq_odd : q = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
        obtain ⟨m, rfl⟩ := ho
        dsimp only [q]; have : (2 * m + 1) / 2 = m := by omega
        rw [this]; push_cast; field_simp [hn_pos.ne']; ring
      have hq_prod : q * (1 - q) = ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2) := by
        rw [hq_odd]; field_simp [hn_pos.ne']; ring
      rw [hq_prod, hq_odd]
      have hn2m1 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hn_pos.ne', hn2m1]
  have han_lo : 4 ≤ balanceConst n hn := balanceConst_ge_four hn
  -- Binomial probabilities P_1, P_2 and tail Pr(K ≥ 3)
  let B := binomDist n p hp0.le hp1
  have h1mp_pow : (1 - t : ℝ) ≤ (1 - p) ^ (n - 2) := by
    have h1 : 1 + ((n - 2 : ℕ) : ℝ) * (-p) ≤ (1 + (-p)) ^ (n - 2) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) (n - 2)
    have hmul : ((n - 2 : ℕ) : ℝ) * p ≤ t := by
      have : ((n - 2 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 2)
      calc ((n - 2 : ℕ) : ℝ) * p ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_right this hp0.le
        _ = t := mul_div_cancel₀ t hn_pos.ne'
    have h1' : 1 - ((n - 2 : ℕ) : ℝ) * p ≤ (1 - p) ^ (n - 2) := by simpa [sub_eq_add_neg] using h1
    linarith
  have h1mp_half : (1 / 2 : ℝ) ≤ (1 - p) ^ (n - 2) := by linarith
  have hP1 : B.pmf ⟨1, by omega⟩ = t * (1 - p) ^ (n - 1) := by
    dsimp only [B]; rw [binomDist_pmf]
    simp only [Nat.choose_one_right, pow_one]
    rw [mul_div_cancel₀ t hn_pos.ne']
  have hP2 : B.pmf ⟨2, by omega⟩ = ((n : ℝ) - 1) / (2 * (n : ℝ)) * t ^ 2 * (1 - p) ^ (n - 2) := by
    dsimp only [B]; rw [binomDist_pmf]
    rw [choose_two_cast hn]; dsimp only [p]; field_simp [hn_pos.ne']
  have hP2_pos : 0 < B.pmf ⟨2, by omega⟩ := by
    rw [hP2]
    have h1 : 0 < ((n : ℝ) - 1) / (2 * (n : ℝ)) := div_pos hnm1_pos (by positivity)
    have h2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have h3 : 0 < (1 - p) ^ (n - 2) := by linarith
    positivity
  have hP2_lo : t ^ 2 / 8 ≤ B.pmf ⟨2, by omega⟩ := by
    rw [hP2]
    have hrat : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc t ^ 2 / 8 = (1 / 4 : ℝ) * t ^ 2 * (1 / 2) := by ring
      _ ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) * t ^ 2 * (1 - p) ^ (n - 2) := by gcongr
  have hP2g : B.pmf ⟨2, by omega⟩ * g = t ^ 2 * (q * (1 - q)) * (1 - p) ^ (n - 2) := by
    rw [hP2]; dsimp only [g]; field_simp [hn_pos.ne', hnm1_pos.ne']
  have hP2g_pos : 0 < B.pmf ⟨2, by omega⟩ * g := mul_pos hP2_pos hg_pos
  have hP2g_lo : t ^ 2 / 9 ≤ B.pmf ⟨2, by omega⟩ * g := by
    rw [hP2g]
    calc t ^ 2 / 9 = t ^ 2 * (2 / 9 : ℝ) * (1 / 2) := by ring
      _ ≤ t ^ 2 * (q * (1 - q)) * (1 - p) ^ (n - 2) := by gcongr
  -- Exact ratio P_1 h_2(q) / (P_2 g) = (1 - p) a_n / t
  have hratio : B.pmf ⟨1, by omega⟩ * binaryEntropy q / (B.pmf ⟨2, by omega⟩ * g) =
      (1 - p) * balanceConst n hn / t := by
    rw [hP1, hP2g, han_eq]
    have hexp : (1 - p) ^ (n - 1) = (1 - p) * (1 - p) ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    rw [hexp]
    have h1mp_ne : (1 - p) ^ (n - 2) ≠ 0 := by linarith
    have hqp_ne : q * (1 - q) ≠ 0 := by linarith
    field_simp [ht0.ne', h1mp_ne, hqp_ne]
  -- Define tail P_{≥3} and parameter v
  let Ptail : ℝ := ∑ k : Fin (n + 1), if 3 ≤ k.1 then B.pmf k else 0
  have hPtail_nonneg : 0 ≤ Ptail := Finset.sum_nonneg fun k _ => by split_ifs; exact B.nonneg k; exact le_rfl
  have hPtail_le : Ptail ≤ t ^ 3 / 6 := binom_tail_ge3_le hn ht0.le (by linarith)
  let v : ℝ := (B.pmf ⟨1, by omega⟩ * binaryEntropy q + 2 * B.pmf ⟨2, by omega⟩ + Ptail) /
      (B.pmf ⟨2, by omega⟩ * g)
  have hv_lo : 6 ≤ v := by
    have h1 : (1 - p) * balanceConst n hn / t ≤ v := by
      rw [← hratio]
      exact div_le_div_of_nonneg_right (by linarith [hP2_pos, hPtail_nonneg]) hP2g_pos.le
    have h2 : (6 : ℝ) ≤ (1 - p) * balanceConst n hn / t := by
      rw [le_div_iff₀ ht0]
      nlinarith
    linarith
  have hv_hi : v ≤ balanceConst n hn / t + 21 / 4 := by
    have hsplit : v = B.pmf ⟨1, by omega⟩ * binaryEntropy q / (B.pmf ⟨2, by omega⟩ * g) +
        2 / g + Ptail / (B.pmf ⟨2, by omega⟩ * g) := by
      dsimp only [v]; field_simp [hP2_pos.ne', hg_pos.ne']
    rw [hsplit, hratio]
    have ht1_le : (1 - p) * balanceConst n hn / t ≤ balanceConst n hn / t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      nlinarith
    have ht2_le : 2 / g ≤ 9 / 2 := by
      rw [div_le_div_iff₀ hg_pos (by norm_num)]; linarith
    have ht3_le : Ptail / (B.pmf ⟨2, by omega⟩ * g) ≤ 3 / 4 := by
      rw [div_le_iff₀ hP2g_pos]
      calc Ptail ≤ t ^ 3 / 6 := hPtail_le
        _ = (3 / 2 * t) * (t ^ 2 / 9) := by ring
        _ ≤ (3 / 4) * (t ^ 2 / 9) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (3 / 4) * (B.pmf ⟨2, by omega⟩ * g) := mul_le_mul_of_nonneg_left hP2g_lo (by norm_num)
    linarith
  -- Choose u = 2^{-v - 1} and α = u / g ∈ (0, 1)
  let u : ℝ := (2 : ℝ) ^ (-v - 1)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu_le : u ≤ (2 : ℝ) ^ (-7 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hu_lt_g : u < g := by
    have h27 : (2 : ℝ) ^ (-7 : ℝ) = 1 / 128 := by
      rw [show (-7 : ℝ) = ((-7 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; norm_num
    rw [h27] at hu_le
    linarith [hu_le, hg_lo]
  let α : ℝ := u / g
  have hα0 : 0 ≤ α := (div_pos hu_pos hg_pos).le
  have hα1 : α ≤ 1 := (div_le_one hg_pos).mpr hu_lt_g.le
  have hαg : α * g = u := div_mul_cancel₀ u hg_pos.ne'
  -- Evaluate deletionChannelMI on balTestDist n hn α hα0 hα1
  let P := balTestDist n hn α hα0 hα1
  have hJ_ge : deletionChannelMI (1 - p) n P ≤ J n p := deletionChannelMI_le_J hp0.le hp1 n P
  have hMI_decomp : deletionChannelMI (1 - p) n P =
      ∑ k : Fin (n + 1), B.pmf k * fixedLenMI P k.1 (Nat.le_of_lt_succ k.2) := by
    exact deletionChannelMI_eq_sum_fixedLenMI hp0.le hp1 P
  have hB_eq : B_const n p = ∑ k : Fin (n + 1), if 1 ≤ k.1 then B.pmf k else 0 := by
    have hsum1 := B.sum_one
    rw [Fin.sum_univ_succ] at hsum1
    have h0 : B.pmf 0 = (1 - p) ^ n := by dsimp only [B]; rw [binomDist_pmf]; simp
    have hrest : (∑ k : Fin (n + 1), if 1 ≤ k.1 then B.pmf k else 0) =
        ∑ k : Fin n, B.pmf k.succ := by
      rw [Fin.sum_univ_succ]; simp
    rw [hrest]; unfold B_const; linarith
  -- Lower bound each term k = 0, 1, 2, ≥ 3
  have hdiff_ge : B.pmf ⟨2, by omega⟩ * (binaryEntropy u - v * u) ≤
      deletionChannelMI (1 - p) n P - B_const n p := by
    rw [hMI_decomp, hB_eq, ← Finset.sum_sub_distrib]
    have hterm_ge : ∀ k : Fin (n + 1),
        (if k.1 = 1 then -B.pmf k * (α * binaryEntropy q)
         else if k.1 = 2 then B.pmf k * (binaryEntropy u - 2 * α)
         else if 3 ≤ k.1 then -B.pmf k * α
         else 0) ≤
        B.pmf k * fixedLenMI P k.1 (Nat.le_of_lt_succ k.2) - (if 1 ≤ k.1 then B.pmf k else 0) := fun k => by
      by_cases hk0 : k.1 = 0
      · have h0 : fixedLenMI P k.1 (Nat.le_of_lt_succ k.2) = 0 := by
          have haux : ∀ (j : ℕ) (hj : j ≤ n), j = 0 → fixedLenMI P j hj = 0 := by
            rintro _ _ rfl; exact fixedLenMI_zero P
          exact haux k.1 (Nat.le_of_lt_succ k.2) hk0
        rw [h0]; simp [hk0]
      · by_cases hk1 : k.1 = 1
        · have h1 : fixedLenMI P k.1 (Nat.le_of_lt_succ k.2) = 1 - α * binaryEntropy q := by
            have haux : ∀ (j : ℕ) (hj : j ≤ n), j = 1 → fixedLenMI P j hj = 1 - α * binaryEntropy q := by
              rintro _ _ rfl; exact fixedLenMI_balTestDist_one hn hα0 hα1
            exact haux k.1 (Nat.le_of_lt_succ k.2) hk1
          rw [h1]; simp only [hk1, ↓reduceIte, show (1 : ℕ) ≤ 1 by decide]; ring_nf; exact le_rfl
        · by_cases hk2 : k.1 = 2
          · have h2 : 1 + binaryEntropy u - 2 * α ≤ fixedLenMI P k.1 (Nat.le_of_lt_succ k.2) := by
              have haux : ∀ (j : ℕ) (hj : j ≤ n), j = 2 → 1 + binaryEntropy u - 2 * α ≤ fixedLenMI P j hj := by
                rintro _ _ rfl
                have h20 := fixedLenMI_balTestDist_two hn hα0 hα1
                dsimp only at h20; rwa [hαg] at h20
              exact haux k.1 (Nat.le_of_lt_succ k.2) hk2
            have h2' := mul_le_mul_of_nonneg_left h2 (B.nonneg k)
            simp only [hk2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (1 : ℕ) ≤ 2 by decide] at h2' ⊢
            linarith
          · have hk3 : 3 ≤ k.1 := by omega
            have h3 := fixedLenMI_balTestDist_ge hn (by omega : 1 ≤ k.1) (Nat.le_of_lt_succ k.2) hα0 hα1
            have h3' := mul_le_mul_of_nonneg_left h3 (B.nonneg k)
            simp only [show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega, hk3, show 1 ≤ k.1 by omega, ↓reduceIte]
            linarith
    have hsum_ge := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hterm_ge k)
    have hlhs_eq :
        ∑ k : Fin (n + 1),
          (if k.1 = 1 then -B.pmf k * (α * binaryEntropy q)
           else if k.1 = 2 then B.pmf k * (binaryEntropy u - 2 * α)
           else if 3 ≤ k.1 then -B.pmf k * α
           else 0) =
        B.pmf ⟨2, by omega⟩ * (binaryEntropy u - v * u) := by
      have hsplit_sum : ∀ k : Fin (n + 1),
          (if k.1 = 1 then -B.pmf k * (α * binaryEntropy q)
           else if k.1 = 2 then B.pmf k * (binaryEntropy u - 2 * α)
           else if 3 ≤ k.1 then -B.pmf k * α
           else 0) =
          (if k = ⟨1, by omega⟩ then -B.pmf ⟨1, by omega⟩ * (α * binaryEntropy q) else 0) +
          (if k = ⟨2, by omega⟩ then B.pmf ⟨2, by omega⟩ * (binaryEntropy u - 2 * α) else 0) +
          (-α * (if 3 ≤ k.1 then B.pmf k else 0)) := fun k => by
        by_cases hk1 : k = ⟨1, by omega⟩
        · subst hk1; simp
        · by_cases hk2 : k = ⟨2, by omega⟩
          · subst hk2; simp
          · have hk1' : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
            have hk2' : k.1 ≠ 2 := fun h => hk2 (Fin.ext h)
            by_cases hk3 : 3 ≤ k.1
            · simp [hk1, hk2, hk1', hk2', hk3]; ring
            · simp [hk1, hk2, hk1', hk2', hk3]
      simp_rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
      change -B.pmf ⟨1, by omega⟩ * (α * binaryEntropy q) +
          B.pmf ⟨2, by omega⟩ * (binaryEntropy u - 2 * α) + -α * Ptail =
        B.pmf ⟨2, by omega⟩ * (binaryEntropy u - v * u)
      have hv_mul : B.pmf ⟨2, by omega⟩ * (v * u) =
          α * (B.pmf ⟨1, by omega⟩ * binaryEntropy q + 2 * B.pmf ⟨2, by omega⟩ + Ptail) := by
        have h1 : B.pmf ⟨2, by omega⟩ * (v * u) = (B.pmf ⟨2, by omega⟩ * g) * v * (u / g) := by
          field_simp [hg_pos.ne']
        rw [h1]; dsimp only [v, α]
        rw [mul_div_cancel₀ _ hP2g_pos.ne']; ring
      linarith
    linarith
  -- Finally, h_2(u) - v * u ≥ u * log2(1/u) - v * u = u, and P_2 * u ≥ 2^{-37/4} * t^2 * 2^{-a_n / t}!
  have hh2_ge : u ≤ binaryEntropy u - v * u := by
    have hu1 : u < 1 := by
      have h27 : (2 : ℝ) ^ (-7 : ℝ) = 1 / 128 := by
        rw [show (-7 : ℝ) = ((-7 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; norm_num
      have hu_le' : u ≤ 1 / 128 := by rwa [h27] at hu_le
      linarith
    have hlog_u : log2 (1 / u) = v + 1 := by
      dsimp only [u, log2]
      rw [one_div, Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp [(Real.log_pos one_lt_two).ne']; ring
    have hterm2 : 0 ≤ -(1 - u) * log2 (1 - u) := by
      have h1mu_pos : 0 < 1 - u := by linarith
      have hlog_nonpos : log2 (1 - u) ≤ 0 := by
        unfold log2
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h1mu_pos.le (by linarith)) (Real.log_pos one_lt_two).le
      rw [show -(1 - u) * log2 (1 - u) = (1 - u) * (-log2 (1 - u)) by ring]
      exact mul_nonneg h1mu_pos.le (neg_nonneg.mpr hlog_nonpos)
    have hterm1 : -u * log2 u = u * (v + 1) := by
      rw [← hlog_u]; unfold log2; rw [one_div, Real.log_inv]; ring
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hu_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - u))]
    linarith
  have hu_lb : (2 : ℝ) ^ (-(25 : ℝ) / 4) * (2 : ℝ) ^ (-balanceConst n hn / t) ≤ u := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp only [u]
    have hnd : -balanceConst n hn / t = -(balanceConst n hn / t) := neg_div _ _
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hv_hi, hnd])
  have hfinal : c_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) ≤ B.pmf ⟨2, by omega⟩ * u := by
    have hc_eq : c_small = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(25 : ℝ) / 4) := by
      unfold c_small
      have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; norm_num
      rw [h8, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    rw [hc_eq]
    calc (1 / 8 : ℝ) * (2 : ℝ) ^ (-(25 : ℝ) / 4) * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t)
        = (t ^ 2 / 8) * ((2 : ℝ) ^ (-(25 : ℝ) / 4) * (2 : ℝ) ^ (-balanceConst n hn / t)) := by ring
      _ ≤ B.pmf ⟨2, by omega⟩ * u := mul_le_mul hP2_lo hu_lb (by positivity) hP2_pos.le
  calc c_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t)
      ≤ B.pmf ⟨2, by omega⟩ * u := hfinal
    _ ≤ B.pmf ⟨2, by omega⟩ * (binaryEntropy u - v * u) := mul_le_mul_of_nonneg_left hh2_ge hP2_pos.le
    _ ≤ deletionChannelMI (1 - p) n P - B_const n p := hdiff_ge
    _ ≤ J n p - B_const n p := by linarith

/-! ### Part 4: Fixed-block second-derivative limit `lim_{p ↓ 0} J_n''(p) = -n(n - 1)` (Appendix C) -/

/-- The set of nonconstant words in `Word n` with first bit `true` (one representative per
nonconstant complement pair `{x, bitNeg x}`). -/
def nonconstHalf (n : ℕ) (hn : 2 ≤ n) : Finset (Word n) :=
  Finset.univ.filter (fun x : Word n => x ⟨0, by omega⟩ = true ∧ x ≠ oneWord n)

/-- Open simplex condition for complement-invariant nonconstant pair weights `z : Fin M → ℝ`. -/
def inOpenSimplex {M : ℕ} (z : Fin M → ℝ) : Prop :=
  (∀ i : Fin M, 0 < z i) ∧ (∑ i : Fin M, z i) < 1

/-- Construct a complement-invariant `ProbDist (Word n)` from open-simplex pair weights `z`. -/
noncomputable def symDistOfZ {n : ℕ} (hn : 2 ≤ n)
    (e : Fin (nonconstHalf n hn).card ≃ {x : Word n // x ∈ nonconstHalf n hn})
    (z : Fin (nonconstHalf n hn).card → ℝ) (hz : inOpenSimplex z) : ProbDist (Word n) where
  pmf x :=
    if x = zeroWord n ∨ x = oneWord n then (1 - ∑ i, z i) / 2
    else if h1 : x ∈ nonconstHalf n hn then z (e.symm ⟨x, h1⟩) / 2
    else if h2 : bitNeg x ∈ nonconstHalf n hn then z (e.symm ⟨bitNeg x, h2⟩) / 2
    else 0
  nonneg x := by
    split_ifs with h0 h1 h2
    · linarith [hz.2]
    · exact div_nonneg (hz.1 _).le (by norm_num)
    · exact div_nonneg (hz.1 _).le (by norm_num)
    · exact le_rfl
  sum_one := by
    classical
    have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
    have hdisj : ∀ x : Word n,
        (x = zeroWord n ∨ x = oneWord n) ∨
        x ∈ nonconstHalf n hn ∨
        bitNeg x ∈ nonconstHalf n hn := fun x => by
      by_cases h0 : x = zeroWord n
      · left; left; exact h0
      · by_cases h1 : x = oneWord n
        · left; right; exact h1
        · cases hx0 : x ⟨0, by omega⟩
          · right; right
            simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [bitNeg, hx0], ?_⟩
            intro heq; apply h0; funext i
            have := congr_fun heq i; simp [bitNeg, oneWord] at this; exact this
          · right; left
            simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx0, h1⟩
    -- Partition Word n into {0^n, 1^n}, nonconstHalf, and bitNeg '' nonconstHalf
    let S0 : Finset (Word n) := {zeroWord n, oneWord n}
    let S1 : Finset (Word n) := nonconstHalf n hn
    let S2 : Finset (Word n) := (nonconstHalf n hn).image bitNeg
    have hS01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
      simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
      rcases hx0 with rfl | rfl
      · simp [zeroWord] at hx1
      · exact hx1.2 rfl
    have hS02 : Disjoint S0 S2 := by
      rw [Finset.disjoint_left]; intro x hx0 hx2
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
      simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hx2
      rcases hx0 with h | h
      · apply hy1; funext i; have := congr_fun h i; simp [bitNeg, zeroWord] at this; exact this
      · have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hy0] at this
    have hS12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
      simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      obtain ⟨y, ⟨hy0, _⟩, rfl⟩ := hx2
      simp [bitNeg, hy0] at hx1
    have huniv : (Finset.univ : Finset (Word n)) = S0 ∪ (S1 ∪ S2) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases hdisj x with h | h | h
      · left; simp only [S0, Finset.mem_insert, Finset.mem_singleton]; exact h
      · right; left; exact h
      · right; right; simp only [S2, Finset.mem_image]
        exact ⟨bitNeg x, h, bitNeg_involutive x⟩
    rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS01, hS02⟩), Finset.sum_union hS12]
    have hsum0 : ∑ x ∈ S0, (if x = zeroWord n ∨ x = oneWord n then (1 - ∑ i, z i) / 2
        else if h1 : x ∈ nonconstHalf n hn then z (e.symm ⟨x, h1⟩) / 2
        else if h2 : bitNeg x ∈ nonconstHalf n hn then z (e.symm ⟨bitNeg x, h2⟩) / 2
        else 0) = 1 - ∑ i, z i := by
      rw [Finset.sum_pair h01]; simp
    have hsum1 : ∑ x ∈ S1, (if x = zeroWord n ∨ x = oneWord n then (1 - ∑ i, z i) / 2
        else if h1 : x ∈ nonconstHalf n hn then z (e.symm ⟨x, h1⟩) / 2
        else if h2 : bitNeg x ∈ nonconstHalf n hn then z (e.symm ⟨bitNeg x, h2⟩) / 2
        else 0) = (∑ i, z i) / 2 := by
      rw [Finset.sum_div]
      refine (Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by have := e.symm.injective h; exact congr_arg Subtype.val this)
        (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
        (fun x hx => ?_))
      have hnot0 : ¬(x = zeroWord n ∨ x = oneWord n) := fun h =>
        Finset.disjoint_left.mp hS01 (by simp [S0, h]) hx
      rw [if_neg hnot0, dif_pos hx]
    have hsum2 : ∑ x ∈ S2, (if x = zeroWord n ∨ x = oneWord n then (1 - ∑ i, z i) / 2
        else if h1 : x ∈ nonconstHalf n hn then z (e.symm ⟨x, h1⟩) / 2
        else if h2 : bitNeg x ∈ nonconstHalf n hn then z (e.symm ⟨bitNeg x, h2⟩) / 2
        else 0) = (∑ i, z i) / 2 := by
      rw [Finset.sum_image (fun a _ b _ h => bitNeg_involutive.injective h), Finset.sum_div]
      refine (Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by have := e.symm.injective h; exact congr_arg Subtype.val this)
        (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
        (fun x hx => ?_))
      have hmem2 : bitNeg x ∈ S2 := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hnot0 : ¬(bitNeg x = zeroWord n ∨ bitNeg x = oneWord n) := fun h =>
        Finset.disjoint_left.mp hS02 (by simp [S0, h]) hmem2
      have hnot1 : bitNeg x ∉ nonconstHalf n hn := fun h =>
        Finset.disjoint_left.mp hS12 h hmem2
      have hmem1 : bitNeg (bitNeg x) ∈ nonconstHalf n hn := by rw [bitNeg_involutive]; exact hx
      rw [if_neg hnot0, dif_neg hnot1, dif_pos hmem1]
      have hsub : (⟨bitNeg (bitNeg x), hmem1⟩ : {w : Word n // w ∈ nonconstHalf n hn}) = ⟨x, hx⟩ :=
        Subtype.ext (bitNeg_involutive x)
      rw [hsub]
    rw [hsum0, hsum1, hsum2]; ring

/-- Exponential decay `r * p^{-k} → 0` when `r(p) ≤ e * 2^{-c / p}` as `p ↓ 0`. -/
lemma exp_suppression_mul_pow_tendsto_zero {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun p : ℝ => Real.exp 1 * (2 : ℝ) ^ (-c / p) / p ^ k) (𝓝[>] 0) (𝓝 0) := by
  -- Use x = (c * log 2) / p → +∞, so 2^{-c/p} / p^k = (c log 2)^{-k} * x^k * exp(-x) → 0!
  have hcl : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos one_lt_two)
  have hinv : Tendsto (fun p : ℝ => (c * Real.log 2) / p) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hcl tendsto_inv_nhdsGT_zero
  have hexp_lim : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp := (hexp_lim.comp hinv).const_mul (Real.exp 1 / (c * Real.log 2) ^ k)
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harg : Real.log 2 * (-c / p) = -((c * Real.log 2) / p) := by ring
  rw [harg, div_pow]
  field_simp [hp.ne', hcl.ne']

/-- Second derivative of `p ↦ B_const n p = 1 - (1 - p)^n` at `p = 0` is `-n(n - 1)`,
and `∑_{k=1}^n P_k''(p) → -n(n - 1)` as `p ↓ 0`. -/
lemma binom_second_deriv_at_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : Fin (n + 1),
      HasDerivAt (fun p : ℝ => deriv (fun q : ℝ => (Nat.choose n k.1 : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1)) p)
        (if k.1 = 0 then (n : ℝ) * ((n : ℝ) - 1)
         else if k.1 = 1 then -2 * (n : ℝ) * ((n : ℝ) - 1)
         else if k.1 = 2 then (n : ℝ) * ((n : ℝ) - 1)
         else 0) 0 := by
  intro k
  -- Compute exact 1st and 2nd derivatives of f_k(q) = C(n,k) * q^k * (1 - q)^(n - k)
  have hd1 : ∀ q : ℝ,
      HasDerivAt (fun r : ℝ => (Nat.choose n k.1 : ℝ) * r ^ k.1 * (1 - r) ^ (n - k.1))
        ((Nat.choose n k.1 : ℝ) * ((k.1 : ℝ) * q ^ (k.1 - 1) * (1 - q) ^ (n - k.1) -
          ((n - k.1 : ℕ) : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1 - 1))) q := fun q => by
    have h1 : HasDerivAt (fun r : ℝ => r ^ k.1) ((k.1 : ℝ) * q ^ (k.1 - 1)) q := by
      simpa using hasDerivAt_pow k.1 q
    have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1))
        (-(((n - k.1 : ℕ) : ℝ) * (1 - q) ^ (n - k.1 - 1))) q := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) q := by
        exact ((hasDerivAt_id q).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (n - k.1) (1 - q)).comp q ha).congr_deriv (by ring)
    have hprod := (h1.const_mul (Nat.choose n k.1 : ℝ)).mul h2
    exact hprod.congr_deriv (by ring)
  have hderiv_eq : (fun p : ℝ => deriv (fun q : ℝ => (Nat.choose n k.1 : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1)) p) =
      fun p : ℝ => (Nat.choose n k.1 : ℝ) * ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) -
        ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)) :=
    funext fun p => (hd1 p).deriv
  rw [hderiv_eq]
  have hd2_a : HasDerivAt (fun p : ℝ => (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1))
      ((k.1 : ℝ) * (((k.1 - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k.1 - 1 - 1) * (1 - 0) ^ (n - k.1) -
        ((n - k.1 : ℕ) : ℝ) * (0 : ℝ) ^ (k.1 - 1) * (1 - 0) ^ (n - k.1 - 1))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r ^ (k.1 - 1)) (((k.1 - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k.1 - 1 - 1)) 0 := by
      simpa using hasDerivAt_pow (k.1 - 1) (0 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1))
        (-(((n - k.1 : ℕ) : ℝ) * (1 - (0 : ℝ)) ^ (n - k.1 - 1))) 0 := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) (0 : ℝ) := by
        exact ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (n - k.1) (1 - (0 : ℝ))).comp (0 : ℝ) ha).congr_deriv (by ring)
    exact ((h1.const_mul (k.1 : ℝ)).mul h2).congr_deriv (by ring)
  have hd2_b : HasDerivAt (fun p : ℝ => ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1))
      (((n - k.1 : ℕ) : ℝ) * ((k.1 : ℝ) * (0 : ℝ) ^ (k.1 - 1) * (1 - 0) ^ (n - k.1 - 1) -
        ((n - k.1 - 1 : ℕ) : ℝ) * (0 : ℝ) ^ k.1 * (1 - 0) ^ (n - k.1 - 1 - 1))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r ^ k.1) ((k.1 : ℝ) * (0 : ℝ) ^ (k.1 - 1)) 0 := by
      simpa using hasDerivAt_pow k.1 (0 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1 - 1))
        (-(((n - k.1 - 1 : ℕ) : ℝ) * (1 - (0 : ℝ)) ^ (n - k.1 - 1 - 1))) 0 := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) (0 : ℝ) := by
        exact ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (n - k.1 - 1) (1 - (0 : ℝ))).comp (0 : ℝ) ha).congr_deriv (by ring)
    exact ((h1.const_mul ((n - k.1 : ℕ) : ℝ)).mul h2).congr_deriv (by ring)
  refine ((hd2_a.sub hd2_b).const_mul (Nat.choose n k.1 : ℝ)).congr_deriv ?_
  by_cases hk0 : k.1 = 0
  · rw [if_pos hk0, hk0]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, Nat.sub_zero,
      sub_zero, one_pow, pow_zero, mul_one, zero_sub, mul_neg, neg_neg, one_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  · rw [if_neg hk0]
    by_cases hk1 : k.1 = 1
    · rw [if_pos hk1, hk1]
      simp only [Nat.choose_one_right, Nat.cast_one, Nat.sub_self, pow_zero, sub_zero, one_pow,
        mul_one, pow_one, mul_zero, sub_zero, zero_mul, zero_sub]
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp; ring
    · rw [if_neg hk1]
      by_cases hk2 : k.1 = 2
      · rw [if_pos hk2, hk2]
        rw [choose_two_cast hn]
        simp only [Nat.cast_ofNat, show 2 - 1 = 1 by decide, show 1 - 1 = 0 by decide,
          pow_zero, pow_one, sub_zero, one_pow, mul_one, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
        ring
      · rw [if_neg hk2]
        have hk3 : 3 ≤ k.1 := by omega
        rw [zero_pow (by omega : k.1 - 1 - 1 ≠ 0), zero_pow (by omega : k.1 - 1 ≠ 0),
          zero_pow (by omega : k.1 ≠ 0)]
        ring

/-- Elementary quadratic lower bound on the KL integrand near `y > 0`:
if `|x - y| ≤ y / 2`, then `x log₂(x / y) - (x - y) / ln 2 ≥ (x - y)² / (3 y ln 2)`. -/
lemma kl_integrand_quad_lb {x y : ℝ} (hy : 0 < y) (hclose : |x - y| ≤ y / 2) :
    (x - y) ^ 2 / (3 * y * Real.log 2) ≤ x * log2 (x / y) - (x - y) / Real.log 2 := by
  have hx : 0 < x := by linarith [(abs_le.mp hclose).1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Multiply by ln 2 and substitute u = x / y ∈ [1/2, 3/2]: want u log u - (u - 1) ≥ (u - 1)^2 / 3!
  set u := x / y
  have hu_lo : 1 / 2 ≤ u := by
    dsimp [u]; rw [div_le_div_iff₀ (by norm_num) hy]; linarith [(abs_le.mp hclose).1]
  have hu_hi : u ≤ 3 / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ hy (by norm_num)]; linarith [(abs_le.mp hclose).2]
  -- f(t) = t log t - (t - 1) - (t - 1)^2 / 3 has f(1) = 0, f'(1) = 0, f''(t) = 1/t - 2/3 ≥ 0 on [1/2, 3/2]!
  let f : ℝ → ℝ := fun t => t * Real.log t - (t - 1) - (t - 1) ^ 2 / 3
  let f' : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / 3
  have hf_deriv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), HasDerivAt f (f' t) t := fun t ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
    have h2 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / 3) (2 * (t - 1) / 3) t := by
      have ha := (hasDerivAt_pow 2 (t - 1)).comp t h2
      exact (ha.div_const 3).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [f']; rw [mul_inv_cancel₀ ht0.ne']; ring)
  have hf'_deriv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), HasDerivAt f' (t⁻¹ - 2 / 3) t := fun t ht => by
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s - 1) / 3) (2 / 3) t := by
      have ha : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
      exact ((ha.const_mul 2).div_const 3).congr_deriv (by ring)
    exact h1.sub h2
  have hf'_mono : MonotoneOn f' (Set.Icc (1 / 2) (3 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hf'_deriv t ht').deriv]
        have ht0 : 0 < t := by linarith [ht'.1]
        have : 2 / 3 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; linarith [ht'.2]
        linarith)
  have hf_nn : 0 ≤ f u := by
    have hf1 : f 1 = 0 := by simp [f]
    have hf'1 : f' 1 = 0 := by simp [f']
    rcases le_total u 1 with hu1 | h1u
    · have hanti : AntitoneOn f (Set.Icc (1 / 2) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t ht => (hf_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hf_deriv t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' := interior_subset ht
            rw [(hf_deriv t ⟨ht'.1, by linarith [ht'.2]⟩).deriv, ← hf'1]
            exact hf'_mono ⟨ht'.1, by linarith [ht'.2]⟩ ⟨by norm_num, by norm_num⟩ ht'.2)
      rw [← hf1]; exact hanti ⟨hu_lo, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    · have hmono : MonotoneOn f (Set.Icc 1 (3 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht => (hf_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hf_deriv t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' := interior_subset ht
            rw [(hf_deriv t ⟨by linarith [ht'.1], ht'.2⟩).deriv, ← hf'1]
            exact hf'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht'.1], ht'.2⟩ ht'.1)
      rw [← hf1]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨h1u, hu_hi⟩ h1u
  have hscaled : 0 ≤ y * f u / Real.log 2 := div_nonneg (mul_nonneg hy.le hf_nn) hlog2.le
  have heq : y * f u / Real.log 2 =
      x * log2 (x / y) - (x - y) / Real.log 2 - (x - y) ^ 2 / (3 * y * Real.log 2) := by
    dsimp only [f, u]; unfold log2
    field_simp [hy.ne', hlog2.ne']
  linarith

open Classical in
/-- Objective `Φ(z, p) = ∑_{k=0}^n P_k(p) I_k(symDistOfZ z)` on the open complement-symmetric simplex. -/
noncomputable def symPhi {n : ℕ} (hn : 2 ≤ n)
    (e : Fin (nonconstHalf n hn).card ≃ {x : Word n // x ∈ nonconstHalf n hn})
    (z : Fin (nonconstHalf n hn).card → ℝ) (p : ℝ) : ℝ :=
  if hz : inOpenSimplex z then
    ∑ k : Fin (n + 1),
      ((Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1)) *
        fixedLenMI (symDistOfZ hn e z hz) k.1 (Nat.lt_succ_iff.mp k.2)
  else 0

private theorem isOpen_openSimplex (m : ℕ) : IsOpen {z : Fin m → ℝ | inOpenSimplex z} := by
  rw [show {z : Fin m → ℝ | inOpenSimplex z} =
      (⋂ i : Fin m, {z : Fin m → ℝ | 0 < z i}) ∩ {z | (∑ i, z i) < 1} by
    ext z
    simp [inOpenSimplex]]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter ?_
  exact isOpen_lt (continuous_sum_finset _ _ fun i _ => continuous_apply i) continuous_const

private theorem negPLogP_contDiffAt_of_pos {k : ℕ∞ω} {q : ℝ} (hq : 0 < q) :
    ContDiffAt ℝ k negPLogP q := by
  have hlog : ContDiffAt ℝ k Real.log q := Real.contDiffAt_log.mpr hq.ne'
  have h := contDiffAt_id.neg.mul (hlog.div_const (Real.log 2))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with x hx
  simp only [negPLogP, log2, if_neg (not_le.mpr (show 0 < x from hx)), id_eq]

private theorem symPhi_contDiffOn {n : ℕ} (hn : 2 ≤ n)
    (e : Fin (nonconstHalf n hn).card ≃ {x : Word n // x ∈ nonconstHalf n hn}) :
    ContDiffOn ℝ 3 (fun x : ℝ × (Fin (nonconstHalf n hn).card → ℝ) => symPhi hn e x.2 x.1)
      {x | inOpenSimplex x.2} := by
  classical
  let X := ℝ × (Fin (nonconstHalf n hn).card → ℝ)
  have hOpen : IsOpen {x : X | inOpenSimplex x.2} :=
    (isOpen_openSimplex (nonconstHalf n hn).card).preimage continuous_snd
  refine hOpen.contDiffOn_iff.mpr fun x hx => ?_
  let w : X → Word n → ℝ := fun x a =>
    if a = zeroWord n ∨ a = oneWord n then (1 - ∑ i, x.2 i) / 2
    else if ha : a ∈ nonconstHalf n hn then x.2 (e.symm ⟨a, ha⟩) / 2
    else if ha : bitNeg a ∈ nonconstHalf n hn then x.2 (e.symm ⟨bitNeg a, ha⟩) / 2
    else 0
  have hw (a : Word n) : ContDiffAt ℝ 3 (fun x => w x a) x := by
    by_cases h0 : a = zeroWord n ∨ a = oneWord n
    · simp only [w, if_pos h0]
      exact ((contDiffAt_const.sub
        (ContDiffAt.sum fun i _ => contDiffAt_pi.mp contDiffAt_snd i)).div_const 2)
    · by_cases h1 : a ∈ nonconstHalf n hn
      · simp only [w, if_neg h0, dif_pos h1]
        exact (contDiffAt_pi.mp contDiffAt_snd _).div_const 2
      · by_cases h2 : bitNeg a ∈ nonconstHalf n hn
        · simp only [w, if_neg h0, dif_neg h1, dif_pos h2]
          exact (contDiffAt_pi.mp contDiffAt_snd _).div_const 2
        · simp [w, h0, h1, h2, contDiffAt_const]
  have hwpos (a : Word n) : 0 < w x a := by
    by_cases h0 : a = zeroWord n ∨ a = oneWord n
    · rw [show w x a = (1 - ∑ i, x.2 i) / 2 by simp [w, h0]]
      linarith [hx.2]
    · by_cases h1 : a ∈ nonconstHalf n hn
      · simp only [w, if_neg h0, dif_pos h1]
        exact div_pos (hx.1 _) (by norm_num)
      · have h2 : bitNeg a ∈ nonconstHalf n hn := by
          simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
          cases hfirst : a ⟨0, by omega⟩
          · refine ⟨by simp [bitNeg, hfirst], fun ha => h0 (Or.inl ?_)⟩
            funext i
            have hi := congr_fun ha i
            simpa [bitNeg, oneWord, zeroWord] using hi
          · exact False.elim (h1 ⟨hfirst, fun ha => h0 (Or.inr ha)⟩)
        simp only [w, if_neg h0, dif_neg h1, dif_pos h2]
        exact div_pos (hx.1 _) (by norm_num)
  let W (k : Fin (n + 1)) := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
  let Q (k : Fin (n + 1)) (y : Fin k.1 → Bool) (x : X) := ∑ a, w x a * (W k).trans a y
  have hQ (k : Fin (n + 1)) (y : Fin k.1 → Bool) :
      ContDiffAt ℝ 3 (fun x => negPLogP (Q k y x)) x := by
    by_cases hzero : ∀ a, (W k).trans a y = 0
    · simpa [Q, hzero, negPLogP] using (contDiffAt_const :
        ContDiffAt ℝ 3 (fun _ : X => (0 : ℝ)) x)
    · push_neg at hzero
      obtain ⟨a, ha⟩ := hzero
      have haPos := lt_of_le_of_ne ((W k).nonneg a y) (Ne.symm ha)
      have hPos : 0 < Q k y x := by
        apply Finset.sum_pos' (fun j _ => mul_nonneg (hwpos j).le ((W k).nonneg j y))
        exact ⟨a, Finset.mem_univ _, mul_pos (hwpos a) haPos⟩
      exact (negPLogP_contDiffAt_of_pos hPos).comp x
        (ContDiffAt.sum fun a _ => (hw a).mul contDiffAt_const)
  let objective : X → ℝ := fun x => ∑ k : Fin (n + 1),
    ((Nat.choose n k.1 : ℝ) * x.1 ^ k.1 * (1 - x.1) ^ (n - k.1)) *
      ((∑ y, negPLogP (Q k y x)) - ∑ a, w x a * ∑ y, negPLogP ((W k).trans a y))
  have hobj : ContDiffAt ℝ 3 objective x := by
    apply ContDiffAt.sum
    intro k _
    refine (show ContDiffAt ℝ 3
      (fun x : X => (Nat.choose n k.1 : ℝ) * x.1 ^ k.1 * (1 - x.1) ^ (n - k.1)) x by
        fun_prop).mul ?_
    exact (ContDiffAt.sum fun y _ => hQ k y).sub
      (ContDiffAt.sum fun a _ => (hw a).mul contDiffAt_const)
  apply hobj.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hx] with q hq
  unfold symPhi
  rw [dif_pos hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (fun r : ℝ =>
    ((Nat.choose n k.1 : ℝ) * q.1 ^ k.1 * (1 - q.1) ^ (n - k.1)) * r)
  rw [fixedLenMI, mutualInfo_eq_entropy_output_sub]
  rfl

private theorem symDistOfZ_read_coordinate {n : ℕ} (hn : 2 ≤ n)
    (e : Fin (nonconstHalf n hn).card ≃ {x : Word n // x ∈ nonconstHalf n hn})
    {z : Fin (nonconstHalf n hn).card → ℝ} (hz : inOpenSimplex z)
    (i : Fin (nonconstHalf n hn).card) :
    z i = 2 * (symDistOfZ hn e z hz).pmf (e i).val := by
  have hm := (e i).property
  have hnc : ¬((e i).val = zeroWord n ∨ (e i).val = oneWord n) := by
    simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rintro (h0 | h1)
    · have hfirst : (e i).val ⟨0, by omega⟩ = false := congrFun h0 _
      have hcontra : false = true := hfirst.symm.trans hm.1
      exact (by decide : false ≠ true) hcontra
    · exact hm.2 h1
  have he : (⟨(e i).val, (e i).property⟩ : {x : Word n // x ∈ nonconstHalf n hn}) = e i :=
    Subtype.ext rfl
  simp only [symDistOfZ, if_neg hnc, dif_pos (e i).property, he, Equiv.symm_apply_apply]
  ring

set_option maxHeartbeats 800000 in
/-- The regularity and second-derivative limit of the fixed-block capacity. -/
theorem thm_small_survival_regular_hessian {n : ℕ} (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (J n) (Set.Ioo 0 1) ∧
      Tendsto (fun p : ℝ => deriv (deriv (J n)) p) (𝓝[>] 0) (𝓝 (-((n : ℝ) * ((n : ℝ) - 1)))) := by
  classical
  set M := (nonconstHalf n hn).card
  let e : Fin M ≃ {x : Word n // x ∈ nonconstHalf n hn} := (Fintype.equivFinOfCardEq (by simp [M])).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by
    dsimp [M]; rw [Finset.card_pos]
    refine ⟨balWord n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (balWord_distinct hn).2.2.2.1.symm⟩⟩
    simp [balWord]; omega
  -- Extract the unique complement-invariant full-support maximizer Pstar(p) and its open-simplex coords z*(p)
  have hex_zstar : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (z : Fin M → ℝ) (hz : inOpenSimplex z),
        deletionChannelMI (1 - p) n (symDistOfZ hn e z hz) = J n p ∧
        (∀ w : Word n, (2 : ℝ) ^ (-(n : ℝ) * p ^ (1 - (n : ℤ))) ≤ (symDistOfZ hn e z hz).pmf w) := fun p hp => by
    obtain ⟨Pstar, hPstar, _⟩ := existsUnique_maximizer_J (n := n) hp.1 hp.2
    have hfull := full_support_maximizer hp.1 hp.2 Pstar hPstar
    have hmin_w := maximizer_lower_bound (by omega : 1 ≤ n) hp.1 hp.2 Pstar hPstar
    have hsym_pmf := maximizer_complement_invariant hp.1 hp.2 Pstar hPstar
    let z : Fin M → ℝ := fun i => 2 * Pstar.pmf (e i).1
    have hz_pos : ∀ i : Fin M, 0 < z i := fun i => by dsimp [z]; linarith [hfull (e i).1]
    have hz_sum_lt1 : ∑ i : Fin M, z i < 1 := by
      -- ∑ i, 2 P*(e i) = 1 - 2 P*(0^n) < 1!
      have hpart : (∑ i : Fin M, z i) + 2 * Pstar.pmf (zeroWord n) = 1 := by
        have htot := Pstar.sum_one
        let S0 : Finset (Word n) := {zeroWord n, oneWord n}
        let S1 : Finset (Word n) := nonconstHalf n hn
        let S2 : Finset (Word n) := (nonconstHalf n hn).image bitNeg
        have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
        have hS01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          rcases hx0 with rfl | rfl
          · simp [zeroWord] at hx1
          · exact hx1.2 rfl
        have hS02 : Disjoint S0 S2 := by
          rw [Finset.disjoint_left]; intro x hx0 hx2
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
          simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hx2
          rcases hx0 with h | h
          · apply hy1; funext i; have := congr_fun h i; simp [bitNeg, zeroWord] at this; exact this
          · have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hy0] at this
        have hS12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          obtain ⟨y, ⟨hy0, _⟩, rfl⟩ := hx2; simp [bitNeg, hy0] at hx1
        have huniv : (Finset.univ : Finset (Word n)) = S0 ∪ (S1 ∪ S2) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
          by_cases h0 : x = zeroWord n
          · left; simp [S0, h0]
          · by_cases h1 : x = oneWord n
            · left; simp [S0, h1]
            · cases hx0 : x ⟨0, by omega⟩
              · right; right; simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨bitNeg x, ⟨by simp [bitNeg, hx0], ?_⟩, bitNeg_involutive x⟩
                intro heq; apply h0; funext i; have := congr_fun heq i; simp [bitNeg, oneWord] at this; exact this
              · right; left; simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx0, h1⟩
        rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS01, hS02⟩), Finset.sum_union hS12] at htot
        have hsum0 : ∑ x ∈ S0, Pstar.pmf x = 2 * Pstar.pmf (zeroWord n) := by
          rw [Finset.sum_pair h01]
          have h10 : oneWord n = bitNeg (zeroWord n) := by funext i; simp [oneWord, zeroWord, bitNeg]
          rw [h10, hsym_pmf]; ring
        have hsum2 : ∑ x ∈ S2, Pstar.pmf x = ∑ x ∈ S1, Pstar.pmf x := by
          rw [Finset.sum_image (fun a _ b _ h => bitNeg_involutive.injective h)]
          exact Finset.sum_congr rfl fun x _ => hsym_pmf x
        have hsum1 : ∑ i : Fin M, z i = 2 * ∑ x ∈ S1, Pstar.pmf x := by
          dsimp [z]; rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun (i : Fin M) _ => (e i).1)
            (fun i _ => (e i).2)
            (fun a _ b _ h => e.injective (Subtype.ext h))
            (fun x hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        linarith
      linarith [hfull (zeroWord n)]
    have hz : inOpenSimplex z := ⟨hz_pos, hz_sum_lt1⟩
    have hP_eq : symDistOfZ hn e z hz = Pstar := by
      apply probDist_ext; intro x
      dsimp only [symDistOfZ]
      by_cases h0 : x = zeroWord n ∨ x = oneWord n
      · rw [if_pos h0]
        have hsum_z : ∑ i : Fin M, z i = 1 - 2 * Pstar.pmf (zeroWord n) := by
          have h1 := (symDistOfZ hn e z hz).sum_one
          -- Directly from hpart above: actually re-derive from Pstar.sum_one cleanly!
          have htot := Pstar.sum_one
          let S0 : Finset (Word n) := {zeroWord n, oneWord n}
          let S1 : Finset (Word n) := nonconstHalf n hn
          let S2 : Finset (Word n) := (nonconstHalf n hn).image bitNeg
          have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
          have hS01 : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]; intro y hy0 hy1
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hy0
            simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
            rcases hy0 with rfl | rfl
            · simp [zeroWord] at hy1
            · exact hy1.2 rfl
          have hS02 : Disjoint S0 S2 := by
            rw [Finset.disjoint_left]; intro y hy0 hy2
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hy0
            simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy2
            obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hy2
            rcases hy0 with h | h
            · apply hw1; funext i; have := congr_fun h i; simp [bitNeg, zeroWord] at this; exact this
            · have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hw0] at this
          have hS12 : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
            simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy2
            obtain ⟨w, ⟨hw0, _⟩, rfl⟩ := hy2; simp [bitNeg, hw0] at hy1
          have huniv : (Finset.univ : Finset (Word n)) = S0 ∪ (S1 ∪ S2) := by
            ext y; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
            by_cases ha : y = zeroWord n
            · left; simp [S0, ha]
            · by_cases hb : y = oneWord n
              · left; simp [S0, hb]
              · cases hy0 : y ⟨0, by omega⟩
                · right; right; simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨bitNeg y, ⟨by simp [bitNeg, hy0], ?_⟩, bitNeg_involutive y⟩
                  intro heq; apply ha; funext i; have := congr_fun heq i; simp [bitNeg, oneWord] at this; exact this
                · right; left; simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hy0, hb⟩
          rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS01, hS02⟩), Finset.sum_union hS12] at htot
          have hsum0 : ∑ y ∈ S0, Pstar.pmf y = 2 * Pstar.pmf (zeroWord n) := by
            rw [Finset.sum_pair h01]
            have h10 : oneWord n = bitNeg (zeroWord n) := by funext i; simp [oneWord, zeroWord, bitNeg]
            rw [h10, hsym_pmf]; ring
          have hsum2 : ∑ y ∈ S2, Pstar.pmf y = ∑ y ∈ S1, Pstar.pmf y := by
            rw [Finset.sum_image (fun a _ b _ h => bitNeg_involutive.injective h)]
            exact Finset.sum_congr rfl fun y _ => hsym_pmf y
          have hsum1 : ∑ i : Fin M, z i = 2 * ∑ y ∈ S1, Pstar.pmf y := by
            dsimp [z]; rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun (i : Fin M) _ => (e i).1)
              (fun i _ => (e i).2)
              (fun a _ b _ h => e.injective (Subtype.ext h))
              (fun y hy => ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
          linarith
        rw [hsum_z]
        rcases h0 with rfl | rfl
        · ring
        · have h10 : oneWord n = bitNeg (zeroWord n) := by funext i; simp [oneWord, zeroWord, bitNeg]
          rw [h10, hsym_pmf]; ring
      · rw [if_neg h0]
        by_cases h1 : x ∈ nonconstHalf n hn
        · rw [dif_pos h1]; dsimp [z]; simp
        · rw [dif_neg h1]
          have h2 : bitNeg x ∈ nonconstHalf n hn := by
            push_neg at h0
            simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
            cases hx0 : x ⟨0, by omega⟩
            · refine ⟨by simp [bitNeg, hx0], ?_⟩
              intro heq; apply h0.1; funext i; have := congr_fun heq i; simp [bitNeg, oneWord] at this; exact this
            · exact absurd ⟨hx0, h0.2⟩ h1
          rw [dif_pos h2]; dsimp [z]; simp [hsym_pmf]
    exact ⟨z, hz, by rw [hP_eq]; exact hPstar, fun w => by rw [hP_eq]; exact hmin_w w⟩
  -- Choose zstar(p) on (0, 1) and define α(p) = ∑ i, zstar(p) i
  let zstar : ℝ → Fin M → ℝ := fun p =>
    if hp : p ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose (hex_zstar p hp) else fun _ => 1 / (2 * (M : ℝ))
  have hzstar_spec : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ hz : inOpenSimplex (zstar p),
        deletionChannelMI (1 - p) n (symDistOfZ hn e (zstar p) hz) = J n p ∧
        (∀ w : Word n, (2 : ℝ) ^ (-(n : ℝ) * p ^ (1 - (n : ℤ))) ≤ (symDistOfZ hn e (zstar p) hz).pmf w) := fun p hp => by
    simp only [zstar, dif_pos hp]; exact Classical.choose_spec (hex_zstar p hp)
  have hzstar_cont : ContinuousOn zstar (Set.Ioo (0 : ℝ) 1) := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let Pmax (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : ProbDist (Word n) :=
      symDistOfZ hn e (zstar q) (Classical.choose (hzstar_spec q ⟨hq0, hq1⟩))
    have hPmax (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
        deletionChannelMI (1 - q) n (Pmax q hq0 hq1) = J n q :=
      (Classical.choose_spec (hzstar_spec q ⟨hq0, hq1⟩)).1
    obtain ⟨δ, hδ, hClose⟩ :=
      maximizer_J_pmf_continuity hp.1 hp.2 (Pmax p hp.1 hp.2) (hPmax p hp.1 hp.2) Pmax hPmax
        (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun q hq hdist => ?_⟩
    rw [Real.dist_eq] at hdist
    have hPdist := hClose q hq.1 hq.2 hdist
    rw [dist_pi_lt_iff hε]
    intro i
    have hi := (dist_le_pi_dist _ _ (e i).val).trans_lt hPdist
    rw [Real.dist_eq] at hi ⊢
    rw [symDistOfZ_read_coordinate hn e (Classical.choose (hzstar_spec q hq)) i,
      symDistOfZ_read_coordinate hn e (Classical.choose (hzstar_spec p hp)) i]
    change |2 * (Pmax q hq.1 hq.2).pmf (e i).val - 2 * (Pmax p hp.1 hp.2).pmf (e i).val| < ε
    rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  -- Helper: exact derivatives of binomial polynomials P_k(p) = C(n, k) * p^k * (1 - p)^(n - k)
  let binomP : ℕ → ℝ → ℝ := fun k p => (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  let binomP' : ℕ → ℝ → ℝ := fun k p =>
    (Nat.choose n k : ℝ) * ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k) -
      ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1))
  let binomP'' : ℕ → ℝ → ℝ := fun k p => deriv (binomP' k) p
  have hbinomP_deriv : ∀ (k : ℕ) (p : ℝ), HasDerivAt (binomP k) (binomP' k p) p := fun k p => by
    dsimp only [binomP, binomP']
    have h1 : HasDerivAt (fun r : ℝ => r ^ k) ((k : ℝ) * p ^ (k - 1)) p := by simpa using hasDerivAt_pow k p
    have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k))
        (-(((n - k : ℕ) : ℝ) * (1 - p) ^ (n - k - 1))) p := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) p :=
        ((hasDerivAt_id p).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (n - k) (1 - p)).comp p ha).congr_deriv (by ring)
    exact ((h1.const_mul (Nat.choose n k : ℝ)).mul h2).congr_deriv (by ring)
  have hbinomP'_diff : ∀ (k : ℕ) (p : ℝ), DifferentiableAt ℝ (binomP' k) p := fun k p => by
    dsimp only [binomP']; fun_prop
  -- Define Φ_pp(p), Φ_zp(p, i), and lam(p)
  let α_fn : ℝ → ℝ := fun p => ∑ i : Fin M, zstar p i
  let lam : ℝ → ℝ := fun p => 2 * p ^ n / (3 * α_fn p * Real.log 2)
  let Φ_pp : ℝ → ℝ := fun p =>
    if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
      let hz := Classical.choose (hzstar_spec p hp)
      ∑ k : Fin (n + 1), binomP'' k.1 p * fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2)
    else 0
  let dI_k : (Fin M → ℝ) → (k : Fin (n + 1)) → Fin M → ℝ := fun z k i =>
    deriv (fun t : ℝ =>
      if h : inOpenSimplex (Function.update z i t) then
        fixedLenMI (symDistOfZ hn e (Function.update z i t) h) k.1 (Nat.lt_succ_iff.mp k.2)
      else 0) (z i)
  let Φ_zp : ℝ → Fin M → ℝ := fun p i =>
    ∑ k : Fin (n + 1), binomP' k.1 p * dI_k (zstar p) k i
  -- Identify the partial derivatives and local quadratic bounds of the objective.
  have hlam_pos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < lam p := fun p hp => by
    obtain ⟨hz, _, _⟩ := hzstar_spec p hp
    have hα_pos : 0 < α_fn p := Finset.sum_pos (fun i _ => hz.1 i) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    have := Real.log_pos one_lt_two
    dsimp [lam]; exact div_pos (by have := hp.1; positivity) (by positivity)
  have hV_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1, J n p = symPhi hn e (zstar p) p := fun p hp => by
    obtain ⟨hz, hJ, _⟩ := hzstar_spec p hp
    unfold symPhi; rw [dif_pos hz, ← hJ]
    rw [deletionChannelMI_eq_sum_fixedLenMI hp.1.le hp.2.le (symDistOfZ hn e (zstar p) hz)]
    refine Finset.sum_congr rfl fun k _ => by rw [binomDist_pmf]
  have hΦ_pp_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun q => deriv (fun r => symPhi hn e (zstar p) r) q) (Φ_pp p) p := fun p hp => by
    obtain ⟨hz, _, _⟩ := hzstar_spec p hp
    have hfn : (fun r => symPhi hn e (zstar p) r) =
        fun r => ∑ k : Fin (n + 1), binomP k.1 r * fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2) :=
      funext fun r => by unfold symPhi; rw [dif_pos hz]
    have hd1 : ∀ q : ℝ, deriv (fun r => symPhi hn e (zstar p) r) q =
        ∑ k : Fin (n + 1), binomP' k.1 q * fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2) := fun q => by
      rw [hfn]
      exact (HasDerivAt.fun_sum fun k _ => (hbinomP_deriv k.1 q).mul_const _).deriv
    have hfn2 : (fun q => deriv (fun r => symPhi hn e (zstar p) r) q) =
        fun q => ∑ k : Fin (n + 1), binomP' k.1 q * fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2) :=
      funext hd1
    rw [hfn2]
    have hd2 : HasDerivAt (fun q => ∑ k : Fin (n + 1), binomP' k.1 q *
          fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2))
        (∑ k : Fin (n + 1), binomP'' k.1 p * fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2)) p :=
      HasDerivAt.fun_sum fun k _ => (hbinomP'_diff k.1 p).hasDerivAt.mul_const _
    have hΦeq : Φ_pp p = ∑ k : Fin (n + 1), binomP'' k.1 p *
        fixedLenMI (symDistOfZ hn e (zstar p) hz) k.1 (Nat.lt_succ_iff.mp k.2) := by
      simp only [Φ_pp, dif_pos hp]
    rwa [hΦeq]
  -- Helper: differentiability of t ↦ fixedLenMI (symDistOfZ (update z i t)) k at t = z i, and exact derivative formula!
  have hdI_k_hasDeriv : ∀ (z : Fin M → ℝ) (hz : inOpenSimplex z) (k : Fin (n + 1)) (i : Fin M),
      let P := symDistOfZ hn e z hz
      let W := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
      let Q := (W.joint P).snd
      let xi := (e i).1
      let Vi : (Fin k.1 → Bool) → ℝ := fun y => (W.trans xi y + W.trans (bitNeg xi) y) / 2
      let V0 : (Fin k.1 → Bool) → ℝ := fun y => (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2
      let Hi : ℝ := (shannonEntropy (dmcRow W xi) + shannonEntropy (dmcRow W (bitNeg xi))) / 2
      let H0 : ℝ := (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2
      HasDerivAt (fun t : ℝ =>
        if h : inOpenSimplex (Function.update z i t) then
          fixedLenMI (symDistOfZ hn e (Function.update z i t) h) k.1 (Nat.lt_succ_iff.mp k.2)
        else 0)
        ((∑ y : Fin k.1 → Bool, (Vi y - V0 y) * (-log2 (Q.pmf y))) - (Hi - H0)) (z i) := fun z hz k i => by
    intro P W Q xi Vi V0 Hi H0
    -- Every output y : Fin k.1 → Bool has Q.pmf y > 0 since P has full support!
    have hP_pos : ∀ x : Word n, 0 < P.pmf x := fun x => by
      dsimp only [P, symDistOfZ]
      by_cases h0 : x = zeroWord n ∨ x = oneWord n
      · rw [if_pos h0]; linarith [hz.2]
      · rw [if_neg h0]
        by_cases h1 : x ∈ nonconstHalf n hn
        · rw [dif_pos h1]; linarith [hz.1 (e.symm ⟨x, h1⟩)]
        · rw [dif_neg h1]
          have h2 : bitNeg x ∈ nonconstHalf n hn := by
            push_neg at h0
            simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
            cases hx0 : x ⟨0, by omega⟩
            · refine ⟨by simp [bitNeg, hx0], ?_⟩
              intro heq; apply h0.1; funext j; have := congr_fun heq j; simp [bitNeg, oneWord] at this; exact this
            · exact absurd ⟨hx0, h0.2⟩ h1
          rw [dif_pos h2]; linarith [hz.1 (e.symm ⟨bitNeg x, h2⟩)]
    have hQ_pos : ∀ y : Fin k.1 → Bool, 0 < Q.pmf y := fun y => by
      -- Pad y with false to length n to get a word x with subseqCount > 0!
      let x : Word n := fun j => if h : j.1 < k.1 then y ⟨j.1, h⟩ else false
      let D : Fin n → Bool := fun j => decide (j.1 < k.1)
      have hmask : applyMask x D = List.ofFn y := by
        unfold applyMask
        rw [finRange_filter_lt n k.1 (Nat.lt_succ_iff.mp k.2), List.map_map]
        apply List.ext_getElem (by simp)
        intro j _ hj2; simp only [List.length_ofFn] at hj2; simp [x, hj2]
      have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y) := by
        rw [subseqCount_eq_card_masks, Finset.card_pos]
        exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
      have hW_pos : 0 < W.trans x y := div_pos (Nat.cast_pos.mpr hcnt)
        (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)))
      calc 0 < P.pmf x * W.trans x y := mul_pos (hP_pos x) hW_pos
        _ ≤ Q.pmf y := Finset.single_le_sum (fun x' _ => mul_nonneg (P.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x)
    -- For t in a neighborhood of z i, Function.update z i t ∈ inOpenSimplex!
    let δ := min (z i) (1 - ∑ j : Fin M, z j)
    have hδ_pos : 0 < δ := lt_min (hz.1 i) (by linarith [hz.2])
    have hopen : ∀ t ∈ Set.Ioo (z i - δ) (z i + δ), inOpenSimplex (Function.update z i t) := fun t ht => by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; linarith [ht.1, min_le_left (z j) (1 - ∑ r, z r)]
        · rw [Function.update_of_ne hj]; exact hz.1 j
      · have hsum : ∑ j : Fin M, Function.update z i t j = (∑ j : Fin M, z j) + (t - z i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ z (Finset.mem_univ i)]
          rw [Function.update_self]
          have he : ∑ j ∈ Finset.univ.erase i, Function.update z i t j = ∑ j ∈ Finset.univ.erase i, z j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [he]; ring
        rw [hsum]; linarith [ht.2, min_le_right (z i) (1 - ∑ r, z r)]
    -- On this neighborhood, fixedLenMI (symDistOfZ (update z i t)) k =
    --   (∑ y, negPLogP (Q.pmf y + (t - z i) * (Vi y - V0 y))) - (H_cond(z) + (t - z i) * (Hi - H0))!
    let Hc : ℝ := ∑ x : Word n, P.pmf x * shannonEntropy (dmcRow W x)
    have heq_nbhd : (fun t : ℝ =>
        if h : inOpenSimplex (Function.update z i t) then
          fixedLenMI (symDistOfZ hn e (Function.update z i t) h) k.1 (Nat.lt_succ_iff.mp k.2)
        else 0) =ᶠ[𝓝 (z i)]
        (fun t : ℝ =>
          (∑ y : Fin k.1 → Bool, negPLogP (Q.pmf y + (t - z i) * (Vi y - V0 y))) - (Hc + (t - z i) * (Hi - H0))) := by
      filter_upwards [Ioo_mem_nhds (by linarith : z i - δ < z i) (by linarith : z i < z i + δ)] with t ht
      have hzt := hopen t ht
      rw [dif_pos hzt]
      let Pt := symDistOfZ hn e (Function.update z i t) hzt
      -- Pt.pmf x - P.pmf x = (t - z i) / 2 on {xi, bitNeg xi}, -(t - z i) / 2 on {0^n, 1^n}, 0 elsewhere!
      have hdiff_pmf : ∀ x : Word n, Pt.pmf x - P.pmf x =
          if x = zeroWord n ∨ x = oneWord n then -((t - z i) / 2)
          else if x = xi ∨ x = bitNeg xi then (t - z i) / 2
          else 0 := fun x => by
        dsimp only [Pt, P, symDistOfZ]
        have hsum_u : ∑ j : Fin M, Function.update z i t j = (∑ j : Fin M, z j) + (t - z i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ z (Finset.mem_univ i), Function.update_self]
          rw [Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]; ring
        by_cases h0 : x = zeroWord n ∨ x = oneWord n
        · rw [if_pos h0, if_pos h0, if_pos h0, hsum_u]; ring
        · rw [if_neg h0, if_neg h0, if_neg h0]
          by_cases h1 : x ∈ nonconstHalf n hn
          · rw [dif_pos h1, dif_pos h1]
            by_cases hxi : x = xi
            · subst hxi
              have hidx : e.symm ⟨xi, h1⟩ = i := by simp [xi]
              rw [if_pos (Or.inl rfl), hidx, Function.update_self]; ring
            · have hnb : x ≠ bitNeg xi := fun h => by
                have hxi_mem := (e i).2
                simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hxi_mem
                have hxi0 : xi ⟨0, by omega⟩ = true := hxi_mem.1
                rw [h] at h1; simp [bitNeg, hxi0] at h1
              have hidx : e.symm ⟨x, h1⟩ ≠ i := fun h => hxi (by have := congr_arg (fun j => (e j).1) h; simpa [xi] using this)
              rw [if_neg (by push_neg; exact ⟨hxi, hnb⟩), Function.update_of_ne hidx]; ring
          · rw [dif_neg h1, dif_neg h1]
            have h2 : bitNeg x ∈ nonconstHalf n hn := by
              push_neg at h0
              simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
              cases hx0 : x ⟨0, by omega⟩
              · refine ⟨by simp [bitNeg, hx0], ?_⟩
                intro heq; apply h0.1; funext j; have := congr_fun heq j; simp [bitNeg, oneWord] at this; exact this
              · exact absurd ⟨hx0, h0.2⟩ h1
            rw [dif_pos h2, dif_pos h2]
            by_cases hbx : x = bitNeg xi
            · subst hbx
              have hidx : e.symm ⟨bitNeg (bitNeg xi), h2⟩ = i := by
                have : (⟨bitNeg (bitNeg xi), h2⟩ : {w : Word n // w ∈ nonconstHalf n hn}) = e i :=
                  Subtype.ext (bitNeg_involutive xi)
                rw [this]; exact e.symm_apply_apply i
              rw [if_pos (Or.inr rfl), hidx, Function.update_self]; ring
            · have hne1 : x ≠ xi := fun h => h1 (h ▸ (e i).2)
              have hidx : e.symm ⟨bitNeg x, h2⟩ ≠ i := fun h => hbx (by
                have := congr_arg (fun j => (e j).1) h
                simp only [Equiv.apply_symm_apply] at this
                rw [← bitNeg_involutive x, this])
              rw [if_neg (by push_neg; exact ⟨hne1, hbx⟩), Function.update_of_ne hidx]; ring
      have hlin_sum : ∀ g : Word n → ℝ,
          ∑ x : Word n, Pt.pmf x * g x =
          (∑ x : Word n, P.pmf x * g x) +
          (t - z i) * ((g xi + g (bitNeg xi)) / 2 - (g (zeroWord n) + g (oneWord n)) / 2) := fun g => by
        have hsub : ∑ x : Word n, Pt.pmf x * g x - ∑ x : Word n, P.pmf x * g x =
            ∑ x : Word n, (Pt.pmf x - P.pmf x) * g x := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
        have hxi_mem := (e i).2
        simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hxi_mem
        have hxi0 : xi ⟨0, by omega⟩ = true := hxi_mem.1
        have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
        have hxi_ne0 : xi ≠ zeroWord n := fun h => by rw [h] at hxi0; simp [zeroWord] at hxi0
        have hxi_ne1 : xi ≠ oneWord n := hxi_mem.2
        have hbxi_ne0 : bitNeg xi ≠ zeroWord n := fun h => hxi_ne1 (by
          funext j; have := congr_fun h j; simp [bitNeg, zeroWord, oneWord] at this ⊢; exact this)
        have hbxi_ne1 : bitNeg xi ≠ oneWord n := fun h => by
          have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hxi0] at this
        have hxi_neb : xi ≠ bitNeg xi := fun h => by
          have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, hxi0] at this
        have hfour : ∑ x : Word n, (Pt.pmf x - P.pmf x) * g x =
            (t - z i) * ((g xi + g (bitNeg xi)) / 2 - (g (zeroWord n) + g (oneWord n)) / 2) := by
          let S4 : Finset (Word n) := {zeroWord n, oneWord n, xi, bitNeg xi}
          have hsub_s : ∑ x : Word n, (Pt.pmf x - P.pmf x) * g x = ∑ x ∈ S4, (Pt.pmf x - P.pmf x) * g x := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hdiff_pmf x]; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
          rw [hsub_s]
          rw [Finset.sum_insert (by simp [h01, hxi_ne0.symm, hbxi_ne0.symm]),
              Finset.sum_insert (by simp [hxi_ne1.symm, hbxi_ne1.symm]),
              Finset.sum_pair hxi_neb]
          simp only [hdiff_pmf, true_or, or_true, ↓reduceIte, hxi_ne0, hxi_ne1, hbxi_ne0, hbxi_ne1, or_self]
          ring
        linarith
      unfold fixedLenMI
      rw [mutualInfo_eq_entropy_output_sub W Pt]
      have hQt : ∀ y : Fin k.1 → Bool, (W.joint Pt).snd.pmf y = Q.pmf y + (t - z i) * (Vi y - V0 y) := fun y => by
        simpa [ProbDist.snd, DMC.joint, Q, Vi, V0] using hlin_sum (fun x => W.trans x y)
      have hHct : ∑ x : Word n, Pt.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y) =
          Hc + (t - z i) * (Hi - H0) := by
        simpa [Hc, Hi, H0, shannonEntropy, dmcRow] using hlin_sum (fun x => ∑ y, negPLogP (W.trans x y))
      unfold shannonEntropy; simp_rw [hQt]; rw [hHct]
    -- Differentiate the smooth RHS at t = z i!
    have hderiv_rhs : HasDerivAt
        (fun t : ℝ => (∑ y : Fin k.1 → Bool, negPLogP (Q.pmf y + (t - z i) * (Vi y - V0 y))) -
          (Hc + (t - z i) * (Hi - H0)))
        ((∑ y : Fin k.1 → Bool, (Vi y - V0 y) * (-log2 (Q.pmf y))) - (Hi - H0)) (z i) := by
      have hterm : ∀ y : Fin k.1 → Bool,
          HasDerivAt (fun t : ℝ => negPLogP (Q.pmf y + (t - z i) * (Vi y - V0 y)))
            (-(Vi y - V0 y) * (log2 (Q.pmf y) + 1 / Real.log 2)) (z i) := fun y => by
        set a := Q.pmf y
        set b := Vi y - V0 y
        have ha : 0 < a := hQ_pos y
        have hlin : HasDerivAt (fun t : ℝ => a + (t - z i) * b) b (z i) := by
          have h1 : HasDerivAt (fun t : ℝ => t - z i) 1 (z i) := (hasDerivAt_id (z i)).sub_const (z i)
          exact ((hasDerivAt_const (z i) a).add (h1.mul_const b)).congr_deriv (by ring)
        have hneg : HasDerivAt negPLogP (-(log2 a + 1 / Real.log 2)) a := by
          have heq : negPLogP =ᶠ[𝓝 a] (fun r => -(r * Real.log r / Real.log 2)) := by
            filter_upwards [Ioi_mem_nhds ha] with r hr
            unfold negPLogP log2; rw [if_neg (not_le.mpr hr)]; ring
          have hd1 : HasDerivAt (fun r : ℝ => r * Real.log r) (1 * Real.log a + a * a⁻¹) a :=
            (hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne')
          refine (((hd1.div_const (Real.log 2)).neg).congr_deriv ?_).congr_of_eventuallyEq heq
          unfold log2; rw [mul_inv_cancel₀ ha.ne', one_mul]; ring
        have hval0 : a + (z i - z i) * b = a := by ring
        have hcomp : HasDerivAt (fun t : ℝ => negPLogP (a + (t - z i) * b))
            (-(log2 a + 1 / Real.log 2) * b) (z i) := by
          simpa only [Function.comp_def] using HasDerivAt.comp (z i) (by rw [hval0]; exact hneg) hlin
        exact hcomp.congr_deriv (by ring)
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hterm y)
      have hlin_d : HasDerivAt (fun t : ℝ => Hc + (t - z i) * (Hi - H0)) (Hi - H0) (z i) := by
        have h1 : HasDerivAt (fun t : ℝ => t - z i) 1 (z i) := (hasDerivAt_id (z i)).sub_const (z i)
        exact ((hasDerivAt_const (z i) Hc).add (h1.mul_const (Hi - H0))).congr_deriv (by ring)
      refine (hsum_d.sub hlin_d).congr_deriv ?_
      have hsum_V : ∑ y : Fin k.1 → Bool, (Vi y - V0 y) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hVi : ∑ y : Fin k.1 → Bool, Vi y = 1 := by
          dsimp [Vi]; rw [← Finset.sum_div, Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num
        have hV0 : ∑ y : Fin k.1 → Bool, V0 y = 1 := by
          dsimp [V0]; rw [← Finset.sum_div, Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num
        linarith
      have hsum_eq : ∑ y : Fin k.1 → Bool, -(Vi y - V0 y) * (log2 (Q.pmf y) + 1 / Real.log 2) =
          ∑ y : Fin k.1 → Bool, (Vi y - V0 y) * (-log2 (Q.pmf y)) := by
        have h1 : ∀ y, -(Vi y - V0 y) * (log2 (Q.pmf y) + 1 / Real.log 2) =
            (Vi y - V0 y) * (-log2 (Q.pmf y)) - (1 / Real.log 2) * (Vi y - V0 y) := fun y => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_V, mul_zero, sub_zero]
      rw [hsum_eq]
    exact hderiv_rhs.congr_of_eventuallyEq heq_nbhd
  -- The parameter derivative of each decision-coordinate derivative.
  have hΦ_z_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (q : ℝ) (i : Fin M),
      HasDerivAt (fun t => symPhi hn e (Function.update (zstar p) i t) q)
        (∑ k : Fin (n + 1), binomP k.1 q * dI_k (zstar p) k i) (zstar p i) := fun p hp q i => by
    obtain ⟨hz, _, _⟩ := hzstar_spec p hp
    let δ := min (zstar p i) (1 - ∑ j : Fin M, zstar p j)
    have hδ_pos : 0 < δ := lt_min (hz.1 i) (by linarith [hz.2])
    have heq : (fun t => symPhi hn e (Function.update (zstar p) i t) q) =ᶠ[𝓝 (zstar p i)]
        (fun t => ∑ k : Fin (n + 1), binomP k.1 q *
          if h : inOpenSimplex (Function.update (zstar p) i t) then
            fixedLenMI (symDistOfZ hn e (Function.update (zstar p) i t) h) k.1 (Nat.lt_succ_iff.mp k.2)
          else 0) := by
      filter_upwards [Ioo_mem_nhds (by linarith : zstar p i - δ < zstar p i) (by linarith : zstar p i < zstar p i + δ)] with t ht
      have hopen : inOpenSimplex (Function.update (zstar p) i t) := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj; rw [Function.update_self]; linarith [ht.1, min_le_left (zstar p j) (1 - ∑ r, zstar p r)]
          · rw [Function.update_of_ne hj]; exact hz.1 j
        · have hsum : ∑ j : Fin M, Function.update (zstar p) i t j = (∑ j : Fin M, zstar p j) + (t - zstar p i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (zstar p) (Finset.mem_univ i), Function.update_self]
            rw [Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]; ring
          rw [hsum]; linarith [ht.2, min_le_right (zstar p i) (1 - ∑ r, zstar p r)]
      unfold symPhi; rw [dif_pos hopen]
      exact Finset.sum_congr rfl fun k _ => by rw [dif_pos hopen]
    refine (HasDerivAt.fun_sum fun k _ => ?_).congr_of_eventuallyEq heq
    have hd := hdI_k_hasDeriv (zstar p) hz k i
    exact (hd.congr_deriv hd.deriv.symm).const_mul (binomP k.1 q)
  have hΦ_zp_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin M,
      HasDerivAt (fun q => deriv (fun t => symPhi hn e (Function.update (zstar p) i t) q) (zstar p i))
        (Φ_zp p i) p := fun p hp i => by
    have hfn : (fun q => deriv (fun t => symPhi hn e (Function.update (zstar p) i t) q) (zstar p i)) =
        fun q => ∑ k : Fin (n + 1), binomP k.1 q * dI_k (zstar p) k i :=
      funext fun q => (hΦ_z_deriv p hp q i).deriv
    rw [hfn]
    exact HasDerivAt.fun_sum fun k _ => (hbinomP_deriv k.1 p).mul_const _
  have hstat : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin M,
      deriv (fun t => symPhi hn e (Function.update (zstar p) i t) p) (zstar p i) = 0 := fun p hp i => by
    obtain ⟨hz, hJ, _⟩ := hzstar_spec p hp
    have hmax : IsLocalMax (fun t => symPhi hn e (Function.update (zstar p) i t) p) (zstar p i) := by
      let δ := min (zstar p i) (1 - ∑ j : Fin M, zstar p j)
      have hδ_pos : 0 < δ := lt_min (hz.1 i) (by linarith [hz.2])
      filter_upwards [Ioo_mem_nhds (by linarith : zstar p i - δ < zstar p i) (by linarith : zstar p i < zstar p i + δ)] with t ht
      have hopen : inOpenSimplex (Function.update (zstar p) i t) := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj; rw [Function.update_self]; linarith [ht.1, min_le_left (zstar p j) (1 - ∑ r, zstar p r)]
          · rw [Function.update_of_ne hj]; exact hz.1 j
        · have hsum : ∑ j : Fin M, Function.update (zstar p) i t j = (∑ j : Fin M, zstar p j) + (t - zstar p i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (zstar p) (Finset.mem_univ i), Function.update_self]
            rw [Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]; ring
          rw [hsum]; linarith [ht.2, min_le_right (zstar p i) (1 - ∑ r, zstar p r)]
      have hle : symPhi hn e (Function.update (zstar p) i t) p ≤ J n p := by
        unfold symPhi; rw [dif_pos hopen]
        have hmi := deletionChannelMI_eq_sum_fixedLenMI hp.1.le hp.2.le (symDistOfZ hn e (Function.update (zstar p) i t) hopen)
        have hsum_eq : ∑ k : Fin (n + 1), binomP k.1 p *
              fixedLenMI (symDistOfZ hn e (Function.update (zstar p) i t) hopen) k.1 (Nat.lt_succ_iff.mp k.2) =
            deletionChannelMI (1 - p) n (symDistOfZ hn e (Function.update (zstar p) i t) hopen) := by
          rw [hmi]; exact Finset.sum_congr rfl fun k _ => by rw [binomDist_pmf]
        rw [hsum_eq]; exact deletionChannelMI_le_J hp.1.le hp.2.le n _
      have heq : symPhi hn e (Function.update (zstar p) i (zstar p i)) p = J n p := by
        rw [Function.update_eq_self]; exact (hV_eq p hp).symm
      linarith
    exact hmax.hasDerivAt_eq_zero (hΦ_z_deriv p hp p i) |>.trans rfl |> fun h => by
      rw [(hΦ_z_deriv p hp p i).deriv]; exact h
  -- Hypothesis 6: Local strong concavity of z ↦ symPhi hn e z p at zstar p with constant lam p!
  have hstrong_conc : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (u : Fin M → ℝ),
      ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ,
        symPhi hn e (fun i => zstar p i + t * u i) p ≤
          symPhi hn e (zstar p) p - (lam p / 2) * t ^ 2 * (∑ i : Fin M, (u i) ^ 2) := fun p hp u => by
    obtain ⟨hz, hJ, _⟩ := hzstar_spec p hp
    let Pstar := symDistOfZ hn e (zstar p) hz
    let z0 := 1 - ∑ i : Fin M, zstar p i
    have hz0_pos : 0 < z0 := by dsimp [z0]; linarith [hz.2]
    let m_min : ℝ := min z0 (Finset.univ.inf' ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ (fun i => zstar p i))
    have hm_pos : 0 < m_min := lt_min hz0_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hz.1 i)
    let U : ℝ := 1 + ∑ i : Fin M, |u i|
    have hU_pos : 0 < U := by dsimp [U]; positivity
    refine ⟨m_min / (2 * U), by positivity, fun t ht => ?_⟩
    have ht_abs : |t| < m_min / (2 * U) := abs_lt.mpr ht
    have htu_le : ∀ i : Fin M, |t * u i| ≤ zstar p i / 2 := fun i => by
      rw [abs_mul]
      have hui : |u i| ≤ U := by
        dsimp [U]; linarith [Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)]
      have hmi : m_min ≤ zstar p i := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      have h1 : |t| * |u i| ≤ (m_min / (2 * U)) * U :=
        mul_le_mul ht_abs.le hui (abs_nonneg _) (by positivity)
      have h2 : (m_min / (2 * U)) * U = m_min / 2 := by field_simp [hU_pos.ne']
      linarith
    have htsum_le : |t * ∑ i : Fin M, u i| ≤ z0 / 2 := by
      rw [abs_mul]
      have hsu : |∑ i : Fin M, u i| ≤ U :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by dsimp [U]; linarith)
      have hm0 : m_min ≤ z0 := min_le_left _ _
      have h1 : |t| * |∑ i : Fin M, u i| ≤ (m_min / (2 * U)) * U :=
        mul_le_mul ht_abs.le hsu (abs_nonneg _) (by positivity)
      have h2 : (m_min / (2 * U)) * U = m_min / 2 := by field_simp [hU_pos.ne']
      linarith
    let zt : Fin M → ℝ := fun i => zstar p i + t * u i
    have hzt_open : inOpenSimplex zt := by
      refine ⟨fun i => by linarith [(abs_le.mp (htu_le i)).1, hz.1 i], ?_⟩
      have hsum : ∑ i : Fin M, zt i = (∑ i : Fin M, zstar p i) + t * ∑ i : Fin M, u i := by
        dsimp [zt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]; linarith [(abs_le.mp htsum_le).2]
    let Pt := symDistOfZ hn e zt hzt_open
    -- Compare symPhi at zt and zstar:
    -- By midpoint concavity of I_k for k < n? Better: directly use I_k(P_t) ≤ I_k(P*) + D I_k(P*)[P_t - P*]
    -- Wait: for ANY DMC W, I(P_t) - I(P*) = ∑ y (Q_t(y) - Q*(y))(-log2 Q*(y)) - D_KL(Q_t ‖ Q*) - (H_cond(P_t) - H_cond(P*))!
    -- OH!! THAT'S EXACT AND ELEMENTARY (NO DERIVATIVE OR CONCAVITY THEOREM NEEDED)!!
    have hMI_exact : ∀ k : Fin (n + 1),
        let W := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
        fixedLenMI Pt k.1 (Nat.lt_succ_iff.mp k.2) - fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) =
        t * (∑ i : Fin M, u i * dI_k (zstar p) k i) -
          klDivergence (W.joint Pt).snd (W.joint Pstar).snd := fun k => by
      intro W
      let Qt := (W.joint Pt).snd
      let Qs := (W.joint Pstar).snd
      have hQs_pos : ∀ y, 0 < Qs.pmf y := fun y => by
        let x : Word n := fun j => if h : j.1 < k.1 then y ⟨j.1, h⟩ else false
        let D : Fin n → Bool := fun j => decide (j.1 < k.1)
        have hmask : applyMask x D = List.ofFn y := by
          unfold applyMask; rw [finRange_filter_lt n k.1 (Nat.lt_succ_iff.mp k.2), List.map_map]
          apply List.ext_getElem (by simp); intro j _ hj2; simp only [List.length_ofFn] at hj2; simp [x, hj2]
        have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y) := by
          rw [subseqCount_eq_card_masks, Finset.card_pos]; exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
        have hW_pos : 0 < W.trans x y := div_pos (Nat.cast_pos.mpr hcnt) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)))
        have hP_pos : 0 < Pstar.pmf x := by
          obtain ⟨_, _, hmin⟩ := hzstar_spec p hp
          have := hmin x
          have h2p : 0 < (2 : ℝ) ^ (-(n : ℝ) * p ^ (1 - (n : ℤ))) := Real.rpow_pos_of_pos (by norm_num) _
          linarith
        calc 0 < Pstar.pmf x * W.trans x y := mul_pos hP_pos hW_pos
          _ ≤ Qs.pmf y := Finset.single_le_sum (fun x' _ => mul_nonneg (Pstar.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x)
      -- Exact entropy identity: H(Qt) - H(Qs) = ∑ y (Qt y - Qs y)(-log2 (Qs y)) - D_KL(Qt ‖ Qs)
      have hH_id : shannonEntropy Qt - shannonEntropy Qs =
          (∑ y, (Qt.pmf y - Qs.pmf y) * (-log2 (Qs.pmf y))) - klDivergence Qt Qs := by
        unfold shannonEntropy klDivergence
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hQsp := hQs_pos y
        by_cases hQt : Qt.pmf y ≤ 0
        · have hQt0 : Qt.pmf y = 0 := le_antisymm hQt (Qt.nonneg y)
          simp [hQt0, negPLogP, not_le.mpr hQsp]
        · have hQtp : 0 < Qt.pmf y := not_le.mp hQt
          simp only [negPLogP, not_le.mpr hQtp, not_le.mpr hQsp, ↓reduceIte, log2, Real.log_div hQtp.ne' hQsp.ne']
          ring
      -- Linear expansion of ∑ x (Pt.pmf x - Pstar.pmf x) * g x = t * ∑ i, u i * ((g xi + g bxi)/2 - (g 0 + g 1)/2)
      have hlin_u : ∀ g : Word n → ℝ,
          ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) * g x =
          t * ∑ i : Fin M, u i * ((g (e i).1 + g (bitNeg (e i).1)) / 2 - (g (zeroWord n) + g (oneWord n)) / 2) := fun g => by
        let S0 : Finset (Word n) := {zeroWord n, oneWord n}
        let S1 : Finset (Word n) := nonconstHalf n hn
        let S2 : Finset (Word n) := (nonconstHalf n hn).image bitNeg
        have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
        have hS01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          rcases hx0 with rfl | rfl
          · simp [zeroWord] at hx1
          · exact hx1.2 rfl
        have hS02 : Disjoint S0 S2 := by
          rw [Finset.disjoint_left]; intro x hx0 hx2
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx0
          simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hx2
          rcases hx0 with h | h
          · apply hy1; funext j; have := congr_fun h j; simp [bitNeg, zeroWord] at this; exact this
          · have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hy0] at this
        have hS12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          obtain ⟨y, ⟨hy0, _⟩, rfl⟩ := hx2; simp [bitNeg, hy0] at hx1
        have huniv : (Finset.univ : Finset (Word n)) = S0 ∪ (S1 ∪ S2) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
          by_cases h0 : x = zeroWord n
          · left; simp [S0, h0]
          · by_cases h1 : x = oneWord n
            · left; simp [S0, h1]
            · cases hx0 : x ⟨0, by omega⟩
              · right; right; simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨bitNeg x, ⟨by simp [bitNeg, hx0], ?_⟩, bitNeg_involutive x⟩
                intro heq; apply h0; funext j; have := congr_fun heq j; simp [bitNeg, oneWord] at this; exact this
              · right; left; simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx0, h1⟩
        rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS01, hS02⟩), Finset.sum_union hS12]
        have hsum_zt : ∑ i : Fin M, zt i = (∑ i : Fin M, zstar p i) + t * ∑ i : Fin M, u i := by
          dsimp [zt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs0 : ∑ x ∈ S0, (Pt.pmf x - Pstar.pmf x) * g x =
            -(t * ∑ i : Fin M, u i) * ((g (zeroWord n) + g (oneWord n)) / 2) := by
          rw [Finset.sum_pair h01]
          dsimp only [Pt, Pstar, symDistOfZ]
          simp only [true_or, or_true, ↓reduceIte]
          rw [hsum_zt]; ring
        have hs1 : ∑ x ∈ S1, (Pt.pmf x - Pstar.pmf x) * g x =
            t * ∑ i : Fin M, u i * (g (e i).1 / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => congr_arg Subtype.val (e.symm.injective h))
            (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
            (fun x hx => ?_)
          have hnot0 : ¬(x = zeroWord n ∨ x = oneWord n) := fun h => Finset.disjoint_left.mp hS01 (by simp [S0, h]) hx
          dsimp only [Pt, Pstar, symDistOfZ]
          rw [if_neg hnot0, if_neg hnot0, dif_pos hx, dif_pos hx]
          simp only [zt, Equiv.apply_symm_apply]; ring
        have hs2 : ∑ x ∈ S2, (Pt.pmf x - Pstar.pmf x) * g x =
            t * ∑ i : Fin M, u i * (g (bitNeg (e i).1) / 2) := by
          rw [Finset.sum_image (fun a _ b _ h => bitNeg_involutive.injective h), Finset.mul_sum]
          refine Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => congr_arg Subtype.val (e.symm.injective h))
            (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
            (fun x hx => ?_)
          have hmem2 : bitNeg x ∈ S2 := Finset.mem_image.mpr ⟨x, hx, rfl⟩
          have hnot0 : ¬(bitNeg x = zeroWord n ∨ bitNeg x = oneWord n) := fun h => Finset.disjoint_left.mp hS02 (by simp [S0, h]) hmem2
          have hnot1 : bitNeg x ∉ nonconstHalf n hn := fun h => Finset.disjoint_left.mp hS12 h hmem2
          have hmem1 : bitNeg (bitNeg x) ∈ nonconstHalf n hn := by rw [bitNeg_involutive]; exact hx
          have heq_sub : (⟨bitNeg (bitNeg x), hmem1⟩ : {w : Word n // w ∈ nonconstHalf n hn}) = ⟨x, hx⟩ :=
            Subtype.ext (bitNeg_involutive x)
          simp only [Pt, Pstar, symDistOfZ, if_neg hnot0, dif_neg hnot1, dif_pos hmem1, heq_sub, zt, Equiv.apply_symm_apply]; ring
        rw [hs0, hs1, hs2]
        have hcomb : ∀ i : Fin M,
            u i * ((g (e i).1 + g (bitNeg (e i).1)) / 2 - (g (zeroWord n) + g (oneWord n)) / 2) =
            u i * (g (e i).1 / 2) + u i * (g (bitNeg (e i).1) / 2) -
            u i * ((g (zeroWord n) + g (oneWord n)) / 2) := fun i => by ring
        simp_rw [hcomb, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      -- Match linear term with t * ∑ i, u i * dI_k (zstar p) k i!
      have hderiv_val : ∀ i : Fin M,
          dI_k (zstar p) k i =
          (∑ y : Fin k.1 → Bool,
            ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
             (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (-log2 (Qs.pmf y))) -
          ((shannonEntropy (dmcRow W (e i).1) + shannonEntropy (dmcRow W (bitNeg (e i).1))) / 2 -
           (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2) := fun i =>
        (hdI_k_hasDeriv (zstar p) hz k i).deriv
      unfold fixedLenMI
      rw [mutualInfo_eq_entropy_output_sub W Pt, mutualInfo_eq_entropy_output_sub W Pstar]
      have hterm1 : ∑ y : Fin k.1 → Bool, (Qt.pmf y - Qs.pmf y) * (-log2 (Qs.pmf y)) =
          t * ∑ i : Fin M, u i * ∑ y : Fin k.1 → Bool,
            ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
             (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (-log2 (Qs.pmf y)) := by
        have hswap : ∑ y : Fin k.1 → Bool, (Qt.pmf y - Qs.pmf y) * (-log2 (Qs.pmf y)) =
            ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) * (∑ y : Fin k.1 → Bool, W.trans x y * (-log2 (Qs.pmf y))) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Qt, Qs, ProbDist.snd, DMC.joint, ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hswap, hlin_u]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hterm2 : (∑ x : Word n, Pt.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) -
          (∑ x : Word n, Pstar.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) =
          t * ∑ i : Fin M, u i *
            ((shannonEntropy (dmcRow W (e i).1) + shannonEntropy (dmcRow W (bitNeg (e i).1))) / 2 -
             (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2) := by
        have hsub : (∑ x : Word n, Pt.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) -
            (∑ x : Word n, Pstar.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) =
            ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) * shannonEntropy (dmcRow W x) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by unfold shannonEntropy dmcRow; ring
        rw [hsub, hlin_u]
      have hrhs : t * ∑ i : Fin M, u i * dI_k (zstar p) k i =
          (t * ∑ i : Fin M, u i * ∑ y : Fin k.1 → Bool,
            ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
             (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (-log2 (Qs.pmf y))) -
          (t * ∑ i : Fin M, u i *
            ((shannonEntropy (dmcRow W (e i).1) + shannonEntropy (dmcRow W (bitNeg (e i).1))) / 2 -
             (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2)) := by
        simp_rw [hderiv_val, mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [hrhs, ← hterm1, ← hterm2]
      change (shannonEntropy Qt - ∑ x : Word n, Pt.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) -
          (shannonEntropy Qs - ∑ x : Word n, Pstar.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) =
          (∑ y : Fin k.1 → Bool, (Qt.pmf y - Qs.pmf y) * (-log2 (Qs.pmf y))) -
          ((∑ x : Word n, Pt.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y)) -
           (∑ x : Word n, Pstar.pmf x * ∑ y : Fin k.1 → Bool, negPLogP (W.trans x y))) -
          klDivergence Qt Qs
      linarith [hH_id]
    -- Sum hMI_exact over k with weights binomP k.1 p; linear term vanishes by hstat!
    have hlinear_zero : ∑ k : Fin (n + 1), binomP k.1 p * (t * ∑ i : Fin M, u i * dI_k (zstar p) k i) = 0 := by
      have hre : ∑ k : Fin (n + 1), binomP k.1 p * (t * ∑ i : Fin M, u i * dI_k (zstar p) k i) =
          t * ∑ i : Fin M, u i * (∑ k : Fin (n + 1), binomP k.1 p * dI_k (zstar p) k i) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hre]
      have h0 : ∀ i : Fin M, ∑ k : Fin (n + 1), binomP k.1 p * dI_k (zstar p) k i = 0 := fun i => by
        rw [← (hΦ_z_deriv p hp p i).deriv]; exact hstat p hp i
      simp [h0]
    -- Lower bound the k = n KL term: D_KL(Pt ‖ Pstar) ≥ t² / (3 α ln 2) * ∑ i, (u i)²!
    have hKL_last : t ^ 2 / (3 * α_fn p * Real.log 2) * (∑ i : Fin M, (u i) ^ 2) ≤
        klDivergence ((fixedLenChannel n n le_rfl).joint Pt).snd ((fixedLenChannel n n le_rfl).joint Pstar).snd := by
      -- For k = n, fixedLenChannel n n is the identity channel!
      have hid_ch : ∀ P : ProbDist (Word n), ((fixedLenChannel n n le_rfl).joint P).snd = P := fun P => by
        apply probDist_ext; intro y
        simp only [ProbDist.snd, DMC.joint, fixedLenChannel, Nat.choose_self, Nat.cast_one, div_one]
        rw [Finset.sum_eq_single y]
        · have h1 : subseqCount (List.ofFn y) (List.ofFn y) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hf : Finset.univ.filter (fun D : Fin n → Bool => applyMask y D = List.ofFn y) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hmask
                have hcard : (Finset.univ.filter (fun j : Fin n => D j = true)).card = n := by
                  rw [← length_applyMask y D, hmask, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                exact funext fun j => (Finset.mem_filter.mp ((Finset.ext_iff.mp hall j).mpr (Finset.mem_univ j))).2
              · rintro rfl; simp [applyMask, List.ofFn_eq_map]
            rw [hf, Finset.card_singleton]
          rw [h1]; simp
        · intro x _ hx
          have h0 : subseqCount (List.ofFn x) (List.ofFn y) = 0 := by
            by_contra hne
            have hpos : 0 < subseqCount (List.ofFn x) (List.ofFn y) := Nat.pos_of_ne_zero hne
            rw [subseqCount_eq_card_masks, Finset.card_pos] at hpos
            obtain ⟨D, hD⟩ := hpos
            have hmask := (Finset.mem_filter.mp hD).2
            have hcard : (Finset.univ.filter (fun j : Fin n => D j = true)).card = n := by
              rw [← length_applyMask x D, hmask, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            have hDtrue : D = fun _ => true := funext fun j =>
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hall j).mpr (Finset.mem_univ j))).2
            subst hDtrue
            exact hx (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask))
          rw [h0]; simp
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hid_ch Pt, hid_ch Pstar]
      -- Use kl_integrand_quad_lb on every x : Word n (since |Pt.pmf x - Pstar.pmf x| ≤ Pstar.pmf x / 2)!
      have hterm_lb : ∀ x : Word n,
          (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) ≤
          (if Pt.pmf x ≤ 0 then 0 else Pt.pmf x * log2 (Pt.pmf x / Pstar.pmf x)) -
            (Pt.pmf x - Pstar.pmf x) / Real.log 2 := fun x => by
        have hclose : |Pt.pmf x - Pstar.pmf x| ≤ Pstar.pmf x / 2 := by
          dsimp only [Pt, Pstar, symDistOfZ]
          have hsum_zt : ∑ i : Fin M, zt i = (∑ i : Fin M, zstar p i) + t * ∑ i : Fin M, u i := by
            dsimp [zt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          by_cases h0 : x = zeroWord n ∨ x = oneWord n
          · rw [if_pos h0, if_pos h0, hsum_zt]
            have : (1 - (∑ i, zstar p i + t * ∑ i, u i)) / 2 - (1 - ∑ i, zstar p i) / 2 = -(t * ∑ i, u i) / 2 := by ring
            rw [this, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith
          · rw [if_neg h0, if_neg h0]
            by_cases h1 : x ∈ nonconstHalf n hn
            · rw [dif_pos h1, dif_pos h1]; dsimp [zt]
              have : (zstar p (e.symm ⟨x, h1⟩) + t * u (e.symm ⟨x, h1⟩)) / 2 - zstar p (e.symm ⟨x, h1⟩) / 2 =
                  t * u (e.symm ⟨x, h1⟩) / 2 := by ring
              rw [this, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [htu_le (e.symm ⟨x, h1⟩)]
            · rw [dif_neg h1, dif_neg h1]
              have h2 : bitNeg x ∈ nonconstHalf n hn := by
                push_neg at h0; simp only [nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
                cases hx0 : x ⟨0, by omega⟩
                · refine ⟨by simp [bitNeg, hx0], ?_⟩
                  intro heq; apply h0.1; funext j; have := congr_fun heq j; simp [bitNeg, oneWord] at this; exact this
                · exact absurd ⟨hx0, h0.2⟩ h1
              rw [dif_pos h2, dif_pos h2]; dsimp [zt]
              have : (zstar p (e.symm ⟨bitNeg x, h2⟩) + t * u (e.symm ⟨bitNeg x, h2⟩)) / 2 - zstar p (e.symm ⟨bitNeg x, h2⟩) / 2 =
                  t * u (e.symm ⟨bitNeg x, h2⟩) / 2 := by ring
              rw [this, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [htu_le (e.symm ⟨bitNeg x, h2⟩)]
        have hPsp : 0 < Pstar.pmf x := by
          obtain ⟨_, _, hmin⟩ := hzstar_spec p hp
          have := hmin x
          have h2p : 0 < (2 : ℝ) ^ (-(n : ℝ) * p ^ (1 - (n : ℤ))) := Real.rpow_pos_of_pos (by norm_num) _
          linarith
        have hPtp : 0 < Pt.pmf x := by linarith [(abs_le.mp hclose).1]
        rw [if_neg (not_le.mpr hPtp)]
        exact kl_integrand_quad_lb hPsp hclose
      have hsum_diff0 : ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) / Real.log 2 = 0 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Pt.sum_one, Pstar.sum_one, sub_self, zero_div]
      have hkl_ge_sum : ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) ≤
          klDivergence Pt Pstar := by
        have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm_lb x
        rw [Finset.sum_sub_distrib, hsum_diff0, sub_zero] at h1
        exact h1
      -- Restrict the nonnegative sum to nonconstHalf n hn (each x = e i contributes (t u_i / 2)^2 / (3 (z*_i / 2) ln 2) = t^2 u_i^2 / (6 z*_i ln 2),
      -- and bitNeg x contributes the exact same amount, giving t^2 u_i^2 / (3 z*_i ln 2) ≥ t^2 u_i^2 / (3 α ln 2)!)
      let S1 : Finset (Word n) := nonconstHalf n hn
      let S2 : Finset (Word n) := (nonconstHalf n hn).image bitNeg
      have hS12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
        simp only [S2, Finset.mem_image, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        obtain ⟨y, ⟨hy0, _⟩, rfl⟩ := hx2; simp [bitNeg, hy0] at hx1
      have hsub_sum : ∑ x ∈ S1 ∪ S2, (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) ≤
          ∑ x : Word n, (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => by
          have := Pstar.nonneg x; have := Real.log_pos one_lt_two; positivity
      have hS1_eq : ∑ x ∈ S1, (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) =
          ∑ i : Fin M, (t * u i) ^ 2 / (6 * zstar p i * Real.log 2) := by
        refine Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => congr_arg Subtype.val (e.symm.injective h))
          (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
          (fun x hx => ?_)
        have hnot0 : ¬(x = zeroWord n ∨ x = oneWord n) := by
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rintro (rfl | rfl)
          · simp [zeroWord] at hx
          · exact hx.2 rfl
        dsimp only [Pt, Pstar, symDistOfZ]
        rw [if_neg hnot0, if_neg hnot0, dif_pos hx, dif_pos hx]; dsimp only [zt]
        have hzp : zstar p (e.symm ⟨x, hx⟩) ≠ 0 := (hz.1 _).ne'
        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hzp, hl]; ring
      have hS2_eq : ∑ x ∈ S2, (Pt.pmf x - Pstar.pmf x) ^ 2 / (3 * Pstar.pmf x * Real.log 2) =
          ∑ i : Fin M, (t * u i) ^ 2 / (6 * zstar p i * Real.log 2) := by
        rw [Finset.sum_image (fun a _ b _ h => bitNeg_involutive.injective h)]
        refine Finset.sum_bij (fun (x : Word n) (hx : x ∈ S1) => e.symm ⟨x, hx⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => congr_arg Subtype.val (e.symm.injective h))
          (fun i _ => ⟨(e i).1, (e i).2, by simp⟩)
          (fun x hx => ?_)
        have hmem2 : bitNeg x ∈ S2 := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hnot0 : ¬(bitNeg x = zeroWord n ∨ bitNeg x = oneWord n) := by
          simp only [S1, nonconstHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rintro (h | h)
          · apply hx.2; funext j; have := congr_fun h j; simp [bitNeg, zeroWord, oneWord] at this ⊢; exact this
          · have := congr_fun h ⟨0, by omega⟩; simp [bitNeg, oneWord, hx.1] at this
        have hnot1 : bitNeg x ∉ nonconstHalf n hn := fun h => Finset.disjoint_left.mp hS12 h hmem2
        have hmem1 : bitNeg (bitNeg x) ∈ nonconstHalf n hn := by rw [bitNeg_involutive]; exact hx
        have heq_sub : (⟨bitNeg (bitNeg x), hmem1⟩ : {w : Word n // w ∈ nonconstHalf n hn}) = ⟨x, hx⟩ :=
          Subtype.ext (bitNeg_involutive x)
        simp only [Pt, Pstar, symDistOfZ, if_neg hnot0, dif_neg hnot1, dif_pos hmem1, heq_sub, zt]
        have hzp : zstar p (e.symm ⟨x, hx⟩) ≠ 0 := (hz.1 _).ne'
        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hzp, hl]; ring
      have hcomb_i : ∑ i : Fin M, (t * u i) ^ 2 / (3 * zstar p i * Real.log 2) ≥
          t ^ 2 / (3 * α_fn p * Real.log 2) * ∑ i : Fin M, (u i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hzi_le : zstar p i ≤ α_fn p :=
          Finset.single_le_sum (fun j _ => (hz.1 j).le) (Finset.mem_univ i)
        have h1 : (t * u i) ^ 2 / (3 * α_fn p * Real.log 2) ≤ (t * u i) ^ 2 / (3 * zstar p i * Real.log 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by have := hz.1 i; have := Real.log_pos one_lt_two; positivity)
            (by have := Real.log_pos one_lt_two; nlinarith)
        calc t ^ 2 / (3 * α_fn p * Real.log 2) * (u i) ^ 2
            = (t * u i) ^ 2 / (3 * α_fn p * Real.log 2) := by ring
          _ ≤ (t * u i) ^ 2 / (3 * zstar p i * Real.log 2) := h1
      rw [Finset.sum_union hS12, hS1_eq, hS2_eq, ← Finset.sum_add_distrib] at hsub_sum
      have hadd2 : ∑ i : Fin M, ((t * u i) ^ 2 / (6 * zstar p i * Real.log 2) +
          (t * u i) ^ 2 / (6 * zstar p i * Real.log 2)) =
          ∑ i : Fin M, (t * u i) ^ 2 / (3 * zstar p i * Real.log 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hadd2] at hsub_sum
      linarith
    -- Put all k together: symPhi(zt, p) - symPhi(z*, p) = -∑ k P_k(p) D_KL(Q_{k,t} ‖ Q_{k,*}) ≤ -p^n D_KL(Pt ‖ P*)!
    have hdiff_phi : symPhi hn e zt p - symPhi hn e (zstar p) p =
        -∑ k : Fin (n + 1), binomP k.1 p *
          klDivergence ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pt).snd
            ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pstar).snd := by
      unfold symPhi; rw [dif_pos hzt_open, dif_pos hz, ← Finset.sum_sub_distrib]
      have h1 : ∀ k : Fin (n + 1),
          binomP k.1 p * fixedLenMI Pt k.1 (Nat.lt_succ_iff.mp k.2) -
          binomP k.1 p * fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) =
          binomP k.1 p * (t * ∑ i : Fin M, u i * dI_k (zstar p) k i) -
          binomP k.1 p * klDivergence ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pt).snd
            ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pstar).snd := fun k => by
        rw [← mul_sub, hMI_exact k]; ring
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, hlinear_zero, zero_sub]
    have hkl_sum_ge : p ^ n * (t ^ 2 / (3 * α_fn p * Real.log 2) * ∑ i : Fin M, (u i) ^ 2) ≤
        ∑ k : Fin (n + 1), binomP k.1 p *
          klDivergence ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pt).snd
            ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pstar).snd := by
      have hnn : ∀ k : Fin (n + 1), 0 ≤ binomP k.1 p *
          klDivergence ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pt).snd
            ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pstar).snd := fun k => by
        refine mul_nonneg (by dsimp [binomP]; have := hp.1; have := hp.2; positivity) ?_
        refine klDivergence_nonneg _ _ fun y hy => ?_
        -- Q_{k,*} has full support so hy is impossible
        exfalso
        let W := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
        let x : Word n := fun j => if h : j.1 < k.1 then y ⟨j.1, h⟩ else false
        let D : Fin n → Bool := fun j => decide (j.1 < k.1)
        have hmask : applyMask x D = List.ofFn y := by
          unfold applyMask; rw [finRange_filter_lt n k.1 (Nat.lt_succ_iff.mp k.2), List.map_map]
          apply List.ext_getElem (by simp); intro j _ hj2; simp only [List.length_ofFn] at hj2; simp [x, hj2]
        have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y) := by
          rw [subseqCount_eq_card_masks, Finset.card_pos]; exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
        have hW_pos : 0 < W.trans x y := div_pos (Nat.cast_pos.mpr hcnt) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)))
        have hP_pos : 0 < Pstar.pmf x := by
          obtain ⟨_, _, hmin⟩ := hzstar_spec p hp
          have := hmin x; have : 0 < (2 : ℝ) ^ (-(n : ℝ) * p ^ (1 - (n : ℤ))) := Real.rpow_pos_of_pos (by norm_num) _; linarith
        have hQ_pos : 0 < (W.joint Pstar).snd.pmf y :=
          lt_of_lt_of_le (mul_pos hP_pos hW_pos) (Finset.single_le_sum (fun x' _ => mul_nonneg (Pstar.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x))
        exact hQ_pos.ne' hy
      have hsingle := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ (Fin.last n))
      have hlast_p : binomP (Fin.last n).1 p = p ^ n := by simp [binomP]
      rw [hlast_p] at hsingle
      exact (mul_le_mul_of_nonneg_left hKL_last (pow_nonneg hp.1.le n)).trans hsingle
    have hlam_eq : (lam p / 2) * t ^ 2 * (∑ i : Fin M, (u i) ^ 2) =
        p ^ n * (t ^ 2 / (3 * α_fn p * Real.log 2) * ∑ i : Fin M, (u i) ^ 2) := by
      dsimp [lam]; ring
    linarith
  have hOpen : IsOpen {x : ℝ × (Fin M → ℝ) | inOpenSimplex x.2} :=
    (isOpen_openSimplex M).preimage continuous_snd
  have hMem (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
      (p, zstar p) ∈ {x : ℝ × (Fin M → ℝ) | inOpenSimplex x.2} :=
    Classical.choose (hzstar_spec p hp)
  obtain ⟨hRegular, hsand⟩ := stationary_envelope_second_deriv
    (fun x => symPhi hn e x.2 x.1) (J n) zstar Φ_pp Φ_zp lam _ hOpen
    (symPhi_contDiffOn hn e) hzstar_cont hMem hV_eq hΦ_pp_deriv hΦ_zp_deriv hstat hlam_pos
    (fun p hp u => by
      obtain ⟨δ, hδ, hloc⟩ := hstrong_conc p hp u
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht using hloc t ht)
  refine ⟨hRegular, ?_⟩
  -- Step A: Exponential suppression α(p) ≤ e * 2^{-c_n / p} for small p > 0!
  have hα_exp : ∃ c_n > 0, ∀ᶠ p : ℝ in 𝓝[>] 0, α_fn p ≤ Real.exp 1 * (2 : ℝ) ^ (-c_n / p) := by
    -- For t = n p ∈ (0, 1/2], P* achieves J_n(p) ≥ B_n(p), and by Curvature upper bound:
    -- 0 ≤ I(P*) - B_n(p) ≤ t² b [log₂(1/b) + M' - a_n / t], so b ≤ 2^{M'} * 2^{-a_n / (n p)}!
    -- Even simpler and self-contained: for p ∈ (0, 1/(2n)],
    --   I_1(P*) ≤ 1 - α h_2(1/n) and I_k(P*) ≤ 1 + h_2(α) + (k - 1) α ≤ 1 + (α log₂(1/α) + α log₂ e) + n α,
    --   so 0 ≤ -P_1 α h_2(1/n) + (∑_{k ≥ 2} P_k) (α log₂(1/α) + (log₂ e + n) α)
    --   ⇒ P_1 h_2(1/n) / (∑_{k ≥ 2} P_k) ≤ log₂(1/α) + log₂ e + n!
    --   Since P_1 = n p (1 - p)^{n-1} ≥ (n/2) p and ∑_{k ≥ 2} P_k ≤ n² p² / 2,
    --   h_2(1/n) / (n p) ≤ log₂(1/α) + log₂ e + n, so α ≤ 2^{log₂ e + n} * 2^{-h_2(1/n) / (n p)}!
    have h1n_pos : 0 < binaryEntropy (1 / (n : ℝ)) := by
      unfold binaryEntropy negPLogP log2
      have h1 : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
      have h2 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
      rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      have hl1 : Real.log (1 / (n : ℝ)) < 0 := Real.log_neg h1 (by linarith)
      have hl2 : Real.log (1 - 1 / (n : ℝ)) < 0 := Real.log_neg h2 (by linarith)
      have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have ht1 : 0 < -(1 / (n : ℝ) * (Real.log (1 / (n : ℝ)) / Real.log 2)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos hl1 hln2))
      have ht2 : 0 < -((1 - 1 / (n : ℝ)) * (Real.log (1 - 1 / (n : ℝ)) / Real.log 2)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg h2 (div_neg_of_neg_of_pos hl2 hln2))
      linarith
    let c_n : ℝ := binaryEntropy (1 / (n : ℝ)) / (2 * (n : ℝ))
    have hcn_pos : 0 < c_n := by dsimp [c_n]; positivity
    refine ⟨c_n, hcn_pos, ?_⟩
    -- Take p < min (1 / (2 n)) (c_n / (n + 1))
    let p_cut := min (1 / (2 * (n : ℝ))) (c_n / ((n : ℝ) + 1))
    have hpcut_pos : 0 < p_cut := lt_min (by positivity) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpcut_pos] with p hp
    have hp0 : 0 < p := hp.1
    have hp_small : p < 1 / (2 * (n : ℝ)) := lt_of_lt_of_le hp.2 (min_le_left _ _)
    have hp1 : p < 1 := by
      have : (2 : ℝ) * n ≥ 4 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    obtain ⟨hz, hJ, _⟩ := hzstar_spec p ⟨hp0, hp1⟩
    let Pstar := symDistOfZ hn e (zstar p) hz
    have hα0 : 0 < α_fn p := Finset.sum_pos (fun i _ => hz.1 i) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    have hα1 : α_fn p < 1 := hz.2
    -- 1. I_1(P*) ≤ 1 - α h_2(1/n)
    have hI1_le : fixedLenMI Pstar 1 (by omega) ≤ 1 - α_fn p * binaryEntropy (1 / (n : ℝ)) := by
      let W1 := fixedLenChannel n 1 (by omega)
      unfold fixedLenMI; rw [mutualInfo_eq_entropy_output_sub W1 Pstar]
      have hHY : shannonEntropy (W1.joint Pstar).snd ≤ 1 := by
        have h := shannonEntropy_le_log2_card (W1.joint Pstar).snd
        have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
        rw [hcard] at h; unfold log2 at h; rw [div_self (Real.log_pos one_lt_two).ne'] at h; exact h
      have hHcond : α_fn p * binaryEntropy (1 / (n : ℝ)) ≤
          ∑ x : Word n, Pstar.pmf x * ∑ y : Fin 1 → Bool, negPLogP (W1.trans x y) := by
        -- For every nonconstant word x (not 0^n, 1^n), its weight w ∈ [1, n-1], so H(W1(·|x)) = h_2(w/n) ≥ h_2(1/n)!
        have hrow_ge : ∀ x : Word n, x ≠ zeroWord n → x ≠ oneWord n →
            binaryEntropy (1 / (n : ℝ)) ≤ ∑ y : Fin 1 → Bool, negPLogP (W1.trans x y) := fun x hx0 hx1 => by
          let w := (Finset.univ.filter (fun j : Fin n => x j = true)).card
          have hw1 : 1 ≤ w := by
            by_contra h; push_neg at h
            have hw0 : w = 0 := by omega
            apply hx0; funext j; simp only [zeroWord]
            by_contra hjt
            have hjt' : x j = true := by cases h' : x j <;> simp [h'] at hjt ⊢
            have : j ∈ Finset.univ.filter (fun r : Fin n => x r = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt'⟩
            have := Finset.card_pos.mpr ⟨j, this⟩; omega
          have hwn : w ≤ n - 1 := by
            by_contra h; push_neg at h
            have hwn' : w = n := le_antisymm ((Finset.card_le_univ _).trans (by simp)) (by omega)
            have hall := Finset.eq_of_subset_of_card_le
              (Finset.filter_subset (fun r : Fin n => x r = true) Finset.univ)
              (by rw [Finset.card_univ, Fintype.card_fin]; exact hwn'.ge)
            apply hx1; funext j; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall j).mpr (Finset.mem_univ j))).2
          have hrow_eq : ∑ y : Fin 1 → Bool, negPLogP (W1.trans x y) = binaryEntropy ((w : ℝ) / (n : ℝ)) := by
            have hne : zeroWord 1 ≠ oneWord 1 := fun h => by simpa [zeroWord, oneWord] using congr_fun h 0
            have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) = {zeroWord 1, oneWord 1} := by
              ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              cases hy : y 0
              · left; funext j; fin_cases j; exact hy
              · right; funext j; fin_cases j; exact hy
            rw [huniv1, Finset.sum_pair hne]
            have ht1 : W1.trans x (oneWord 1) = (w : ℝ) / (n : ℝ) := by
              simp only [W1, fixedLenChannel, Nat.choose_one_right]
              congr 1
              have hof1 : List.ofFn (oneWord 1) = [true] := by decide
              rw [hof1, subseqCount_singleton]
              have hcnt : List.count true (List.ofFn x) = w := by
                dsimp only [w]
                rw [List.count_eq_length_filter, List.ofFn_eq_map]
                rw [List.filter_map, List.length_map]
                have hnd : ((List.finRange n).filter ((fun b : Bool => b == true) ∘ x)).Nodup :=
                  (List.nodup_finRange n).filter _
                rw [← List.toFinset_card_of_nodup hnd]
                congr 1; ext i; simp
              exact_mod_cast hcnt
            have ht0 : W1.trans x (zeroWord 1) = 1 - (w : ℝ) / (n : ℝ) := by
              have hsum := W1.sum_one x; rw [huniv1, Finset.sum_pair hne, ht1] at hsum; linarith
            rw [ht0, ht1]; unfold binaryEntropy; ring
          rw [hrow_eq]
          -- binaryEntropy (w / n) ≥ binaryEntropy (1 / n) since 1/n ≤ w/n ≤ 1 - 1/n!
          have hq_lo : 1 / (n : ℝ) ≤ (w : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hw1) hn_pos.le
          have hq_hi : (w : ℝ) / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
            rw [show (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp [hn_pos.ne']]
            apply div_le_div_of_nonneg_right _ hn_pos.le
            have : (w : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hwn
            rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
          -- By concavity of binaryEntropy on [0, 1] and symmetry h_2(1 - t) = h_2(t):
          -- w/n = λ (1/n) + (1 - λ)(1 - 1/n) for λ ∈ [0, 1], so h_2(w/n) ≥ h_2(1/n)!
          have hsym_h2 : binaryEntropy (1 - 1 / (n : ℝ)) = binaryEntropy (1 / (n : ℝ)) := by
            unfold binaryEntropy; ring_nf
          by_cases hn2 : n = 2
          · have hw_eq : w = 1 := by omega
            rw [hw_eq, Nat.cast_one]
          · have hn3 : 3 ≤ n := by omega
            have hden_pos : 0 < 1 - 2 / (n : ℝ) := by
              have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
              rw [sub_pos, div_lt_one hn_pos]; linarith
            let lam_c : ℝ := (1 - 1 / (n : ℝ) - (w : ℝ) / (n : ℝ)) / (1 - 2 / (n : ℝ))
            have hl0 : 0 ≤ lam_c := div_nonneg (by linarith) hden_pos.le
            have hl1 : lam_c ≤ 1 := by
              dsimp only [lam_c]; rw [div_le_one hden_pos]
              have : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
              linarith
            have hconv : (w : ℝ) / (n : ℝ) = lam_c * (1 / (n : ℝ)) + (1 - lam_c) * (1 - 1 / (n : ℝ)) := by
              have hnm2 : (n : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
              dsimp only [lam_c]; field_simp [hden_pos.ne', hn_pos.ne', hnm2]; ring
            let Pa : ProbDist Bool :=
              { pmf := fun b => if b then 1 / (n : ℝ) else 1 - 1 / (n : ℝ)
                nonneg := fun b => by
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg, div_le_one hn_pos]
                    exact_mod_cast (by omega : 1 ≤ n)
                  · simp only [↓reduceIte]; positivity
                sum_one := by simp }
            let Pb : ProbDist Bool :=
              { pmf := fun b => if b then 1 - 1 / (n : ℝ) else 1 / (n : ℝ)
                nonneg := fun b => by
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
                  · simp only [↓reduceIte, sub_nonneg, div_le_one hn_pos]
                    exact_mod_cast (by omega : 1 ≤ n)
                sum_one := by simp }
            have hconc : lam_c * shannonEntropy Pa + (1 - lam_c) * shannonEntropy Pb ≤
                shannonEntropy (mixDist lam_c hl0 hl1 Pa Pb) := by
              by_cases h0 : lam_c = 0
              · have hmix0 : mixDist lam_c hl0 hl1 Pa Pb = Pb := by apply probDist_ext; intro b; simp [mixDist, h0]
                rw [hmix0, h0]; ring_nf; exact le_rfl
              · by_cases h1 : lam_c = 1
                · have hmix1 : mixDist lam_c hl0 hl1 Pa Pb = Pa := by apply probDist_ext; intro b; simp [mixDist, h1]
                  rw [hmix1, h1]; ring_nf; exact le_rfl
                · by_cases hab : Pa = Pb
                  · have hmixe : mixDist lam_c hl0 hl1 Pa Pb = Pa := by
                      apply probDist_ext; intro b; simp [mixDist, hab]; ring
                    rw [hmixe, hab]; ring_nf; exact le_rfl
                  · exact (shannonEntropy_strictConcave (lt_of_le_of_ne hl0 (Ne.symm h0))
                      (lt_of_le_of_ne hl1 h1) hab).le
            have hHa : shannonEntropy Pa = binaryEntropy (1 / (n : ℝ)) := by
              unfold shannonEntropy binaryEntropy Pa; simp [Fintype.sum_bool]
            have hHb : shannonEntropy Pb = binaryEntropy (1 / (n : ℝ)) := by
              unfold shannonEntropy binaryEntropy Pb; simp [Fintype.sum_bool]; ring
            have hHm : shannonEntropy (mixDist lam_c hl0 hl1 Pa Pb) = binaryEntropy ((w : ℝ) / (n : ℝ)) := by
              unfold shannonEntropy binaryEntropy mixDist Pa Pb
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
              have h1 : lam_c * (1 / (n : ℝ)) + (1 - lam_c) * (1 - 1 / (n : ℝ)) = (w : ℝ) / (n : ℝ) := hconv.symm
              have h2 : lam_c * (1 - 1 / (n : ℝ)) + (1 - lam_c) * (1 / (n : ℝ)) = 1 - (w : ℝ) / (n : ℝ) := by linarith
              rw [h1, h2]
            rw [hHa, hHb, hHm] at hconc; linarith
        have hsum_nonconst : ∑ x ∈ Finset.univ \ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x = α_fn p := by
          have h1 : ∑ x : Word n, Pstar.pmf x = (∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x) +
              ∑ x ∈ Finset.univ \ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x :=
            (Finset.sum_add_sum_compl _ _).symm
          have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
          have hpair : ∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x = 1 - α_fn p := by
            rw [Finset.sum_pair h01]; simp [Pstar, symDistOfZ, α_fn]; ring
          linarith [Pstar.sum_one]
        calc α_fn p * binaryEntropy (1 / (n : ℝ))
            = ∑ x ∈ Finset.univ \ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x * binaryEntropy (1 / (n : ℝ)) := by
                rw [← Finset.sum_mul, hsum_nonconst]
          _ ≤ ∑ x ∈ Finset.univ \ ({zeroWord n, oneWord n} : Finset (Word n)),
                Pstar.pmf x * ∑ y : Fin 1 → Bool, negPLogP (W1.trans x y) := by
                refine Finset.sum_le_sum fun x hx => ?_
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hx
                exact mul_le_mul_of_nonneg_left (hrow_ge x hx.1 hx.2) (Pstar.nonneg x)
          _ ≤ ∑ x : Word n, Pstar.pmf x * ∑ y : Fin 1 → Bool, negPLogP (W1.trans x y) :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (Pstar.nonneg x)
                  (Finset.sum_nonneg fun y _ => negPLogP_nonneg
                    ((Finset.single_le_sum (fun y' _ => W1.nonneg x y') (Finset.mem_univ y)).trans_eq (W1.sum_one x)))
      linarith
    -- 2. For k ≥ 2, I_k(P*) ≤ 1 + binaryEntropy (α_fn p) + k * α_fn p (since mixed output mass m_k ≤ α_fn p)!
    have hIk_le : ∀ k : Fin (n + 1), 2 ≤ k.1 →
        fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) ≤ 1 + (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) := fun k hk2 => by
      let Wk := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
      let Qk := (Wk.joint Pstar).snd
      have hmi_le_H : fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) ≤ shannonEntropy Qk := mutualInfo_le_entropy_snd _
      -- Constant outputs Sconst = {0^k, 1^k} have total mass ≥ 1 - α_fn p, so nonconstant outputs have mass mk ≤ α_fn p!
      let Sconst : Finset (Fin k.1 → Bool) := {zeroWord k.1, oneWord k.1}
      let mk : ℝ := ∑ y ∈ Sconstᶜ, Qk.pmf y
      have hmk_nn : 0 ≤ mk := Finset.sum_nonneg fun y _ => Qk.nonneg y
      have hmk_le : mk ≤ α_fn p := by
        have hconst_ge : 1 - α_fn p ≤ ∑ y ∈ Sconst, Qk.pmf y := by
          have h01k : zeroWord k.1 ≠ oneWord k.1 := fun h => by
            simpa [zeroWord, oneWord] using congr_fun h ⟨0, by omega⟩
          rw [Finset.sum_pair h01k]
          have h0 : Pstar.pmf (zeroWord n) ≤ Qk.pmf (zeroWord k.1) := by
            have hw : Wk.trans (zeroWord n) (zeroWord k.1) = 1 := by
              simp only [Wk, fixedLenChannel, list_ofFn_zeroWord, subseqCount_const_self]
              exact div_self (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))).ne'
            have h1 := Finset.single_le_sum (fun x _ => mul_nonneg (Pstar.nonneg x) (Wk.nonneg x (zeroWord k.1))) (Finset.mem_univ (zeroWord n))
            simpa [Qk, ProbDist.snd, DMC.joint, hw] using h1
          have h1 : Pstar.pmf (oneWord n) ≤ Qk.pmf (oneWord k.1) := by
            have hw : Wk.trans (oneWord n) (oneWord k.1) = 1 := by
              simp only [Wk, fixedLenChannel, list_ofFn_oneWord, subseqCount_const_self]
              exact div_self (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))).ne'
            have h2 := Finset.single_le_sum (fun x _ => mul_nonneg (Pstar.nonneg x) (Wk.nonneg x (oneWord k.1))) (Finset.mem_univ (oneWord n))
            simpa [Qk, ProbDist.snd, DMC.joint, hw] using h2
          have hp01 : Pstar.pmf (zeroWord n) + Pstar.pmf (oneWord n) = 1 - α_fn p := by
            simp [Pstar, symDistOfZ, α_fn]; ring
          linarith
        have htot := Qk.sum_one
        rw [← Finset.sum_add_sum_compl Sconst Qk.pmf] at htot
        linarith
      have hH_le : shannonEntropy Qk ≤ 1 + binaryEntropy mk + (k.1 : ℝ) * mk := by
        unfold shannonEntropy
        rw [← Finset.sum_add_sum_compl Sconst]
        have h1 : ∑ y ∈ Sconst, negPLogP (Qk.pmf y) ≤ (1 - mk) * 1 + negPLogP (1 - mk) := by
          have hsum_c : ∑ y ∈ Sconst, Qk.pmf y = 1 - mk := by
            have := Qk.sum_one; rw [← Finset.sum_add_sum_compl Sconst Qk.pmf] at this; linarith
          have h01k : zeroWord k.1 ≠ oneWord k.1 := fun h => by
            simpa [zeroWord, oneWord] using congr_fun h ⟨0, by omega⟩
          have hcard2 : (Sconst.card : ℝ) = 2 := by rw [Finset.card_pair h01k]; norm_num
          have hle := sum_negPLogP_le_mul_log2_card Sconst (fun y => Qk.pmf y) (fun y _ => Qk.nonneg y)
          rw [hsum_c, hcard2, show log2 2 = 1 by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'] at hle
          exact hle
        have h2 : ∑ y ∈ Sconstᶜ, negPLogP (Qk.pmf y) ≤ mk * (k.1 : ℝ) + negPLogP mk := by
          have hle := sum_negPLogP_le_mul_log2_card Sconstᶜ (fun y => Qk.pmf y) (fun y _ => Qk.nonneg y)
          change ∑ y ∈ Sconstᶜ, negPLogP (Qk.pmf y) ≤ mk * log2 (Sconstᶜ.card : ℝ) + negPLogP mk at hle
          have hcard_le : (Sconstᶜ.card : ℝ) ≤ (2 : ℝ) ^ k.1 := by
            have : Sconstᶜ.card ≤ Fintype.card (Fin k.1 → Bool) := Finset.card_le_univ _
            have h2 : Fintype.card (Fin k.1 → Bool) = 2 ^ k.1 := by simp
            exact_mod_cast this.trans_eq h2
          by_cases hmk0 : mk = 0
          · rw [hmk0] at hle ⊢; simp [negPLogP] at hle ⊢; exact hle
          · have hmk_pos : 0 < mk := lt_of_le_of_ne hmk_nn (Ne.symm hmk0)
            have hS_pos : (0 : ℝ) < Sconstᶜ.card := by
              by_contra h; push_neg at h
              have h0 : Sconstᶜ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast h))
              have : mk = 0 := by dsimp [mk]; rw [h0, Finset.sum_empty]
              exact hmk0 this
            have hlog_le : log2 (Sconstᶜ.card : ℝ) ≤ (k.1 : ℝ) := by
              unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
              have := Real.log_le_log hS_pos hcard_le; rw [Real.log_pow] at this; linarith
            nlinarith
        have hbin : negPLogP mk + negPLogP (1 - mk) = binaryEntropy mk := rfl
        linarith
      -- Bound binaryEntropy mk ≤ α_fn p * log2 (1 / α_fn p) + log2 e * α_fn p!
      have hbin_le : binaryEntropy mk ≤ α_fn p * log2 (1 / α_fn p) + log2 (Real.exp 1) * α_fn p := by
        -- Using negPLogP (1 - mk) ≤ mk * log2 e and negPLogP mk ≤ mk * log2 (1/α) + α / (e ln 2)?
        -- Better: for 0 ≤ mk ≤ α ≤ 1, -(1 - mk) log₂(1 - mk) ≤ mk log₂ e, and
        -- mk log₂(1 / mk) = mk log₂(1 / α) + α * (mk/α) log₂(α/mk) ≤ α log₂(1/α) + α / (e ln 2) ≤ α log₂(1/α) + α log₂ e?
        -- Even simpler: binaryEntropy_split_ub with b = α_fn p gives:
        -- binaryEntropy mk ≤ mk * (log2 (1/α) + log2 e) + α / (e ln 2) ≤ α * log2 (1/α) + (log2 e + 1/(e ln 2)) * α!
        -- Actually even cleaner: log₂(e) > 1/(e ln 2) is FALSE? Wait: log₂(e) = 1/ln 2 ≈ 1.44, and 1/(e ln 2) ≈ 0.53!
        -- Wait: we only need binaryEntropy mk ≤ α * log2 (1/α) + (log2 e + 1) * α (just put + 1 in the constant)!
        -- Let's check: -(1 - mk) log(1 - mk) ≤ mk (since -log(1-mk) ≥ 0 and log(1-mk) ≤ -mk ⇒ -(1-mk)log(1-mk) ≤ ... wait:
        -- log(1/(1-mk)) = -log(1-mk) ≤ mk/(1-mk), so -(1-mk)log(1-mk) ≤ mk! So negPLogP (1 - mk) ≤ mk / ln 2 = mk * log2 e!
        -- And for negPLogP mk: if mk = 0, 0; if mk > 0: mk * log2 (1/mk) = mk * log2 (1/α) + mk * log2 (α/mk)
        -- ≤ α * log2 (1/α) + mk * (α/mk - 1) / ln 2 = α * log2 (1/α) + (α - mk) / ln 2!
        -- ADDING THEM: negPLogP mk + negPLogP (1 - mk) ≤ α * log2 (1/α) + (α - mk) / ln 2 + mk / ln 2 = α * log2 (1/α) + α * log2 e!!
        -- WHOA!! THE `mk / ln 2` TERMS CANCEL IDENTICALLY!!
        have h1 : negPLogP (1 - mk) ≤ mk * log2 (Real.exp 1) := by
          unfold negPLogP log2
          by_cases h1m : 1 - mk ≤ 0
          · rw [if_pos h1m, Real.log_exp]; positivity
          · rw [if_neg h1m, Real.log_exp]
            have hpos : 0 < 1 - mk := not_le.mp h1m
            have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
            rw [Real.log_inv] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
            have hsimp : (1 - mk) * ((1 - mk)⁻¹ - 1) = mk := by field_simp [hpos.ne']; ring
            rw [hsimp] at hmul
            have hdiv := div_le_div_of_nonneg_right hmul (Real.log_pos one_lt_two).le
            have hlhs : -((1 - mk) * (Real.log (1 - mk) / Real.log 2)) =
                (1 - mk) * -Real.log (1 - mk) / Real.log 2 := by ring
            have hrhs : mk * (1 / Real.log 2) = mk / Real.log 2 := by ring
            linarith
        have h2 : negPLogP mk ≤ α_fn p * log2 (1 / α_fn p) + (α_fn p - mk) * log2 (Real.exp 1) := by
          unfold negPLogP log2
          by_cases h0 : mk ≤ 0
          · rw [if_pos h0, Real.log_exp]
            have hmk0 : mk = 0 := le_antisymm h0 hmk_nn
            have hl : 0 ≤ Real.log (1 / α_fn p) := Real.log_nonneg ((one_le_div hα0).mpr hα1.le)
            have hln2 := Real.log_pos one_lt_two
            rw [hmk0, sub_zero]; positivity
          · rw [if_neg h0, Real.log_exp]
            have hmkp : 0 < mk := not_le.mp h0
            have hlog_rat := Real.log_le_sub_one_of_pos (div_pos hα0 hmkp)
            have hmul := mul_le_mul_of_nonneg_left hlog_rat hmkp.le
            have hsimp : mk * (α_fn p / mk - 1) = α_fn p - mk := by field_simp [hmkp.ne']
            rw [hsimp, Real.log_div hα0.ne' hmkp.ne'] at hmul
            have hlog_inv : Real.log (1 / α_fn p) = -Real.log (α_fn p) := by rw [one_div, Real.log_inv]
            have hln2 := Real.log_pos one_lt_two
            have hge : mk * (-Real.log (α_fn p)) ≤ α_fn p * (-Real.log (α_fn p)) := by
              have : 0 ≤ -Real.log (α_fn p) := neg_nonneg.mpr (Real.log_nonpos hα0.le hα1.le)
              nlinarith
            have htot : -(mk * Real.log mk) ≤ α_fn p * Real.log (1 / α_fn p) + (α_fn p - mk) := by
              rw [hlog_inv]; linarith
            have hdiv := div_le_div_of_nonneg_right htot hln2.le
            have hlhs : -(mk * (Real.log mk / Real.log 2)) = -(mk * Real.log mk) / Real.log 2 := by ring
            have hrhs : α_fn p * (Real.log (1 / α_fn p) / Real.log 2) + (α_fn p - mk) * (1 / Real.log 2) =
                (α_fn p * Real.log (1 / α_fn p) + (α_fn p - mk)) / Real.log 2 := by ring
            linarith
        unfold binaryEntropy; linarith
      have hk_le_n : (k.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
      nlinarith
    -- 3. Combine 0 ≤ J n p - B_const n p = ∑_{k=1}^n P_k (I_k - 1) to get α_fn p ≤ e * 2^{-c_n / p}!
    have hdiff_nn : 0 ≤ deletionChannelMI (1 - p) n Pstar - B_const n p := by
      rw [hJ]; exact sub_nonneg.mpr (B_const_le_J (by omega : 1 ≤ n) hp0.le hp1.le)
    rw [deletionChannelMI_eq_sum_fixedLenMI hp0.le hp1.le Pstar] at hdiff_nn
    have hB_sum : B_const n p = ∑ k : Fin (n + 1), if 1 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0 := by
      have htot := (binomDist n p hp0.le hp1.le).sum_one
      rw [Fin.sum_univ_succ] at htot
      have h0 : (binomDist n p hp0.le hp1.le).pmf 0 = (1 - p) ^ n := by simp [binomDist_pmf]
      have hfilt : ∑ k : Fin (n + 1), (if 1 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0) =
          ∑ k : Fin n, (binomDist n p hp0.le hp1.le).pmf k.succ := by
        rw [Fin.sum_univ_succ]; simp
      rw [hfilt]; unfold B_const; linarith
    have hI0 : fixedLenMI Pstar 0 (Nat.zero_le n) = 0 := fixedLenMI_zero Pstar
    let P1 := (binomDist n p hp0.le hp1.le).pmf ⟨1, by omega⟩
    let Pge2 := ∑ k : Fin (n + 1), if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0
    have hcomb_ineq : 0 ≤ -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ))) +
        Pge2 * (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) := by
      have hterm : ∀ k : Fin (n + 1),
          (binomDist n p hp0.le hp1.le).pmf k * fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) -
            (if 1 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0) ≤
          if k.1 = 1 then -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ)))
          else if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k *
            (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p)
          else 0 := fun k => by
        by_cases hk0 : k.1 = 0
        · have haux0 : ∀ (j : ℕ) (hj : j ≤ n), j = 0 → fixedLenMI Pstar j hj = 0 := by
            rintro _ _ rfl; exact fixedLenMI_zero Pstar
          rw [haux0 k.1 (Nat.lt_succ_iff.mp k.2) hk0]; simp [hk0]
        · by_cases hk1 : k.1 = 1
          · have haux1 : ∀ (j : ℕ) (hj : j ≤ n), j = 1 →
                fixedLenMI Pstar j hj ≤ 1 - α_fn p * binaryEntropy (1 / (n : ℝ)) := by
              rintro _ _ rfl; exact hI1_le
            have hP1_eq : (binomDist n p hp0.le hp1.le).pmf k = P1 := congr_arg _ (Fin.ext hk1)
            have hmul := mul_le_mul_of_nonneg_left (haux1 k.1 (Nat.lt_succ_iff.mp k.2) hk1)
              ((binomDist n p hp0.le hp1.le).nonneg k)
            rw [hP1_eq] at hmul ⊢
            simp only [hk1, ↓reduceIte, show (1 : ℕ) ≤ 1 by decide] at hmul ⊢
            dsimp only [P1] at *; linarith
          · have hk2 : 2 ≤ k.1 := by omega
            simp only [hk1, ↓reduceIte, hk2, show 1 ≤ k.1 by omega]
            have := mul_le_mul_of_nonneg_left (hIk_le k hk2) ((binomDist n p hp0.le hp1.le).nonneg k)
            linarith
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
      rw [Finset.sum_sub_distrib, ← hB_sum] at hsum_le
      have hrhs_eq : ∑ k : Fin (n + 1),
            (if k.1 = 1 then -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ)))
             else if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k *
               (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p)
             else 0) =
          -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ))) +
          Pge2 * (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) := by
        have hsplit : ∀ k : Fin (n + 1),
            (if k.1 = 1 then -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ)))
             else if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k *
               (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p)
             else 0) =
            (if k = ⟨1, by omega⟩ then -P1 * (α_fn p * binaryEntropy (1 / (n : ℝ))) else 0) +
            (if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0) *
              (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) := fun k => by
          by_cases hk1 : k = ⟨1, by omega⟩
          · subst hk1; simp
          · have hk1' : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
            by_cases hk2 : 2 ≤ k.1
            · simp [hk1, hk1', hk2]
            · simp [hk1, hk1', hk2]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul]
        simp only [Finset.mem_univ, ↓reduceIte]; rfl
      linarith
    -- Bounds P1 ≥ (n / 2) * p and 0 < Pge2 ≤ n² * p² / 2
    have hP1_lo : (n : ℝ) * p / 2 ≤ P1 := by
      dsimp only [P1]; rw [binomDist_pmf, Nat.choose_one_right, pow_one]
      have h1 : 1 - ((n - 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (n - 1) := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) (n - 1)
        simpa [sub_eq_add_neg] using this
      have h2 : ((n - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
        have hnp : (n : ℝ) * p < 1 / 2 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hp_small; linarith
        nlinarith
      have h3 : (1 / 2 : ℝ) ≤ (1 - p) ^ (n - 1) := by linarith
      calc (n : ℝ) * p / 2 = (n : ℝ) * p * (1 / 2) := by ring
        _ ≤ (n : ℝ) * p * (1 - p) ^ (n - 1) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hn_pos.le hp0.le)
    have hPge2_pos : 0 < Pge2 := by
      dsimp only [Pge2]
      have h2 : 0 < (binomDist n p hp0.le hp1.le).pmf ⟨2, by omega⟩ := by
        rw [binomDist_pmf]
        have : (0 : ℝ) < Nat.choose n 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
        have : 0 < 1 - p := by linarith
        positivity
      have hle := Finset.single_le_sum (f := fun k : Fin (n + 1) => if 2 ≤ k.1 then (binomDist n p hp0.le hp1.le).pmf k else 0)
        (fun k _ => by split_ifs; exact (binomDist n p hp0.le hp1.le).nonneg k; exact le_rfl) (Finset.mem_univ ⟨2, by omega⟩)
      simp only [le_refl, ↓reduceIte] at hle; linarith
    have hPge2_hi : Pge2 ≤ (n : ℝ) ^ 2 * p ^ 2 / 2 := by
      have hmom := (binom_factorial_moments (n := n) hn p).1
      have h2le : 2 * Pge2 ≤ ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
          ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) := by
        dsimp only [Pge2]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [binomDist_pmf]
        by_cases hk : 2 ≤ k.1
        · rw [if_pos hk]
          have hge2 : (2 : ℝ) ≤ (k.1 : ℝ) * ((k.1 : ℝ) - 1) := by
            have : (2 : ℝ) ≤ k.1 := Nat.cast_le.mpr hk; nlinarith
          have hnn : 0 ≤ (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          nlinarith
        · rw [if_neg hk, mul_zero]
          have : k.1 = 0 ∨ k.1 = 1 := by omega
          rcases this with h0 | h1
          · simp [h0]
          · simp [h1]
      rw [hmom] at h2le
      have hle : (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 ≤ (n : ℝ) ^ 2 * p ^ 2 := by nlinarith [sq_nonneg p]
      linarith
    -- Divide hcomb_ineq by α_fn p * Pge2 > 0!
    have hlog_ge : binaryEntropy (1 / (n : ℝ)) / ((n : ℝ) * p) - (n : ℝ) - log2 (Real.exp 1) ≤ log2 (1 / α_fn p) := by
      have h1 : P1 * binaryEntropy (1 / (n : ℝ)) ≤ Pge2 * (log2 (1 / α_fn p) + log2 (Real.exp 1) + (n : ℝ)) := by
        have hfac : α_fn p * (P1 * binaryEntropy (1 / (n : ℝ))) ≤
            α_fn p * (Pge2 * (log2 (1 / α_fn p) + log2 (Real.exp 1) + (n : ℝ))) := by linarith
        exact le_of_mul_le_mul_left hfac hα0
      have hrat : binaryEntropy (1 / (n : ℝ)) / ((n : ℝ) * p) ≤ P1 * binaryEntropy (1 / (n : ℝ)) / Pge2 := by
        rw [div_le_div_iff₀ (mul_pos hn_pos hp0) hPge2_pos]
        calc binaryEntropy (1 / (n : ℝ)) * Pge2
            ≤ binaryEntropy (1 / (n : ℝ)) * ((n : ℝ) ^ 2 * p ^ 2 / 2) := mul_le_mul_of_nonneg_left hPge2_hi h1n_pos.le
          _ = ((n : ℝ) * p / 2) * binaryEntropy (1 / (n : ℝ)) * ((n : ℝ) * p) := by ring
          _ ≤ P1 * binaryEntropy (1 / (n : ℝ)) * ((n : ℝ) * p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP1_lo h1n_pos.le) (mul_pos hn_pos hp0).le
      have hdiv := (div_le_iff₀ hPge2_pos).mpr (by linarith : P1 * binaryEntropy (1 / (n : ℝ)) ≤ (log2 (1 / α_fn p) + log2 (Real.exp 1) + (n : ℝ)) * Pge2)
      linarith
    -- Since p < c_n / (n + 1), c_n / p > n + 1, so binaryEntropy(1/n)/(n p) - n = 2 c_n / p - n ≥ c_n / p!
    have hcn_ge : c_n / p - log2 (Real.exp 1) ≤ log2 (1 / α_fn p) := by
      have hp_c : p < c_n / ((n : ℝ) + 1) := lt_of_lt_of_le hp.2 (min_le_right _ _)
      have hn_lt : (n : ℝ) + 1 < c_n / p := by
        rw [lt_div_iff₀ hp0]; have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hp_c; linarith
      have h2cn : binaryEntropy (1 / (n : ℝ)) / ((n : ℝ) * p) = 2 * (c_n / p) := by
        dsimp [c_n]; field_simp [hn_pos.ne', hp0.ne']
      linarith
    -- Exponentiate base 2: α_fn p ≤ 2^{log2 e - c_n / p} = e * 2^{-c_n / p}!
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -log2 (1 / α_fn p) ≤ log2 (Real.exp 1) - c_n / p)
    have hlhs : (2 : ℝ) ^ (-log2 (1 / α_fn p)) = α_fn p := by
      unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div, Real.log_inv]
      have : Real.log 2 * -(-Real.log (α_fn p) / Real.log 2) = Real.log (α_fn p) := by
        field_simp [(Real.log_pos one_lt_two).ne']
      rw [this, Real.exp_log hα0]
    have hrhs : (2 : ℝ) ^ (log2 (Real.exp 1) - c_n / p) = Real.exp 1 * (2 : ℝ) ^ (-c_n / p) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_div]
      congr 1; unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp]
      rw [mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    rw [hlhs, hrhs] at hpow; exact hpow
  -- Step B: Polynomial bound |Φ_zp p i| ≤ C_zp / p^n for p ∈ (0, 1)!
  obtain ⟨C_zp, hCzp_pos, hΦ_zp_bd⟩ : ∃ C_zp > 0, ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin M,
      |Φ_zp p i| ≤ C_zp / p ^ n := by
    -- Bound |dI_k (zstar p) k i| ≤ (6 n + 2) / p^n and |binomP' k.1 p| ≤ 2 n 2^n!
    let B_poly : ℝ := 2 * (n : ℝ) * (2 : ℝ) ^ n
    let B_dI : ℝ := 6 * (n : ℝ) + 2
    refine ⟨((n : ℝ) + 1) * B_poly * B_dI, by positivity, fun p hp i => ?_⟩
    obtain ⟨hz, _, hmin_w⟩ := hzstar_spec p hp
    let Pstar := symDistOfZ hn e (zstar p) hz
    have hP_pos : ∀ x : Word n, 0 < Pstar.pmf x := fun x =>
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hmin_w x)
    have hbinom'_bd : ∀ k : Fin (n + 1), |binomP' k.1 p| ≤ B_poly := fun k => by
      dsimp only [binomP', B_poly]
      have hch : (Nat.choose n k.1 : ℝ) ≤ (2 : ℝ) ^ n := by
        have := Nat.choose_le_two_pow n k.1; exact_mod_cast this
      have hp_le1 : p ^ (k.1 - 1) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
      have hp_le1' : p ^ k.1 ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
      have h1mp_le1 : (1 - p) ^ (n - k.1) ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
      have h1mp_le1' : (1 - p) ^ (n - k.1 - 1) ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
      have hk_le : (k.1 : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
      have hnk_le : ((n - k.1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n k.1)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hdiff : |(k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) -
          ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)| ≤ 2 * (n : ℝ) := by
        have ha : 0 ≤ (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) := by have := hp.1; have := hp.2; positivity
        have hb : 0 ≤ ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1) := by have := hp.1; have := hp.2; positivity
        have ha1 : (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) ≤ n := by
          have hp_nn : 0 ≤ p ^ (k.1 - 1) := pow_nonneg hp.1.le _
          have h1mp_nn : 0 ≤ (1 - p) ^ (n - k.1) := pow_nonneg (by linarith [hp.2]) _
          have hp_le1 : p ^ (k.1 - 1) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
          have h1mp_le1 : (1 - p) ^ (n - k.1) ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
          calc (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1)
              ≤ (n : ℝ) * 1 * 1 := by gcongr
            _ = n := by ring
        have hb1 : ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1) ≤ n := by
          have hp_nn : 0 ≤ p ^ k.1 := pow_nonneg hp.1.le _
          have h1mp_nn : 0 ≤ (1 - p) ^ (n - k.1 - 1) := pow_nonneg (by linarith [hp.2]) _
          have hp_le1 : p ^ k.1 ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
          have h1mp_le1 : (1 - p) ^ (n - k.1 - 1) ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
          calc ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)
              ≤ (n : ℝ) * 1 * 1 := by gcongr
            _ = n := by ring
        rw [abs_le]; constructor <;> linarith
      calc (Nat.choose n k.1 : ℝ) * |(k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) - _|
          ≤ (2 : ℝ) ^ n * (2 * (n : ℝ)) := mul_le_mul hch hdiff (abs_nonneg _) (by positivity)
        _ = 2 * (n : ℝ) * (2 : ℝ) ^ n := by ring
    have hdI_bd : ∀ k : Fin (n + 1), |dI_k (zstar p) k i| ≤ B_dI / p ^ n := fun k => by
      let W := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
      let Q := (W.joint Pstar).snd
      have hdk : dI_k (zstar p) k i =
          (∑ y : Fin k.1 → Bool,
            ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
             (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (-log2 (Q.pmf y))) -
          ((shannonEntropy (dmcRow W (e i).1) + shannonEntropy (dmcRow W (bitNeg (e i).1))) / 2 -
           (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2) :=
        (hdI_k_hasDeriv (zstar p) hz k i).deriv
      rw [hdk]
      -- Bound -log2 (Q.pmf y) ≤ 2 n / p^n for every y!
      have hlogQ_bd : ∀ y : Fin k.1 → Bool, 0 ≤ -log2 (Q.pmf y) ∧ -log2 (Q.pmf y) ≤ 2 * (n : ℝ) / p ^ n := fun y => by
        let x : Word n := fun j => if h : j.1 < k.1 then y ⟨j.1, h⟩ else false
        let D : Fin n → Bool := fun j => decide (j.1 < k.1)
        have hmask : applyMask x D = List.ofFn y := by
          unfold applyMask; rw [finRange_filter_lt n k.1 (Nat.lt_succ_iff.mp k.2), List.map_map]
          apply List.ext_getElem (by simp); intro j _ hj2; simp only [List.length_ofFn] at hj2; simp [x, hj2]
        have hcnt : 1 ≤ subseqCount (List.ofFn x) (List.ofFn y) := by
          rw [subseqCount_eq_card_masks]; exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
        have hW_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ W.trans x y := by
          simp only [W, fixedLenChannel]
          have hch : (Nat.choose n k.1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n k.1
          have h1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ (subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / (Nat.choose n k.1 : ℝ) :=
            div_le_div₀ (by positivity) (Nat.one_le_cast.mpr hcnt) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))) hch
          have h2 : (2 : ℝ) ^ (-(n : ℝ)) = 1 / (2 : ℝ) ^ n := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
          linarith
        have hQ_lo : (2 : ℝ) ^ (-(n : ℝ) - (n : ℝ) * p ^ (1 - (n : ℤ))) ≤ Q.pmf y := by
          have h1 : Pstar.pmf x * W.trans x y ≤ Q.pmf y :=
            Finset.single_le_sum (fun x' _ => mul_nonneg (Pstar.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x)
          have h2 := mul_le_mul (hmin_w x) hW_lo (Real.rpow_pos_of_pos (by norm_num) _).le (Pstar.nonneg x)
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2
          have hexp : -(n : ℝ) * p ^ (1 - (n : ℤ)) + -(n : ℝ) = -(n : ℝ) - (n : ℝ) * p ^ (1 - (n : ℤ)) := by ring
          rw [hexp] at h2; exact h2.trans h1
        have hQ_pos : 0 < Q.pmf y := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hQ_lo
        have hQ_le1 : Q.pmf y ≤ 1 := by
          have := Finset.single_le_sum (fun y' _ => Q.nonneg y') (Finset.mem_univ y); linarith [Q.sum_one]
        refine ⟨?_, ?_⟩
        · unfold log2; rw [neg_nonneg]
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hQ_pos.le hQ_le1) (Real.log_pos one_lt_two).le
        · have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hQ_lo
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
          unfold log2
          have hdiv : -(n : ℝ) - (n : ℝ) * p ^ (1 - (n : ℤ)) ≤ Real.log (Q.pmf y) / Real.log 2 := by
            rw [le_div_iff₀ (Real.log_pos one_lt_two)]; linarith
          have hpz : p ^ (1 - (n : ℤ)) ≤ 1 / p ^ n := by
            rw [zpow_sub₀ hp.1.ne', zpow_one, zpow_natCast]
            exact div_le_div_of_nonneg_right hp.2.le (pow_pos hp.1 n).le
          have h1pn : (1 : ℝ) ≤ 1 / p ^ n := (one_le_div (pow_pos hp.1 n)).mpr (pow_le_one₀ hp.1.le hp.2.le)
          have hbound : (n : ℝ) + (n : ℝ) * p ^ (1 - (n : ℤ)) ≤ 2 * (n : ℝ) / p ^ n := by
            have h1 : (n : ℝ) * p ^ (1 - (n : ℤ)) ≤ (n : ℝ) / p ^ n := by
              rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hpz hn_pos.le
            have h2 : (n : ℝ) ≤ (n : ℝ) / p ^ n := by
              rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right hn_pos.le h1pn
            have h3 : (n : ℝ) / p ^ n + (n : ℝ) / p ^ n = 2 * (n : ℝ) / p ^ n := by ring
            linarith
          linarith
      -- Bound |∑ y (Vi y - V0 y) (-log2 (Q y))| ≤ 2 * (2 n / p^n) = 4 n / p^n, and |Hi - H0| ≤ n ≤ n / p^n!
      have hterm1 : |∑ y : Fin k.1 → Bool,
          ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
           (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (-log2 (Q.pmf y))| ≤ 4 * (n : ℝ) / p ^ n := by
        calc |∑ y, _| ≤ ∑ y, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : Fin k.1 → Bool,
                ((W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 +
                 (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2) * (2 * (n : ℝ) / p ^ n) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (hlogQ_bd y).1]
              have habs : |(W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 -
                  (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2| ≤
                  (W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 +
                  (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2 := by
                have h1 : 0 ≤ (W.trans (e i).1 y + W.trans (bitNeg (e i).1) y) / 2 := by
                  linarith [W.nonneg (e i).1 y, W.nonneg (bitNeg (e i).1) y]
                have h2 : 0 ≤ (W.trans (zeroWord n) y + W.trans (oneWord n) y) / 2 := by
                  linarith [W.nonneg (zeroWord n) y, W.nonneg (oneWord n) y]
                rw [abs_le]; constructor <;> linarith
              exact mul_le_mul habs (hlogQ_bd y).2 (hlogQ_bd y).1 (by
                linarith [W.nonneg (e i).1 y, W.nonneg (bitNeg (e i).1) y, W.nonneg (zeroWord n) y, W.nonneg (oneWord n) y])
          _ = 2 * (2 * (n : ℝ) / p ^ n) := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
                  Finset.sum_add_distrib, Finset.sum_add_distrib, W.sum_one, W.sum_one, W.sum_one, W.sum_one]
              norm_num
          _ = 4 * (n : ℝ) / p ^ n := by ring
      have hH_le_n : ∀ x : Word n, shannonEntropy (dmcRow W x) ≤ (n : ℝ) := fun x => by
        have h := shannonEntropy_le_log2_card (dmcRow W x)
        have hcard : (Fintype.card (Fin k.1 → Bool) : ℝ) = (2 : ℝ) ^ k.1 := by simp
        rw [hcard] at h
        have hlog : log2 ((2 : ℝ) ^ k.1) = (k.1 : ℝ) := by
          unfold log2; rw [Real.log_pow]; field_simp [(Real.log_pos one_lt_two).ne']
        have hk_le : (k.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
        linarith
      have hterm2 : |(shannonEntropy (dmcRow W (e i).1) + shannonEntropy (dmcRow W (bitNeg (e i).1))) / 2 -
          (shannonEntropy (dmcRow W (zeroWord n)) + shannonEntropy (dmcRow W (oneWord n))) / 2| ≤ (n : ℝ) := by
        have h1 := shannonEntropy_nonneg (dmcRow W (e i).1)
        have h2 := shannonEntropy_nonneg (dmcRow W (bitNeg (e i).1))
        have h3 := shannonEntropy_nonneg (dmcRow W (zeroWord n))
        have h4 := shannonEntropy_nonneg (dmcRow W (oneWord n))
        rw [abs_le]; constructor <;> linarith [hH_le_n (e i).1, hH_le_n (bitNeg (e i).1), hH_le_n (zeroWord n), hH_le_n (oneWord n)]
      have hn_le_div : (n : ℝ) ≤ (n : ℝ) / p ^ n := by
        rw [le_div_iff₀ (pow_pos hp.1 n)]
        exact mul_le_of_le_one_right hn_pos.le (pow_le_one₀ hp.1.le hp.2.le)
      have htot := abs_sub _ _ |>.trans (add_le_add hterm1 hterm2)
      have h5n : 4 * (n : ℝ) / p ^ n + (n : ℝ) ≤ B_dI / p ^ n := by
        dsimp [B_dI]
        have hdiv : (5 * (n : ℝ)) / p ^ n ≤ (6 * (n : ℝ) + 2) / p ^ n :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hp.1 n).le
        have hadd : 4 * (n : ℝ) / p ^ n + (n : ℝ) / p ^ n = 5 * (n : ℝ) / p ^ n := by ring
        linarith
      exact htot.trans h5n
    dsimp only [Φ_zp]
    calc |∑ k : Fin (n + 1), binomP' k.1 p * dI_k (zstar p) k i|
        ≤ ∑ k : Fin (n + 1), |binomP' k.1 p * dI_k (zstar p) k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (n + 1), (B_poly * (B_dI / p ^ n)) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul (hbinom'_bd k) (hdI_bd k) (abs_nonneg _) (by positivity)
      _ = ((n : ℝ) + 1) * B_poly * B_dI / p ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- Step C: Reoptimization error (1 / lam p) * ∑ i, (Φ_zp p i)^2 → 0 as p ↓ 0!
  have hreopt_tendsto : Tendsto (fun p : ℝ => (1 / lam p) * ∑ i : Fin M, (Φ_zp p i) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨c_n, hcn_pos, hα_ev⟩ := hα_exp
    have hupper : ∀ᶠ p : ℝ in 𝓝[>] 0,
        0 ≤ (1 / lam p) * ∑ i : Fin M, (Φ_zp p i) ^ 2 ∧
        (1 / lam p) * ∑ i : Fin M, (Φ_zp p i) ^ 2 ≤
          (3 * Real.log 2 / 2 * (M : ℝ) * C_zp ^ 2) * (Real.exp 1 * (2 : ℝ) ^ (-c_n / p) / p ^ (3 * n)) := by
      filter_upwards [hα_ev, Ioo_mem_nhdsGT one_pos] with p hα hp
      refine ⟨mul_nonneg (div_nonneg zero_le_one (hlam_pos p hp).le) (Finset.sum_nonneg fun i _ => sq_nonneg _), ?_⟩
      have hsum_sq : ∑ i : Fin M, (Φ_zp p i) ^ 2 ≤ (M : ℝ) * (C_zp ^ 2 / p ^ (2 * n)) := by
        calc ∑ i : Fin M, (Φ_zp p i) ^ 2
            ≤ ∑ _i : Fin M, (C_zp / p ^ n) ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ_zp_bd p hp i) 2
          _ = (M : ℝ) * (C_zp ^ 2 / p ^ (2 * n)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, ← pow_mul, mul_comm n 2]
      have hinv_lam : 1 / lam p = 3 * Real.log 2 / 2 * (α_fn p / p ^ n) := by
        dsimp [lam]; field_simp [(pow_pos hp.1 n).ne', (Real.log_pos one_lt_two).ne']
      rw [hinv_lam]
      have h1 : (3 * Real.log 2 / 2 * (α_fn p / p ^ n)) * ∑ i : Fin M, (Φ_zp p i) ^ 2 ≤
          (3 * Real.log 2 / 2 * (α_fn p / p ^ n)) * ((M : ℝ) * (C_zp ^ 2 / p ^ (2 * n))) :=
        mul_le_mul_of_nonneg_left hsum_sq (by
          obtain ⟨hz, _, _⟩ := hzstar_spec p hp
          have : 0 ≤ α_fn p := Finset.sum_nonneg fun i _ => (hz.1 i).le
          have := Real.log_pos one_lt_two; have := hp.1; positivity)
      have h2 : (3 * Real.log 2 / 2 * (α_fn p / p ^ n)) * ((M : ℝ) * (C_zp ^ 2 / p ^ (2 * n))) =
          (3 * Real.log 2 / 2 * (M : ℝ) * C_zp ^ 2) * (α_fn p / p ^ (3 * n)) := by
        rw [show 3 * n = n + 2 * n by omega, pow_add]
        have hp_ne : p ≠ 0 := hp.1.ne'
        field_simp [pow_ne_zero n hp_ne, pow_ne_zero (2 * n) hp_ne]
      have h3 : α_fn p / p ^ (3 * n) ≤ Real.exp 1 * (2 : ℝ) ^ (-c_n / p) / p ^ (3 * n) :=
        div_le_div_of_nonneg_right hα (pow_pos hp.1 (3 * n)).le
      have hconst_nn : 0 ≤ 3 * Real.log 2 / 2 * (M : ℝ) * C_zp ^ 2 := by
        have hl := Real.log_pos one_lt_two
        exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hl.le) (by norm_num)) (Nat.cast_nonneg M)) (sq_nonneg C_zp)
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 hconst_nn))
    have hlim_hi : Tendsto (fun p : ℝ => (3 * Real.log 2 / 2 * (M : ℝ) * C_zp ^ 2) *
        (Real.exp 1 * (2 : ℝ) ^ (-c_n / p) / p ^ (3 * n))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (exp_suppression_mul_pow_tendsto_zero hcn_pos (3 * n)).const_mul _
    exact squeeze_zero' (hupper.mono fun _ h => h.1) (hupper.mono fun _ h => h.2) hlim_hi
  -- Step D: Φ_pp p → -n(n - 1) as p ↓ 0!
  have hΦ_pp_tendsto : Tendsto Φ_pp (𝓝[>] 0) (𝓝 (-((n : ℝ) * ((n : ℝ) - 1)))) := by
    obtain ⟨c_n, hcn_pos, hα_ev⟩ := hα_exp
    have hα_zero : Tendsto α_fn (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun p : ℝ => Real.exp 1 * (2 : ℝ) ^ (-c_n / p)) (𝓝[>] 0) (𝓝 0) := by
        simpa using exp_suppression_mul_pow_tendsto_zero hcn_pos 0
      refine squeeze_zero' ?_ hα_ev hlim
      filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
      obtain ⟨hz, _, _⟩ := hzstar_spec p hp
      exact Finset.sum_nonneg fun i _ => (hz.1 i).le
    -- For each k ≥ 1, I_k(P*(p)) → 1 as p ↓ 0!
    have hIk_one : ∀ k : Fin (n + 1), 1 ≤ k.1 →
        Tendsto (fun p : ℝ =>
          if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
            fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p hp))) k.1 (Nat.lt_succ_iff.mp k.2)
          else 1) (𝓝[>] 0) (𝓝 1) := fun k hk1 => by
      -- Lower bound 1 - α(p) ≤ I_k(P*(p)) (by conditioning on const/nonconst via fixedLenMI_balTestDist_ge-style bound,
      -- or simply: P* = (1 - α) constTwoDist + α P_nc ⇒ I_k(P*) ≥ (1 - α) * 1 + α * 0 = 1 - α by dmc_mutualInfo_concave!)
      -- Upper bound I_k(P*(p)) ≤ 1 + binaryEntropy (α(p)) + n * α(p) → 1!
      have hlo : ∀ᶠ p : ℝ in 𝓝[>] 0,
          1 - α_fn p ≤ if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
            fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p hp))) k.1 (Nat.lt_succ_iff.mp k.2)
          else 1 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
        rw [dif_pos hp]
        set hz := Classical.choose (hzstar_spec p hp)
        let Pstar := symDistOfZ hn e (zstar p) hz
        have hα0 : 0 < α_fn p := Finset.sum_pos (fun i _ => hz.1 i) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
        have hα1 : α_fn p < 1 := hz.2
        -- Write Pstar = mixDist (1 - α) constTwoDist P_nc!
        let Pnc : ProbDist (Word n) :=
          { pmf := fun x => if x = zeroWord n ∨ x = oneWord n then 0 else Pstar.pmf x / α_fn p
            nonneg := fun x => by
              split_ifs
              · exact le_rfl
              · exact div_nonneg (Pstar.nonneg x) hα0.le
            sum_one := by
              have h01 : zeroWord n ≠ oneWord n := (balWord_distinct hn).1
              have htot := Pstar.sum_one
              rw [← Finset.sum_add_sum_compl ({zeroWord n, oneWord n} : Finset (Word n))] at htot
              have hpair : ∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n)), Pstar.pmf x = 1 - α_fn p := by
                rw [Finset.sum_pair h01]; simp [Pstar, symDistOfZ, α_fn]; ring
              rw [← Finset.sum_add_sum_compl ({zeroWord n, oneWord n} : Finset (Word n))]
              have h1 : ∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n)), (if x = zeroWord n ∨ x = oneWord n then (0 : ℝ) else Pstar.pmf x / α_fn p) = 0 := by
                rw [Finset.sum_pair h01]; simp
              have h2 : ∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n))ᶜ, (if x = zeroWord n ∨ x = oneWord n then (0 : ℝ) else Pstar.pmf x / α_fn p) = 1 := by
                have he : ∀ x ∈ ({zeroWord n, oneWord n} : Finset (Word n))ᶜ,
                    (if x = zeroWord n ∨ x = oneWord n then (0 : ℝ) else Pstar.pmf x / α_fn p) = Pstar.pmf x / α_fn p := fun x hx => by
                  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                  simp [hx.1, hx.2]
                rw [Finset.sum_congr rfl he, ← Finset.sum_div, show ∑ x ∈ ({zeroWord n, oneWord n} : Finset (Word n))ᶜ, Pstar.pmf x = α_fn p by linarith, div_self hα0.ne']
              linarith }
        have hmix : Pstar = mixDist (1 - α_fn p) (by linarith) (by linarith) (constTwoDist n (by omega)) Pnc := by
          apply probDist_ext; intro x
          simp only [mixDist, constTwoDist, Pnc]
          by_cases h0 : x = zeroWord n ∨ x = oneWord n
          · rw [if_pos h0, if_pos h0]; simp only [Pstar, symDistOfZ, if_pos h0, α_fn]; ring
          · rw [if_neg h0, if_neg h0]; field_simp [hα0.ne']; ring
        have hconc := dmc_mutualInfo_concave (fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2))
          (by linarith : 0 ≤ 1 - α_fn p) (by linarith : 1 - α_fn p ≤ 1) (constTwoDist n (by omega)) Pnc
        rw [← hmix] at hconc
        have hc1 := fixedLenMI_constTwoDist hk1 (Nat.lt_succ_iff.mp k.2)
        have hnc0 : 0 ≤ fixedLenMI Pnc k.1 (Nat.lt_succ_iff.mp k.2) := mutualInfo_nonneg _
        unfold fixedLenMI DMC.mutualInfo at hc1 hnc0 ⊢
        unfold DMC.mutualInfo at hconc
        nlinarith
      have hhi : ∀ᶠ p : ℝ in 𝓝[>] 0,
          (if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
            fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p hp))) k.1 (Nat.lt_succ_iff.mp k.2)
          else 1) ≤ 1 + (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
        rw [dif_pos hp]
        set hz := Classical.choose (hzstar_spec p hp)
        let Pstar := symDistOfZ hn e (zstar p) hz
        have hα0 : 0 < α_fn p := Finset.sum_pos (fun i _ => hz.1 i) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
        have hα1 : α_fn p < 1 := hz.2
        by_cases hk2 : 2 ≤ k.1
        · -- Same argument as hIk_le above!
          let Wk := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
          let Qk := (Wk.joint Pstar).snd
          have hmi_le_H : fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) ≤ shannonEntropy Qk := mutualInfo_le_entropy_snd _
          let Sconst : Finset (Fin k.1 → Bool) := {zeroWord k.1, oneWord k.1}
          let mk : ℝ := ∑ y ∈ Sconstᶜ, Qk.pmf y
          have hmk_nn : 0 ≤ mk := Finset.sum_nonneg fun y _ => Qk.nonneg y
          have h01k : zeroWord k.1 ≠ oneWord k.1 := fun h => by
            simpa [zeroWord, oneWord] using congr_fun h ⟨0, by omega⟩
          have hmk_le : mk ≤ α_fn p := by
            have hconst_ge : 1 - α_fn p ≤ ∑ y ∈ Sconst, Qk.pmf y := by
              rw [Finset.sum_pair h01k]
              have h0 : Pstar.pmf (zeroWord n) ≤ Qk.pmf (zeroWord k.1) := by
                have hw : Wk.trans (zeroWord n) (zeroWord k.1) = 1 := by
                  simp only [Wk, fixedLenChannel, list_ofFn_zeroWord, subseqCount_const_self]
                  exact div_self (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))).ne'
                simpa [Qk, ProbDist.snd, DMC.joint, hw] using
                  Finset.single_le_sum (fun x _ => mul_nonneg (Pstar.nonneg x) (Wk.nonneg x (zeroWord k.1))) (Finset.mem_univ (zeroWord n))
              have h1 : Pstar.pmf (oneWord n) ≤ Qk.pmf (oneWord k.1) := by
                have hw : Wk.trans (oneWord n) (oneWord k.1) = 1 := by
                  simp only [Wk, fixedLenChannel, list_ofFn_oneWord, subseqCount_const_self]
                  exact div_self (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))).ne'
                simpa [Qk, ProbDist.snd, DMC.joint, hw] using
                  Finset.single_le_sum (fun x _ => mul_nonneg (Pstar.nonneg x) (Wk.nonneg x (oneWord k.1))) (Finset.mem_univ (oneWord n))
              have hp01 : Pstar.pmf (zeroWord n) + Pstar.pmf (oneWord n) = 1 - α_fn p := by
                simp [Pstar, symDistOfZ, α_fn]; ring
              linarith
            have := Qk.sum_one; rw [← Finset.sum_add_sum_compl Sconst Qk.pmf] at this; linarith
          have hH_le : shannonEntropy Qk ≤ 1 + binaryEntropy mk + (k.1 : ℝ) * mk := by
            unfold shannonEntropy; rw [← Finset.sum_add_sum_compl Sconst]
            have h1 : ∑ y ∈ Sconst, negPLogP (Qk.pmf y) ≤ (1 - mk) * 1 + negPLogP (1 - mk) := by
              have hsum_c : ∑ y ∈ Sconst, Qk.pmf y = 1 - mk := by
                have := Qk.sum_one; rw [← Finset.sum_add_sum_compl Sconst Qk.pmf] at this; linarith
              have hle := sum_negPLogP_le_mul_log2_card Sconst (fun y => Qk.pmf y) (fun y _ => Qk.nonneg y)
              rw [hsum_c, Finset.card_pair h01k, Nat.cast_ofNat, show log2 2 = 1 by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'] at hle
              exact hle
            have h2 : ∑ y ∈ Sconstᶜ, negPLogP (Qk.pmf y) ≤ mk * (k.1 : ℝ) + negPLogP mk := by
              have hle := sum_negPLogP_le_mul_log2_card Sconstᶜ (fun y => Qk.pmf y) (fun y _ => Qk.nonneg y)
              change ∑ y ∈ Sconstᶜ, negPLogP (Qk.pmf y) ≤ mk * log2 (Sconstᶜ.card : ℝ) + negPLogP mk at hle
              have hcard_le : (Sconstᶜ.card : ℝ) ≤ (2 : ℝ) ^ k.1 := by
                have : Sconstᶜ.card ≤ Fintype.card (Fin k.1 → Bool) := Finset.card_le_univ _
                have h2 : Fintype.card (Fin k.1 → Bool) = 2 ^ k.1 := by simp
                exact_mod_cast this.trans_eq h2
              by_cases hmk0 : mk = 0
              · rw [hmk0] at hle ⊢; simp [negPLogP] at hle ⊢; exact hle
              · have hmk_pos : 0 < mk := lt_of_le_of_ne hmk_nn (Ne.symm hmk0)
                have hS_pos : (0 : ℝ) < Sconstᶜ.card := by
                  by_contra h; push_neg at h
                  have h0 : Sconstᶜ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast h))
                  exact hmk0 (by dsimp [mk]; rw [h0, Finset.sum_empty])
                have hlog_le : log2 (Sconstᶜ.card : ℝ) ≤ (k.1 : ℝ) := by
                  unfold log2; rw [div_le_iff₀ (Real.log_pos one_lt_two)]
                  have := Real.log_le_log hS_pos hcard_le; rw [Real.log_pow] at this; linarith
                nlinarith
            have hbin : negPLogP mk + negPLogP (1 - mk) = binaryEntropy mk := rfl
            linarith
          have hbin_le : binaryEntropy mk ≤ α_fn p * log2 (1 / α_fn p) + log2 (Real.exp 1) * α_fn p := by
            have h1 : negPLogP (1 - mk) ≤ mk * log2 (Real.exp 1) := by
              unfold negPLogP log2
              by_cases h1m : 1 - mk ≤ 0
              · rw [if_pos h1m, Real.log_exp]; positivity
              · rw [if_neg h1m, Real.log_exp]
                have hpos : 0 < 1 - mk := not_le.mp h1m
                have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
                rw [Real.log_inv] at hlog
                have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
                rw [show (1 - mk) * ((1 - mk)⁻¹ - 1) = mk by field_simp [hpos.ne']; ring] at hmul
                have hdiv := div_le_div_of_nonneg_right hmul (Real.log_pos one_lt_two).le
                have hlhs : -((1 - mk) * (Real.log (1 - mk) / Real.log 2)) =
                    (1 - mk) * -Real.log (1 - mk) / Real.log 2 := by ring
                have hrhs : mk * (1 / Real.log 2) = mk / Real.log 2 := by ring
                linarith
            have h2 : negPLogP mk ≤ α_fn p * log2 (1 / α_fn p) + (α_fn p - mk) * log2 (Real.exp 1) := by
              unfold negPLogP log2
              by_cases h0 : mk ≤ 0
              · rw [if_pos h0, Real.log_exp, le_antisymm h0 hmk_nn, sub_zero]
                have hl : 0 ≤ Real.log (1 / α_fn p) := Real.log_nonneg ((one_le_div hα0).mpr hα1.le)
                have hln2 := Real.log_pos one_lt_two; positivity
              · rw [if_neg h0, Real.log_exp]
                have hmkp : 0 < mk := not_le.mp h0
                have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hα0 hmkp)) hmkp.le
                rw [show mk * (α_fn p / mk - 1) = α_fn p - mk by field_simp [hmkp.ne'], Real.log_div hα0.ne' hmkp.ne'] at hmul
                have hlog_inv : Real.log (1 / α_fn p) = -Real.log (α_fn p) := by rw [one_div, Real.log_inv]
                have hge : mk * (-Real.log (α_fn p)) ≤ α_fn p * (-Real.log (α_fn p)) := by
                  have : 0 ≤ -Real.log (α_fn p) := neg_nonneg.mpr (Real.log_nonpos hα0.le hα1.le); nlinarith
                have htot : -(mk * Real.log mk) ≤ α_fn p * Real.log (1 / α_fn p) + (α_fn p - mk) := by rw [hlog_inv]; linarith
                have hdiv := div_le_div_of_nonneg_right htot (Real.log_pos one_lt_two).le
                have hlhs : -(mk * (Real.log mk / Real.log 2)) = -(mk * Real.log mk) / Real.log 2 := by ring
                have hrhs : α_fn p * (Real.log (1 / α_fn p) / Real.log 2) + (α_fn p - mk) * (1 / Real.log 2) =
                    (α_fn p * Real.log (1 / α_fn p) + (α_fn p - mk)) / Real.log 2 := by ring
                linarith
            unfold binaryEntropy; linarith
          have hk_le_n : (k.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
          nlinarith
        · -- k.1 = 1: I_1 ≤ 1 ≤ 1 + (nonneg)
          have hk1' : k.1 = 1 := by omega
          have h1 : fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.2) ≤ 1 := by
            have h := (mutualInfo_le_entropy_snd ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint Pstar)).trans
              (shannonEntropy_le_log2_card _)
            have hcard : (Fintype.card (Fin k.1 → Bool) : ℝ) = 2 := by rw [hk1']; norm_num
            rw [hcard] at h; unfold log2 at h; rw [div_self (Real.log_pos one_lt_two).ne'] at h; exact h
          have hl : 0 ≤ log2 (1 / α_fn p) :=
            div_nonneg (Real.log_nonneg ((one_le_div hα0).mpr hα1.le)) (Real.log_pos one_lt_two).le
          have hle : 0 ≤ log2 (Real.exp 1) := div_nonneg (by rw [Real.log_exp]; norm_num) (Real.log_pos one_lt_two).le
          nlinarith
      have hlim_lo : Tendsto (fun p : ℝ => 1 - α_fn p) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hα_zero
      have hlim_hi : Tendsto (fun p : ℝ => 1 + (α_fn p * log2 (1 / α_fn p) + (log2 (Real.exp 1) + (n : ℝ)) * α_fn p))
          (𝓝[>] 0) (𝓝 1) := by
        have hmul_log : Tendsto (fun p : ℝ => α_fn p * log2 (1 / α_fn p)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => -(t * Real.log t / Real.log 2)) :=
            (Real.continuous_mul_log.div_const (Real.log 2)).neg
          have hcomp : Tendsto (fun p : ℝ => -(α_fn p * Real.log (α_fn p) / Real.log 2)) (𝓝[>] 0) (𝓝 0) := by
            have h := (hc.tendsto 0).comp hα_zero
            simpa only [Function.comp_def, zero_mul, zero_div, neg_zero] using h
          refine hcomp.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
          unfold log2; rw [one_div, Real.log_inv]; ring
        have hlin : Tendsto (fun p : ℝ => (log2 (Real.exp 1) + (n : ℝ)) * α_fn p) (𝓝[>] 0) (𝓝 0) := by
          simpa using hα_zero.const_mul _
        simpa using tendsto_const_nhds.add (hmul_log.add hlin)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi
    -- Each binomP'' k.1 is continuous at 0 with value binom_second_deriv_at_zero!
    have hP''_tendsto : ∀ k : Fin (n + 1),
        Tendsto (binomP'' k.1) (𝓝[>] 0)
          (𝓝 (if k.1 = 0 then (n : ℝ) * ((n : ℝ) - 1)
              else if k.1 = 1 then -2 * (n : ℝ) * ((n : ℝ) - 1)
              else if k.1 = 2 then (n : ℝ) * ((n : ℝ) - 1)
              else 0)) := fun k => by
      have hcont : Continuous (binomP'' k.1) := by
        -- binomP' k.1 is a polynomial, so its deriv is a polynomial and hence continuous!
        have hder : binomP'' k.1 = fun p =>
            (Nat.choose n k.1 : ℝ) *
              (((k.1 : ℝ) * (((k.1 - 1 : ℕ) : ℝ) * p ^ (k.1 - 1 - 1) * (1 - p) ^ (n - k.1) -
                  ((n - k.1 : ℕ) : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1 - 1))) -
               (((n - k.1 : ℕ) : ℝ) * ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1 - 1) -
                  ((n - k.1 - 1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1 - 1)))) := by
          funext p; dsimp only [binomP'', binomP']
          have hd_a : HasDerivAt (fun r : ℝ => (k.1 : ℝ) * r ^ (k.1 - 1) * (1 - r) ^ (n - k.1))
              ((k.1 : ℝ) * (((k.1 - 1 : ℕ) : ℝ) * p ^ (k.1 - 1 - 1) * (1 - p) ^ (n - k.1) -
                ((n - k.1 : ℕ) : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1 - 1))) p := by
            have h1 : HasDerivAt (fun r : ℝ => r ^ (k.1 - 1)) (((k.1 - 1 : ℕ) : ℝ) * p ^ (k.1 - 1 - 1)) p := by
              simpa using hasDerivAt_pow (k.1 - 1) p
            have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1)) (-(((n - k.1 : ℕ) : ℝ) * (1 - p) ^ (n - k.1 - 1))) p := by
              have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) p := ((hasDerivAt_id p).const_sub (1 : ℝ)).congr_deriv (by ring)
              exact ((hasDerivAt_pow (n - k.1) (1 - p)).comp p ha).congr_deriv (by ring)
            exact ((h1.const_mul (k.1 : ℝ)).mul h2).congr_deriv (by ring)
          have hd_b : HasDerivAt (fun r : ℝ => ((n - k.1 : ℕ) : ℝ) * r ^ k.1 * (1 - r) ^ (n - k.1 - 1))
              (((n - k.1 : ℕ) : ℝ) * ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1 - 1) -
                ((n - k.1 - 1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1 - 1))) p := by
            have h1 : HasDerivAt (fun r : ℝ => r ^ k.1) ((k.1 : ℝ) * p ^ (k.1 - 1)) p := by
              simpa using hasDerivAt_pow k.1 p
            have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1 - 1)) (-(((n - k.1 - 1 : ℕ) : ℝ) * (1 - p) ^ (n - k.1 - 1 - 1))) p := by
              have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) p := ((hasDerivAt_id p).const_sub (1 : ℝ)).congr_deriv (by ring)
              exact ((hasDerivAt_pow (n - k.1 - 1) (1 - p)).comp p ha).congr_deriv (by ring)
            exact ((h1.const_mul ((n - k.1 : ℕ) : ℝ)).mul h2).congr_deriv (by ring)
          exact ((hd_a.sub hd_b).const_mul (Nat.choose n k.1 : ℝ)).deriv
        rw [hder]; fun_prop
      have hval0 : binomP'' k.1 0 =
          if k.1 = 0 then (n : ℝ) * ((n : ℝ) - 1)
          else if k.1 = 1 then -2 * (n : ℝ) * ((n : ℝ) - 1)
          else if k.1 = 2 then (n : ℝ) * ((n : ℝ) - 1)
          else 0 := by
        have h1 := binom_second_deriv_at_zero hn k
        have hderiv_eq : (fun p : ℝ => deriv (fun q : ℝ => (Nat.choose n k.1 : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1)) p) =
            binomP' k.1 := funext fun p => (hbinomP_deriv k.1 p).deriv
        rw [hderiv_eq] at h1
        exact h1.deriv
      rw [← hval0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    -- Sum over k : Fin (n + 1): k = 0 term is 0, k = 1 gives -2 n (n - 1), k = 2 gives n (n - 1), k ≥ 3 gives 0!
    have hsum_lim : Tendsto (fun p : ℝ =>
        ∑ k : Fin (n + 1), binomP'' k.1 p *
          (if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
            fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p hp))) k.1 (Nat.lt_succ_iff.mp k.2)
          else if k.1 = 0 then 0 else 1))
        (𝓝[>] 0)
        (𝓝 (∑ k : Fin (n + 1),
          (if k.1 = 0 then (n : ℝ) * ((n : ℝ) - 1)
           else if k.1 = 1 then -2 * (n : ℝ) * ((n : ℝ) - 1)
           else if k.1 = 2 then (n : ℝ) * ((n : ℝ) - 1)
           else 0) * (if k.1 = 0 then (0 : ℝ) else 1))) := by
      have hsum_tendsto : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ → ℝ) (L : Fin (n + 1) → ℝ),
          (∀ k ∈ s, Tendsto (f k) (𝓝[>] 0) (𝓝 (L k))) →
          Tendsto (fun p => ∑ k ∈ s, f k p) (𝓝[>] 0) (𝓝 (∑ k ∈ s, L k)) := by
        intro s f L hf
        induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
      refine hsum_tendsto Finset.univ _ _ fun k _ => ?_
      by_cases hk0 : k.1 = 0
      · have h0 : ∀ p, (if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
              fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p hp))) k.1 (Nat.lt_succ_iff.mp k.2)
            else if k.1 = 0 then (0 : ℝ) else 1) = 0 := fun p => by
          split_ifs
          · have haux : ∀ (j : ℕ) (hj : j ≤ n), j = 0 →
                fixedLenMI (symDistOfZ hn e (zstar p) (Classical.choose (hzstar_spec p ‹_›))) j hj = 0 := by
              rintro _ _ rfl; exact fixedLenMI_zero _
            exact haux k.1 (Nat.lt_succ_iff.mp k.2) hk0
          · rfl
        simp_rw [h0, mul_zero]
        simp only [hk0, ↓reduceIte, mul_zero]; exact tendsto_const_nhds
      · have h1 := (hP''_tendsto k).mul (hIk_one k (by omega))
        simpa only [hk0, ↓reduceIte] using h1
    have hsum_val : ∑ k : Fin (n + 1),
        (if k.1 = 0 then (n : ℝ) * ((n : ℝ) - 1)
         else if k.1 = 1 then -2 * (n : ℝ) * ((n : ℝ) - 1)
         else if k.1 = 2 then (n : ℝ) * ((n : ℝ) - 1)
         else 0) * (if k.1 = 0 then (0 : ℝ) else 1) = -((n : ℝ) * ((n : ℝ) - 1)) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin n',
          (if j.succ.succ.succ.1 = 0 then (((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1))
           else if j.succ.succ.succ.1 = 1 then -2 * ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1)
           else if j.succ.succ.succ.1 = 2 then ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1)
           else 0) * (if j.succ.succ.succ.1 = 0 then (0 : ℝ) else 1) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          simp only [Fin.val_succ, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte, zero_mul]
      rw [hrest]
      simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.one_ne_zero, Nat.succ_ne_zero,
        Nat.succ.injEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
      ring
    rw [hsum_val] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    simp only [Φ_pp, dif_pos hp]
  -- Final squeeze: Φ_pp p ≤ J_n''(p) ≤ Φ_pp p + reopt(p), both → -n(n - 1)!
  have hlo : ∀ᶠ p : ℝ in 𝓝[>] 0, Φ_pp p ≤ deriv (deriv (J n)) p := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    linarith [(hsand p hp).1]
  have hhi : ∀ᶠ p : ℝ in 𝓝[>] 0, deriv (deriv (J n)) p ≤ Φ_pp p + (1 / lam p) * ∑ i : Fin M, (Φ_zp p i) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    linarith [(hsand p hp).2]
  have hlim_hi : Tendsto (fun p : ℝ => Φ_pp p + (1 / lam p) * ∑ i : Fin M, (Φ_zp p i) ^ 2)
      (𝓝[>] 0) (𝓝 (-((n : ℝ) * ((n : ℝ) - 1)))) := by
    simpa using hΦ_pp_tendsto.add hreopt_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hΦ_pp_tendsto hlim_hi hlo hhi

/-- The second derivative converges to `-n(n - 1)` as survival tends to zero. -/
theorem thm_small_survival_hessian {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p : ℝ => deriv (deriv (J n)) p) (𝓝[>] 0) (𝓝 (-((n : ℝ) * ((n : ℝ) - 1)))) :=
  (thm_small_survival_regular_hessian hn).2

/-- For every fixed block length, the normalized block capacity is strictly
concave on an interval adjacent to complete deletion. -/
theorem thm_small_survival_concave_near_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ pₙ > 0, StrictConcaveOn ℝ (Set.Ioo 0 pₙ) (fun p => J n p / (n : ℝ)) := by
  obtain ⟨hRegular, hlim⟩ := thm_small_survival_regular_hessian hn
  have hnR : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hneg : -((n : ℝ) * ((n : ℝ) - 1)) < 0 := by nlinarith
  have hev := hlim.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε0, hε⟩ := hev
  have hsub : Set.Ioo (0 : ℝ) (min ε 1) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun _ hp => ⟨hp.1, hp.2.trans_le (min_le_right _ _)⟩
  have hcont : ContinuousOn (fun q : ℝ => J n q / (n : ℝ)) (Set.Ioo 0 (min ε 1)) :=
    (hRegular.continuousOn.mono hsub).div_const _
  refine ⟨min ε 1, lt_min hε0 zero_lt_one, strictConcaveOn_of_deriv2_neg'
    (convex_Ioo _ _) hcont ?_⟩
  intro p hp
  have hdist : dist p 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
    exact hp.2.trans_le (min_le_left _ _)
  have hInner : deriv (fun q : ℝ => J n q / (n : ℝ)) =
      (fun q => deriv (J n) q / (n : ℝ)) := funext fun _ => deriv_div_const _
  change deriv (deriv (fun q => J n q / (n : ℝ))) p < 0
  rw [hInner, deriv_div_const]
  exact div_neg_of_neg_of_pos (hε hdist hp.1) (by linarith only [hnR])

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``thm_small_survival_lower, ``thm_small_survival_regular_hessian,
      ``thm_small_survival_hessian, ``thm_small_survival_concave_near_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless ax ∈ allowed do
        throwError "{decl} uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
