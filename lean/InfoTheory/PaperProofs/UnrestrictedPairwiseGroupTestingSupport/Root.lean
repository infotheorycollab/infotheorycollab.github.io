import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2

/-!
# The root of the search: all items fresh

At the product prior the potential of Lemma 2 equals `P_n = n c + K (1 - (-q)^n)`:
`W(univ) = 1`, `H(univ) = n h₂(p)` and `E Z = n q`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-- The expected cost of the pairwise procedure, `P_n = n c + K (1 - (-q)^n)`. -/
noncomputable def Pn (p : ℝ) (n : ℕ) : ℝ := n * cc p + KK p * (1 - (-(1 - p)) ^ n)

/-- Enumerating words by their first coordinate. -/
lemma sum_word_succ {m : ℕ} (f : Word (m + 1) → ℝ) :
    ∑ x, f x = ∑ y : Word m, (f (Fin.cons true y) + f (Fin.cons false y)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

lemma sum_word_zero (f : Word 0 → ℝ) : ∑ x, f x = f Fin.elim0 := by
  rw [Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)

/-- The coordinate marginal of the product prior. -/
lemma sum_wt_mul_coord (p : ℝ) (i : Fin n) (f : Bool → ℝ) :
    ∑ x : Word n, wt p x * f (x i) = p * f true + (1 - p) * f false := by
  have h1 : ∀ x : Word n, wt p x * f (x i)
      = ∏ j, (bf p (x j) * (if j = i then f (x j) else 1)) := by
    intro x; rw [Finset.prod_mul_distrib]; unfold wt; congr 1
    rw [Finset.prod_ite_eq' univ i]; simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b => bf p b * (if j = i then f b else 1))]
  rw [Finset.prod_eq_single i]
  · simp [Fintype.sum_bool, bf]
  · intro j _ hj; simp [hj, Fintype.sum_bool, bf]
  · simp

lemma W_univ (p : ℝ) : W p (univ : Finset (Word n)) = 1 := by
  unfold W wt
  rw [← Fintype.prod_sum (fun _ b => bf p b)]
  simp [Fintype.sum_bool, bf]

lemma Hu_univ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Hu p (univ : Finset (Word n)) = n * h2 p := by
  unfold Hu h2
  rw [W_univ, negMulLog_one, sub_zero]
  congr 1
  have h1 : ∀ x : Word n, negMulLog (wt p x) = -∑ j, wt p x * log (bf p (x j)) := by
    intro x
    unfold negMulLog wt
    rw [log_prod (fun j _ => (bf_pos hp0 hp1 (x j)).ne'), Finset.mul_sum]
    simp
  simp_rw [h1]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [fun j => sum_wt_mul_coord p j (fun b => log (bf p b))]
  simp [bf, binEntropy]
  ring

lemma act_univ : act (univ : Finset (Word n)) = univ := by
  ext i; simp only [mem_act, mem_univ, true_and, iff_true]; exact ⟨fun _ => true, rfl⟩

lemma Zu_univ (p : ℝ) : Zu p (univ : Finset (Word n)) = n * (1 - p) := by
  unfold Zu
  rw [act_univ]
  have h1 : ∀ x : Word n, wt p x * ((univ.filter fun i => x i = false).card : ℝ)
      = ∑ i, wt p x * (fun b : Bool => if b = false then (1 : ℝ) else 0) (x i) := by
    intro x
    rw [← Finset.mul_sum, Finset.card_filter]
    push_cast; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [fun j => sum_wt_mul_coord p j (fun b : Bool => if b = false then (1 : ℝ) else 0)]
  simp; ring

/-- At the root the bound of Lemma 2 is exactly `P_n`. -/
theorem root_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    Phi p t (univ : Finset (Word n)) + Bd p t (univ : Finset (Word n)) (univ : Finset (Fin n)) ∅ ∅
      = Pn p n := by
  unfold Phi Bd Fst F0 Xc Pn Bc
  rw [Hu_univ hp0 hp1, Zu_univ, W_univ]
  simp only [if_true, card_univ, Fintype.card_fin, card_empty, CharP.cast_eq_zero]
  ring

/-! ### The recurrence of the pairwise procedure -/

lemma cc_mul {p : ℝ} (hp : p < 2) : (1 + (1 - p)) * cc p = 2 - (1 - p) ^ 2 := by
  unfold cc; field_simp [(by linarith : (1 + (1 - p)) ≠ 0)]

lemma Pn_zero (p : ℝ) : Pn p 0 = 0 := by simp [Pn]

lemma Pn_one {p : ℝ} (hp : p < 2) : Pn p 1 = 1 := by
  have h : (1 + (1 - p)) ≠ 0 := by intro h; linarith
  unfold Pn KK Wc; field_simp; ring

lemma Pn_rec {p : ℝ} (hp : p < 2) (m : ℕ) :
    Pn p (m + 2) = 2 - (1 - p) ^ 2 + p * Pn p (m + 1) + (1 - p) * Pn p m := by
  have h : (1 + (1 - p)) ≠ 0 := by intro h; linarith
  unfold Pn KK Wc cc
  rw [pow_succ, pow_succ]
  push_cast
  field_simp
  ring
