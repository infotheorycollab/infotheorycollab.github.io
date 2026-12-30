import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Defs

/-!
# The renewal word: a geometric number of uniform letters

Words are histories (most recent letter first).  `Eword g = E[g(W)]` where `|W| = k` has probability
`2^{-(k+1)}` and the letters are uniform.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

variable {J : Type} [Fintype J] [Nonempty J]

/-- `E[g(W)]` for the renewal word `W`. -/
noncomputable def Eword (g : List J → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (hsum k g / (Fintype.card J : ℝ) ^ k)

/-- Half the average over the next letter. -/
noncomputable def avgStep (g : List J → ℝ) (w : List J) : ℝ :=
  1 / (2 * (Fintype.card J : ℝ)) * ∑ j, g (j :: w)

/-- `2^{-k}` times the average of `g` over words of length `k`. -/
noncomputable def lev (k : ℕ) (g : List J → ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ k * (hsum k g / (Fintype.card J : ℝ) ^ k)

theorem cardJ_pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos

@[simp] theorem lev_zero (g : List J → ℝ) : lev 0 g = g [] := by simp [lev]

theorem lev_succ (k : ℕ) (g : List J → ℝ) : lev (k + 1) g = lev k (avgStep g) := by
  have h0 := (cardJ_pos (J := J)).ne'
  have : hsum k (avgStep g) = 1 / (2 * (Fintype.card J : ℝ)) * hsum (k + 1) g := by
    rw [hsum_succ, ← hsum_const_mul]; rfl
  rw [lev, lev, this]
  field_simp
  ring

theorem avgStep_mono {g g' : List J → ℝ} (h : ∀ w, g w ≤ g' w) (w : List J) :
    avgStep g w ≤ avgStep g' w := by
  have := cardJ_pos (J := J)
  unfold avgStep
  gcongr with j
  exact h _

theorem avgStep_const (B : ℝ) (w : List J) : avgStep (fun _ : List J => B) w = B / 2 := by
  have := (cardJ_pos (J := J)).ne'
  simp [avgStep]; field_simp

theorem avgStep_nonneg {g : List J → ℝ} (h : ∀ w, 0 ≤ g w) (w : List J) : 0 ≤ avgStep g w := by
  have := avgStep_mono (g := fun _ => 0) h w
  rwa [avgStep_const, zero_div] at this

theorem iter_bound {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) (k : ℕ) :
    ∀ w, 0 ≤ (avgStep^[k] g) w ∧ (avgStep^[k] g) w ≤ B * (1 / 2) ^ k := by
  induction k with
  | zero => intro w; simp [h0, hB]
  | succ k ih =>
    intro w
    rw [Function.iterate_succ_apply']
    refine ⟨avgStep_nonneg (fun w => (ih w).1) w, ?_⟩
    refine (avgStep_mono (fun w => (ih w).2) w).trans ?_
    rw [avgStep_const, pow_succ]; linarith

theorem lev_eq_iter (k : ℕ) (g : List J → ℝ) : lev k g = (avgStep^[k] g) [] := by
  induction k generalizing g with
  | zero => simp
  | succ k ih => rw [lev_succ, ih, Function.iterate_succ_apply]

theorem Eword_eq (g : List J → ℝ) : Eword g = ∑' k, 1 / 2 * lev k g := by
  unfold Eword lev; congr 1; ext k; rw [pow_succ]; ring

theorem summable_iter {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B)
    (w : List J) : Summable fun k => (avgStep^[k] g) w :=
  Summable.of_nonneg_of_le (fun k => (iter_bound h0 hB k w).1) (fun k => (iter_bound h0 hB k w).2)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)

theorem summable_lev {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) :
    Summable fun k => 1 / 2 * lev k g := by
  simp only [lev_eq_iter]
  exact (summable_iter h0 hB []).mul_left _

/-- Partial sums of the renewal expectation are lower bounds … -/
theorem partial_le_Eword {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) (t : ℕ) :
    ∑ k ∈ range t, 1 / 2 * lev k g ≤ Eword g := by
  rw [Eword_eq]
  refine (summable_lev h0 hB).sum_le_tsum _ fun k _ => ?_
  rw [lev_eq_iter]; have := (iter_bound h0 hB k []).1; positivity

/-- … with a geometric remainder. -/
theorem Eword_le_partial {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) (t : ℕ) :
    Eword g ≤ ∑ k ∈ range t, 1 / 2 * lev k g + B * (1 / 2) ^ t := by
  rw [Eword_eq, ← (summable_lev h0 hB).sum_add_tsum_nat_add t]
  gcongr
  have hg : Summable fun k : ℕ => B * (1 / 2) ^ t * (1 / 2) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' k, 1 / 2 * lev (k + t) g ≤ ∑' k : ℕ, B * (1 / 2) ^ t * (1 / 2) * (1 / 2 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff t).2 (summable_lev h0 hB)) hg
        rw [lev_eq_iter]
        have := (iter_bound h0 hB (k + t) []).2
        rw [pow_add] at this
        nlinarith
    _ = B * (1 / 2) ^ t := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring

theorem Eword_nonneg {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) :
    0 ≤ Eword g := by simpa using partial_le_Eword h0 hB 0

theorem Eword_mono {g g' : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (h : ∀ w, g w ≤ g' w)
    (hB : ∀ w, g' w ≤ B) : Eword g ≤ Eword g' := by
  rw [Eword_eq, Eword_eq]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_lev h0 fun w => (h w).trans (hB w))
    (summable_lev (fun w => (h0 w).trans (h w)) hB)
  have := cardJ_pos (J := J)
  unfold lev
  gcongr
  exact hsum_mono fun l _ => h l

/-- The potential solving the Poisson equation of the renewal word. -/
noncomputable def pot (g : List J → ℝ) (w : List J) : ℝ := ∑' k, (avgStep^[k] g) w

theorem pot_nil (g : List J → ℝ) : pot g [] = 2 * Eword g := by
  rw [Eword_eq, tsum_mul_left]; simp only [lev_eq_iter, pot]; ring

theorem pot_bounds {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) (w : List J) :
    0 ≤ pot g w ∧ pot g w ≤ 2 * B := by
  refine ⟨tsum_nonneg fun k => (iter_bound h0 hB k w).1, ?_⟩
  calc pot g w ≤ ∑' k : ℕ, B * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum (fun k => (iter_bound h0 hB k w).2) (summable_iter h0 hB w)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)
    _ = 2 * B := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem pot_eq {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B) (w : List J) :
    pot g w = g w + avgStep (pot g) w := by
  unfold pot
  rw [(summable_iter h0 hB w).tsum_eq_zero_add]
  congr 1
  simp only [avgStep, Function.iterate_succ_apply']
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => summable_iter h0 hB _]

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
