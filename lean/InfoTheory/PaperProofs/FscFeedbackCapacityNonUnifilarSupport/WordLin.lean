import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Word

/-!
# Linearity, positivity and explicit evaluation of renewal expectations
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

variable {J : Type} [Fintype J] [Nonempty J]

theorem lev_add (k : ℕ) (f g : List J → ℝ) : lev k (fun w => f w + g w) = lev k f + lev k g := by
  unfold lev; rw [hsum_add]; ring

theorem lev_const_mul (k : ℕ) (c : ℝ) (f : List J → ℝ) : lev k (fun w => c * f w) = c * lev k f := by
  unfold lev; rw [hsum_const_mul]; ring

theorem lev_mono (k : ℕ) {f g : List J → ℝ} (h : ∀ w, w.length = k → f w ≤ g w) :
    lev k f ≤ lev k g := by
  have := cardJ_pos (J := J)
  unfold lev
  gcongr
  exact hsum_mono h

theorem lev_const (k : ℕ) (c : ℝ) : lev k (fun _ : List J => c) = c * (1 / 2) ^ k := by
  have := cardJ_pos (J := J)
  simp [lev, hsum, Finset.card_univ]; field_simp

theorem lev_abs_le (k : ℕ) {f : List J → ℝ} {B : ℝ} (h : ∀ w, |f w| ≤ B) :
    |lev k f| ≤ B * (1 / 2) ^ k := by
  rw [abs_le]
  constructor
  · rw [← neg_mul, ← lev_const (J := J)]
    exact lev_mono k fun w _ => (abs_le.1 (h w)).1
  · rw [← lev_const (J := J)]
    exact lev_mono k fun w _ => (abs_le.1 (h w)).2

theorem summable_lev_abs {f : List J → ℝ} {B : ℝ} (h : ∀ w, |f w| ≤ B) :
    Summable fun k => 1 / 2 * lev k f := by
  refine Summable.mul_left _ (Summable.of_norm_bounded
    (g := fun k : ℕ => B * (1 / 2 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B) fun k => ?_)
  rw [Real.norm_eq_abs]; exact lev_abs_le k h

theorem Eword_add {f g : List J → ℝ} {B B' : ℝ} (hf : ∀ w, |f w| ≤ B) (hg : ∀ w, |g w| ≤ B') :
    Eword (fun w => f w + g w) = Eword f + Eword g := by
  simp only [Eword_eq, lev_add, mul_add]
  exact Summable.tsum_add (summable_lev_abs hf) (summable_lev_abs hg)

theorem Eword_const_mul (c : ℝ) (f : List J → ℝ) : Eword (fun w => c * f w) = c * Eword f := by
  simp only [Eword_eq, lev_const_mul]
  rw [← tsum_mul_left]; congr 1; ext k; ring

theorem Eword_const (c : ℝ) : Eword (fun _ : List J => c) = c := by
  simp only [Eword_eq, lev_const]
  have : ∀ k : ℕ, 1 / 2 * (c * (1 / 2 : ℝ) ^ k) = 1 / 2 * c * (1 / 2) ^ k := fun k => by ring
  simp only [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- One word of positive weight already contributes. -/
theorem lev_ge_single (k : ℕ) {g : List J → ℝ} (h0 : ∀ w, 0 ≤ g w) (w : List J) (hw : w.length = k) :
    (1 / (2 * (Fintype.card J : ℝ))) ^ k * g w ≤ lev k g := by
  have hJ := cardJ_pos (J := J)
  unfold lev
  have h1 : g w ≤ hsum k g := by
    have h2 : w = hist (fun i : Fin k => w.reverse.get (i.cast (by simp [hw]))) := by
      subst hw
      unfold hist
      rw [eq_comm, List.reverse_eq_iff]
      apply List.ext_get <;> simp
    rw [h2]
    exact Finset.single_le_sum (f := fun z : Fin k → J => g (hist z)) (fun z _ => h0 _) (mem_univ _)
  calc _ = (1 / 2 : ℝ) ^ k * (g w / (Fintype.card J : ℝ) ^ k) := by
        rw [one_div, mul_inv, mul_pow, one_div, inv_pow (Fintype.card J : ℝ)]; ring
    _ ≤ _ := by gcongr

theorem Eword_ge_single {g : List J → ℝ} {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B)
    (w : List J) :
    1 / 2 * ((1 / (2 * (Fintype.card J : ℝ))) ^ w.length * g w) ≤ Eword g := by
  have h1 := partial_le_Eword h0 hB (w.length + 1)
  rw [Finset.sum_range_succ] at h1
  have h2 : 0 ≤ ∑ k ∈ range w.length, 1 / 2 * lev k g :=
    Finset.sum_nonneg fun k _ => by
      rw [lev_eq_iter]; have := (iter_bound h0 hB k []).1; positivity
  have h3 := lev_ge_single w.length h0 w rfl
  linarith

/-- Evaluation through a bounded solution of the Poisson equation. -/
theorem Eword_of_solution {g V : List J → ℝ} {B B' : ℝ} (hg : ∀ w, |g w| ≤ B') (hV : ∀ w, |V w| ≤ B)
    (h : ∀ w, V w = g w + avgStep V w) : Eword g = V [] / 2 := by
  have hn : ∀ n, V [] = ∑ k ∈ range n, lev k g + lev n V := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, lev_succ, add_assoc, ← lev_add]
      congr 2; funext w; exact h w
  have hs := summable_lev_abs hg
  have hlim : Filter.Tendsto (fun n => 1 / 2 * lev n V) Filter.atTop (nhds 0) :=
    (summable_lev_abs hV).tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun n => ∑ k ∈ range n, 1 / 2 * lev k g) Filter.atTop (nhds (V [] / 2)) := by
    have : ∀ n, ∑ k ∈ range n, 1 / 2 * lev k g = V [] / 2 - 1 / 2 * lev n V := by
      intro n; rw [← Finset.mul_sum, hn n]; ring
    simp only [this]
    simpa using hlim.const_sub (V [] / 2)
  rw [Eword_eq]
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h1

/-- Tail bound: a function that vanishes on short words has a small mean. -/
theorem Eword_le_tail {g : List J → ℝ} {c r : ℝ} {n : ℕ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c)
    (h0 : ∀ w, 0 ≤ g w)
    (hshort : ∀ w, w.length < n → g w = 0) (hlong : ∀ w, n ≤ w.length → g w ≤ c * r ^ w.length) :
    Eword g ≤ c / 2 * (r / 2) ^ n / (1 - r / 2) := by
  have hB : ∀ w, |g w| ≤ c := by
    intro w
    rw [abs_of_nonneg (h0 w)]
    by_cases h : w.length < n
    · rw [hshort w h]; exact hc
    · exact (hlong w (not_lt.1 h)).trans (mul_le_of_le_one_right hc (pow_le_one₀ hr hr1))
  have hl : ∀ k, lev k g ≤ if k < n then 0 else c * (r / 2) ^ k := by
    intro k
    split_ifs with h
    · refine (lev_mono k (g := fun _ => 0) fun w hw => (hshort w (by omega)).le).trans ?_
      rw [lev_const]; simp
    · refine (lev_mono k (g := fun _ => c * r ^ k) fun w hw => ?_).trans ?_
      · have := hlong w (by omega); rwa [hw] at this
      · rw [lev_const]; exact le_of_eq (by simp only [div_pow, one_pow]; ring)
  have hgeo : Summable fun k : ℕ => (r / 2) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hs := summable_lev_abs hB
  rw [Eword_eq, ← hs.sum_add_tsum_nat_add n]
  have h1 : ∑ k ∈ range n, 1 / 2 * lev k g ≤ 0 := Finset.sum_nonpos fun k hk => by
    have := hl k; rw [if_pos (Finset.mem_range.1 hk)] at this; linarith
  have h2 : ∑' k, 1 / 2 * lev (k + n) g ≤ ∑' k : ℕ, c / 2 * (r / 2) ^ n * (r / 2) ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff n).2 hs) (hgeo.mul_left _)
    have := hl (k + n); rw [if_neg (by omega), pow_add] at this
    nlinarith
  have h3 : ∑' k : ℕ, c / 2 * (r / 2) ^ n * (r / 2) ^ k = c / 2 * (r / 2) ^ n * (1 - r / 2)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  rw [h3] at h2
  rw [div_eq_mul_inv (c / 2 * (r / 2) ^ n) (1 - r / 2)]; linarith

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
