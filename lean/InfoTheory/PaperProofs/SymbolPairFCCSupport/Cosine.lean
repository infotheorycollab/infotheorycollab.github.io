module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Small
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Discrete normalized sine weights. Both second moments follow by
telescoping real trigonometric sums. -/
open Finset Real

namespace InfoTheory.PaperProofs.SymbolPairFCC

def θ (M : ℕ) := π / (M : ℝ)
def S (M a : ℕ) := Real.sin (θ M * ((a : ℝ) + 1/2))
def W (M a : ℕ) := S M a / ∑ i ∈ range M, S M i

variable {M : ℕ}

theorem angle_bounds (hM : 2 ≤ M) : 0 < θ M ∧ θ M < π ∧ θ M * M = π := by
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  unfold θ
  exact ⟨by positivity, div_lt_self pi_pos hm, div_mul_cancel₀ _ (by linarith)⟩

theorem sine_prefix (M r : ℕ) :
    2 * sin (θ M/2) * (∑ a ∈ range r, S M a) = 1 - cos (θ M*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih, S, Nat.cast_succ]
    have h := Real.cos_sub_cos (θ M*r) (θ M*(r+1))
    rw [show (θ M*r + θ M*(r+1))/2 = θ M*(r+1/2) by ring,
      show (θ M*r - θ M*(r+1))/2 = -(θ M/2) by ring, Real.sin_neg] at h
    linarith

theorem sine_total (hM : 2 ≤ M) : ∑ a ∈ range M, S M a = 1 / sin (θ M/2) := by
  obtain ⟨h0,h1,hπ⟩ := angle_bounds hM
  have h := sine_prefix M M
  rw [hπ, Real.cos_pi] at h
  apply (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ M/2) (by linarith)).ne').2
  linarith

theorem normalized (hM : 2 ≤ M) (r : ℕ) :
    ∑ a ∈ range r, W M a = (1 - cos (θ M*r))/2 := by
  simp only [W, sine_total hM, one_div, div_inv_eq_mul, ← Finset.sum_mul]
  linarith [sine_prefix M r]

theorem weight_one (hM : 2 ≤ M) : ∑ a ∈ range M, W M a = 1 := by
  rw [normalized hM, (angle_bounds hM).2.2, Real.cos_pi]
  norm_num

theorem weight_pos (hM : 2 ≤ M) {a : ℕ} (ha : a < M) : 0 < W M a := by
  obtain ⟨h0,h1,hπ⟩ := angle_bounds hM
  have h : (a:ℝ)+1 ≤ M := by exact_mod_cast ha
  rw [W, sine_total hM, S]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
    (one_div_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))

theorem sine_squares (hM : 2 ≤ M) (x : ℝ) :
    ∑ a ∈ range M, sin (θ M * ((a : ℝ)+x))^2 = (M : ℝ)/2 := by
  obtain ⟨h0,h1,hπ⟩ := angle_bounds hM
  let f (r : ℕ) := sin (2 * θ M * (r+x) - θ M)
  have hstep (r : ℕ) :
      f (r+1) - f r = 2 * sin (θ M) * cos (2 * (θ M * (r+x))) := by
    unfold f
    rw [Nat.cast_succ, Real.sin_sub_sin]
    congr 2 <;> congr 1 <;> ring
  have hf : f M = f 0 := by
    unfold f
    rw [show 2 * θ M * (M+x) - θ M = 2 * θ M * (0+x) - θ M + 2*π by
      linarith, Real.sin_add_two_pi]
    simp
  have hc : ∑ a ∈ range M, cos (2 * (θ M * (a+x))) = 0 := by
    apply (mul_eq_zero.mp (show 2 * sin (θ M) * (∑ a ∈ range M, cos (2 * (θ M * (a+x)))) = 0 by
      rw [Finset.mul_sum]
      simp only [← hstep, Finset.sum_range_sub, hf, sub_self])).resolve_left
    exact (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h0 h1)).ne'
  simp only [Real.sin_sq_eq_half_sub, Finset.sum_sub_distrib, ← Finset.sum_div, hc,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem sine_second (hM : 2 ≤ M) :
    (∑ a ∈ range M, W M a ^ 2) = M / 2 * sin (θ M/2) ^ 2 ∧
    (∑ a ∈ range M, W M a ^ 2) < π^2 / (8*M) := by
  have he : (∑ a ∈ range M, W M a ^ 2) = M / 2 * sin (θ M/2) ^ 2 := by
    simp only [W, sine_total hM, one_div, div_inv_eq_mul, mul_pow, ← Finset.sum_mul]
    unfold S
    rw [sine_squares hM]
  refine ⟨he, ?_⟩
  obtain ⟨h0,h1,_⟩ := angle_bounds hM
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ M/2) (by linarith)
  rw [he]
  calc
    _ < (M:ℝ)/2 * (θ M/2)^2 := by
      have h := Real.sin_lt (by linarith : 0 < θ M/2)
      exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    _ = π^2 / (8*M) := by unfold θ; field_simp; norm_num

def stepAt (r a : ℕ) : ℝ := if r < a then 1 else 0

theorem steps {a : ℕ} (ha : a ≤ M) : ∑ r ∈ range M, stepAt r a = a := by
  have h : (range M).filter (fun r => r < a) = range a := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  simp only [stepAt, ← sum_filter, h, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem gap_sum {a b : ℕ} (ha : a < M) (hb : b < M) :
    |(a : ℝ) - b| = ∑ r ∈ range M,
      (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b) := by
  have he (r : ℕ) :
      stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b =
      stepAt r a + stepAt r b - 2 * stepAt r (min a b) := by
    unfold stepAt
    simp only [lt_min_iff]
    by_cases h : r < a <;> by_cases h' : r < b <;> simp [h,h'] ; norm_num
  simp only [he, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, steps ha.le, steps hb.le,
    steps (show min a b ≤ M by omega)]
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (by exact sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by exact sub_nonneg.mpr (Nat.cast_le.mpr h))]
    ring

theorem cdf_sum (w : ℕ → ℝ) (hw : ∑ a ∈ range M, w a = 1) :
    ∑ a ∈ range M, ∑ b ∈ range M, w a * w b * |(a : ℝ)-b| =
      ∑ r ∈ range M, 2 * (∑ a ∈ range (r+1), w a) * (1-∑ a ∈ range (r+1), w a) := by
  have layer (r : ℕ) (hr : r ∈ range M) :
      (∑ a ∈ range M, ∑ b ∈ range M, w a * w b *
        (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b)) =
      2 * (∑ a ∈ range (r+1), w a) * (1-∑ a ∈ range (r+1), w a) := by
    have hA : ∑ a ∈ range M, w a * (1-stepAt r a) = ∑ a ∈ range (r+1), w a := by
      have h : (range M).filter (fun a => a ≤ r) = range (r+1) := by
        ext i
        simp only [mem_filter, mem_range] at *
        omega
      rw [← h, sum_filter]
      apply sum_congr rfl
      intro i _
      unfold stepAt
      rcases le_or_gt i r with hi|hi
      · simp [hi, not_lt_of_ge hi]
      · simp [hi, not_le_of_gt hi]
    have hB : ∑ a ∈ range M, w a * stepAt r a = 1 - ∑ a ∈ range (r+1), w a := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hw] at hA
      linarith
    have hp (a b : ℕ) :
        w a * w b * (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b) =
        w a * stepAt r a * (w b * (1-stepAt r b)) + w a * (1-stepAt r a) * (w b * stepAt r b) := by ring
    simp only [hp, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA, hB]
    ring
  calc
    _ = ∑ a ∈ range M, ∑ b ∈ range M, ∑ r ∈ range M, w a * w b *
        (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      rw [gap_sum (mem_range.mp ha) (mem_range.mp hb), Finset.mul_sum]
    _ = _ := by
      simp_rw [show ∀ a, (∑ b ∈ range M, ∑ r ∈ range M, w a * w b *
        (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b)) =
        ∑ r ∈ range M, ∑ b ∈ range M, w a * w b *
        (stepAt r a * (1-stepAt r b) + (1-stepAt r a) * stepAt r b) from fun _ => sum_comm]
      rw [sum_comm]
      exact sum_congr rfl layer

theorem sine_distance (hM : 2 ≤ M) :
    ∑ a ∈ range M, ∑ b ∈ range M, W M a * W M b * |(a : ℝ)-b| = (M : ℝ)/4 := by
  rw [cdf_sum _ (weight_one hM)]
  have he (r : ℕ) : 2 * (∑ a ∈ range (r+1), W M a) * (1-∑ a ∈ range (r+1), W M a) =
      sin (θ M * (r+1))^2 / 2 := by
    rw [normalized hM, Nat.cast_succ]
    nlinarith [Real.sin_sq_add_cos_sq (θ M * (r+1))]
  simp only [he, ← Finset.sum_div, sine_squares hM]
  ring

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Weighted pair Plotkin bound by the three nonconstant binary characters.
A single nested-run family suffices at all widths. -/
open Finset Real

namespace InfoTheory.PaperProofs.SymbolPairFCC

def avg (M : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range M, ∑ j ∈ range M, W M i * W M j * f i j

variable {M : ℕ}

theorem avg_mono (hM : 2 ≤ M) (f g : ℕ → ℕ → ℝ)
    (h : ∀ i j, i < M → j < M → f i j ≤ g i j) : avg M f ≤ avg M g := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have ha := mem_range.mp hi
  have hb := mem_range.mp hj
  exact mul_le_mul_of_nonneg_left (h i j ha hb)
    (mul_pos (weight_pos hM ha) (weight_pos hM hb)).le
theorem avg_add (M : ℕ) (f g : ℕ → ℕ → ℝ) :
    avg M (fun i j => f i j + g i j) = avg M f + avg M g := by
  simp only [avg, mul_add, sum_add_distrib]
theorem avg_sub (M : ℕ) (f g : ℕ → ℕ → ℝ) :
    avg M (fun i j => f i j - g i j) = avg M f - avg M g := by
  simp only [avg, mul_sub, sum_sub_distrib]
theorem avg_scale (M : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    avg M (fun i j => a*f i j) = a*avg M f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]
theorem avg_const (hM : 2 ≤ M) (a : ℝ) :
    avg M (fun _ _ => a) = a := by
  simp only [avg, ← Finset.sum_mul, ← Finset.mul_sum, weight_one hM, mul_one, one_mul]

def signBit (b : Bool) : ℝ := if b then -1 else 1

theorem binary_plotkin (hM : 2 ≤ M) (a : ℕ → Bool) :
    avg M (fun i j => (bit (a i != a j) : ℝ)) ≤ 1/2 := by
  let u (i : ℕ) := signBit (a i)
  have he (x y : Bool) : 2*(bit (x != y) : ℝ) = 1 - signBit x * signBit y := by
    cases x <;> cases y <;> norm_num [signBit, bit]
  have hsq : avg M (fun i j => u i * u j) = (∑ i ∈ range M, W M i * u i)^2 := by
    simp only [avg, sq, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hi : 2 * avg M (fun i j => (bit (a i != a j) : ℝ)) =
      1 - (∑ i ∈ range M, W M i * u i)^2 := by
    rw [← avg_scale]
    simp only [he]
    rw [avg_sub, avg_const hM, hsq]
  linarith [sq_nonneg (∑ i ∈ range M, W M i * u i)]
theorem color_plotkin (hM : 2 ≤ M) (a b : ℕ → Bool) :
    avg M (fun i j => (edge (a i != a j) (b i != b j) : ℝ)) ≤ 3/4 := by
  have he (x y z w : Bool) :
      2*(edge (x != y) (z != w) : ℝ) =
        (bit (x != y) : ℝ) + bit (z != w) + bit ((x != z) != (y != w)) := by
    cases x <;> cases y <;> cases z <;> cases w <;> norm_num [edge, bit]
  have hi := binary_plotkin hM (fun i => a i != b i)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [← avg_scale]
  simp only [he]
  rw [avg_add, avg_add]
  linarith [binary_plotkin hM a, binary_plotkin hM b]

theorem split_rows (p : ℕ → Word) (r : ℕ) (hp : ∀ i, (p i).length = r+1) :
    ∃ (b : ℕ → Bool) (q : ℕ → Word), (∀ i, p i = b i :: q i) ∧
      ∀ i, (q i).length = r := by
  refine ⟨fun i => (p i).headD false, fun i => (p i).tail, ?_, ?_⟩
  · intro i
    cases he : p i with
    | nil => have := hp i; rw [he] at this; simp at this
    | cons => simp [he]
  · simp [hp]

theorem inner_plotkin (hM : 2 ≤ M) (a : ℕ → Bool) (p : ℕ → Word) (r : ℕ)
    (hp : ∀ i, (p i).length = r) :
    avg M (fun i j => (path (a i != a j) (diff (p i) (p j)) false : ℝ)) ≤
      3/4*r + 1/2 := by
  induction r generalizing a p with
  | zero =>
    have h (i : ℕ) := List.eq_nil_of_length_eq_zero (hp i)
    have he (c : Bool) : edge c false = bit c := by cases c <;> rfl
    simpa [h, diff, he] using binary_plotkin hM a
  | succ r ih =>
    obtain ⟨b,q,h,hq⟩ := split_rows p r hp
    simp only [h, diff, path_cons, Nat.cast_add, Nat.cast_succ]
    rw [avg_add]
    linarith [ih b q hq, color_plotkin hM a b]

theorem path_plotkin (hM : 2 ≤ M) (p : ℕ → Word) (r : ℕ) (hr : 1 ≤ r)
    (hp : ∀ i, (p i).length = r) :
    avg M (fun i j => (path false (diff (p i) (p j)) false : ℝ)) ≤
      3/4*r + 1/4 := by
  obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
  obtain ⟨b,q,h,hq⟩ := split_rows p n hp
  have he (c : Bool) : edge false c = bit c := by cases c <;> rfl
  simp only [h, diff, path_cons, he, Nat.cast_add, Nat.cast_one]
  rw [avg_add]
  linarith [inner_plotkin hM b q n hq, binary_plotkin hM b]

theorem weighted_plotkin (hM : 2 ≤ M) {t T r : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (p : ℕ → Word) (hp : ∀ i, (p i).length = r)
    (hd : ∀ i j, i < M → j < M → i ≠ j →
      (2*t : ℝ) ≤ T*|(i:ℝ)-j| + path false (diff (p i) (p j)) false) :
    2*(t:ℝ)*(1-π^2/(8*M)) ≤ T*(M/4:ℝ) + 3/4*r + 1/4 := by
  have hdiag : avg M (fun i j => if i=j then (1:ℝ) else 0) =
      ∑ i ∈ range M, W M i ^ 2 := by
    unfold avg
    refine sum_congr rfl fun i hi => ?_
    simp [hi, sq]
  have h := avg_mono hM (fun i j => (2*t:ℝ)*(1-(if i=j then 1 else 0)))
    (fun i j => (T:ℝ)*|(i:ℝ)-j| + path false (diff (p i) (p j)) false) (by
      intro i j hi hj
      by_cases he : i=j
      · simp [he]
      simpa [he] using hd i j hi hj he)
  rw [avg_scale, avg_sub, avg_const hM, hdiag, avg_add, avg_scale,
    show avg M (fun i j => |(i:ℝ)-j|) = (M:ℝ)/4 from sine_distance hM] at h
  have htt : (0:ℝ) < t := by exact_mod_cast ht
  have hh := mul_lt_mul_of_pos_left (sine_second hM).2 (show (0:ℝ) < 2*t by positivity)
  linarith [path_plotkin hM p r hr hp]

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Sharp cosine-weighted converse for nested run messages. -/
open Finset Real

namespace InfoTheory.PaperProofs.SymbolPairFCC

def nested (k n : ℕ) : Word := false :: (List.replicate (n+1) true ++ zeros (k-n-2))

theorem nested_length {k n : ℕ} (h : n+3 ≤ k) : (nested k n).length = k := by
  simp only [nested, zeros, List.length_cons, List.length_append, List.length_replicate]
  omega

theorem nested_weight {k n : ℕ} (h : n+3 ≤ k) : wt (nested k n) = n+2 := by
  have he (a : Bool) (n : ℕ) : path a (zeros (n+1)) false = bit a := by
    simpa [edge, bit] using path_zeros a false n []
  rw [nested, wt, path_ones, show k-n-2 = k-n-3+1 by omega, he, bit]

theorem nested_final {k n : ℕ} (h : n+3 ≤ k) : finalBit (nested k n) = false := by
  rw [nested, finalBit, run_last, show k-n-2 = k-n-3+1 by omega]
  simpa [lastBit, zeros] using run_last (k-n-3) true false []

theorem nested_dist {k n m : ℕ} (hn : n < m) (hm : m+3 ≤ k) :
    dpair (nested k n) (nested k m) = m-n+1 := by
  obtain ⟨d,hd⟩ : ∃ d, m = n+1+d := ⟨m-n-1,by omega⟩
  let z := k-m-3
  have h1 : List.replicate (m+1) true =
      List.replicate (n+1) true ++ List.replicate (d+1) true := by
    rw [← List.replicate_add, show n+1+(d+1) = m+1 by omega]
  have h2 : zeros (k-n-2) = zeros (d+1) ++ zeros (z+1) := by
    unfold zeros
    rw [← List.replicate_add, show d+1+(z+1) = k-n-2 by unfold z; omega]
  have h3 : path true (zeros (z+1)) false = 1 := by
    simpa [edge, bit] using path_zeros true false z []
  rw [dpair, nested, nested, h1, h2, show k-m-2 = z+1 by unfold z; omega,
    List.append_assoc, diff, diff_append (Eq.refl _), diff_self,
    diff_append (by simp [zeros]), diff_self]
  simp only [zeros, List.length_replicate, diff_rep, Bool.false_bne]
  change path false (zeros (n+1) ++ (List.replicate (d+1) true ++ zeros (z+1))) false = _
  rw [path_zeros, path_ones, h3, bit]
  omega

theorem nested_plotkin {k t T M : ℕ} (hM : 2 ≤ M) (ht : 1 ≤ t) (hT : 1 ≤ T)
    (hk : (M-1)*T+3 ≤ k) :
    2*(t:ℝ)*(1-π^2/(8*M)) ≤ T*(M/4:ℝ) + 3/4*redundancy k t T + 1/4 := by
  let r := redundancy k t T
  obtain ⟨p,hp,hs⟩ := feasible_min k t T
  have h1 : T+1 ≤ k := by
    have := Nat.mul_le_mul_right T (show 1 ≤ M-1 by omega)
    rw [Nat.one_mul] at this
    omega
  have hr : 1 ≤ r := by unfold r; have := first_bit_min t hT h1; omega
  let x (i : ℕ) := nested k (i*T)
  have hlen (i : ℕ) (hi : i < M) : i*T+3 ≤ k := by
    have := Nat.mul_le_mul_right T (show i ≤ M-1 by omega)
    omega
  have hx (i : ℕ) (hi : i < M) : (x i).length = k := nested_length (hlen i hi)
  let P (i : ℕ) := if i < M then p (x i) else zeros r
  have hP (i : ℕ) : (P i).length = r := by
    unfold P
    split
    · exact hp _ (hx i (by assumption))
    · simp [zeros]
  have hdist (i j : ℕ) (hi : i<M) (hj : j<M) (hij : i<j) :
      (2*t:ℝ) ≤ T*|(i:ℝ)-j| + path false (diff (P i) (P j)) false := by
    have hij' := Nat.mul_lt_mul_of_pos_right hij hT
    have hb : wt (x i)/T ≠ wt (x j)/T := by
      rw [show wt (x i) = i*T+2 from nested_weight (hlen i hi),
        show wt (x j) = j*T+2 from nested_weight (hlen j hj),
        Nat.add_comm, Nat.add_comm (j*T), Nat.mul_comm i, Nat.mul_comm j,
        Nat.add_mul_div_left _ _ hT, Nat.add_mul_div_left _ _ hT]
      omega
    have hsep := hs (x i) (x j) (hx i hi) (hx j hj) hb
    have hjoin := joins (x := x i) (y := x j) (by rw [hx i hi]; omega)
      ((hx i hi).trans (hx j hj).symm) (p (x i)) (p (x j))
    rw [show finalBit (x i) = false from nested_final (hlen i hi),
      show finalBit (x j) = false from nested_final (hlen j hj),
      show first (x i) = false by rfl, show first (x j) = false by rfl,
      show dpair (x i) (x j) = j*T-i*T+1 from nested_dist hij' (hlen j hj)] at hjoin
    have he : 2*t+i*T ≤ j*T+path false (diff (p (x i)) (p (x j))) false := by
      simp [edge,bit] at hjoin
      omega
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij.le))]
    simp only [P, hi, hj, ite_true]
    have he' : (2*t:ℝ)+i*T ≤ j*T+path false (diff (p (x i)) (p (x j))) false := by
      exact_mod_cast he
    linarith
  apply weighted_plotkin hM hr ht P hP
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hdist _ _ hi hj h
  rw [abs_sub_comm, diff_comm]
  exact hdist _ _ hj hi h

theorem cosine_raw {k t T : ℕ} (ht : 1 ≤ t) (hT : 1 ≤ T)
    (hk : (⌈π*√((t:ℝ)/T)⌉₊-1)*T+3 ≤ k) :
    8/3*(t:ℝ) - 2*π/3*√((t:ℝ)*T) - (1/3+(T:ℝ)/6) ≤ redundancy k t T := by
  let x := π*√((t:ℝ)/T)
  let M := ⌈x⌉₊
  have hp : (0:ℝ)<T := by exact_mod_cast hT
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x ≤ M := Nat.le_ceil _
  have h2 : (M:ℝ) < x+1 := Nat.ceil_lt_add_one hx
  have hs : (T:ℝ)*x^2 = π^2*t := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have he : (T:ℝ)*x = π*√((t:ℝ)*T) := by
    have hh : ((T:ℝ)*x)^2 = (π*√((t:ℝ)*T))^2 := by
      rw [mul_pow, mul_pow π (√((t:ℝ)*T)) 2, Real.sq_sqrt (by positivity : (0:ℝ) ≤ t*T)]
      linarith only [congrArg (fun a : ℝ => a*T) hs]
    have hn : 0 ≤ π*√((t:ℝ)*T) := by positivity
    nlinarith [mul_nonneg hp.le hx]
  by_cases hm : 2 ≤ M
  · have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
    have hm0 : (0:ℝ)<M := by linarith
    have h := nested_plotkin hm ht hT hk
    have hclear : 8*(t:ℝ)*M - π^2*t ≤ T*M^2 + 3*(redundancy k t T:ℝ)*M + M := by
      field_simp at h
      linarith
    have hround : ((M:ℝ)-x)^2 ≤ 1 := by nlinarith
    have hc := mul_le_mul_of_nonneg_left hround hp.le
    have hh := mul_le_mul_of_nonneg_left hm' hp.le
    apply le_of_mul_le_mul_right _ hm0
    have hmhe := congrArg (fun z : ℝ => z*M) he
    linarith only [hclear,hs,hc,hh,hmhe]
  have hm' : (M:ℝ) ≤ 1 := by exact_mod_cast (show M ≤ 1 by omega)
  have h3 : π^2*t ≤ T := by
    rw [← hs]
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) hp.le]
  have ht0 : (0:ℝ) ≤ t := by positivity
  have h4 := mul_le_mul_of_nonneg_right (show 8 ≤ π^2 by nlinarith [Real.pi_gt_three]) ht0
  have h5 : (T:ℝ)*x^2 ≤ T*x := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hp.le
  have hr : 0 ≤ (redundancy k t T : ℝ) := by positivity
  linarith

theorem cosine_weight {k t : ℕ} (ht : 1 ≤ t) (hk : ⌈π*√(t:ℝ)⌉₊+2 ≤ k) :
    8/3*(t:ℝ) - 2*π/3*√(t:ℝ) - 1/2 ≤ redundancy k t 1 := by
  have h := cosine_raw (k := k) (T := 1) ht (by decide) (by
    simp only [Nat.cast_one, div_one, Nat.mul_one]
    have hh : 0 < ⌈π*√(t:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega)
  simp only [Nat.cast_one, mul_one] at h
  linarith

theorem cosine_bins {k t T : ℕ} (ht : 1 ≤ t) (hT : 2 ≤ T)
    (hk : ⌈π*√((t:ℝ)/T)⌉₊*T+1 ≤ k) :
    8/3*(t:ℝ) - 2*π/3*√((t:ℝ)*T) - T ≤ redundancy k t T := by
  have h : (⌈π*√((t:ℝ)/T)⌉₊-1)*T+3 ≤ k := by
    have hh : 0 < ⌈π*√((t:ℝ)/T)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hm := Nat.mul_le_mul_right T hh
    rw [Nat.one_mul] at hm
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  linarith [cosine_raw ht (show 1 ≤ T by omega) h]

end InfoTheory.PaperProofs.SymbolPairFCC
end
