module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Erasure probabilities on MSB-first polar paths, false for a check step.
The two sensitivity estimates use multiplication throughout and are valid
at both erasure endpoints. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.BEC

def nextZ (b : Bool) (x : ℝ) := if b then x^2 else 2*x-x^2

def Z (b : List Bool) (x : ℝ) := b.foldl (fun z a => nextZ a z) x

theorem Z_cons (a : Bool) (b : List Bool) (x : ℝ) :
    Z (a::b) x = Z b (nextZ a x) := rfl

theorem next_mem (a : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    nextZ a x ∈ Set.Icc (0:ℝ) 1 := by
  rcases hx with ⟨h, h'⟩
  cases a <;> simp [nextZ, abs_of_nonneg h] <;> constructor <;> nlinarith

theorem mono (b : List Bool) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    Z b x ≤ Z b y := by
  induction b generalizing x y with
  | nil => exact h
  | cons a b ih =>
    rw [Z_cons, Z_cons]
    apply ih (next_mem a ⟨hx, h.trans hy⟩).1 _ (next_mem a ⟨hx.trans h, hy⟩).2
    cases a <;> simp [nextZ] <;> nlinarith

theorem box (b : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Z b x ∈ Set.Icc (0:ℝ) 1 := by
  induction b generalizing x with
  | nil => exact hx
  | cons a b ih => exact ih (next_mem a hx)

theorem complement (b : List Bool) (x : ℝ) :
    Z (b.map Bool.not) (1-x) = 1 - Z b x := by
  induction b generalizing x with
  | nil => rfl
  | cons a b ih =>
    have ha : nextZ (!a) (1-x) = 1 - nextZ a x := by
      cases a <;> simp [nextZ] <;> ring
    rw [List.map_cons, Z_cons, Z_cons, ha, ih]

theorem plus_ratio (b : List Bool) {x y r : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (hr : 0 ≤ r) (hxy : r*y ≤ x) :
    r^(2^b.count true : ℕ) * Z b y ≤ Z b x := by
  induction b generalizing x y r with
  | nil => simpa [Z] using hxy
  | cons a b ih =>
    have ix := next_mem a (x := x) ⟨hx, h.trans hy⟩
    have iy := next_mem a (x := y) ⟨hx.trans h, hy⟩
    have hh : nextZ a x ≤ nextZ a y := by cases a <;> simp [nextZ] <;> nlinarith
    rw [Z_cons, Z_cons]
    cases a with
    | false =>
      have h1 := mul_le_mul hxy (show 2-y ≤ 2-x by linarith)
        (show 0 ≤ 2-y by linarith) hx
      have h2 : r * nextZ false y ≤ nextZ false x := by
        simp [nextZ]
        linarith only [h1]
      simpa using ih ix.1 hh iy.2 hr h2
    | true =>
      have h1 : r^2 * nextZ true y ≤ nextZ true x := by
        simpa [nextZ, mul_pow] using pow_le_pow_left₀ (mul_nonneg hr (hx.trans h)) hxy 2
      have hi := ih ix.1 hh iy.2 (sq_nonneg r) h1
      simpa [pow_succ', pow_mul] using hi

theorem sensitivity (b : List Bool) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (hp : 0 < y) :
    (x/y)^(2^b.count true : ℕ) * Z b y ≤ Z b x :=
  plus_ratio b hx h hy (div_nonneg hx hp.le) (div_mul_cancel₀ _ hp.ne').le

theorem dual_ratio (b : List Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) :
    Z b (1/2) - Z b (1/2-δ) ≤
      ((1+2*δ)^(2^b.count false : ℕ)-1)*(1-Z b (1/2)) := by
  have hi := plus_ratio (b.map Bool.not) (x := 1-(1/2)) (y := 1-(1/2-δ))
    (r := (1+2*δ)⁻¹) (by norm_num) (by linarith) (by linarith) (by positivity)
    (by rw [inv_mul_le_iff₀ (by positivity : 0 < 1+2*δ)]; linarith)
  have hc : (b.map Bool.not).count true = b.count false := by
    clear hi
    induction b with
    | nil => rfl
    | cons a b ih => cases a <;> simp [ih]
  rw [hc, complement, complement, inv_pow, inv_mul_le_iff₀ (by positivity)] at hi
  linarith only [hi]

/-- Unlike the exponential majorant, this estimate is linear even when
the product δ times the zero-column weight is large. -/
theorem dual_linear (b : List Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) :
    Z b (1/2) - Z b (1/2-δ) ≤ 2 * (2:ℝ)^b.count false * δ * (1-Z b (1/2-δ)) := by
  have hi := plus_ratio (b.map Bool.not) (x := 1-(1/2)) (y := 1-(1/2-δ))
    (r := 1+(-2*δ)) (by norm_num) (by linarith) (by linarith) (by linarith) (by nlinarith)
  have hc : (b.map Bool.not).count true = b.count false := by
    clear hi
    induction b with
    | nil => rfl
    | cons a b ih => cases a <;> simp [ih]
  rw [hc, complement, complement] at hi
  have hh := one_add_mul_le_pow (show -2 ≤ -2*δ by linarith) (2^b.count false)
  push_cast at hh
  have hz := (box b (x := 1/2-δ) ⟨by linarith, by linarith⟩).2
  linarith only [hi, mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz)]

/-- Every step doubles the denominator exponent and preserves an odd numerator. -/
theorem odd_step (a : Bool) (x : ℝ) (j : ℤ) (k : ℕ)
    (h : x * 2^k = 2*j+1) :
    ∃ l : ℤ, nextZ a x * 2^(k+k) = 2*l+1 := by
  cases a with
  | false =>
    refine ⟨(2:ℤ)^k * (2*j+1) - 2*j^2 - 2*j - 1, ?_⟩
    simp only [nextZ, Bool.false_eq_true, ite_false, pow_add]
    push_cast
    calc
      _ = 2 * (x * 2^k) * 2^k - (x * 2^k)^2 := by ring
      _ = _ := by rw [h]; ring
  | true =>
    refine ⟨2*j^2 + 2*j, ?_⟩
    simp only [nextZ, ite_true, pow_add]
    push_cast
    calc
      _ = (x * 2^k)^2 := by ring
      _ = _ := by rw [h]; ring

theorem odd_path (b : List Bool) (x : ℝ) (j : ℤ) (k : ℕ)
    (h : x * 2^k = 2*j+1) :
    ∃ l : ℤ, Z b x * 2^(k*2^b.length) = 2*l+1 := by
  induction b generalizing x j k with
  | nil => exact ⟨j, by simpa [Z] using h⟩
  | cons a b ih =>
    obtain ⟨l, hl⟩ := odd_step a x j k h
    rw [Z_cons, List.length_cons, pow_succ', ← mul_assoc, mul_two]
    exact ih _ _ _ hl

theorem no_half (a : Bool) (b : List Bool) : Z (a::b) (1/2) ≠ 1/2 := by
  obtain ⟨l, hl⟩ := odd_path (a::b) (1/2) 0 1 (by norm_num)
  intro h
  rw [h, one_mul, List.length_cons, pow_succ, mul_two] at hl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^b.length ≠ 0 by positivity)
  rw [hn, show n.succ + n.succ = n+n+1+1 by omega, pow_succ, pow_succ] at hl
  have he : (2:ℝ)^(n+n) * 2 = 2*l+1 := by linarith
  have hi : (2:ℤ)^(n+n) * 2 = 2*l+1 := by exact_mod_cast he
  omega

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.BEC
