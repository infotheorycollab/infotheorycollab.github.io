module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Finset

def cost (x ℓ : ℝ) (m : ℤ) := (2:ℝ) ^ (x-m) * (x-m-ℓ)
def best (x ℓ : ℝ) := ⌈x-ℓ+1⌉
def phi (x ℓ : ℝ) := cost x ℓ (best x ℓ)

theorem step (x ℓ : ℝ) (m : ℤ) :
    cost x ℓ m - cost x ℓ (m+1) = (2:ℝ)^(x-(m:ℝ)-1) * (x-ℓ+1-m) := by
  unfold cost
  rw [Int.cast_add, Int.cast_one, ← sub_sub]
  have he : (2:ℝ)^(x-(m:ℝ)) = (2:ℝ)^(x-(m:ℝ)-1) * 2 := by
    conv_rhs => rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    ring
  rw [he]
  ring

theorem optimum (x ℓ : ℝ) (m : ℤ) : phi x ℓ ≤ cost x ℓ m := by
  let k := best x ℓ
  have hl : x-ℓ+1 ≤ (k:ℝ) := Int.le_ceil _
  have hu : (k:ℝ) < x-ℓ+1+1 := Int.ceil_lt_add_one _
  rcases le_total k m with h|h
  · have mono : Monotone (fun i : ℕ => cost x ℓ (k+i)) := by
      apply monotone_nat_of_le_succ
      intro i
      dsimp
      rw [← add_assoc, ← sub_nonpos, step]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have := mono (show 0 ≤ (m-k).toNat from Nat.zero_le _)
    change cost x ℓ k ≤ cost x ℓ m
    simpa only [Nat.cast_zero, add_zero, show k + ↑(m-k).toNat = m by omega] using this
  · have mono : Monotone (fun i : ℕ => cost x ℓ (k-i)) := by
      apply monotone_nat_of_le_succ
      intro i
      dsimp
      rw [show k-(i:ℤ) = k-((i:ℤ)+1)+1 by omega, ← sub_nonneg, step]
      apply mul_nonneg (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have := mono (show 0 ≤ (k-m).toNat from Nat.zero_le _)
    change cost x ℓ k ≤ cost x ℓ m
    simpa only [Nat.cast_zero, sub_zero, show k - ↑(k-m).toNat = m by omega] using this

theorem phi_neg (x ℓ : ℝ) : phi x ℓ < 0 := by
  have h : x-ℓ+1 ≤ (best x ℓ : ℝ) := Int.le_ceil _
  exact mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^(x-best x ℓ)) (by linarith)

/-- The none branch is an unused word, with infinite input length. -/
def mass : Option ℕ → ℝ
  | none => 0
  | some l => (2:ℝ)^(-(l:ℝ))

def phase (p : ℝ) := Int.fract (-Real.logb 2 p)

theorem pointwise {p : ℝ} (hp : 0 < p) (l : Option ℕ) (ℓ : ℝ) :
    p * phi (phase p) ℓ ≤ mass l * (Real.logb 2 (mass l / p) - ℓ) := by
  cases l with
  | none =>
    rw [mass, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (phi_neg _ _).le
  | some l =>
    let m : ℤ := l - ⌊-Real.logb 2 p⌋
    have h : phase p - (m : ℝ) = -(l:ℝ) - Real.logb 2 p := by
      unfold phase Int.fract m
      push_cast
      ring
    have h₀ : 0 < (2:ℝ) := by norm_num
    have h₁ : (2:ℝ) ≠ 1 := by norm_num
    refine (mul_le_mul_of_nonneg_left (optimum _ _ m) hp.le).trans_eq ?_
    rw [cost, h, Real.rpow_sub h₀, Real.rpow_logb h₀ h₁ hp, mass,
      Real.logb_div (by positivity) hp.ne', Real.logb_rpow h₀ h₁]
    field_simp

variable {α : Type*} [Fintype α]

def divergence (Q P : α → ℝ) := ∑ x, Q x * Real.logb 2 (Q x / P x)

/-- Finite-blocklength v2f dual. Works on every finite alphabet and
allows zero-length words too, a relaxation of the printed domain. -/
theorem kraft_dual (P : α → ℝ) (hp : ∀ x, 0 < P x)
    (l : α → Option ℕ) (hk : ∑ x, mass (l x) = 1) (ℓ : ℝ) :
    ℓ + ∑ x, P x * phi (phase (P x)) ℓ ≤ divergence (mass ∘ l) P := by
  have h := sum_le_sum (s := univ) fun x _ => pointwise (hp x) (l x) ℓ
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hk, one_mul] at h
  unfold divergence
  simp only [Function.comp_apply]
  linarith

/-- Exact change-of-measure identity from the tilted converse. Z is
the block normalization, equal to the nth power of the symbol partition
function for product targets. -/
theorem tilt (Q P : α → ℝ) (hP : ∀ x, 0 < P x)
    (hs : ∑ x, Q x = 1) {k δ Z : ℝ} (hu : ∀ x, Q x = 0 ∨ Q x = (2:ℝ)^(-k))
    (hz : 0 < Z) :
    divergence Q (fun x => P x ^ (1 - δ) / Z) =
      (1 - δ) * divergence Q P + Real.logb 2 Z - δ * k := by
  have h (x : α) : Q x * Real.logb 2 (Q x / (P x ^ (1-δ) / Z)) =
      (1-δ) * (Q x * Real.logb 2 (Q x / P x)) + Q x * (Real.logb 2 Z - δ*k) := by
    have hp := hP x
    rcases hu x with h|h
    · simp [h]
    rw [h, Real.logb_div (by positivity) (by positivity), Real.logb_div (by positivity) hz.ne',
      Real.logb_div (by positivity) hp.ne', Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hp]
    ring
  unfold divergence
  simp_rw [h, sum_add_distrib, ← mul_sum, ← sum_mul, hs]
  ring

def forward := -(1:ℝ)/2 - Real.logb 2 (Real.log 2)
def reverse := Real.logb 2 (4 * Real.log 2 / Real.exp 1)

theorem dual_sum : forward + reverse = 3/2 - 1 / Real.log 2 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold forward reverse Real.logb
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) h.ne',
    Real.log_exp, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  field_simp
  ring

theorem dual_integral : forward + reverse = ∫ u in (0:ℝ)..1, u + 1 - (2:ℝ)^u := by
  have hp : 0 < (2:ℝ) := by norm_num
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : (∫ u in (0:ℝ)..1, (2:ℝ)^u) = 1 / Real.log 2 := by
    simp_rw [Real.rpow_def_of_pos hp]
    rw [intervalIntegral.integral_comp_mul_left Real.exp h.ne', integral_exp]
    norm_num [Real.exp_log hp, one_div]
  rw [dual_sum, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), he,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), integral_id,
    intervalIntegral.integral_const]
  norm_num

theorem periodic (x ℓ : ℝ) : phi (x+1) ℓ = phi x ℓ := by
  apply le_antisymm
  · refine (optimum (x+1) ℓ (best x ℓ + 1)).trans_eq ?_
    unfold phi cost
    rw [Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  · refine (optimum x ℓ (best (x+1) ℓ - 1)).trans_eq ?_
    unfold phi cost
    rw [Int.cast_sub, Int.cast_one, show x - ((best (x+1) ℓ:ℝ) - 1) =
        x+1 - (best (x+1) ℓ:ℝ) by ring]

theorem phase_cost (t y : ℝ) (hl : 0 ≤ y) (hr : y < 1) :
    phi (t+y) (1+t) = (2:ℝ)^t / 2 * 2^y * (y-2) := by
  have he : phi (t+y) (1+t) = cost (t+y) (1+t) 1 := by
    rcases hl.eq_or_lt with he|he
    · subst y
      have hb : best (t+0) (1+t) = 0 := by unfold best; rw [show t+0-(1+t)+1=0 by ring]; simp
      rw [phi, hb]
      have hs := step (t+0) (1+t) 0
      rw [Int.cast_zero, show t+0-(1+t)+1-(0:ℝ)=0 by ring, mul_zero] at hs
      exact sub_eq_zero.mp hs
    · have hb : best (t+y) (1+t) = 1 := by
        rw [best, Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [phi, hb]
  rw [he, cost, Int.cast_one, Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_one, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring

theorem geometric_weighted {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 1 < r) (h : r^q = 2) :
    (∑ i ∈ range q, r^i * ((i:ℝ)/q - 2)) = -r / (q*(r-1)^2) := by
  have hd : r-1 ≠ 0 := by linarith
  have hq' : (q : ℝ) ≠ 0 := by positivity
  let f (i : ℕ) := r^i * (((i:ℝ)/q - 2)/(r-1) - r/(q*(r-1)^2))
  have step' (i : ℕ) : r^i * ((i:ℝ)/q - 2) = f (i+1) - f i := by
    unfold f
    rw [pow_succ]
    push_cast
    field_simp
    ring
  simp_rw [step']
  rw [sum_range_sub]
  unfold f
  rw [h, pow_zero, Nat.cast_zero]
  field_simp
  ring

/-- The dual average on the q-point coset is unchanged by choosing a
different first point. This uses exact periodicity, including the tie. -/
theorem rotate {q : ℕ} (hq : 0 < q) (x ℓ : ℝ) (k : ℕ) :
    (∑ i ∈ range q, phi (x + i/(q:ℝ)) ℓ) =
      ∑ i ∈ range q, phi ((x+k/(q:ℝ)) + i/(q:ℝ)) ℓ := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    let f (i : ℕ) := phi (x + k/(q:ℝ) + i/(q:ℝ)) ℓ
    have he : f q = f 0 := by
      unfold f
      rw [div_self hq', periodic, Nat.cast_zero, zero_div, add_zero]
    have eq := sum_range_succ' f q
    rw [sum_range_succ, he, add_left_inj] at eq
    refine eq.trans ?_
    apply sum_congr rfl
    intro i _
    unfold f
    push_cast
    congr 1
    ring

theorem rotate_int {q : ℕ} (hq : 0 < q) (x ℓ : ℝ) (k : ℤ) :
    (∑ i ∈ range q, phi (x + i/(q:ℝ)) ℓ) =
      ∑ i ∈ range q, phi ((x+k/(q:ℝ)) + i/(q:ℝ)) ℓ := by
  rcases le_total 0 k with h|h
  · have hk : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    simpa only [hk] using rotate hq x ℓ k.toNat
  · have he := rotate hq (x+k/(q:ℝ)) ℓ (-k).toNat
    have hk : ((-k).toNat : ℝ) = -(k:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
    rw [hk, show x + k/(q:ℝ) + -(k:ℝ)/q = x by ring] at he
    exact he.symm

def ratio (q : ℕ) := (2:ℝ)^((1:ℝ)/q)
def theta (q : ℕ) := 1 + Real.logb 2 (q*(ratio q - 1))
def delta (q : ℕ) (u : ℝ) := Int.fract (q * (theta q - u)) / q
def curve (q : ℕ) (u : ℝ) := 1 + theta q - delta q u -
  (2:ℝ)^((1:ℝ)/q - delta q u) / (q * (ratio q - 1))

theorem ratio_spec {q : ℕ} (hq : 0 < q) :
    1 < ratio q ∧ (ratio q)^q = 2 ∧ ∀ i : ℕ, (2:ℝ)^((i:ℝ)/q) = (ratio q)^i := by
  have hr (i : ℕ) : (2:ℝ)^((i:ℝ)/q) = (ratio q)^i := by
    unfold ratio
    rw [show (i:ℝ)/q = (1/(q:ℝ))*i by ring, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast]
  refine ⟨Real.one_lt_rpow (by norm_num) (by positivity), ?_, hr⟩
  rw [← hr, div_self (by positivity : (q:ℝ) ≠ 0), Real.rpow_one]

/-- Evaluate the dual on the exact uniform coset. No arithmeticity,
mixing or asymptotic attainability hypothesis enters the identity. -/
theorem coset {q : ℕ} (hq : 0 < q) (u : ℝ) :
    let ℓ := 1 + theta q - delta q u
    ℓ + (∑ i ∈ range q, phi (u + i/(q:ℝ)) ℓ) / q = curve q u := by
  let d := delta q u
  let t := theta q - d
  let k := ⌊q*(theta q - u)⌋
  have h0 : (0:ℝ) < q := by positivity
  have h2 : (0:ℝ) < 2 := by norm_num
  obtain ⟨hr,hrq,hpow⟩ := ratio_spec hq
  have he : u + k/(q:ℝ) = t := by
    unfold t d delta Int.fract k
    field_simp
    ring
  have hf (i : ℕ) (hi : i ∈ range q) :
      phi (t+i/(q:ℝ)) (1+t) = (2:ℝ)^t / 2 * ((ratio q)^i * ((i:ℝ)/q - 2)) := by
    rw [phase_cost t _ (by positivity) ((div_lt_one h0).mpr (by exact_mod_cast mem_range.mp hi)),
      hpow, mul_assoc]
  have hs : (2:ℝ)^t = 2 * (q*(ratio q-1)) / (2:ℝ)^d := by
    unfold t theta
    rw [Real.rpow_sub h2, Real.rpow_add h2, Real.rpow_one,
      Real.rpow_logb h2 (by norm_num) (mul_pos h0 (by linarith))]
  have hd : ratio q - 1 ≠ 0 := by linarith
  dsimp only
  rw [show 1 + theta q - delta q u = 1 + t by unfold t d; ring, rotate_int hq u (1+t) k,
      he, sum_congr rfl hf, ← mul_sum, geometric_weighted hq hr hrq, hs]
  change 1+t + _ = (1 + theta q - d) - _
  rw [show 1 + theta q - d = 1+t by unfold t; ring,
      Real.rpow_sub h2 (1/(q:ℝ)) (delta q u)]
  change 1+t + _ = 1+t - (ratio q / (2:ℝ)^d) / _
  field_simp
  ring

theorem span_one {u : ℝ} (hl : 0 ≤ u) (hu : u < 1) :
    curve 1 u = u + 1 - (2:ℝ)^u := by
  have ht : theta 1 = 1 := by norm_num [theta, ratio, Real.logb]
  have hd : delta 1 u = Int.fract (1-u) := by simp [delta, ht]
  rw [curve, ht, hd]
  rcases hl.eq_or_lt with he|he
  · subst u
    norm_num [ratio, Int.fract]
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    norm_num [ratio]
    ring


/-- q is regarded as real in the switching calculation. Taking j as
the signed offset from the tie and y = Z/z makes the thresholds affine. -/
def multiplier (q ν x : ℝ) := (1+ν)*(1+x) - 1/(2*q)

def g (q ν x y j : ℝ) (m : ℤ) :=
  (2:ℝ)^(x + j/q - m) * ((1+ν)*(x+j/q-m) - multiplier q ν x - y/(2*q))

def threshold (q ν j : ℝ) (m : ℤ) := 1 + 2*(1+ν)*(j-q*m)

theorem gap {q : ℝ} (hq : 0 < q) (ν x y j : ℝ) (m : ℤ) :
    g q ν x y j m - g q ν x y j (m+1) =
      (2:ℝ)^(x+j/q-m-1) * ((threshold q ν j m - y)/(2*q)) := by
  unfold g threshold multiplier
  rw [Int.cast_add, Int.cast_one, ← sub_sub]
  have he : (2:ℝ)^(x+j/q-m) = (2:ℝ)^(x+j/q-m-1) * 2 := by
    conv_rhs => rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    ring
  rw [he]
  field_simp
  ring

theorem switch_iff {q : ℝ} (hq : 0 < q) (ν x y j : ℝ) (m : ℤ) :
    g q ν x y j m < g q ν x y j (m+1) ↔ threshold q ν j m < y := by
  rw [← sub_neg, gap hq, show (0:ℝ) = (2:ℝ)^(x+j/q-(m:ℝ)-1) * (0/ (2*q)) by simp,
    mul_lt_mul_iff_right₀ (by positivity),
    div_lt_div_iff_of_pos_right (by positivity), sub_neg]

theorem active {q ν y j : ℝ} (hq : 0 < q) (hν : 0 ≤ ν) (x : ℝ) {m : ℤ}
    (h₁ : threshold q ν j m ≤ y) (h₂ : y < threshold q ν j (m-1)) :
    g q ν x y j m < 0 ∧ ∀ n, g q ν x y j m ≤ g q ν x y j n := by
  let ℓ := (multiplier q ν x + y/(2*q))/(1+ν)
  have hpos : 0 < 1+ν := by linarith
  have he (n : ℤ) : g q ν x y j n = (1+ν) * cost (x+j/q) ℓ n := by
    unfold g cost ℓ
    field_simp
    ring
  have hf (n : ℤ) :
      x+j/q-ℓ+1-n = (threshold q ν j n-y)/(2*q*(1+ν)) := by
    unfold ℓ threshold multiplier
    field_simp
    ring
  have hm : best (x+j/q) ℓ = m := by
    rw [best, Int.ceil_eq_iff]
    have hu : 0 < x+j/q-ℓ+1-((m-1:ℤ):ℝ) := by
      rw [hf]
      exact div_pos (sub_pos.mpr h₂) (by positivity)
    have hl : x+j/q-ℓ+1-(m:ℝ) ≤ 0 := by
      rw [hf]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (by positivity)
    push_cast at hu
    constructor <;> linarith
  rw [he, ← hm]
  exact ⟨mul_neg_of_pos_of_neg hpos (phi_neg _ _), fun n => by
    rw [he]; exact mul_le_mul_of_nonneg_left (optimum _ _ _) hpos.le⟩

/-- On the whole moderate window the only changes are the two
adjacent cosets. At ties either adjacent length minimizes the cost. -/
theorem moderate {q ν y : ℝ} (hq : 2 ≤ q) (hν : 0 ≤ ν) (x : ℝ)
    (hy : |y| ≤ 5/2) {j : ℤ} (hl : -q+1 ≤ (j:ℝ)) (hu : (j:ℝ) ≤ q-2) :
    let m : ℤ := if j = 0 then (if 1 ≤ y then 0 else 1)
      else if j = -1 then (if y < -(1+2*ν) then 1 else 0)
      else if j < 0 then 0 else 1
    g q ν x y j m < 0 ∧ ∀ n, g q ν x y j m ≤ g q ν x y j n := by
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  have hv : 0 < 1+ν := by linarith
  have l : 1 ≤ (j:ℝ)+q := by linarith
  have r : (j:ℝ)-q ≤ -2 := by linarith
  have ll := mul_le_mul_of_nonneg_left l hv.le
  have rr := mul_le_mul_of_nonneg_left r hv.le
  dsimp only
  apply active (by linarith) hν
  all_goals
    unfold threshold
    split_ifs <;> push_cast
    all_goals
      first
      | have hj : j ≤ -2 := by omega
        have hj' : (j:ℝ) ≤ -2 := by exact_mod_cast hj
        linarith [mul_le_mul_of_nonneg_left hj' hv.le]
      | have hj : 1 ≤ j := by omega
        have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        linarith [mul_le_mul_of_nonneg_left hj' hv.le]
      | subst j; push_cast at *; linarith

theorem centered (D K x q ν : ℝ) :
    multiplier q ν x + (1+ν) * (D-(1+x)*(1-K)) - multiplier q ν x*K =
      (1+ν)*D - (1-K)/(2*q) := by
  unfold multiplier
  ring

theorem primal (D ε η x q : ℝ) :
    D-(1+x)*ε + (1+x)*(η+ε) - (1+x-1/q)*η = D+η/q := by ring

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem dyadic_multiple {i j : ℕ} (h : i ≤ j) :
    mass (some i) = (2:ℝ)^(j-i) * mass (some j) := by
  unfold mass
  rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_sub h]
  ring_nf

theorem prune (A : Finset α) (l : α → ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hu : R ≤ ∑ i ∈ A, mass (some (l i)))
    (hm : ∀ i ∈ A, ∃ m : ℕ, R = m * mass (some (l i))) :
    ∃ S ⊆ A, ∑ i ∈ S, mass (some (l i)) = R := by
  classical
  induction A using Finset.strongInductionOn generalizing R with
  | _ A ih =>
    rcases hR.eq_or_lt with hz|hz
    · exact ⟨∅,empty_subset _,by simp [hz.symm]⟩
    have hA : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hu
      exact hz.not_ge hu
    obtain ⟨i,hi,hmin⟩ := A.exists_min_image l hA
    obtain ⟨m,he⟩ := hm i hi
    cases m with
    | zero => simp at he; exact absurd he hz.ne'
    | succ m =>
      have hr : R - mass (some (l i)) = m * mass (some (l i)) := by
        rw [he,Nat.cast_succ];ring
      obtain ⟨S,hs,hs'⟩ := ih (A.erase i) (erase_ssubset hi) (R := R - mass (some (l i)))
        (by rw [hr,mass];positivity)
        (by rw [sub_le_iff_le_add,sum_erase_add _ _ hi];exact hu)
        (fun j hj => ⟨m*2^(l j-l i),by
          rw [hr,dyadic_multiple (hmin j (mem_of_mem_erase hj)),Nat.cast_mul,Nat.cast_pow,
            Nat.cast_ofNat,mul_assoc]⟩)
      refine ⟨insert i S, insert_subset hi (hs.trans (erase_subset _ _)),?_⟩
      rw [sum_insert (fun h => notMem_erase i A (hs h)),hs']
      ring

theorem threshold_set (A : Finset α) (x w : α → ℝ) {t₀ R δ : ℝ}
    (ht₀ : t₀ ≤ 1) (hx : ∀ i ∈ A, t₀ ≤ x i ∧ x i ≤ 1)
    (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ δ)
    (hd : 0 ≤ δ) (hR : 0 ≤ R) (hu : R ≤ ∑ i ∈ A, w i) :
    ∃ S ⊆ A, ∃ t ∈ Set.Icc t₀ 1,
      (∀ i ∈ S, x i ≤ t) ∧ (∀ i ∈ A, i ∉ S → t ≤ x i) ∧
      R ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ R+δ := by
  classical
  induction A using Finset.strongInductionOn generalizing t₀ R with
  | _ A ih =>
    rcases hR.eq_or_lt with hz|hz
    · subst R
      exact ⟨∅,empty_subset _,t₀,⟨le_rfl,ht₀⟩,by simp,fun i hi _ => (hx i hi).1,by simp,
        by simpa using hd⟩
    have hA : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hu
      exact hz.not_ge hu
    obtain ⟨i,hi,hmin⟩ := A.exists_min_image x hA
    rcases le_total R (w i) with hr|hr
    · exact ⟨{i},singleton_subset_iff.mpr hi,x i,hx i hi,by simp,fun j hj _ => hmin j hj,
        by simpa using hr,by rw [sum_singleton];linarith [(hw i hi).2]⟩
    obtain ⟨S,hs,t,ht,hl,hg,h₁,h₂⟩ := ih (A.erase i) (erase_ssubset hi)
      (R := R-w i) (hx i hi).2
      (fun j hj => ⟨hmin j (mem_of_mem_erase hj),(hx j (mem_of_mem_erase hj)).2⟩)
      (fun j hj => hw j (mem_of_mem_erase hj)) (sub_nonneg.mpr hr)
      (by rw [sub_le_iff_le_add,sum_erase_add _ _ hi];exact hu)
    refine ⟨insert i S,insert_subset hi (hs.trans (erase_subset _ _)),t,
      ⟨(hx i hi).1.trans ht.1,ht.2⟩,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact ht.1
      exact hl j h
    · intro j hj hn
      exact hg j (mem_erase.mpr ⟨fun h => hn (mem_insert.mpr (.inl h)),hj⟩)
        (fun h => hn (mem_insert.mpr (.inr h)))
    rw [sum_insert (fun h => notMem_erase i A (hs h))]
    constructor <;> linarith


def length0 (p : ℝ) := ⌊-logb 2 p⌋₊

theorem phase_bounds (p : ℝ) : 0 ≤ phase p ∧ phase p < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem phase_eq {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    phase p = -logb 2 p - (length0 p : ℝ) := by
  have h : logb 2 p ≤ 0 := by
    simpa using logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hle
  rw [phase,Int.fract,length0,← Int.natCast_floor_eq_floor (neg_nonneg.mpr h),Int.cast_natCast]

theorem short_eq {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    mass (some (length0 p)) = p * (2:ℝ)^phase p := by
  rw [mass,phase_eq hp hle,Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hp]
  field_simp

def low (p : ℝ) := mass (some (length0 p + 1))

theorem short_low (p : ℝ) : mass (some (length0 p)) = 2*low p := by
  simpa [low] using dyadic_multiple (Nat.le_succ (length0 p))

theorem low_bounds {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    p ≤ 2*low p ∧ low p ≤ p := by
  have h := (short_low p).symm.trans (short_eq hp hle)
  have hh := (phase_bounds p)
  have h₀ := one_le_rpow (by norm_num : (1:ℝ)≤2) hh.1
  have h₁ := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hh.2.le
  rw [rpow_one] at h₁
  constructor <;> nlinarith

theorem threshold_cost {x t : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (x ≤ t → phi x (1+t) = cost x (1+t) 0) ∧
    (t ≤ x → phi x (1+t) = cost x (1+t) 1) := by
  constructor
  · intro h
    rcases eq_or_lt_of_le (show -1 ≤ x-t by linarith) with he|he
    · have hb : best x (1+t) = -1 := by
        rw [best,Int.ceil_eq_iff];push_cast;constructor <;> linarith
      have hs := step x (1+t) (-1)
      norm_num at hs
      rw [phi,hb]
      exact sub_eq_zero.mp (hs.trans (mul_eq_zero.mpr (.inr (by linarith))))
    have hb : best x (1+t) = 0 := by
      rw [best,Int.ceil_eq_iff];push_cast;constructor <;> linarith
    rw [phi,hb]
  intro h
  have h₁ := phase_cost t (x-t) (by linarith) (by linarith)
  rw [add_sub_cancel] at h₁
  rw [h₁,cost,Int.cast_one,rpow_sub (by norm_num : (0:ℝ)<2),
    rpow_sub (by norm_num : (0:ℝ)<2),rpow_one]
  field_simp
  ring

theorem both_choices {p t : ℝ} (hp : 0 < p) (hle : p ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (l : ℕ) (h : (l = length0 p ∧ phase p ≤ t) ∨ (l = length0 p + 1 ∧ t ≤ phase p)) :
    p * phi (phase p) (1+t) = mass (some l) * (logb 2 (mass (some l) / p) - (1+t)) ∧
    -1 ≤ logb 2 (mass (some l) / p) := by
  obtain ⟨hx,hx'⟩ := phase_bounds p
  have hs := threshold_cost hx hx' ht.1 ht.2
  obtain ⟨m,hm,he⟩ : ∃ m : ℤ, phi (phase p) (1+t) = cost (phase p) (1+t) m ∧
      phase p - m = -(l:ℝ) - logb 2 p ∧ -1 ≤ phase p - m := by
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨0,hs.1 h,by rw [phase_eq hp hle];push_cast;ring,by push_cast;linarith⟩
    exact ⟨1,hs.2 h,by rw [phase_eq hp hle];push_cast;ring,by push_cast;linarith⟩
  rw [hm,cost,he.1,mass,logb_div (by positivity) hp.ne',logb_rpow (by norm_num) (by norm_num)]
  refine ⟨?_,he.1 ▸ he.2⟩
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_logb (by norm_num) (by norm_num) hp]
  field_simp


variable [Fintype α]

theorem threshold_round {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ x, P x ≤ δ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ l : α → ℕ, 1 ≤ ∑ i, mass (some (l i)) ∧
      ∑ i, mass (some (l i)) ≤ 1+δ ∧
      ∀ i, (l i = length0 (P i) ∧ phase (P i) ≤ t) ∨
        (l i = length0 (P i)+1 ∧ t ≤ phase (P i)) := by
  classical
  have hle (i) : P i ≤ 1 :=
    (single_le_sum (f := P) (fun j _ => (hp j).le) (mem_univ i)).trans_eq hs
  let w := fun i => low (P i)
  have h₀ : ∑ i, w i ≤ 1 :=
    (sum_le_sum fun i _ => (low_bounds (hp i) (hle i)).2).trans_eq hs
  have h₁ : 1 ≤ 2*∑ i, w i := by
    rw [mul_sum]
    exact hs.ge.trans (sum_le_sum fun i _ => (low_bounds (hp i) (hle i)).1)
  obtain ⟨S,_,t,ht,hl,hg,h₁,h₂⟩ := threshold_set univ (fun i => phase (P i)) w zero_le_one
    (fun i _ => ⟨(phase_bounds _).1,(phase_bounds _).2.le⟩)
    (fun i _ => ⟨by unfold w low mass;positivity,((low_bounds (hp i) (hle i)).2).trans (hm i)⟩)
    hd (sub_nonneg.mpr h₀) (by linarith)
  let l := fun i => if i ∈ S then length0 (P i) else length0 (P i)+1
  have he (i) : mass (some (l i)) = w i + (if i ∈ S then w i else 0) := by
    by_cases h : i ∈ S
    · simp [l,h,short_low,w,two_mul]
    simp [l,h,w,low]
  have hsum : ∑ i, mass (some (l i)) = (∑ i, w i) + ∑ i ∈ S, w i := by
    simp_rw [he,sum_add_distrib,← sum_filter]
    simp
  refine ⟨t,ht,l,by linarith,by linarith,fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact .inl ⟨ite_eq_left hi,hl i hi⟩
  exact .inr ⟨ite_eq_right hi,hg i (mem_univ _) hi⟩

def objective (P : α → ℝ) (t : ℝ) :=
  1+t + ∑ i, P i * phi (phase (P i)) (1+t)

theorem near_dual {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ x, P x ≤ δ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ l : α → Option ℕ,
      ∑ i, mass (l i) = 1 ∧ divergence (mass ∘ l) P ≤ objective P t + 3*δ := by
  classical
  obtain ⟨t,ht,l,hl,hu,h⟩ := threshold_round hp hs hd hm
  have hle (i) : P i ≤ 1 :=
    (single_le_sum (f := P) (fun j _ => (hp j).le) (mem_univ i)).trans_eq hs
  obtain ⟨S,_,he⟩ := prune univ l zero_le_one hl (fun i _ => by
    refine ⟨2^l i,?_⟩
    rw [Nat.cast_pow,Nat.cast_ofNat,mass,rpow_neg (by norm_num),rpow_natCast,
      mul_inv_cancel₀ (by positivity)])
  let L := fun i => if i ∈ S then some (l i) else none
  have hk : ∑ i, mass (L i) = 1 := by
    have h' (i) : mass (L i) = if i ∈ S then mass (some (l i)) else 0 := by
      unfold L;split <;> rfl
    simp_rw [h',← sum_filter]
    simpa using he
  refine ⟨t,ht,L,hk,?_⟩
  have hb (i) : mass (L i)*logb 2 (mass (L i)/P i) ≤
      P i*phi (phase (P i)) (1+t) + (1+t)*mass (some (l i)) +
        (mass (some (l i)) - mass (L i)) := by
    obtain ⟨h₁,h₂⟩ := both_choices (hp i) (hle i) ht (l i) (h i)
    unfold L
    split
    · linarith
    rw [mass,zero_mul]
    have hz : 0 ≤ mass (some (l i)) := by rw [mass];positivity
    linarith [mul_le_mul_of_nonneg_left h₂ hz]
  have hb' := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,hk] at hb'
  unfold divergence objective
  simp only [Function.comp_apply]
  linarith only [hb',hu,mul_le_mul_of_nonneg_left hu ht.1,
    mul_le_mul_of_nonneg_right ht.2 hd]

def optimal (P : α → ℝ) :=
  sInf {D | ∃ l : α → Option ℕ, ∑ i, mass (l i) = 1 ∧ divergence (mass ∘ l) P = D}

theorem sandwich {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ x, P x ≤ δ) :
    (∀ t, objective P t ≤ optimal P) ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, optimal P ≤ objective P t + 3*δ := by
  obtain ⟨t,ht,l,hl,h⟩ := near_dual hp hs hd hm
  let U := {D | ∃ l : α → Option ℕ, ∑ i, mass (l i) = 1 ∧ divergence (mass ∘ l) P = D}
  have h₁ : divergence (mass ∘ l) P ∈ U := ⟨l,hl,rfl⟩
  have h₂ (u : ℝ) : objective P u ∈ lowerBounds U := by
    rintro D ⟨l,hl,rfl⟩
    exact kraft_dual P hp l hl (1+u)
  exact ⟨fun u => le_csInf ⟨_,h₁⟩ (h₂ u), t,ht,(csInf_le ⟨_,h₂ t⟩ h₁).trans h⟩

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end
