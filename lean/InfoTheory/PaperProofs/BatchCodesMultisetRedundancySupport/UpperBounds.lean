import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Upper
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Bertrand

noncomputable section
namespace InfoTheory.PaperProofs.BatchUpper
open InfoTheory.Problems.BatchCodesOptimalRedundancy Real

theorem log_bound {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 4 * √x := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  have he := log_pow (√x) 2
  rw [sq_sqrt hx.le] at he
  norm_num at he
  nlinarith [log_le_sub_one_of_pos (sqrt_pos.mpr hx), sqrt_nonneg x]

theorem parameter_bound {p k n : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hn : 4 ≤ n) (hkp : (k:ℝ) ≤ √((n:ℝ) / logb 2 n))
    (hl : 2 * √((n:ℝ) / logb 2 n) ≤ p)
    (hu : (p:ℝ) ≤ 6 * √((n:ℝ) / logb 2 n)) :
    (minBatchRedundancy n k : ℝ) ≤
      6 * ((k:ℝ)-1)^2 * √((n:ℝ)/logb 2 n) * (logb 2 n / 2 + 4) := by
  let L := logb 2 n
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 : 1 ≤ L := by
    calc
      _ = logb 2 2 := (logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hL : 0 < L := by linarith
  let z := √((n:ℝ) / L)
  change (k:ℝ) ≤ z at hkp
  change 2 * z ≤ (p:ℝ) at hl
  change (p:ℝ) ≤ 6 * z at hu
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hpk : k ≤ p := by exact_mod_cast (show (k:ℝ) ≤ p by linarith)
  have hp' : (2:ℝ) ≤ p := by linarith
  have hsq : z^2 * L = n := by rw [show z^2 = _ from sq_sqrt (div_pos hn0 hL).le, div_mul_cancel₀ _ hL.ne']
  have hsq' : 4 * n ≤ (p:ℝ)^2 * L := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ 2*z) hl 2) hL.le]
  have hh : √(n:ℝ) ≤ (p:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4 * √(n:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (log_bound hn0) (sq_nonneg (p:ℝ)), sq_sqrt hn0.le]
  have hn4 : (n:ℝ) ≤ (p:ℝ)^4 := by
    nlinarith [pow_le_pow_left₀ (sqrt_nonneg _) hh 2, sq_sqrt hn0.le]
  let b := Nat.clog 2 (p+k-1)
  have hb : b = ⌈logb 2 ((p+k-1:ℕ):ℝ)⌉₊ := by
    simpa [b] using (natCeil_logb_natCast 2 (p+k-1)).symm
  have hx : (p:ℝ) ≤ ((p+k-1:ℕ):ℝ) := by exact_mod_cast (show p ≤ p+k-1 by omega)
  have lb : L ≤ 4 * (b:ℝ) := by
    have ha := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hn0 hn4
    rw [logb_pow] at ha
    norm_num at ha
    have hc := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < (p:ℝ)) hx
    rw [hb]
    unfold L
    linarith [Nat.le_ceil (logb 2 ((p+k-1:ℕ):ℝ))]
  have nd : n ≤ p^2*b := by
    have : (n:ℝ) ≤ (p:ℝ)^2*b := by nlinarith [mul_le_mul_of_nonneg_left lb (sq_nonneg (p:ℝ))]
    exact_mod_cast this
  have zle : z ≤ √(n:ℝ) := Real.sqrt_le_sqrt (div_le_self hn0.le h1)
  have hx' : ((p+k-1:ℕ):ℝ) ≤ (2:ℝ)^3 * √(n:ℝ) := by
    have : ((p+k-1:ℕ):ℝ) ≤ (p:ℝ)+k := by exact_mod_cast Nat.sub_le (p+k) 1
    linarith
  have ub : (b:ℝ) ≤ L / 2 + 4 := by
    have pos : 0 < ((p+k-1:ℕ):ℝ) := by linarith
    have ha := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) pos hx'
    rw [logb_mul (by norm_num) (by positivity), logb_pow, logb_self_eq_one (by norm_num)] at ha
    have hs := logb_pow 2 (√(n:ℝ)) 2
    rw [sq_sqrt hn0.le] at hs
    norm_num at hs ha
    have hc : 0 ≤ logb 2 ((p+k-1:ℕ):ℝ) :=
      logb_nonneg (by norm_num) (by linarith)
    rw [hb]
    unfold L
    linarith [Nat.ceil_lt_add_one hc]
  have hr := (upper hp hk (by omega) b rfl).2.2 n (by omega) nd
  have hr' : (minBatchRedundancy n k : ℝ) ≤ ((k:ℝ)-1)^2*p*b := by
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hr
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hcast
    exact hcast
  apply hr'.trans
  change _ ≤ 6 * ((k:ℝ)-1)^2 * z * (L/2 + 4)
  apply mul_le_mul _ ub (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ((k:ℝ)-1))]

theorem growing {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (h : (k:ℝ) ≤ √((n:ℝ) / logb 2 n)) :
    (minBatchRedundancy n k : ℝ) ≤
      6 * ((k:ℝ)-1)^2 * √((n:ℝ)/logb 2 n) * (logb 2 n / 2 + 4) := by
  let z := √((n:ℝ) / logb 2 n)
  have hz : 2 ≤ z := le_trans (by exact_mod_cast hk) h
  let m := ⌈2 * z⌉₊
  have hm : 2 * z ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < 2*z + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul m
    (by intro e; rw [e] at hm; norm_num at hm; linarith)
  apply parameter_bound hp hk hn h
  · exact hm.trans (by exact_mod_cast hl.le)
  · change (p:ℝ) ≤ 6*z
    linarith [show (p:ℝ) ≤ 2*m by exact_mod_cast hu]

open Lean in
run_cmd do
  for result in [``growing, ``parameter_bound, ``log_bound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchUpper
