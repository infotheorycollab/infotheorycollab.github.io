import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.UpperBounds

noncomputable section
namespace InfoTheory.PaperProofs.BatchUpper
open InfoTheory.Problems.BatchCodesOptimalRedundancy Real Filter
open scoped Topology

/-- Taking the side length one above a multiple of k! avoids any need for
an analytic input about prime gaps. -/
theorem separated (k m : ℕ) (i j : Fin (k-1)) (h : i ≠ j) :
    IsUnit ((i.val : ZMod (m * k.factorial + 1)) - j.val) := by
  have aux (x y : Fin (k-1)) (hxy : y < x) :
      IsUnit ((x.val : ZMod (m * k.factorial + 1)) - y.val) := by
    rw [← Nat.cast_sub hxy.le, ZMod.isUnit_iff_coprime]
    have hc : k.factorial.Coprime (m * k.factorial + 1) :=
      (Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _)
    exact hc.of_dvd_left (Nat.dvd_factorial (by omega) (by omega))
  rcases lt_or_gt_of_ne h with h' | h'
  · simpa using (aux j i h').neg
  · exact aux i j h'

theorem fixedEstimate {k n : ℕ} (hk : 2 ≤ k)
    (hk' : (k.factorial : ℝ) + 1 + k ≤ √(n:ℝ)) (hl : 10 ≤ logb 2 n) :
    (minBatchRedundancy n k : ℝ) / √((n:ℝ)*logb 2 n) ≤
      ((k:ℝ)-1)^2 * (√(1/2 + 5 / logb 2 n) + (k.factorial + 1 : ℝ) * √(logb 2 n / n)) := by
  let L := logb 2 n
  let b := ⌈L / 2 + 4⌉₊
  have hL : 10 ≤ L := hl
  have hL0 : 0 < L := by linarith
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz : (n:ℝ) = 0 := le_antisymm h (by positivity)
    norm_num [hz] at hl
  have hb : L / 2 + 4 ≤ b := Nat.le_ceil _
  have hb' : (b:ℝ) < L/2 + 5 := by
    have ht : (b:ℝ) < L/2 + 4 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb1 : 1 ≤ (b:ℝ) := by linarith
  have hb0 : 0 < (b:ℝ) := by linarith
  let z := √((n:ℝ)/b)
  have hz : z ≤ √(n:ℝ) := sqrt_le_sqrt (div_le_self hn.le hb1)
  let m := ⌈z / (k.factorial:ℝ)⌉₊
  let p := m * k.factorial + 1
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : z ≤ p := by
    have hu : z ≤ (m:ℝ)*k.factorial := (div_le_iff₀ hf).mp (Nat.le_ceil _)
    unfold p
    push_cast
    linarith
  have hp' : (p:ℝ) ≤ z + (k.factorial + 1 : ℝ) := by
    have hu : (m:ℝ) < z / (k.factorial:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := (lt_div_iff₀ hf).mp (show (m:ℝ)-1 < z / k.factorial by linarith)
    unfold p
    push_cast
    linarith
  have hc : p+k-1 ≤ 2^b := by
    have ha : (p:ℝ)+k ≤ 2 * √(n:ℝ) := by linarith
    have he := logb_pow 2 (√(n:ℝ)) 2
    rw [sq_sqrt hn.le] at he
    norm_num at he
    have ht : 2 * √(n:ℝ) ≤ (2:ℝ)^b := by
      rw [← Real.rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) (by positivity),
          logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num)]
      unfold L at hb
      linarith
    exact le_trans (Nat.sub_le _ _) (by exact_mod_cast ha.trans ht)
  have hd : n ≤ p^2*b := by
    have ha : (n:ℝ) / b ≤ (p:ℝ)^2 := by
      simpa only [z, sq_sqrt (div_pos hn hb0).le] using pow_le_pow_left₀ (show 0 ≤ z by positivity) hp 2
    exact_mod_cast (div_le_iff₀ hb0).mp ha
  letI : NeZero p := ⟨by unfold p; omega⟩
  have hr := (grid hk b hc (fun i => (i.val : ZMod p)) (separated k m)).2.2 n
    (by exact_mod_cast (show 0 < (n:ℝ) from hn)) hd
  have rr := Nat.cast_le (α := ℝ) |>.mpr hr
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at rr
  have ha : z * b / √((n:ℝ)*L) ≤ √(1/2 + 5/L) := by
    rw [show z * (b:ℝ) = √((n:ℝ)*b) by
      unfold z
      rw [sqrt_div hn.le, sqrt_mul hn.le]
      field_simp
      nlinarith [sq_sqrt hb0.le]
      ]
    rw [← sqrt_div (by positivity)]
    apply sqrt_le_sqrt
    field_simp
    linarith
  have hd' : (b:ℝ) / √((n:ℝ)*L) ≤ √(L/n) := by
    apply le_trans (b := L / √((n:ℝ)*L)) (div_le_div_of_nonneg_right (by linarith) (by positivity))
    rw [sqrt_mul hn.le, sqrt_div hL0.le]
    field_simp
    nlinarith [sq_sqrt hL0.le]
  change _ ≤ ((k:ℝ)-1)^2 * (√(1/2 + 5 / L) + (k.factorial + 1 : ℝ) * √(L / n))
  apply le_trans (div_le_div_of_nonneg_right rr (sqrt_nonneg _))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (sq_nonneg ((k:ℝ)-1))) hb0.le)
    (sqrt_nonneg _))
  convert mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_left hd'
    (show 0 ≤ (k.factorial+1:ℝ) by positivity))) (sq_nonneg ((k:ℝ)-1)) using 1
  unfold L
  ring


theorem fixed {k : ℕ} (hk : 2 ≤ k) :
    limsup (fun n : ℕ => (minBatchRedundancy n k : ℝ) / √((n:ℝ)*logb 2 n)) atTop ≤
      ((k:ℝ)-1)^2 / √2 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp ht
  have hz : Tendsto (fun n : ℕ => logb 2 n / (n:ℝ)) atTop (𝓝 0) :=
    (isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp ht
  have he := ((hl.const_div_atTop 5).const_add (1/2)).sqrt
  have hs := (he.add (hz.sqrt.const_mul (k.factorial + 1 : ℝ))).const_mul (((k:ℝ)-1)^2)
  apply le_trans _ (show _ ≤ ((k:ℝ)-1)^2 / √2 from hs.limsup_eq.le.trans (by
    simp [sqrt_div (by norm_num : (0:ℝ) ≤ 1), div_eq_mul_inv]))
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le _ (x := (0:ℝ)) (fun n => by positivity))
    hs.isBoundedUnder_le
  filter_upwards [(tendsto_sqrt_atTop.comp ht).eventually
    (eventually_ge_atTop ((k.factorial:ℝ)+1+k)), hl.eventually (eventually_ge_atTop 10)] with n hn hL
  exact fixedEstimate hk hn hL

theorem constants :
    ((6:ℝ)-1)^2 / √2 < 17.6777 ∧ ((7:ℝ)-1)^2 / √2 < 25.4559 ∧
      ((8:ℝ)-1)^2 / √2 < 34.6483 := by
  have h : (1.4142135:ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_,?_,?_⟩ <;> rw [div_lt_iff₀ (by positivity)] <;> linarith

/-- Explicit uniform witness to the big-O estimate in Corollary 2. -/
theorem growing_order {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    6 * ((k:ℝ)-1)^2 * √((n:ℝ)/logb 2 n) * (logb 2 n / 2 + 4) ≤
    27 * (k:ℝ)^2 * √((n:ℝ)*logb 2 n) := by
  have hL : 1 ≤ logb 2 n := by
    calc
      _ = logb 2 2 := (logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hp : 0 < logb 2 n := by linarith
  have he : √((n:ℝ)*logb 2 n) = √((n:ℝ)/logb 2 n) * logb 2 n := by
    rw [sqrt_mul (by positivity), sqrt_div (by positivity)]
    field_simp
    nlinarith [sq_sqrt hp.le]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (show logb 2 n / 2 + 4 ≤ (9/2)*logb 2 n by linarith)
    (by positivity : 0 ≤ 6 * ((k:ℝ)-1)^2 * √((n:ℝ)/logb 2 n)))
  nlinarith [mul_le_mul_of_nonneg_right (show ((k:ℝ)-1)^2 ≤ (k:ℝ)^2 by nlinarith)
    (show 0 ≤ √((n:ℝ)/logb 2 n)*logb 2 n by positivity)]

open Lean in
run_cmd do
  for result in [``separated, ``fixedEstimate, ``fixed, ``constants, ``growing_order] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchUpper
