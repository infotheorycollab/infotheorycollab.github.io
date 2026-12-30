import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Sampling
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The simultaneous all-length bound
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

open InfoTheory InfoTheory.Known

/-- `z_k = q k q^{-(k+1)/4}`. -/
noncomputable def zK (q : ℝ) (k : ℕ) : ℝ := q * k * q ^ (-((k : ℝ) + 1) / 4)

/-- Closed form of the averaged overlap budget `T₁ + T₂ + T₃`. -/
noncomputable def budget (q H D : ℝ) (k : ℕ) : ℝ :=
  72 * (k * zK q k) * Real.exp (zK q k / D) / D + 648 * q * H ^ 2 / D ^ 2 +
    324 * ((k : ℝ) ^ 2 * q ^ (1 - (k : ℝ))) * ((2 * q / D ^ 2) ^ 2 * Real.exp (2 * q / D ^ 2))

lemma sum_exp_tail_one {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (if 1 ≤ r then x ^ r / r.factorial else 0) ≤ x * Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx (k + 1)
  rw [Finset.sum_range_succ'] at h ⊢
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  have h1 : ∑ i ∈ Finset.range k, (if 1 ≤ i + 1 then x ^ (i + 1) / ((i + 1).factorial : ℝ) else 0) =
      ∑ i ∈ Finset.range k, x ^ (i + 1) / ((i + 1).factorial : ℝ) :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [h1]
  have h2 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg x)
  simp only [nonpos_iff_eq_zero, one_ne_zero, ite_false, add_zero]
  linarith [h, h4, h3, mul_sub (Real.exp x) 1 x, mul_comm x (Real.exp x)]

lemma sum_exp_tail_two {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (k + 1), (if 2 ≤ r then y ^ r / r.factorial else 0) ≤
      y ^ 2 * Real.exp y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h1 : ∑ i ∈ Finset.range j, (if 2 ≤ i + 1 + 1 then
      y ^ (i + 1 + 1) / ((i + 1 + 1).factorial : ℝ) else 0) ≤
      ∑ i ∈ Finset.range j, y ^ 2 * (y ^ i / (i.factorial : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ite_eq_left (by omega), show y ^ (i + 1 + 1) = y ^ 2 * y ^ i by ring, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega : i ≤ i + 1 + 1)
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hy j) (by positivity : 0 ≤ y ^ 2)
  simp only [zero_add, Nat.not_ofNat_le_one, ite_false, add_zero, nonpos_iff_eq_zero,
    OfNat.ofNat_ne_zero]
  exact h1.trans h2

/-- Ratio of consecutive bounds after removing `r` coordinates. -/
lemma Bd_ratio {p : ℝ} (hp : 0 < p) {D : ℝ} (hD : 0 < D) {n : ℕ} (hL : 1 ≤ lg n) {k r : ℕ}
    (hr : r ≤ k) :
    Bd p D n (k - r) / Bd p D n k =
      p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4) / ((D * lg n) ^ r * k.descFactorial r) := by
  have hq := inv_pos.2 hp
  have hL0 : 0 < lg n := by linarith
  have hfac : ((k - r).factorial : ℝ) * k.descFactorial r = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hr
  have hdf : (0 : ℝ) < k.descFactorial r := by
    exact_mod_cast Nat.descFactorial_pos.2 hr
  rw [div_eq_div_iff (Bd_pos hp hD hL k).ne' (by positivity)]
  unfold Bd
  have e1 : p⁻¹ ^ (((k : ℝ) * (k + 1)) / 4) * p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4) =
      p⁻¹ ^ ((((k - r : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) + 1)) / 4) := by
    rw [← Real.rpow_add hq, Nat.cast_sub hr]; congr 1; ring
  have e2 : (D * lg n) ^ k = (D * lg n) ^ (k - r) * (D * lg n) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [← e1, e2, ← hfac]
  ring

lemma mRows_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n k : ℕ} (hL : 1 ≤ lg n) (hk : 1 ≤ k) :
    (mRows p n k : ℝ) ≤ 18 * k * lg n * p⁻¹ ^ k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 1 ≤ p⁻¹ ^ k := one_le_pow₀ (one_le_inv_iff₀.2 ⟨hp0, hp1⟩)
  have h1 : 1 ≤ (k : ℝ) * lg n * p⁻¹ ^ k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hkR hL) hq
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (k : ℝ) * lg n * p⁻¹ ^ k)
  unfold mRows; push_cast; nlinarith

lemma Bd_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {D : ℝ} (hD : 18 * p⁻¹ ≤ D) {n k : ℕ}
    (hL : 1 ≤ lg n) (hk : 1 ≤ k) : 18 * k * lg n * p⁻¹ ^ k ≤ Bd p D n k := by
  have hq1 : 1 ≤ p⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
  have hL0 : 0 < lg n := by linarith
  have h1 : (18 : ℝ) ≤ 18 ^ k := le_self_pow₀ (by norm_num) (by omega)
  have h2 : lg n ≤ lg n ^ k := le_self_pow₀ hL (by omega)
  have h3 : (k : ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
  have h4 : 1 ≤ p⁻¹ ^ (((k : ℝ) * (k + 1)) / 4) := Real.one_le_rpow hq1 (by positivity)
  have h5 : (18 * p⁻¹ * lg n) ^ k ≤ (D * lg n) ^ k :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  unfold Bd
  calc 18 * (k : ℝ) * lg n * p⁻¹ ^ k = 18 * p⁻¹ ^ k * lg n * k * 1 := by ring
    _ ≤ 18 ^ k * p⁻¹ ^ k * lg n ^ k * k.factorial * p⁻¹ ^ (((k : ℝ) * (k + 1)) / 4) := by gcongr
    _ = (18 * p⁻¹ * lg n) ^ k * k.factorial * p⁻¹ ^ (((k : ℝ) * (k + 1)) / 4) := by
        rw [mul_pow, mul_pow]
    _ ≤ _ := by gcongr

section core
variable {p : ℝ} {D : ℝ} {n k : ℕ}

/-- First collision sum: row pairs that share a row. -/
lemma shared_budget (hp0 : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hL : 1 ≤ lg n) :
    lg n * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) *
        ((if 1 ≤ r then p⁻¹ ^ r else 0) * (Bd p D n (k - r) / Bd p D n k))) ≤
      zK p⁻¹ k * Real.exp (zK p⁻¹ k / D) / D := by
  have hq := inv_pos.2 hp0
  have hq1 : 1 ≤ p⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
  have hL0 : 0 < lg n := by linarith
  have hz : 0 ≤ zK p⁻¹ k := by unfold zK; positivity
  set x := zK p⁻¹ k / (D * lg n) with hx
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) *
        ((if 1 ≤ r then p⁻¹ ^ r else 0) * (Bd p D n (k - r) / Bd p D n k))) ≤
      if 1 ≤ r then x ^ r / r.factorial else 0 := by
    intro r hr
    have hrk : r ≤ k := by have := Finset.mem_range.1 hr; omega
    by_cases h1 : 1 ≤ r
    swap
    · simp [h1]
    rw [ite_eq_left h1, ite_eq_left h1, Bd_ratio hp0 hD hL hrk]
    have hdf : (0 : ℝ) < k.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.2 hrk
    have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hch : (k.choose r : ℝ) = k.descFactorial r / r.factorial := by
      rw [eq_div_iff hrf.ne']
      have := Nat.descFactorial_eq_factorial_mul_choose k r
      rw [mul_comm]; exact_mod_cast this.symm
    have hdk : (k.descFactorial r : ℝ) ≤ (k : ℝ) ^ r := by
      exact_mod_cast Nat.descFactorial_le_pow k r
    have hexp : p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4) ≤
        (p⁻¹ ^ (-((k : ℝ) + 1) / 4)) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      have h2 : (r : ℝ) ≤ k := by exact_mod_cast hrk
      have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]
    have e : x ^ r / r.factorial = (k : ℝ) ^ r / r.factorial * (p⁻¹ ^ r *
        ((p⁻¹ ^ (-((k : ℝ) + 1) / 4)) ^ r / (D * lg n) ^ r)) := by
      rw [hx, zK]
      rw [div_pow, mul_pow, mul_pow]
      ring
    rw [e, hch]
    calc _ = (k.descFactorial r : ℝ) / r.factorial * (p⁻¹ ^ r *
          (p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4) / (D * lg n) ^ r)) := by field_simp
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans (sum_exp_tail_one hx0 k))
    hL0.le).trans ?_
  have h1 : lg n * (x * Real.exp x) = zK p⁻¹ k * Real.exp x / D := by
    rw [hx]; field_simp
  rw [h1]
  have h2 : x ≤ zK p⁻¹ k / D := by
    rw [hx]
    exact div_le_div_of_nonneg_left hz hD (by nlinarith)
  gcongr

/-- Second collision sum: at least two coincidences between disjoint row pairs. -/
lemma disjoint_budget (hp0 : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hL : 1 ≤ lg n) (hk : 1 ≤ k) :
    lg n ^ 2 * p⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        ((k.descFactorial r : ℝ) * ((if 2 ≤ r then p⁻¹ ^ r else 0) *
          (2 ^ r * (Bd p D n (k - r) / Bd p D n k) ^ 2))) ≤
      p⁻¹ ^ (1 - (k : ℝ)) * ((2 * p⁻¹ / D ^ 2) ^ 2 * Real.exp (2 * p⁻¹ / D ^ 2)) := by
  have hq := inv_pos.2 hp0
  have hq1 : 1 ≤ p⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
  have hL0 : 0 < lg n := by linarith
  set y := 2 * p⁻¹ / D ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  rw [Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (k + 1), lg n ^ 2 * p⁻¹ ^ k * ((k.choose r : ℝ) *
        ((k.descFactorial r : ℝ) * ((if 2 ≤ r then p⁻¹ ^ r else 0) *
          (2 ^ r * (Bd p D n (k - r) / Bd p D n k) ^ 2)))) ≤
      p⁻¹ ^ (1 - (k : ℝ)) * if 2 ≤ r then y ^ r / r.factorial else 0 := by
    intro r hr
    have hrk : r ≤ k := by have := Finset.mem_range.1 hr; omega
    by_cases h1 : 2 ≤ r
    swap
    · simp [h1]
    rw [ite_eq_left h1, ite_eq_left h1, Bd_ratio hp0 hD hL hrk]
    have hdf : (0 : ℝ) < k.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.2 hrk
    have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hch : (k.choose r : ℝ) = k.descFactorial r / r.factorial := by
      rw [eq_div_iff hrf.ne']
      have := Nat.descFactorial_eq_factorial_mul_choose k r
      rw [mul_comm]; exact_mod_cast this.symm
    have hLr : lg n ^ 2 ≤ (lg n ^ r) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hL (by omega)
    set E := p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4) with hE
    have hexp : p⁻¹ ^ k * E ^ 2 ≤ p⁻¹ ^ (1 - (k : ℝ)) := by
      rw [hE, ← Real.rpow_natCast (p⁻¹ ^ (-((r : ℝ) * (2 * k - r + 1)) / 4)), ← Real.rpow_mul hq.le,
        ← Real.rpow_natCast, ← Real.rpow_add hq]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      have h2 : (r : ℝ) ≤ k := by exact_mod_cast hrk
      have h3 : (2 : ℝ) ≤ r := by exact_mod_cast h1
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
    calc _ = (lg n ^ 2 / (lg n ^ r) ^ 2) * (p⁻¹ ^ k * E ^ 2) * (y ^ r / r.factorial) := by
          have hy' : y ^ r = 2 ^ r * p⁻¹ ^ r / (D ^ r) ^ 2 := by
            rw [hy, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 r]
          rw [hch, hy', mul_pow D (lg n) r]
          clear_value E y
          generalize (p⁻¹ : ℝ) ^ r = Pr'
          generalize (p⁻¹ : ℝ) ^ k = Pk
          have hDr : (0 : ℝ) < D ^ r := by positivity
          generalize D ^ r = Dr at *
          have hLrr : (0 : ℝ) < lg n ^ r := by positivity
          generalize lg n ^ r = Lr at *
          first
          | (field_simp; done)
          | (field_simp; ring)
      _ ≤ 1 * p⁻¹ ^ (1 - (k : ℝ)) * (y ^ r / r.factorial) := by
          have : lg n ^ 2 / (lg n ^ r) ^ 2 ≤ 1 := div_le_one_of_le₀ hLr (by positivity)
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_tail_two hy0 hk) (by positivity)

end core

lemma single_term_identity (x M H : ℝ) {k g : ℝ} (hk : k ≠ 0) (hg : g ≠ 0) :
    x * (2 * (k * (M ^ 2 * (H / (k * g)))) ^ 2) = M ^ 4 * (2 * x * H ^ 2 / g ^ 2) := by
  have h : k * (M ^ 2 * (H / (k * g))) = M ^ 2 * H / g := by field_simp
  rw [h]; ring

/-- Deterministic core: on the exclusion and density events the bound holds for every length. -/
theorem all_k_core {p A a D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hA : 64 ≤ A) (ha : 0 < a)
    (haq : (4 / p) ^ a ≤ p⁻¹ ^ (1 / 4 : ℝ)) (hD : 18 * p⁻¹ ≤ D)
    (hbud : ∀ k : ℕ, 1 ≤ k → budget p⁻¹ (A / D + 1 / a) D k ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hE1 : ExclEvent p n G) (hE2 : DensEvent p A n G) (k : ℕ) :
    (indepNumber (strongPower G k) : ℝ) ≤ Bd p D n k := by
  classical
  have hq := inv_pos.2 hp0
  have hq1 : 1 ≤ p⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hL := one_le_lg hn
  have hL0 : 0 < lg n := by linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [indepNumber_strongPower_zero, Bd_zero]; simp
  by_contra! hcon
  obtain ⟨C, hC, hCc⟩ := exists_indepSet_card_eq_indepNumber (strongPower G k)
  rw [← hCc] at hcon
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set M : ℝ := (C.card : ℝ) with hMdef
  have hB0 := Bd_pos hp0 hD0 hL k
  have hM0 : 0 < M := hB0.trans hcon
  have hqk : 1 ≤ p⁻¹ ^ k := one_le_pow₀ hq1
  have hBge := Bd_ge hp0 hp1 hD hL hk
  have hmle := mRows_le hp0 hp1 (n := n) hL hk
  have hM19 : 19 ≤ C.card := by
    have h1 : 1 ≤ (k : ℝ) * lg n * p⁻¹ ^ k := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hkR hL) hqk
    have h2 : (18 : ℝ) < C.card := by nlinarith
    exact_mod_cast h2
  have hmM : mRows p n k ≤ C.card := by
    have : (mRows p n k : ℝ) ≤ C.card := by linarith
    exact_mod_cast this
  set R : ℕ → ℝ := fun r => Bd p D n (k - r) / Bd p D n k with hR
  have hR0 : ∀ r, 0 ≤ R r := fun r => div_nonneg (Bd_pos hp0 hD0 hL _).le hB0.le
  have hfib : FiberBound C R := by
    intro S u
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [hR, Finset.card_empty, Nat.sub_zero, div_self hB0.ne', mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    · have h1 := card_le_of_compat (C := C.filter fun z => ∀ s ∈ S, z s = u s)
        (fun x hx y hy => hC x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) S
        (fun x hx y hy t ht => Or.inl
          (((Finset.mem_filter.1 hx).2 t ht).trans ((Finset.mem_filter.1 hy).2 t ht).symm))
      have h2 := ih (k - S.card) (by have := hS.card_pos; omega)
      have h3 : ((C.filter fun z => ∀ s ∈ S, z s = u s).card : ℝ) ≤ Bd p D n (k - S.card) :=
        le_trans (by exact_mod_cast h1) h2
      refine h3.trans ?_
      simp only [hR]
      rw [mul_div_assoc', le_div_iff₀ hB0, mul_comm]
      exact mul_le_mul_of_nonneg_right hcon.le (Bd_pos hp0 hD0 hL _).le
  set H := A / D + 1 / a with hH
  set g := gB p D n k with hg
  have hg0 : 0 < g := gB_pos hp0 hD0 hL hk
  have hH0 : 0 ≤ H := by positivity
  have hl : ∀ i : Fin k, ∑ v, (cnt C i v : ℝ) ^ 2 ≤ M ^ 2 * (H / (k * g)) := by
    intro i
    have h := l2_mass hp0 hp1 hA ha haq hD1 hn hE2 hk (ih (k - 1) (by omega)) hC hcon i
    simp only [div_pow] at h
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at h
    linarith
  set S3 : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) *
        ((if 1 ≤ r then p⁻¹ ^ r else 0) * R r)) with hS3
  set S5 : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        ((k.descFactorial r : ℝ) * ((if 2 ≤ r then p⁻¹ ^ r else 0) * (2 ^ r * R r ^ 2))) with hS5
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun r _ => by
    have := hR0 r
    have h2 : (0 : ℝ) ≤ if 1 ≤ r then p⁻¹ ^ r else 0 := by split_ifs <;> positivity
    positivity
  have hS50 : 0 ≤ S5 := Finset.sum_nonneg fun r _ => by
    have h2 : (0 : ℝ) ≤ if 2 ≤ r then p⁻¹ ^ r else 0 := by split_ifs <;> positivity
    positivity
  have h3 := sum_phi_shared hq.le hfib
  have h4 := sum_phi_disjoint hq.le hfib hl
  have h4' : ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, phi p⁻¹ x y z w ≤
      (C.card : ℝ) ^ 4 * (2 * p⁻¹ * H ^ 2 / g ^ 2 + S5) := by
    refine h4.trans (le_of_eq ?_)
    rw [mul_add]
    exact congrArg₂ (· + ·) (single_term_identity _ _ _ hk0.ne' hg0.ne') rfl
  have hpq : p ^ k * p⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
  have hbudget : p ^ k * (4 * (mRows p n k : ℝ) * S3 +
      (mRows p n k : ℝ) ^ 2 * (2 * p⁻¹ * H ^ 2 / g ^ 2 + S5)) ≤ 1 := by
    refine le_trans ?_ (hbud k hk)
    have hg2 : g ^ 2 = D ^ 2 * lg n ^ 2 * (k : ℝ) ^ 2 * p⁻¹ ^ k := by
      rw [hg, gB, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (p⁻¹ ^ ((k : ℝ) / 2)),
        ← Real.rpow_mul hq.le, ← Real.rpow_natCast p⁻¹ k]
      congr 2; push_cast; ring
    have hm0 : (0 : ℝ) ≤ mRows p n k := Nat.cast_nonneg _
    have hX : 0 ≤ 2 * p⁻¹ * H ^ 2 / g ^ 2 + S5 := by positivity
    have hs := shared_budget (k := k) hp0 hp1 hD0 hL
    have hd := disjoint_budget hp0 hp1 hD0 hL hk
    rw [← hS3] at hs
    rw [← hS5] at hd
    calc _ ≤ p ^ k * (4 * (18 * k * lg n * p⁻¹ ^ k) * S3 +
          (18 * k * lg n * p⁻¹ ^ k) ^ 2 * (2 * p⁻¹ * H ^ 2 / g ^ 2 + S5)) := by gcongr
      _ = 72 * k * (lg n * S3) * (p ^ k * p⁻¹ ^ k) +
          324 * k ^ 2 * lg n ^ 2 * p⁻¹ ^ k * (p ^ k * p⁻¹ ^ k) * (2 * p⁻¹ * H ^ 2 / g ^ 2) +
          324 * k ^ 2 * (lg n ^ 2 * p⁻¹ ^ k * S5) * (p ^ k * p⁻¹ ^ k) := by ring
      _ = 72 * k * (lg n * S3) + 648 * p⁻¹ * H ^ 2 / D ^ 2 +
          324 * k ^ 2 * (lg n ^ 2 * p⁻¹ ^ k * S5) := by
          rw [hpq, hg2]
          have : 0 < p⁻¹ ^ k := by positivity
          generalize p⁻¹ ^ k = Q at *
          field_simp
          ring
      _ ≤ 72 * k * (zK p⁻¹ k * Real.exp (zK p⁻¹ k / D) / D) + 648 * p⁻¹ * H ^ 2 / D ^ 2 +
          324 * k ^ 2 * (p⁻¹ ^ (1 - (k : ℝ)) *
            ((2 * p⁻¹ / D ^ 2) ^ 2 * Real.exp (2 * p⁻¹ / D ^ 2))) := by gcongr
      _ = budget p⁻¹ H D k := by unfold budget; ring
  obtain ⟨U, hUinj, hUC, hUd⟩ := exists_low_overlap hp0 hM19 hmM h3 h4' hS30
    (by positivity) hbudget
  refine hE1 k hk U hUinj hUd fun i j hij => ?_
  exact hC _ (hUC i) _ (hUC j)

set_option maxHeartbeats 800000 in
/-- A constant that makes the budget at most one exists for every `p`. -/
lemma exists_budget_const {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A a : ℝ} (hA : 0 ≤ A)
    (ha : 0 < a) :
    ∃ D : ℝ, 18 * p⁻¹ ≤ D ∧ ∀ k : ℕ, 1 ≤ k → budget p⁻¹ (A / D + 1 / a) D k ≤ 1 := by
  set q := p⁻¹ with hq
  have hq1 : 1 < q := (one_lt_inv₀ hp0).2 hp1
  have hq0 : 0 < q := by linarith
  clear_value q
  have hbdd : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, (k : ℝ) ^ 2 * r ^ k ≤ B := by
    intro r h0 h1
    have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg h0])
    obtain ⟨B, hB⟩ := ht.bddAbove_range
    have hB' : ∀ k : ℕ, (k : ℝ) ^ 2 * r ^ k ≤ B := fun k => hB ⟨k, rfl⟩
    exact ⟨B, by simpa using hB' 0, hB'⟩
  obtain ⟨B1, hB10, hB1⟩ := hbdd (q ^ (-1 / 4 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num))
  obtain ⟨B2, hB20, hB2⟩ := hbdd q⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hq1)
  set Z := q * B1 with hZ
  set Q := q * B2 with hQ
  have hZ0 : 0 ≤ Z := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hkz : ∀ k : ℕ, 1 ≤ k → k * zK q k ≤ Z := by
    intro k _
    have e1 : q ^ (-((k : ℝ) + 1) / 4) = (q ^ (-1 / 4 : ℝ)) ^ k * q ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]; congr 1; ring
    have h1 : q ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by norm_num)
    unfold zK
    rw [e1]
    calc _ = q * ((k : ℝ) ^ 2 * (q ^ (-1 / 4 : ℝ)) ^ k) * q ^ (-1 / 4 : ℝ) := by ring
      _ ≤ q * B1 * 1 := by
          have := hB1 k
          gcongr
      _ = Z := by rw [hZ]; ring
  have hkQ : ∀ k : ℕ, (k : ℝ) ^ 2 * q ^ (1 - (k : ℝ)) ≤ Q := by
    intro k
    rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_natCast]
    calc _ = q * ((k : ℝ) ^ 2 * q⁻¹ ^ k) := by rw [inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB2 k) hq0.le
  set K := 72 * Z * Real.exp Z + 648 * q * (A + 1 / a) ^ 2 +
    324 * Q * ((2 * q) ^ 2 * Real.exp (2 * q)) with hK
  have hK0 : 0 ≤ K := by positivity
  set D := K + 18 * q with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  clear_value D K Q Z
  refine ⟨D, by linarith, fun k hk => ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz0 : 0 ≤ zK q k := by unfold zK; positivity
  have hzZ : zK q k / D ≤ Z := by
    refine (div_le_self hz0 hD1).trans (le_trans ?_ (hkz k hk))
    nlinarith
  have hDsq : D ≤ D ^ 2 := by nlinarith
  have t1 : 72 * (k * zK q k) * Real.exp (zK q k / D) / D ≤ 72 * Z * Real.exp Z / D := by
    have := hkz k hk
    gcongr
  have t2 : 648 * q * (A / D + 1 / a) ^ 2 / D ^ 2 ≤ 648 * q * (A + 1 / a) ^ 2 / D := by
    have : A / D ≤ A := div_le_self hA hD1
    gcongr
  have t3 : 324 * ((k : ℝ) ^ 2 * q ^ (1 - (k : ℝ))) * ((2 * q / D ^ 2) ^ 2 *
      Real.exp (2 * q / D ^ 2)) ≤ 324 * Q * ((2 * q) ^ 2 * Real.exp (2 * q)) / D := by
    have h1 := hkQ k
    have h2 : 2 * q / D ^ 2 ≤ 2 * q := div_le_self (by positivity) (by nlinarith)
    have h3 : (2 * q / D ^ 2) ^ 2 ≤ (2 * q) ^ 2 / D := by
      rw [div_pow, ← pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) hD0 (le_self_pow₀ hD1 (by norm_num))
    calc _ ≤ 324 * Q * ((2 * q) ^ 2 / D * Real.exp (2 * q)) := by gcongr
      _ = _ := by ring
  unfold budget
  have hsum : 72 * Z * Real.exp Z / D + 648 * q * (A + 1 / a) ^ 2 / D +
      324 * Q * ((2 * q) ^ 2 * Real.exp (2 * q)) / D = K / D := by rw [hK]; ring
  have hfin : K / D ≤ 1 := div_le_one_of_le₀ (by linarith) hD0.le
  linarith

/-- **Theorem 1.** With high probability, simultaneously for every length `k`,
`α(G^{⊠k}) ≤ (D_p log₂ n)^k k! q^{k(k+1)/4}` with `q = 1/p`. -/
theorem all_length_bound (p : unitInterval) (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    ∃ D : ℝ, 1 ≤ D ∧ Whp p (fun n G => ∀ k : ℕ, 1 ≤ k →
      (indepNumber (strongPower G k) : ℝ) ≤
        (D * Real.logb 2 n) ^ k * k.factorial * (1 / (p : ℝ)) ^ (((k : ℝ) * (k + 1)) / 4)) := by
  have hq1 : 1 < (p : ℝ)⁻¹ := (one_lt_inv₀ hp0).2 hp1
  have hq0 : 0 < (p : ℝ)⁻¹ := by linarith
  set A : ℝ := 64 / p
  have hA : 64 ≤ A := by simp only [A]; rw [le_div_iff₀ hp0]; linarith
  set a : ℝ := Real.log (p : ℝ)⁻¹ / (4 * Real.log (4 / p)) with ha
  have h4 : 1 < 4 / (p : ℝ) := by rw [lt_div_iff₀ hp0]; linarith
  have hl4 : 0 < Real.log (4 / (p : ℝ)) := Real.log_pos h4
  have ha0 : 0 < a := div_pos (Real.log_pos hq1) (by positivity)
  have haq : (4 / (p : ℝ)) ^ a ≤ (p : ℝ)⁻¹ ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [ha]; field_simp
  obtain ⟨D, hD, hbud⟩ := exists_budget_const hp0 hp1 (by linarith : 0 ≤ A) ha0
  refine ⟨D, by linarith, ?_⟩
  refine ((excl_whp p hp0).and (dens_whp p hp0 (le_refl A))).mono ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn G hG k _
  have := all_k_core hp0 hp1.le hA ha0 haq hD hbud hn hG.1 hG.2 k
  simpa [Bd, lg, one_div] using this

/-- `k⁸ ≤ 36⁴ 2^{k+1}`. -/
lemma pow_eight_le (k : ℕ) : k ^ 8 ≤ 36 ^ 4 * 2 ^ (k + 1) := by
  rcases Nat.lt_or_ge k 12 with h | h
  · interval_cases k <;> norm_num
  · induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k + 1) ^ 8 ≤ 2 * k ^ 8 := by
        have h2 : 12 * (k + 1) ≤ 13 * k := by omega
        have h3 : (12 * (k + 1)) ^ 8 ≤ (13 * k) ^ 8 := Nat.pow_le_pow_left h2 8
        rw [mul_pow, mul_pow] at h3
        have h4 : (13 : ℕ) ^ 8 ≤ 2 * 12 ^ 8 := by norm_num
        have h5 : 12 ^ 8 * (k + 1) ^ 8 ≤ 12 ^ 8 * (2 * k ^ 8) := by
          calc _ ≤ 13 ^ 8 * k ^ 8 := h3
            _ ≤ 2 * 12 ^ 8 * k ^ 8 := Nat.mul_le_mul_right _ h4
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
      calc _ ≤ 2 * k ^ 8 := h1
        _ ≤ 2 * (36 ^ 4 * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

lemma half_budget (k : ℕ) (hk : 1 ≤ k) :
    budget 2 (128 / 10 ^ 4 + 1 / (1 / 12)) (10 ^ 4) k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz0 : 0 ≤ zK 2 k := by unfold zK; positivity
  have hkz : k * zK 2 k ≤ 72 := by
    have h1 : (k : ℝ) ^ 2 ≤ 36 * 2 ^ (((k : ℝ) + 1) / 4) := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast (2 ^ (((k : ℝ) + 1) / 4)), ← Real.rpow_mul (by norm_num),
        show ((k : ℝ) + 1) / 4 * ((4 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← pow_mul]
      exact_mod_cast pow_eight_le k
    have h2 : (2 : ℝ) ^ (-((k : ℝ) + 1) / 4) = (2 ^ (((k : ℝ) + 1) / 4))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    unfold zK
    rw [h2]
    have h3 : (0 : ℝ) < 2 ^ (((k : ℝ) + 1) / 4) := by positivity
    calc _ = 2 * (k : ℝ) ^ 2 / 2 ^ (((k : ℝ) + 1) / 4) := by field_simp
      _ ≤ 72 := by rw [div_le_iff₀ h3]; linarith
  have hz : zK 2 k ≤ 72 := by nlinarith
  have hkQ : (k : ℝ) ^ 2 * 2 ^ (1 - (k : ℝ)) ≤ 72 := by
    have h1 : k ^ 2 ≤ 36 * 2 ^ k := by
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      rcases Nat.lt_or_ge k 5 with h | h
      · interval_cases k <;> norm_num
      · have : k ^ 2 ≤ 2 ^ k * 2 := by
          clear hkR hz0 hkz hz h2
          induction k, h using Nat.le_induction with
          | base => norm_num
          | succ k hk5 ih => 
            have := ih (by omega)
            rw [pow_succ 2 k]; nlinarith
        omega
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_div_assoc',
      div_le_iff₀ (by positivity)]
    have : (k : ℝ) ^ 2 ≤ 36 * 2 ^ k := by exact_mod_cast h1
    linarith
  have he1 : Real.exp (zK 2 k / 10 ^ 4) ≤ 1.01 := by
    have h1 : zK 2 k / 10 ^ 4 ≤ 0.0072 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 0.0072) (by norm_num) (by norm_num)
    exact ((Real.exp_le_exp.2 h1).trans h2).trans (by norm_num)
  have he2 : Real.exp (2 * 2 / (10 ^ 4) ^ 2) ≤ 2 := by
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 2 * 2 / (10 ^ 4) ^ 2) (by norm_num)
      (by norm_num)
    exact h2.trans (by norm_num)
  unfold budget
  have t1 : 72 * (k * zK 2 k) * Real.exp (zK 2 k / 10 ^ 4) / 10 ^ 4 ≤ 72 * 72 * 1.01 / 10 ^ 4 := by
    gcongr
  have t3 : 324 * ((k : ℝ) ^ 2 * 2 ^ (1 - (k : ℝ))) * ((2 * 2 / (10 ^ 4) ^ 2) ^ 2 *
      Real.exp (2 * 2 / (10 ^ 4) ^ 2)) ≤ 324 * 72 * ((2 * 2 / (10 ^ 4) ^ 2) ^ 2 * 2) := by
    gcongr
  norm_num at t1 t3 ⊢
  linarith

/-- **Theorem 1, explicit constant.** At `p = 1/2` one may take `D = 10⁴`. -/
theorem all_length_bound_half : Whp half (fun n G => ∀ k : ℕ, 1 ≤ k →
      (indepNumber (strongPower G k) : ℝ) ≤
        (10 ^ 4 * Real.logb 2 n) ^ k * k.factorial * 2 ^ (((k : ℝ) * (k + 1)) / 4)) := by
  have hp0 : (0 : ℝ) < half := by norm_num [half]
  have hinv : ((half : unitInterval) : ℝ)⁻¹ = 2 := by norm_num [half]
  have haq : (4 / ((half : unitInterval) : ℝ)) ^ (1 / 12 : ℝ) ≤
      ((half : unitInterval) : ℝ)⁻¹ ^ (1 / 4 : ℝ) := by
    rw [hinv, show 4 / ((half : unitInterval) : ℝ) = 2 ^ (3 : ℝ) by norm_num [half],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ((excl_whp half hp0).and (dens_whp half hp0 (A := 128) (by norm_num [half]))).mono ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn G hG k _
  have := all_k_core (D := 10 ^ 4) (a := 1 / 12) hp0 half.2.2 (by norm_num) (by norm_num) haq
    (by rw [hinv]; norm_num) (fun k hk => by rw [hinv]; exact half_budget k hk) hn hG.1 hG.2 k
  rw [Bd, hinv] at this
  exact this

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
