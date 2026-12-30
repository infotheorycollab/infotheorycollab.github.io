import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Eberlein
import Mathlib.Tactic

/-!
# Lemma 2: Simultaneous Arbitrary-`D` PSD Certificate in Hamming Space (`lem:arbitrary-D-psd`)

Proves the three Hamming eigenvalue bounds `eq:Fd-sub`, `eq:Fd-sup`, `eq:Fd-diag`
for `k ≥ 3`, `Q ≥ k^4`, and the simultaneous PSD certificate `∑_{i=0}^m b_i F_{d_i}(s) > 0`
for arbitrary `D = {d_1 < ... < d_m} ⊆ {1, ..., k}`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory

/-! ## Elementary Binomial Helpers -/

/-- `choose n r ≤ n ^ r`. -/
lemma choose_le_pow_self (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n r
  have h2 := Nat.descFactorial_le_pow n r
  have h3 : 1 ≤ Nat.factorial r := Nat.factorial_pos r
  nlinarith

/-- Increasing the upper index of `choose n r` by 1 multiplies by at most `n + 1`
when `r ≤ n`. -/
lemma choose_succ_le_mul (n r : ℕ) (hr : r ≤ n) :
    Nat.choose (n + 1) r ≤ (n + 1) * Nat.choose n r := by
  have h1 : Nat.choose (n + 1) r * (n + 1 - r) = (n + 1) * Nat.choose n r := by
    have := Nat.choose_succ_left n r
    -- Use choose (n+1) r * (n+1-r) = (n+1) * choose n r
    have h2 : Nat.choose (n + 1) r * (n + 1 - r) = Nat.choose (n + 1) (n + 1 - r) * (n + 1 - r) := by
      rw [Nat.choose_symm (by omega : r ≤ n + 1)]
    have h3 : Nat.choose n r = Nat.choose n (n - r) := (Nat.choose_symm hr).symm
    rw [h2, h3]
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    rw [hsub]
    exact (Nat.add_one_mul_choose_eq n (n - r)).symm
  have hpos : 1 ≤ n + 1 - r := by omega
  nlinarith

/-- Increasing the upper index from `s` to `t` (`r ≤ s ≤ t ≤ k`) multiplies `choose s r`
by at most `k ^ (t - s)`. -/
lemma choose_upper_step_le (s t r k : ℕ) (hrs : r ≤ s) (hst : s ≤ t) (htk : t ≤ k) :
    Nat.choose t r ≤ Nat.choose s r * k ^ (t - s) := by
  induction hdiff : t - s generalizing t with
  | zero =>
    have : t = s := by omega
    subst this; simp
  | succ d ih =>
    have ht_eq : t = (t - 1) + 1 := by omega
    have h1 : Nat.choose t r ≤ t * Nat.choose (t - 1) r := by
      conv_lhs => rw [ht_eq]
      conv_rhs => rw [ht_eq]
      exact choose_succ_le_mul (t - 1) r (by omega)
    have h2 : Nat.choose (t - 1) r ≤ Nat.choose s r * k ^ d :=
      ih (t - 1) (by omega) (by omega) (by omega)
    calc Nat.choose t r ≤ t * Nat.choose (t - 1) r := h1
      _ ≤ k * (Nat.choose s r * k ^ d) := Nat.mul_le_mul htk h2
      _ = Nat.choose s r * k ^ (d + 1) := by rw [pow_succ]; ring

/-! ## Hamming Eigenvalue Bounds (`eq:Fd-sub`, `eq:Fd-sup`, `eq:Fd-diag`) -/

/-- Rewriting `hammingEig k Q d s` as a range sum `∑ u ∈ range (min d (k - s) + 1), (-1)^u * M u`. -/
lemma hammingEig_eq_sum_range (k d s : ℕ) (Q : ℝ) :
    hammingEig k Q d s =
      ∑ u ∈ Finset.range (min d (k - s) + 1),
        (-1 : ℝ) ^ u * ((Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u) := by
  unfold hammingEig
  by_cases hle : d - s ≤ min d (k - s)
  · have hsplit : Finset.range (min d (k - s) + 1) =
        Finset.range (d - s) ∪ Finset.Icc (d - s) (min d (k - s)) := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (d - s)) (Finset.Icc (d - s) (min d (k - s))) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ u ∈ Finset.range (d - s),
        (-1 : ℝ) ^ u * ((Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hgt : s < d - u := by have := Finset.mem_range.mp hu; omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun u _ => by ring
  · have hempty : Finset.Icc (d - s) (min d (k - s)) = ∅ := by
      ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    have hgt : s < d - u := by have := Finset.mem_range.mp hu; omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

/-- Consecutive magnitude ratio `M (u + 1) ≤ (k^2 / Q) * M u` for Hamming eigenvalue terms. -/
private lemma hammingEig_term_dec (k d s u : ℕ) (Q : ℝ) (hQ : 0 < Q)
    (hs : s ≤ k) (hu_lo : d - s ≤ u) (hu_hi : u < min d (k - s)) :
    let M := fun j => (Nat.choose s (d - j) : ℝ) * (Nat.choose (k - s) j : ℝ) * Q⁻¹ ^ j
    M (u + 1) ≤ ((k : ℝ) ^ 2 / Q) * M u := by
  intro M
  have hdu_eq : d - u = (d - (u + 1)) + 1 := by omega
  have hc1 : Nat.choose s (d - u) * (d - u) =
      Nat.choose s (d - (u + 1)) * (s - (d - (u + 1))) := by
    conv_lhs => rw [hdu_eq]
    exact Nat.choose_succ_right_eq s (d - (u + 1))
  have hc2 : Nat.choose (k - s) (u + 1) * (u + 1) = Nat.choose (k - s) u * (k - s - u) :=
    Nat.choose_succ_right_eq (k - s) u
  have hnat : (Nat.choose s (d - (u + 1)) * Nat.choose (k - s) (u + 1)) *
      ((s - (d - (u + 1))) * (u + 1)) =
      (Nat.choose s (d - u) * Nat.choose (k - s) u) * ((d - u) * (k - s - u)) := by
    calc (Nat.choose s (d - (u + 1)) * Nat.choose (k - s) (u + 1)) *
          ((s - (d - (u + 1))) * (u + 1))
        = (Nat.choose s (d - (u + 1)) * (s - (d - (u + 1)))) *
          (Nat.choose (k - s) (u + 1) * (u + 1)) := by ring
      _ = (Nat.choose s (d - u) * (d - u)) * (Nat.choose (k - s) u * (k - s - u)) := by
          rw [← hc1, hc2]
      _ = (Nat.choose s (d - u) * Nat.choose (k - s) u) * ((d - u) * (k - s - u)) := by ring
  have hden_ge : 1 ≤ (s - (d - (u + 1))) * (u + 1) := by
    have h1 : 1 ≤ s - (d - (u + 1)) := by omega
    have h2 : 1 ≤ u + 1 := by omega
    nlinarith
  have hnum_le : (d - u) * (k - s - u) ≤ k ^ 2 := by
    have hd_le : d - u ≤ k := by omega
    have hk_le : k - s - u ≤ k := by omega
    rw [sq]; exact Nat.mul_le_mul hd_le hk_le
  have hprod_le : Nat.choose s (d - (u + 1)) * Nat.choose (k - s) (u + 1) ≤
      (Nat.choose s (d - u) * Nat.choose (k - s) u) * k ^ 2 := by
    calc Nat.choose s (d - (u + 1)) * Nat.choose (k - s) (u + 1)
        ≤ (Nat.choose s (d - (u + 1)) * Nat.choose (k - s) (u + 1)) *
            ((s - (d - (u + 1))) * (u + 1)) := Nat.le_mul_of_pos_right _ hden_ge
      _ = (Nat.choose s (d - u) * Nat.choose (k - s) u) * ((d - u) * (k - s - u)) := hnat
      _ ≤ (Nat.choose s (d - u) * Nat.choose (k - s) u) * k ^ 2 := Nat.mul_le_mul_left _ hnum_le
  have hprod_leR : (Nat.choose s (d - (u + 1)) : ℝ) * (Nat.choose (k - s) (u + 1) : ℝ) ≤
      (Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast hprod_le
  dsimp only [M]
  rw [pow_succ]
  calc (Nat.choose s (d - (u + 1)) : ℝ) * (Nat.choose (k - s) (u + 1) : ℝ) * (Q⁻¹ ^ u * Q⁻¹)
      ≤ ((Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * (k : ℝ) ^ 2) * (Q⁻¹ ^ u * Q⁻¹) :=
        mul_le_mul_of_nonneg_right hprod_leR (by positivity)
    _ = ((k : ℝ) ^ 2 / Q) * ((Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u) := by
        rw [div_eq_mul_inv]; ring

/-- **Equation (`eq:Fd-sub`)**: For `k ≥ 3`, `Q ≥ k^4`, and `0 ≤ d ≤ s ≤ k`,
`(1/2) choose s d ≤ F_d(s) ≤ choose s d`. -/
theorem hammingEig_sub (k d s : ℕ) (Q : ℝ)
    (hk : 3 ≤ k) (hQ : (k : ℝ) ^ 4 ≤ Q) (hds : d ≤ s) (hsk : s ≤ k) :
    (1 / 2 : ℝ) * (Nat.choose s d : ℝ) ≤ hammingEig k Q d s ∧
    hammingEig k Q d s ≤ (Nat.choose s d : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hk2Q : (k : ℝ) ^ 2 / Q ≤ 1 / 2 := by
    rw [div_le_iff₀ hQpos]
    have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hk4 : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    nlinarith
  let M : ℕ → ℝ := fun u => (Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u
  have halt := alternating_sum_bounds M 0 (min d (k - s)) ((k : ℝ) ^ 2 / Q)
    (Nat.zero_le _) (by positivity) (by linarith)
    (fun u hu => by omega)
    (fun u _ => by dsimp only [M]; positivity)
    (fun u _ hu => hammingEig_term_dec k d s u Q hQpos hsk (by omega) hu)
  rw [← hammingEig_eq_sum_range] at halt
  simp only [pow_zero, one_mul] at halt
  have hM0 : M 0 = (Nat.choose s d : ℝ) := by simp [M]
  rw [hM0] at halt
  exact ⟨le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose s d)]) halt.1, halt.2⟩

/-- **Equation (`eq:Fd-sup`)**: For `k ≥ 3`, `Q ≥ k^4`, and `s < d ≤ k`,
`|F_d(s)| ≤ 2 * (k / Q)^(d - s)`. -/
theorem hammingEig_sup (k d s : ℕ) (Q : ℝ)
    (hk : 3 ≤ k) (hQ : (k : ℝ) ^ 4 ≤ Q) (hsd : s < d) (hdk : d ≤ k) :
    |hammingEig k Q d s| ≤ 2 * ((k : ℝ) / Q) ^ (d - s) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hk2Q : (k : ℝ) ^ 2 / Q ≤ 1 := by
    rw [div_le_one hQpos]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hk4 : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    nlinarith
  let M : ℕ → ℝ := fun u => (Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u
  have hu₀_le : d - s ≤ min d (k - s) := by omega
  have halt := alternating_sum_bounds M (d - s) (min d (k - s)) ((k : ℝ) ^ 2 / Q)
    hu₀_le (by positivity) hk2Q
    (fun u hu => by
      dsimp only [M]
      have hgt : s < d - u := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp)
    (fun u _ => by dsimp only [M]; positivity)
    (fun u hu1 hu2 => hammingEig_term_dec k d s u Q hQpos (by omega) hu1 hu2)
  rw [← hammingEig_eq_sum_range] at halt
  have hM_u₀ : M (d - s) = (Nat.choose (k - s) (d - s) : ℝ) * Q⁻¹ ^ (d - s) := by
    dsimp only [M]
    have : d - (d - s) = s := by omega
    rw [this, Nat.choose_self]; simp
  have habs : |hammingEig k Q d s| ≤ M (d - s) := by
    have hnn : 0 ≤ (-1 : ℝ) ^ (d - s) * hammingEig k Q d s :=
      le_trans (mul_nonneg (by linarith) (by dsimp only [M]; positivity)) halt.1
    calc |hammingEig k Q d s| = |(-1 : ℝ) ^ (d - s) * hammingEig k Q d s| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (-1 : ℝ) ^ (d - s) * hammingEig k Q d s := abs_of_nonneg hnn
      _ ≤ M (d - s) := halt.2
  have hch_le : (Nat.choose (k - s) (d - s) : ℝ) ≤ (k : ℝ) ^ (d - s) := by
    have hnat : Nat.choose (k - s) (d - s) ≤ k ^ (d - s) :=
      (choose_le_pow_self (k - s) (d - s)).trans (Nat.pow_le_pow_left (Nat.sub_le k s) _)
    exact_mod_cast hnat
  calc |hammingEig k Q d s| ≤ M (d - s) := habs
    _ = (Nat.choose (k - s) (d - s) : ℝ) * Q⁻¹ ^ (d - s) := hM_u₀
    _ ≤ (k : ℝ) ^ (d - s) * Q⁻¹ ^ (d - s) :=
        mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = ((k : ℝ) / Q) ^ (d - s) := by rw [div_eq_mul_inv, mul_pow]
    _ ≤ 2 * ((k : ℝ) / Q) ^ (d - s) := by linarith [pow_nonneg (div_nonneg hkpos.le hQpos.le) (d - s)]

/-- **Equation (`eq:Fd-diag`)**: For `k ≥ 3`, `Q ≥ k^4`, and `0 ≤ s < k`,
`1 / (2Q) ≤ -F_{s+1}(s) ≤ 2k / Q`. -/
theorem hammingEig_diag (k s : ℕ) (Q : ℝ)
    (hk : 3 ≤ k) (hQ : (k : ℝ) ^ 4 ≤ Q) (hsk : s < k) :
    1 / (2 * Q) ≤ -hammingEig k Q (s + 1) s ∧
    -hammingEig k Q (s + 1) s ≤ 2 * (k : ℝ) / Q := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hk2Q : (k : ℝ) ^ 2 / Q ≤ 1 / 2 := by
    rw [div_le_iff₀ hQpos]
    have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hk4 : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    nlinarith
  let M : ℕ → ℝ := fun u => (Nat.choose s (s + 1 - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u
  have halt := alternating_sum_bounds M 1 (min (s + 1) (k - s)) ((k : ℝ) ^ 2 / Q)
    (by omega) (by positivity) (by linarith)
    (fun u hu => by
      have : u = 0 := by omega
      subst this; dsimp only [M]
      rw [Nat.choose_eq_zero_of_lt (by omega : s < s + 1 - 0)]; simp)
    (fun u _ => by dsimp only [M]; positivity)
    (fun u hu1 hu2 => hammingEig_term_dec k (s + 1) s u Q hQpos (by omega) (by omega) hu2)
  rw [← hammingEig_eq_sum_range] at halt
  simp only [pow_one, neg_one_mul] at halt
  have hM1 : M 1 = ((k - s : ℕ) : ℝ) / Q := by
    dsimp only [M]
    have : s + 1 - 1 = s := by omega
    rw [this, Nat.choose_self, Nat.choose_one_right, pow_one, div_eq_mul_inv]; simp
  rw [hM1] at halt
  have hks_ge : (1 : ℝ) ≤ ((k - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - s)
  have hks_le : ((k - s : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - s ≤ k)
  constructor
  · have h1 : (1 / 2 : ℝ) * (((k - s : ℕ) : ℝ) / Q) ≤ -hammingEig k Q (s + 1) s :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) halt.1
    have h2 : 1 / (2 * Q) ≤ (1 / 2 : ℝ) * (((k - s : ℕ) : ℝ) / Q) := by
      have : (1 / 2 : ℝ) * (1 / Q) = 1 / (2 * Q) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hks_ge hQpos.le) (by norm_num)
    exact h2.trans h1
  · calc -hammingEig k Q (s + 1) s ≤ ((k - s : ℕ) : ℝ) / Q := halt.2
      _ ≤ (k : ℝ) / Q := div_le_div_of_nonneg_right hks_le hQpos.le
      _ ≤ 2 * (k : ℝ) / Q := by
          have h1 : 0 ≤ (k : ℝ) / Q := by positivity
          have h2 : 2 * (k : ℝ) / Q = 2 * ((k : ℝ) / Q) := by ring
          linarith

/-! ## Lemma 2 (`lem:arbitrary-D-psd`): Simultaneous Arbitrary-`D` PSD Certificate -/

/-- Step factor `choose (d_{l+1}) (d_l)` for `l < m`, and `1` otherwise. -/
noncomputable def psdStep {m : ℕ} (d : Fin (m + 1) → ℕ) (l : ℕ) : ℝ :=
  if hl : l < m then (Nat.choose (d ⟨l + 1, by omega⟩) (d ⟨l, by omega⟩) : ℝ) else 1

/-- Recursive weights `b_i` from eq. (11): `b_0 = 1`, `b_i = b_{i-1} (Q / k^4) choose (d_i) (d_{i-1})`. -/
noncomputable def psdWeight (k : ℕ) (Q : ℝ) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Fin (m + 1) → ℝ :=
  fun i => ((Q / (k : ℝ) ^ 4) ^ i.1) *
    ∏ l ∈ Finset.range i.1, psdStep d l

lemma psdWeight_zero (k : ℕ) (Q : ℝ) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    psdWeight k Q d 0 = 1 := by
  simp [psdWeight]

lemma psdWeight_pos (k : ℕ) (Q : ℝ) {m : ℕ} (d : Fin (m + 1) → ℕ)
    (hk : 1 ≤ k) (hQ : 0 < Q)
    (hmono : StrictMono d) :
    ∀ i : Fin (m + 1), 0 < psdWeight k Q d i := by
  intro i
  unfold psdWeight
  refine mul_pos (pow_pos (div_pos hQ (pow_pos (Nat.cast_pos.mpr hk) 4)) i.1) ?_
  refine Finset.prod_pos fun l hl => ?_
  have hl' : l < i.1 := Finset.mem_range.mp hl
  have hlm : l < m := by omega
  simp only [psdStep, hlm, ↓reduceDIte]
  have hlt : d ⟨l, by omega⟩ < d ⟨l + 1, by omega⟩ := hmono (by simp [Fin.lt_def])
  exact Nat.cast_pos.mpr (Nat.choose_pos hlt.le)

/-- Core eigenvalue positivity for Lemma 2: for every `s ≤ k`,
`∑_{i=0}^m b_i F_{d_i}(s) > 0`. -/
theorem arbitrary_D_psd_eigenvalues_pos (k m : ℕ) (Q : ℝ)
    (d : Fin (m + 1) → ℕ)
    (hk : 3 ≤ k) (hQ : (k : ℝ) ^ 4 ≤ Q)
    (hd0 : d 0 = 0) (hmono : StrictMono d) (hdk : ∀ i, d i ≤ k) :
    ∀ s ≤ k, 0 < ∑ i : Fin (m + 1), psdWeight k Q d i * hammingEig k Q (d i) s := by
  intro s hsk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  -- Let j be the largest index in Fin (m+1) with d j ≤ s
  let S_le : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => d i ≤ s)
  have hS_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by omega⟩⟩
  let j : Fin (m + 1) := S_le.max' hS_ne
  have hj_le : d j ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S_le hS_ne)).2
  have h_gt_j : ∀ i : Fin (m + 1), j.1 < i.1 → s < d i := by
    intro i hi
    by_contra hnot
    push_neg at hnot
    have himem : i ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
    have := Finset.le_max' S_le i himem
    change i.1 ≤ j.1 at this
    omega
  have h_le_j : ∀ i : Fin (m + 1), i.1 ≤ j.1 → d i ≤ s := by
    intro i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact hj_le
    · exact (hmono hlt).le.trans hj_le
  -- Split sum into i ≤ j and i > j
  have hsplit : ∑ i : Fin (m + 1), psdWeight k Q d i * hammingEig k Q (d i) s =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 ≤ j.1),
        psdWeight k Q d i * hammingEig k Q (d i) s) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
        psdWeight k Q d i * hammingEig k Q (d i) s) := by
    rw [← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt i.1 j.1
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit]
  -- Lower bound on the i ≤ j sum: ≥ (1/2) b_j choose s (d j)
  have hlo : (1 / 2 : ℝ) * psdWeight k Q d j * (Nat.choose s (d j) : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 ≤ j.1),
        psdWeight k Q d i * hammingEig k Q (d i) s := by
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 ≤ j.1) := by simp
    have hsingle : psdWeight k Q d j * hammingEig k Q (d j) s ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 ≤ j.1),
          psdWeight k Q d i * hammingEig k Q (d i) s := by
      refine Finset.single_le_sum (f := fun i => psdWeight k Q d i * hammingEig k Q (d i) s) (fun i hi => ?_) hj_mem
      have hdi : d i ≤ s := h_le_j i (Finset.mem_filter.mp hi).2
      have hF := (hammingEig_sub k (d i) s Q hk hQ hdi hsk).1
      have hbp := (psdWeight_pos k Q d (by omega) hQpos hmono i).le
      have hch : (0 : ℝ) ≤ Nat.choose s (d i) := Nat.cast_nonneg _
      exact mul_nonneg hbp (le_trans (by positivity) hF)
    have hFj := (hammingEig_sub k (d j) s Q hk hQ hj_le hsk).1
    have hbpj := (psdWeight_pos k Q d (by omega) hQpos hmono j).le
    calc (1 / 2 : ℝ) * psdWeight k Q d j * (Nat.choose s (d j) : ℝ)
        = psdWeight k Q d j * ((1 / 2 : ℝ) * (Nat.choose s (d j) : ℝ)) := by ring
      _ ≤ psdWeight k Q d j * hammingEig k Q (d j) s := mul_le_mul_of_nonneg_left hFj hbpj
      _ ≤ _ := hsingle
  -- Upper bound on |b_i F_{d_i}(s)| for each i > j
  have hterm_hi : ∀ i : Fin (m + 1), j.1 < i.1 →
      |psdWeight k Q d i * hammingEig k Q (d i) s| ≤
        psdWeight k Q d j * (Nat.choose s (d j) : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹ ^ (i.1 - j.1)) := by
    intro i hi
    have hsdi : s < d i := h_gt_j i hi
    have hFsup := hammingEig_sup k (d i) s Q hk hQ hsdi (hdk i)
    -- Product ratio: b_i / b_j = (Q / k^4)^(i - j) * ∏_{l=j}^{i-1} psdStep d l
    have hbi_eq : psdWeight k Q d i = psdWeight k Q d j *
        ((Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) *
          ∏ l ∈ Finset.Ico j.1 i.1, psdStep d l) := by
      unfold psdWeight
      have hpow : (Q / (k : ℝ) ^ 4) ^ i.1 = (Q / (k : ℝ) ^ 4) ^ j.1 * (Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le hi.le]
      have hprod : ∏ l ∈ Finset.range i.1, psdStep d l =
          (∏ l ∈ Finset.range j.1, psdStep d l) *
          (∏ l ∈ Finset.Ico j.1 i.1, psdStep d l) := by
        have hsp : Finset.range i.1 = Finset.range j.1 ∪ Finset.Ico j.1 i.1 := by
          ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range j.1) (Finset.Ico j.1 i.1) := by
          rw [Finset.disjoint_left]; intro l h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.prod_union hd]
      rw [hpow, hprod]; ring
    -- Bound ∏_{l=j}^{i-1} psdStep d l ≤ choose s (d j) * k^(d i - s)
    have hprod_bound : (∏ l ∈ Finset.Ico j.1 i.1, psdStep d l) ≤
        (Nat.choose s (d j) : ℝ) * (k : ℝ) ^ (d i - s) := by
      have hj_ico : j.1 ∈ Finset.Ico j.1 i.1 := Finset.mem_Ico.mpr ⟨le_rfl, hi⟩
      have hsplit_ico : Finset.Ico j.1 i.1 = insert j.1 (Finset.Ico (j.1 + 1) i.1) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hj_not : j.1 ∉ Finset.Ico (j.1 + 1) i.1 := by simp
      rw [hsplit_ico, Finset.prod_insert hj_not]
      have hjm : j.1 < m := by omega
      have hstep_j : psdStep d j.1 = (Nat.choose (d ⟨j.1 + 1, by omega⟩) (d j) : ℝ) := by
        simp only [psdStep, hjm, ↓reduceDIte, Fin.eta]
      rw [hstep_j]
      have hd_j1 : s < d ⟨j.1 + 1, by omega⟩ := h_gt_j ⟨j.1 + 1, by omega⟩ (by simp)
      have hfirst : (Nat.choose (d ⟨j.1 + 1, by omega⟩) (d j) : ℝ) ≤
          (Nat.choose s (d j) : ℝ) * (k : ℝ) ^ (d ⟨j.1 + 1, by omega⟩ - s) := by
        exact_mod_cast choose_upper_step_le s (d ⟨j.1 + 1, by omega⟩) (d j) k hj_le hd_j1.le
          (hdk ⟨j.1 + 1, by omega⟩)
      let dDiff : ℕ → ℕ := fun l => if hl : l < m then d ⟨l + 1, by omega⟩ - d ⟨l, by omega⟩ else 0
      have hrest : (∏ l ∈ Finset.Ico (j.1 + 1) i.1, psdStep d l) ≤
          (k : ℝ) ^ (d i - d ⟨j.1 + 1, by omega⟩) := by
        have hstep_l : ∀ l ∈ Finset.Ico (j.1 + 1) i.1,
            psdStep d l ≤ (k : ℝ) ^ (dDiff l) := by
          intro l hl
          have hl' := Finset.mem_Ico.mp hl
          have hlm : l < m := by omega
          simp only [psdStep, dDiff, hlm, ↓reduceDIte]
          have hlt : d ⟨l, by omega⟩ < d ⟨l + 1, by omega⟩ := hmono (by simp [Fin.lt_def])
          have h1 := choose_le_pow_self (d ⟨l + 1, by omega⟩) (d ⟨l + 1, by omega⟩ - d ⟨l, by omega⟩)
          have h2 := Nat.pow_le_pow_left (hdk ⟨l + 1, by omega⟩) (d ⟨l + 1, by omega⟩ - d ⟨l, by omega⟩)
          rw [Nat.choose_symm hlt.le] at h1
          exact_mod_cast h1.trans h2
        have hprod_nn_le : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
            (∀ l ∈ S, 0 ≤ f l) → (∀ l ∈ S, f l ≤ g l) → ∏ l ∈ S, f l ≤ ∏ l ∈ S, g l := by
          intro S f g hf hfg
          induction S using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha0 := hf a (Finset.mem_insert_self a t)
            have hale := hfg a (Finset.mem_insert_self a t)
            have ht0 : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
            have htle : ∀ x ∈ t, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
            exact mul_le_mul hale (ih ht0 htle) (Finset.prod_nonneg ht0) (ha0.trans hale)
        have hstep_nn : ∀ l ∈ Finset.Ico (j.1 + 1) i.1, 0 ≤ psdStep d l := fun l _ => by
          unfold psdStep; split_ifs <;> positivity
        calc ∏ l ∈ Finset.Ico (j.1 + 1) i.1, psdStep d l
            ≤ ∏ l ∈ Finset.Ico (j.1 + 1) i.1, (k : ℝ) ^ (dDiff l) :=
              hprod_nn_le _ _ _ hstep_nn hstep_l
          _ = (k : ℝ) ^ (∑ l ∈ Finset.Ico (j.1 + 1) i.1, dDiff l) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = (k : ℝ) ^ (d i - d ⟨j.1 + 1, by omega⟩) := by
              congr 1
              have htel : ∀ a b : ℕ, (hb : b ≤ m) → (hab : a ≤ b) →
                  ∑ l ∈ Finset.Ico a b, dDiff l = d ⟨b, by omega⟩ - d ⟨a, by omega⟩ := by
                intro a b hb hab
                induction b with
                | zero =>
                  have : a = 0 := by omega
                  subst this; simp
                | succ b ihb =>
                  rcases eq_or_lt_of_le hab with rfl | hlt
                  · simp
                  · rw [Finset.sum_Ico_succ_top (by omega : a ≤ b), ihb (by omega) (by omega)]
                    have hbm : b < m := by omega
                    simp only [dDiff, hbm, ↓reduceDIte]
                    have h1 : d ⟨a, by omega⟩ ≤ d ⟨b, by omega⟩ :=
                      hmono.monotone (by simp [Fin.le_def]; omega)
                    have h2 : d ⟨b, by omega⟩ ≤ d ⟨b + 1, by omega⟩ :=
                      hmono.monotone (by simp [Fin.le_def])
                    omega
              exact htel (j.1 + 1) i.1 (by omega) (by omega)
      have hexp : (d ⟨j.1 + 1, by omega⟩ - s) + (d i - d ⟨j.1 + 1, by omega⟩) = d i - s := by
        have hle : d ⟨j.1 + 1, by omega⟩ ≤ d i := hmono.monotone (by simp [Fin.le_def]; omega)
        omega
      calc (Nat.choose (d ⟨j.1 + 1, by omega⟩) (d j) : ℝ) *
            (∏ l ∈ Finset.Ico (j.1 + 1) i.1, psdStep d l)
          ≤ ((Nat.choose s (d j) : ℝ) * (k : ℝ) ^ (d ⟨j.1 + 1, by omega⟩ - s)) *
              (k : ℝ) ^ (d i - d ⟨j.1 + 1, by omega⟩) :=
            mul_le_mul hfirst hrest (Finset.prod_nonneg fun l _ => by unfold psdStep; split_ifs <;> positivity) (by positivity)
        _ = (Nat.choose s (d j) : ℝ) * (k : ℝ) ^ (d i - s) := by
            rw [mul_assoc, ← pow_add, hexp]
    -- Also h = d i - s ≥ i - j
    have hh_ge : i.1 - j.1 ≤ d i - s := by
      have h1 : d ⟨j.1 + 1, by omega⟩ ≥ s + 1 := h_gt_j ⟨j.1 + 1, by omega⟩ (by simp)
      have h2 : ∀ a b : ℕ, (hb : b ≤ m) → (hab : a ≤ b) →
          b - a ≤ d ⟨b, by omega⟩ - d ⟨a, by omega⟩ := by
        intro a b hb hab
        induction b with
        | zero => omega
        | succ b ihb =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · have hih := ihb (by omega) (by omega)
            have hle : d ⟨a, by omega⟩ ≤ d ⟨b, by omega⟩ := hmono.monotone (by simp [Fin.le_def]; omega)
            have hstep : d ⟨b, by omega⟩ < d ⟨b + 1, by omega⟩ := hmono (by simp [Fin.lt_def])
            omega
      have h3 := h2 (j.1 + 1) i.1 (by omega) (by omega)
      simp only [Fin.eta] at h3
      omega
    -- Combine: (Q/k^4)^(i-j) * (k^2/Q)^h ≤ (k^2)⁻¹^(i-j)
    have hk2Q_le : (k : ℝ) ^ 2 / Q ≤ ((k : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ hQpos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have : (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ 4 := by ring
      linarith
    have hk2Q_le1 : (k : ℝ) ^ 2 / Q ≤ 1 := by
      refine hk2Q_le.trans ?_
      rw [inv_le_one₀ (by positivity)]
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hpow_h : ((k : ℝ) ^ 2 / Q) ^ (d i - s) ≤ ((k : ℝ) ^ 2 / Q) ^ (i.1 - j.1) :=
      pow_le_pow_of_le_one (by positivity) hk2Q_le1 hh_ge
    have hbp_i := (psdWeight_pos k Q d (by omega) hQpos hmono i).le
    have hbp_j := (psdWeight_pos k Q d (by omega) hQpos hmono j).le
    rw [abs_mul, abs_of_nonneg hbp_i, hbi_eq]
    calc psdWeight k Q d j *
          ((Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) *
            ∏ l ∈ Finset.Ico j.1 i.1, psdStep d l) *
          |hammingEig k Q (d i) s|
        ≤ psdWeight k Q d j *
          ((Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) *
            ((Nat.choose s (d j) : ℝ) * (k : ℝ) ^ (d i - s))) *
          (2 * ((k : ℝ) / Q) ^ (d i - s)) := by
          refine mul_le_mul ?_ hFsup (abs_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hbp_j
          exact mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = psdWeight k Q d j * (Nat.choose s (d j) : ℝ) *
          (2 * ((Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) * ((k : ℝ) ^ 2 / Q) ^ (d i - s))) := by
          rw [div_pow, div_pow, div_pow, pow_two, mul_pow]
          ring
      _ ≤ psdWeight k Q d j * (Nat.choose s (d j) : ℝ) *
          (2 * ((Q / (k : ℝ) ^ 4) ^ (i.1 - j.1) * ((k : ℝ) ^ 2 / Q) ^ (i.1 - j.1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_h (by positivity)) (by norm_num)
      _ = psdWeight k Q d j * (Nat.choose s (d j) : ℝ) *
          (2 * ((k : ℝ) ^ 2)⁻¹ ^ (i.1 - j.1)) := by
          congr 2
          rw [← mul_pow]
          congr 1
          field_simp [hQpos.ne', hkpos.ne']
  -- Sum the geometric tail: ∑_{i > j} 2 * (k^2)⁻¹^(i - j) ≤ 1/4
  have hgeom : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
      (2 * ((k : ℝ) ^ 2)⁻¹ ^ (i.1 - j.1)) ≤ 1 / 4 := by
    let r : ℝ := ((k : ℝ) ^ 2)⁻¹
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 9 := by
      dsimp only [r]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
        (2 * r ^ (i.1 - j.1)) =
        2 * r * ∑ t ∈ Finset.range (m - j.1), r ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i.1 - j.1 - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨⟨j.1 + 1 + t, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hexp : i.1 - j.1 = (i.1 - j.1 - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
        ring
    rw [hsum_eq]
    have hgeom_le : ∑ t ∈ Finset.range (m - j.1), r ^ t ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (by linarith)]
      have h1 : 1 - r ^ (m - j.1) ≤ 1 := by linarith [pow_nonneg hr_pos.le (m - j.1)]
      have h2 : (r ^ (m - j.1) - 1) / (r - 1) = (1 - r ^ (m - j.1)) / (1 - r) := by
        field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]; ring
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (by linarith)
    calc 2 * r * ∑ t ∈ Finset.range (m - j.1), r ^ t
        ≤ 2 * r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = 2 * r / (1 - r) := by ring
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
  have htail_abs : |∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
        psdWeight k Q d i * hammingEig k Q (d i) s| ≤
      (1 / 4 : ℝ) * psdWeight k Q d j * (Nat.choose s (d j) : ℝ) := by
    calc |∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
            psdWeight k Q d i * hammingEig k Q (d i) s|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
            |psdWeight k Q d i * hammingEig k Q (d i) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
            psdWeight k Q d j * (Nat.choose s (d j) : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹ ^ (i.1 - j.1)) :=
          Finset.sum_le_sum fun i hi => hterm_hi i (Finset.mem_filter.mp hi).2
      _ = psdWeight k Q d j * (Nat.choose s (d j) : ℝ) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
              (2 * ((k : ℝ) ^ 2)⁻¹ ^ (i.1 - j.1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ psdWeight k Q d j * (Nat.choose s (d j) : ℝ) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (psdWeight_pos k Q d (by omega) hQpos hmono j).le (Nat.cast_nonneg _))
      _ = (1 / 4 : ℝ) * psdWeight k Q d j * (Nat.choose s (d j) : ℝ) := by ring
  have hmain_pos : 0 < psdWeight k Q d j * (Nat.choose s (d j) : ℝ) :=
    mul_pos (psdWeight_pos k Q d (by omega) hQpos hmono j)
      (Nat.cast_pos.mpr (Nat.choose_pos hj_le))
  have htail_ge : -((1 / 4 : ℝ) * psdWeight k Q d j * (Nat.choose s (d j) : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1),
        psdWeight k Q d i * hammingEig k Q (d i) s :=
    (abs_le.mp htail_abs).1
  linarith

/-- **Lemma 2 (`lem:arbitrary-D-psd`)**: Simultaneous arbitrary-`D` PSD certificate in Hamming space.
For `k ≥ 3`, `q ≥ 2` with `Q = q - 1 ≥ k^4`, and strictly increasing `d_0 = 0 < d_1 < ... < d_m ≤ k`
with `d_i ∈ D` (`i ≥ 1`),
`ϑ(H(k, q, D)ᶜ) ≥ ∑_{i=0}^m b_i choose k d_i ≥ b_m = (Q / k^4)^m ∏_{i=1}^m choose d_i d_{i-1}`. -/
theorem arbitrary_D_psd_certificate (hSDP : HammingSchemeSDP)
    (k q m : ℕ) (D : Finset ℕ) (d : Fin (m + 1) → ℕ)
    (hk : 3 ≤ k) (hq : 2 ≤ q) (hQ : (k : ℝ) ^ 4 ≤ (q : ℝ) - 1)
    (hd0 : d 0 = 0) (hmono : StrictMono d)
    (hdD : ∀ i : Fin (m + 1), i ≠ 0 → d i ∈ D)
    (hdk : ∀ i : Fin (m + 1), d i ≤ k) :
    let Q := (q : ℝ) - 1
    let b := psdWeight k Q d
    b (Fin.last m) ≤ ∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ) ∧
    ∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ) ≤
      lovaszTheta (hammingGraph k q D)ᶜ := by
  intro Q b
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have heig := arbitrary_D_psd_eigenvalues_pos k m Q d hk hQ hd0 hmono hdk
  have hdpos (i : Fin (m + 1)) (hi : i ≠ 0) : 0 < d i := by
    simpa only [hd0] using hmono ((Fin.pos_iff_ne_zero' i).2 hi)
  have hprimal := hSDP.hamming_primal_psd k q m D d b hq hd0 (psdWeight_zero k Q d) hdD hdpos hdk
    (fun s hs => (heig s hs).le)
  refine ⟨?_, hprimal⟩
  have hlast_le : b (Fin.last m) * (Nat.choose k (d (Fin.last m)) : ℝ) ≤
      ∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ) :=
    Finset.single_le_sum
      (fun i _ => mul_nonneg (psdWeight_pos k Q d (by omega) hQpos hmono i).le (Nat.cast_nonneg _))
      (Finset.mem_univ (Fin.last m))
  have hch_ge : (1 : ℝ) ≤ (Nat.choose k (d (Fin.last m)) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (hdk (Fin.last m)))
  have hbm_nn : 0 ≤ b (Fin.last m) := (psdWeight_pos k Q d (by omega) hQpos hmono (Fin.last m)).le
  calc b (Fin.last m) = b (Fin.last m) * 1 := (mul_one _).symm
    _ ≤ b (Fin.last m) * (Nat.choose k (d (Fin.last m)) : ℝ) := mul_le_mul_of_nonneg_left hch_ge hbm_nn
    _ ≤ ∑ i : Fin (m + 1), b i * (Nat.choose k (d i) : ℝ) := hlast_le

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
