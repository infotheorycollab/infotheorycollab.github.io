import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.RecipInterp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Theorem 2: Dimension-Three Interpolation, Sharp Even-`q` Constant `c = 10/9`, and Curve Bound

Formalizes Theorem 2 of the manuscript:
1. `thm2_odd_interp`: for odd prime power `q` and `n ≥ 5`, `t < d` gives interpolation in degree `t + 1`.
2. `thm2_even_interp`: for even prime power `q = 2^h` and `n ≥ 6`, `t < d` gives interpolation in
   some degree `j ≤ 10 * (t + 1) / 9`.
3. `thm2_arithmetic_sharpness_13_64` and `thm2_arithmetic_boundary_5_4`.
4. `thm2_dim3_bounds`: `n ≤ C(J + 2, 2)`, the `√(8n + 1)` field-size lower bound, and the
   Hilbert plane-curve bound `m ≤ eJ + e(3 - e)/2` (`e ≤ J`).
5. Exclusions: `[6, 3]_7`, `[7, 3]_{11}`, `[8, 3]_{16}`, `[8, 3]_{17}`, `[9, 3]_{23}`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u

section Theorem2Helpers

private theorem card_eq_prime_pow {F : Type u} [Field F] [Fintype F] :
    ∃ (p h : ℕ), p.Prime ∧ 1 ≤ h ∧ CharP F p ∧ Fintype.card F = p ^ h := by
  obtain ⟨h, hp, hq⟩ := FiniteField.card F (ringChar F)
  exact ⟨ringChar F, h.1, hp, h.2, ringChar.charP F, hq⟩

/-- Fundamental `k = 3` identity: `2 * q = d * (d + 1) + 2 * (t + 1)` where `d = n - 3`. -/
theorem dim3_two_q_identity {q n : ℕ} (hn : 5 ≤ n) (hq : 1 + (n - 2).choose 2 ≤ q) :
    let d := n - 3
    let t := q - 1 - (n - 2).choose 2
    2 * q = d * (d + 1) + 2 * (t + 1) := by
  dsimp only
  have hch : 2 * (n - 2).choose 2 = (n - 3) * (n - 2) := by
    have h := Nat.choose_two_right (n - 2)
    rw [show n - 2 - 1 = n - 3 by omega] at h
    have hdvd : 2 ∣ (n - 2) * (n - 3) := by
      rcases Nat.even_or_odd (n - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (n - 3), ?_⟩; rw [hm]; ring
      · refine ⟨(n - 2) * m, ?_⟩; rw [show n - 3 = 2 * m by omega]; ring
    rw [h, Nat.mul_div_cancel' hdvd, mul_comm]
  rw [show n - 3 + 1 = n - 2 by omega]
  omega

/-- Pure arithmetic lemma for even-`q` Case 3 elimination (`n ≥ 6`):
if `q = 2^h`, `n ≥ 6`, `t < d`, `2 ∣ d.choose (t + 1)`, `¬ 2 ∣ (d - 1).choose t`, and
`n ≤ (j + 2).choose 2` where `j = (t / 2^r + 1) * 2^r` (`r = multiplicity 2 d`),
then `j ≤ 10 * (t + 1) / 9`. -/
theorem even_q_case3_j_le {h n q : ℕ} (hh : 1 ≤ h) (hq : q = 2 ^ h) (hn : 6 ≤ n)
    (hq_ge : 1 + (n - 2).choose 2 ≤ q)
    (htd : q - 1 - (n - 2).choose 2 < n - 3)
    (hc1 : 2 ∣ (n - 3).choose (q - 1 - (n - 2).choose 2 + 1))
    (hc2 : ¬ 2 ∣ (n - 3 - 1).choose (q - 1 - (n - 2).choose 2))
    (hdim : n ≤ (((q - 1 - (n - 2).choose 2) / 2 ^ (multiplicity 2 (n - 3)) + 1) *
        2 ^ (multiplicity 2 (n - 3)) + 2).choose 2) :
    ((q - 1 - (n - 2).choose 2) / 2 ^ (multiplicity 2 (n - 3)) + 1) *
        2 ^ (multiplicity 2 (n - 3)) ≤ 10 * (q - 1 - (n - 2).choose 2 + 1) / 9 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  set d := n - 3
  set t := q - 1 - (n - 2).choose 2
  set r := multiplicity 2 d
  set j := (t / 2 ^ r + 1) * 2 ^ r
  have h2q : 2 * q = d * (d + 1) + 2 * (t + 1) := dim3_two_q_identity (by omega) hq_ge
  have hk := kummer_case3_degree (p := 2) (by norm_num) (by omega : 1 ≤ d) htd hc1 hc2
  have hr_ge : 1 ≤ r := hk.1
  -- `v_2(d) > v_2(t + 1)`, and `q > d`, so `v_2(2q) > v_2(d) + 1`.
  have hv_d_gt : multiplicity 2 (t + 1) < r := by
    have hd_ne : d ≠ 0 := by omega
    have hch1_ne : (d - 1).choose t ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hch2_ne : d.choose (t + 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hid : d * (d - 1).choose t = (t + 1) * d.choose (t + 1) := by
      have := Nat.add_one_mul_choose_eq (d - 1) t
      rw [show d - 1 + 1 = d by omega] at this
      linarith
    have hv := congrArg (multiplicity 2) hid
    rw [Nat.multiplicity_mul hd_ne hch1_ne, Nat.multiplicity_mul (Nat.succ_ne_zero t) hch2_ne] at hv
    rw [multiplicity_eq_zero_of_not_dvd hc2, add_zero] at hv
    have hle1 : 1 ≤ multiplicity 2 (d.choose (t + 1)) :=
      (multiplicity_dvd_iff_le hch2_ne).mp (by simpa using hc1)
    change multiplicity 2 d = multiplicity 2 (t + 1) + multiplicity 2 (d.choose (t + 1)) at hv
    change multiplicity 2 (t + 1) < multiplicity 2 d
    omega
  have hd_lt_q : d < q := by
    have : d + 1 ≤ (n - 2).choose 2 := by
      rw [Nat.choose_two_right, show n - 2 - 1 = d by omega, show n - 2 = d + 1 by omega]
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (Nat.mul_le_mul_left (d + 1) (by omega))
    omega
  have hr_lt_h : r < h := by
    by_contra hge
    have hq_dvd_d : q ∣ d := by
      rw [hq]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : h ≤ r)) (pow_multiplicity_dvd 2 d)
    have := Nat.le_of_dvd (by omega : 0 < d) hq_dvd_d
    omega
  -- Prove `r = v_2(t + 1) + 1`: otherwise `2^(v_2(t+1)+2)` divides `2q` and `d(d+1)`, hence `2(t+1)`.
  set s := multiplicity 2 (t + 1)
  have hr_eq : r = s + 1 := by
    by_contra hne
    have hs2 : s + 2 ≤ r := by omega
    have h1 : 2 ^ (s + 2) ∣ 2 * q := by
      rw [hq, show 2 * 2 ^ h = 2 ^ (h + 1) by ring]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (s + 2) ∣ d * (d + 1) :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow 2 hs2) (pow_multiplicity_dvd 2 d)) _
    have h3 : 2 ^ (s + 2) ∣ 2 * (t + 1) := by
      have hsub : 2 * (t + 1) = 2 * q - d * (d + 1) := by omega
      rw [hsub]; exact Nat.dvd_sub h1 h2
    have h4 : 2 ^ (s + 1) ∣ t + 1 := by
      rw [show 2 ^ (s + 2) = 2 * 2 ^ (s + 1) by ring] at h3
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h3
    have hle := (multiplicity_dvd_iff_le (Nat.succ_ne_zero t)).mp h4
    change s + 1 ≤ s at hle
    omega
  set b := 2 ^ s
  have hb_pos : 1 ≤ b := Nat.one_le_pow s 2 (by norm_num)
  have h2r_eq : 2 ^ r = 2 * b := by rw [hr_eq, pow_succ, mul_comm]
  obtain ⟨D, hD_eq⟩ := (pow_multiplicity_dvd 2 d : 2 ^ r ∣ d)
  rw [h2r_eq] at hD_eq
  have hD_odd : D % 2 = 1 := by
    by_contra hev
    have h2D : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨D', rfl⟩ := h2D
    have : 2 ^ (r + 1) ∣ d := ⟨D', by rw [hD_eq, pow_succ, h2r_eq]; ring⟩
    have := (multiplicity_dvd_iff_le (show d ≠ 0 by omega)).mp this
    omega
  have hD_pos : 1 ≤ D := by omega
  obtain ⟨K, hK_eq⟩ := (pow_multiplicity_dvd 2 (t + 1) : b ∣ t + 1)
  have hK_odd : K % 2 = 1 := by
    by_contra hev
    have h2K : 2 ∣ K := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨K', rfl⟩ := h2K
    have : 2 ^ (s + 1) ∣ t + 1 := ⟨K', by rw [hK_eq, pow_succ]; ring⟩
    have hle := (multiplicity_dvd_iff_le (Nat.succ_ne_zero t)).mp this
    change s + 1 ≤ s at hle
    omega
  set T := K / 2
  have hK_val : K = 2 * T + 1 := by omega
  have ht1_eq : t + 1 = b * (2 * T + 1) := by rw [hK_eq, hK_val]
  have ht_eq : t = 2 * b * T + (b - 1) := by
    have hmul : b * (2 * T + 1) = 2 * b * T + b := by ring
    omega
  -- By Lucas at `p = 2` on `m + t = d - 1`, bit `r` of `m` + bit `r` of `t` < 2.
  -- Since `d - 1 = 2b*(D - 1) + (2b - 1)`, bit `r` of `d - 1` is `(D - 1) % 2 = 0`!
  -- Bit `r` of `t` is `T % 2`! So `T % 2 = 0` (T is even)!
  have hT_even : T % 2 = 0 := by
    have hdig := lucas_no_carry (p := 2) (m := d - 1 - t) (t := t) (by norm_num)
      (by rwa [show d - 1 - t + t = d - 1 by omega]) r
    rw [show d - 1 - t + t = d - 1 by omega] at hdig
    have hd1_r : (d - 1) / 2 ^ r % 2 = 0 := by
      rw [h2r_eq]
      have h1 : d - 1 = (2 * b) * (D - 1) + (2 * b - 1) := by
        have hms : (2 * b) * (D - 1) = (2 * b) * D - (2 * b) := by
          simpa using Nat.mul_sub_left_distrib (2 * b) D 1
        have hle : 2 * b ≤ (2 * b) * D := Nat.le_mul_of_pos_right _ hD_pos
        omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * b),
          Nat.div_eq_of_lt (by omega : 2 * b - 1 < 2 * b), add_zero]
      omega
    have ht_r : t / 2 ^ r % 2 = T % 2 := by
      rw [h2r_eq, ht_eq, show 2 * b * T + (b - 1) = (2 * b) * T + (b - 1) by ring,
          Nat.mul_add_div (by omega : 0 < 2 * b),
          Nat.div_eq_of_lt (by omega : b - 1 < 2 * b), add_zero]
    omega
  have hT_le : T ≤ D - 1 := by
    have : 2 * b * T < 2 * b * D := by omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  -- Also bit `r + 1` of `T` ≤ bit `r + 1` of `D - 1`: specifically if `T = 2`, then `D % 4 = 3`!
  have hT2_Dmod4 : T = 2 → D % 4 = 3 := fun hT2 => by
    have hdig := lucas_no_carry (p := 2) (m := d - 1 - t) (t := t) (by norm_num)
      (by rwa [show d - 1 - t + t = d - 1 by omega]) (r + 1)
    rw [show d - 1 - t + t = d - 1 by omega] at hdig
    have h2r1 : 2 ^ (r + 1) = 4 * b := by rw [pow_succ, h2r_eq]; ring
    have hd1_div : (d - 1) / (4 * b) = (D - 1) / 2 := by
      have h1 : d - 1 = (2 * b) * (D - 1) + (2 * b - 1) := by
        have hms : (2 * b) * (D - 1) = (2 * b) * D - (2 * b) := by
          simpa using Nat.mul_sub_left_distrib (2 * b) D 1
        have hle : 2 * b ≤ (2 * b) * D := Nat.le_mul_of_pos_right _ hD_pos
        omega
      rw [show 4 * b = (2 * b) * 2 by ring, ← Nat.div_div_eq_div_mul, h1,
          Nat.mul_add_div (by omega : 0 < 2 * b),
          Nat.div_eq_of_lt (by omega : 2 * b - 1 < 2 * b), add_zero]
    have ht_div : t / (4 * b) = 1 := by
      rw [ht_eq, hT2]
      have h1 : 2 * b * 2 + (b - 1) = (4 * b) * 1 + (b - 1) := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 4 * b),
          Nat.div_eq_of_lt (by omega : b - 1 < 4 * b), add_zero]
    rw [h2r1, hd1_div, ht_div] at hdig
    omega
  -- Compute `j = 2b(T + 1) = t + 1 + b`
  have hj_eq : j = 2 * b * (T + 1) := by
    dsimp only [j]
    rw [h2r_eq, ht_eq, Nat.mul_add_div (by omega : 0 < 2 * b),
        Nat.div_eq_of_lt (by omega : b - 1 < 2 * b), add_zero, mul_comm]
  have hj_eq' : j = t + 1 + b := by
    have : 2 * b * (T + 1) = b * (2 * T + 1) + b := by ring
    omega
  -- Substitute into `2q = d(d+1) + 2(t+1)` to obtain `D + 2T + 1 = 2b(2^κ - D^2)`!
  have hqb_eq : q = 2 * b * b * D ^ 2 + b * (D + 2 * T + 1) := by
    have h1 : 2 * q = 2 * (2 * b * b * D ^ 2 + b * (D + 2 * T + 1)) := by
      rw [h2q, hD_eq, ht1_eq]; ring
    omega
  have h2s2_lt_h : 2 * s + 1 < h := by
    have hpow_gt : 2 * b * b < q := by
      have h1 : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD_pos
      have h2 : 2 * b * b * 1 ≤ 2 * b * b * D ^ 2 := Nat.mul_le_mul_left _ h1
      have h3 : 0 < b * (D + 2 * T + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [hq, show 2 * b * b = 2 ^ (2 * s + 1) by
      dsimp only [b]; rw [pow_succ, show 2 * s = s + s by omega, pow_add]; ring] at hpow_gt
    by_contra hge
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : h ≤ 2 * s + 1)
    omega
  set κ := h - (2 * s + 1)
  have hκ_pos : 1 ≤ κ := by omega
  have hq_pow : q = 2 * b * b * 2 ^ κ := by
    rw [hq, show h = (2 * s + 1) + κ by omega, pow_add, pow_succ]
    dsimp only [b]
    rw [show 2 ^ (2 * s) = 2 ^ s * 2 ^ s by rw [← pow_add, two_mul]]
    ring
  have hD2_lt : D ^ 2 < 2 ^ κ := by
    have h3 : 0 < b * (D + 2 * T + 1) := Nat.mul_pos (by omega) (by omega)
    have h1 : 2 * b * b * D ^ 2 < 2 * b * b * 2 ^ κ := by omega
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hdioph : D + 2 * T + 1 = 2 * b * (2 ^ κ - D ^ 2) := by
    have h1 : b * (D + 2 * T + 1) = b * (2 * b * (2 ^ κ - D ^ 2)) := by
      have hsub := Nat.mul_sub_left_distrib (2 * b * b) (2 ^ κ) (D ^ 2)
      have hmul : b * (2 * b * (2 ^ κ - D ^ 2)) = 2 * b * b * (2 ^ κ - D ^ 2) := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) h1
  -- Case analysis on `κ`:
  -- 1) `κ = 1` impossible (forces `n = 5 < 6`).
  -- 2) `κ = 2m` even impossible (RHS ≥ 4D + 2 > 3D - 1 ≥ LHS).
  -- 3) `κ = 2m + 1` (`m ≥ 1`) gives `2^κ - D^2 ≥ 7` (mod 8), so `D + 2T + 1 ≥ 14b`!
  have hκ_ge3_odd : 3 ≤ κ ∧ κ % 2 = 1 := by
    by_cases hκ1 : κ = 1
    · exfalso
      rw [hκ1, pow_one] at hD2_lt hdioph
      have hD1 : D = 1 := by
        by_contra hne
        have h2 : 2 ≤ D := by omega
        have : 4 ≤ D ^ 2 := by nlinarith only [h2]
        omega
      have hT0 : T = 0 := by omega
      rw [hD1] at hdioph hD_eq
      rw [hT0] at hdioph
      have hb1 : b = 1 := by omega
      rw [hb1] at hD_eq; omega
    · by_cases hev : κ % 2 = 0
      · exfalso
        set m := κ / 2
        have hκ_eq : κ = 2 * m := by omega
        have h2m_gt : D < 2 ^ m := by
          have hsq : D ^ 2 < (2 ^ m) ^ 2 := by
            rw [← pow_mul, show m * 2 = κ by omega]; exact hD2_lt
          by_contra hge
          have : (2 ^ m) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have hdiff_ge : 2 * D + 1 ≤ 2 ^ κ - D ^ 2 := by
          have h1 : (2 ^ m) ^ 2 = 2 ^ κ := by rw [← pow_mul, show m * 2 = κ by omega]
          rw [← h1]
          have hsq2 : D ^ 2 < (2 ^ m) ^ 2 := by rw [h1]; exact hD2_lt
          have hfac : (2 ^ m - D) * (2 ^ m + D) = (2 ^ m) ^ 2 - D ^ 2 := by
            zify [le_of_lt h2m_gt, le_of_lt hsq2]; ring
          rw [← hfac]
          have h1' : 1 ≤ 2 ^ m - D := by omega
          have h2' : 2 * D + 1 ≤ 2 ^ m + D := by omega
          nlinarith only [h1', h2']
        have hle_rhs : 2 * b * (2 ^ κ - D ^ 2) ≥ 4 * D + 2 := by
          nlinarith only [hb_pos, hdiff_ge]
        omega
      · exact ⟨by omega, by omega⟩
  have hmod8 : 7 ≤ 2 ^ κ - D ^ 2 := by
    have h8_dvd : 8 ∣ 2 ^ κ := by
      have : 2 ^ 3 ∣ 2 ^ κ := Nat.pow_dvd_pow 2 hκ_ge3_odd.1
      simpa using this
    have hD2_mod8 : D ^ 2 % 8 = 1 := by
      have hdm := Nat.div_add_mod D 8
      have hcases : D % 8 = 1 ∨ D % 8 = 3 ∨ D % 8 = 5 ∨ D % 8 = 7 := by omega
      rcases hcases with h | h | h | h <;>
        (rw [← hdm, h]; ring_nf; omega)
    omega
  have hlower : 14 * b ≤ D + 2 * T + 1 := by nlinarith only [hdioph, hmod8]
  -- Eliminate `T = 0` and `T = 2` using `n = 2bD + 3 ≤ C(j + 2, 2)`.
  have hn_eq : n = 2 * b * D + 3 := by omega
  have hdim_mul : 2 * n ≤ (j + 2) * (j + 1) := by
    have hch := Nat.choose_two_right (j + 2)
    rw [show j + 2 - 1 = j + 1 by omega] at hch
    have hdvd : 2 ∣ (j + 2) * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(m + 1) * (j + 1), ?_⟩; rw [hm]; ring
      · refine ⟨(j + 2) * (m + 1), ?_⟩; rw [hm]; ring
    rw [hch] at hdim
    have := Nat.mul_le_mul_left 2 hdim
    rwa [Nat.mul_div_cancel' hdvd] at this
  have hT_ge4 : 4 ≤ T := by
    by_contra hlt4
    have hcases : T = 0 ∨ T = 2 := by omega
    rcases hcases with hT0 | hT2
    · have hD_ge : 14 * b ≤ D + 1 := by omega
      rw [hn_eq, hj_eq, hT0] at hdim_mul
      nlinarith only [hD_ge, hdim_mul, hb_pos]
    · have hD4 : D % 4 = 3 := hT2_Dmod4 hT2
      by_cases hb1 : b = 1
      · rw [hb1, hT2] at hdioph
        have h4_dvd_rhs : 4 ∣ 2 ^ κ := by
          exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ κ)
        have hD2_mod4 : D ^ 2 % 4 = 1 := by
          have := Nat.div_add_mod D 4
          rw [← this, hD4]; ring_nf; omega
        omega
      · have hb2 : 2 ≤ b := by omega
        have hD_ge : 14 * b ≤ D + 5 := by omega
        rw [hn_eq, hj_eq, hT2] at hdim_mul
        nlinarith only [hD_ge, hdim_mul, hb2]
  -- `T ≥ 4` implies `t + 1 = b(2T + 1) ≥ 9b`, hence `j = t + 1 + b ≤ 10(t + 1)/9`!
  have h9b : 9 * b ≤ t + 1 := by nlinarith only [ht1_eq, hT_ge4, hb_pos]
  omega

end Theorem2Helpers

section Theorem2

variable {n : ℕ}

/-- **Theorem 2(1) (Odd-characteristic dimension-3 interpolation):**
For any odd prime power `q`, `n ≥ 5`, and `[n, 3]_q` `MDS(3)` code with `t < n - 3`,
degree `j = t + 1` evaluates surjectively onto `F^n`. -/
theorem thm2_odd_interp {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (g : Fin n → Fin 3 → F) (hmds3 : IsMds3 g)
    (hn : 5 ≤ n)
    (htd : Fintype.card F - 1 - (n - 2).choose 2 < n - 3) :
    Function.Surjective (homogEval g (Fintype.card F - 1 - (n - 2).choose 2 + 1)) := by
  obtain ⟨p, h, hp, hh, hcp, hq⟩ := card_eq_prime_pow (F := F)
  haveI : CharP F p := hcp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := by
    by_contra hev
    have hp2 : p = 2 := (Nat.Prime.eq_two_or_odd hp).resolve_right (fun ho => hev (by
      exact Nat.odd_iff.mpr ho))
    rw [hq, hp2] at hodd
    have : Even (2 ^ h) := ⟨2 ^ (h - 1), by
      rw [← two_mul, ← pow_succ', show h - 1 + 1 = h by omega]⟩
    exact Nat.not_even_iff_odd.mpr hodd this
  have hq_ge : 1 + (n - 2).choose 2 ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 (le_refl 3) (by omega)
  set q := Fintype.card F
  set d := n - 3
  set t := q - 1 - (n - 2).choose 2
  have hDk : (n - 2).choose (3 - 2) - 1 = d := by
    change (n - 2).choose 1 - 1 = n - 3; rw [Nat.choose_one_right]; omega
  have h1 := thm1_general_k_interp hp g hmds3 (le_refl 3) (by omega)
    (by change q - 1 - (n - 2).choose 2 < (n - 2).choose (3 - 2) - 1; rwa [hDk])
  have hcond : (¬ p ∣ d.choose (t + 1)) ∨ p ∣ (d - 1).choose t := by
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    have h2q : 2 * q = d * (d + 1) + 2 * (t + 1) := dim3_two_q_identity hn hq_ge
    have hid : d * (d - 1).choose t = (t + 1) * d.choose (t + 1) := by
      have := Nat.add_one_mul_choose_eq (d - 1) t
      rw [show d - 1 + 1 = d by omega] at this
      linarith
    have hv := congrArg (multiplicity p) hid
    have hd_ne : d ≠ 0 := by omega
    have hch1_ne : (d - 1).choose t ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hch2_ne : d.choose (t + 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    rw [Nat.multiplicity_mul hd_ne hch1_ne, Nat.multiplicity_mul (Nat.succ_ne_zero t) hch2_ne,
        multiplicity_eq_zero_of_not_dvd hc2, add_zero] at hv
    have hv_gt : multiplicity p (t + 1) < multiplicity p d := by
      have hle1 : 1 ≤ multiplicity p (d.choose (t + 1)) :=
        (multiplicity_dvd_iff_le hch2_ne).mp (by simpa using hc1)
      change multiplicity p d = multiplicity p (t + 1) + multiplicity p (d.choose (t + 1)) at hv
      omega
    have hd_lt_q : d < q := by
      have : d + 1 ≤ (n - 2).choose 2 := by
        rw [Nat.choose_two_right, show n - 2 - 1 = d by omega, show n - 2 = d + 1 by omega]
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (Nat.mul_le_mul_left (d + 1) (by omega))
      omega
    have hvd_lt_h : multiplicity p d < h := by
      by_contra hge
      have hqd : q ∣ d := by
        rw [hq]; exact dvd_trans (Nat.pow_dvd_pow p (by omega : h ≤ multiplicity p d))
          (pow_multiplicity_dvd p d)
      have := Nat.le_of_dvd (by omega : 0 < d) hqd; omega
    set e := multiplicity p (t + 1) + 1
    have hdvd_q : p ^ e ∣ 2 * q :=
      dvd_mul_of_dvd_right (by rw [hq]; exact Nat.pow_dvd_pow p (by omega)) 2
    have hdvd_d : p ^ e ∣ d * (d + 1) :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow p (by omega : e ≤ multiplicity p d))
        (pow_multiplicity_dvd p d)) _
    have hdvd_2t : p ^ e ∣ 2 * (t + 1) := by
      rw [show 2 * (t + 1) = 2 * q - d * (d + 1) by omega]
      exact Nat.dvd_sub hdvd_q hdvd_d
    have hcop : Nat.Coprime (p ^ e) 2 :=
      (Nat.coprime_of_dvd' fun k hk hkp hk2 => by
        have hk_eq : k = 2 := (Nat.prime_two.eq_one_or_self_of_dvd k hk2).resolve_left hk.ne_one
        subst hk_eq
        have : p = 2 := ((hp.eq_one_or_self_of_dvd 2 hkp).resolve_left (by norm_num)).symm
        subst this
        have hnot : ¬ Odd 2 := by rintro ⟨m, hm⟩; omega
        exact False.elim (hnot hp_odd)).pow_left e
    have hdvd_t : p ^ e ∣ t + 1 := hcop.dvd_of_dvd_mul_left hdvd_2t
    have hle := (multiplicity_dvd_iff_le (Nat.succ_ne_zero t)).mp hdvd_t
    change multiplicity p (t + 1) + 1 ≤ multiplicity p (t + 1) at hle
    omega
  change (if (¬ p ∣ ((n - 2).choose (3 - 2) - 1).choose (t + 1)) ∨
    p ∣ ((n - 2).choose (3 - 2) - 1 - 1).choose t then _ else _) at h1
  rw [hDk, if_pos hcond] at h1
  exact h1

/-- **Theorem 2(2) (Even-characteristic dimension-3 interpolation, sharp constant `c = 10/9`):**
For any even prime power `q = 2^h`, `n ≥ 6`, and `[n, 3]_q` `MDS(3)` code with `t < n - 3`,
there exists a degree `j ≤ 10 * (t + 1) / 9` that evaluates surjectively onto `F^n`. -/
theorem thm2_even_interp {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (heven : Even (Fintype.card F)) (g : Fin n → Fin 3 → F) (hmds3 : IsMds3 g)
    (hn : 6 ≤ n)
    (htd : Fintype.card F - 1 - (n - 2).choose 2 < n - 3) :
    ∃ j : ℕ, j ≤ 10 * (Fintype.card F - 1 - (n - 2).choose 2 + 1) / 9 ∧
      Function.Surjective (homogEval g j) := by
  obtain ⟨p, h, hp, hh, hcp, hq⟩ := card_eq_prime_pow (F := F)
  haveI : CharP F p := hcp
  have hp2 : p = 2 := by
    by_contra hne
    have hodd : Odd p := Nat.odd_iff.mpr ((Nat.Prime.eq_two_or_odd hp).resolve_left hne)
    exact Nat.not_even_iff_odd.mpr (hq ▸ hodd.pow) heven
  subst hp2
  have hq_ge : 1 + (n - 2).choose 2 ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 (le_refl 3) (by omega)
  set t := Fintype.card F - 1 - (n - 2).choose 2
  set d := n - 3
  have hDk : (n - 2).choose (3 - 2) - 1 = d := by
    change (n - 2).choose 1 - 1 = n - 3; rw [Nat.choose_one_right]; omega
  have h1 := thm1_general_k_interp (by norm_num : Nat.Prime 2) g hmds3 (le_refl 3) (by omega)
    (by change Fintype.card F - 1 - (n - 2).choose 2 < (n - 2).choose (3 - 2) - 1; rwa [hDk])
  change (if (¬ 2 ∣ ((n - 2).choose (3 - 2) - 1).choose (t + 1)) ∨
    2 ∣ ((n - 2).choose (3 - 2) - 1 - 1).choose t then _ else _) at h1
  rw [hDk] at h1
  by_cases hcond : (¬ 2 ∣ d.choose (t + 1)) ∨ 2 ∣ (d - 1).choose t
  · rw [if_pos hcond] at h1
    exact ⟨t + 1, by omega, h1⟩
  · rw [if_neg hcond] at h1
    push Not at hcond
    obtain ⟨hc1, hc2⟩ := hcond
    set j := (t / 2 ^ (multiplicity 2 d) + 1) * 2 ^ (multiplicity 2 d)
    have hsurj : Function.Surjective (homogEval g j) := h1.2.2.2
    have hdim : n ≤ (j + 2).choose 2 := by
      have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin 3) F j) :=
        (homogeneousSubmodule_finite_and_finrank F (by norm_num : 1 ≤ 3) j).1
      have hr := LinearMap.finrank_range_le (homogEval g j)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
          finrank_homogeneousSubmodule_eq F (by norm_num : 1 ≤ 3) j] at hr
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Module.finrank_self, mul_one] at hr
      exact hr
    have hj_le : j ≤ 10 * (t + 1) / 9 :=
      even_q_case3_j_le hh hq hn hq_ge htd hc1 hc2 hdim
    exact ⟨j, hj_le, hsurj⟩

/-- Arithmetic sharpness witness `(n, q, t, j) = (13, 64, 8, 10)` (`j / (t + 1) = 10 / 9`)
and boundary `(n, q, t, j) = (5, 4, 0, 2)` (`j = 2(t + 1)`). -/
theorem thm2_arithmetic_sharpness_13_64 :
    let n := 13; let q := 64; let d := n - 3; let t := q - 1 - (n - 2).choose 2
    let r := multiplicity 2 d; let j := (t / 2 ^ r + 1) * 2 ^ r
    d = 10 ∧ t = 8 ∧ 2 ∣ d.choose (t + 1) ∧ ¬ 2 ∣ (d - 1).choose t ∧
    j = 10 ∧ 9 * j = 10 * (t + 1) ∧ n ≤ (j + 2).choose 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hr : multiplicity 2 10 = 1 := by
    rw [show (10 : ℕ) = 2 ^ 1 * 5 by norm_num,
        Nat.multiplicity_mul (by norm_num) (by norm_num),
        Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by norm_num)]
  dsimp only
  rw [show 13 - 3 = 10 by norm_num, hr]
  decide

theorem thm2_arithmetic_boundary_5_4 :
    let n := 5; let q := 4; let d := n - 3; let t := q - 1 - (n - 2).choose 2
    let r := multiplicity 2 d; let j := (t / 2 ^ r + 1) * 2 ^ r
    d = 2 ∧ t = 0 ∧ 2 ∣ d.choose (t + 1) ∧ ¬ 2 ∣ (d - 1).choose t ∧
    j = 2 ∧ j = 2 * (t + 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hr : multiplicity 2 2 = 1 := by simpa using Nat.multiplicity_prime_pow (p := 2) 1
  dsimp only
  rw [show 5 - 3 = 2 by norm_num, hr]
  decide

/-- Helper: algebraic identity for the Hilbert plane-curve bound when `e ≤ J`:
`C(J + 2, 2) - C(J - e + 2, 2) = e * J + e * (3 - e) / 2` over `ℚ`. -/
theorem hilbert_curve_formula (J e : ℕ) (he : e ≤ J) :
    (((J + 2).choose 2 - (J - e + 2).choose 2 : ℕ) : ℚ) =
      (e : ℚ) * J + (e : ℚ) * (3 - (e : ℚ)) / 2 := by
  have h1 : (J + 2).choose 2 * 2 = (J + 2) * (J + 1) := by
    rw [Nat.choose_two_right, show J + 2 - 1 = J + 1 by omega]
    exact Nat.div_mul_cancel (by
      rcases Nat.even_or_odd J with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(m + 1) * (J + 1), by rw [hm]; ring⟩
      · exact ⟨(J + 2) * (m + 1), by rw [hm]; ring⟩)
  have h2 : (J - e + 2).choose 2 * 2 = (J - e + 2) * (J - e + 1) := by
    rw [Nat.choose_two_right, show J - e + 2 - 1 = J - e + 1 by omega]
    exact Nat.div_mul_cancel (by
      rcases Nat.even_or_odd (J - e) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(m + 1) * (J - e + 1), by rw [hm]; ring⟩
      · exact ⟨(J - e + 2) * (m + 1), by rw [hm]; ring⟩)
  have hle : (J - e + 2).choose 2 ≤ (J + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h1q : ((J + 2).choose 2 : ℚ) = ((J : ℚ) + 2) * ((J : ℚ) + 1) / 2 := by
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast at this; linarith
  have h2q : ((J - e + 2).choose 2 : ℚ) = ((J : ℚ) - e + 2) * ((J : ℚ) - e + 1) / 2 := by
    have := congrArg (Nat.cast (R := ℚ)) h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub he] at this
    push_cast at this; linarith
  rw [Nat.cast_sub hle, h1q, h2q]
  ring

/-- **Theorem 2(3) (Cardinality, `√(8n+1)` field-size, and plane-curve bounds):**
With `J := t + 1` (`c = 1`) for odd `q` (`n ≥ 5`) and `J := 10 * (t + 1) / 9` (`c = 10/9`) for
even `q` (`n ≥ 6`), every `[n, 3]_q` `MDS(3)` code satisfies:
1. `n ≤ (J + 2).choose 2`.
2. `(q : ℝ) ≥ ((n - 2).choose 2 : ℝ) + (Real.sqrt (8 * n + 1) - 3) / (2 * c)`.
3. For any nonzero homogeneous plane curve `f` of degree `e ≥ 1` vanishing on `M`,
   `M.card ≤ (J + 2).choose 2 - (J + 2 - e).choose 2`. -/
theorem thm2_dim3_bounds {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (g : Fin n → Fin 3 → F) (hmds3 : IsMds3 g)
    (hn : if Odd (Fintype.card F) then 5 ≤ n else 6 ≤ n) :
    let q := Fintype.card F
    let t := q - 1 - (n - 2).choose 2
    let J := if Odd q then t + 1 else 10 * (t + 1) / 9
    let c : ℝ := if Odd q then 1 else 10 / 9
    n ≤ (J + 2).choose 2 ∧
    ((n - 2).choose 2 : ℝ) + (Real.sqrt (8 * n + 1) - 3) / (2 * c) ≤ (q : ℝ) ∧
    ∀ (e : ℕ) (f : MvPolynomial (Fin 3) F), 1 ≤ e →
      f ∈ MvPolynomial.homogeneousSubmodule (Fin 3) F e → f ≠ 0 →
      ∀ M : Finset (Fin n), (∀ i ∈ M, MvPolynomial.eval (g i) f = 0) →
        M.card ≤ (J + 2).choose 2 - (J + 2 - e).choose 2 := by
  have hmds := mds3_implies_mds g hmds3
  have hn5 : 5 ≤ n := by split_ifs at hn <;> omega
  have hq_ge : 1 + (n - 2).choose 2 ≤ Fintype.card F :=
    mds3_field_size_ge_binom_add_one g hmds3 (le_refl 3) (by omega)
  set q := Fintype.card F
  set t := q - 1 - (n - 2).choose 2
  set d := n - 3
  set J := if Odd q then t + 1 else 10 * (t + 1) / 9
  set c : ℝ := if Odd q then 1 else 10 / 9
  have hJ_ge_t1 : t + 1 ≤ J := by dsimp only [J]; split_ifs <;> omega
  have hJ_le_ct1 : (J : ℝ) ≤ c * ((t + 1 : ℕ) : ℝ) := by
    dsimp only [J, c]
    split_ifs
    · push_cast; linarith
    · have h : (9 * (10 * (t + 1) / 9) : ℕ) ≤ 10 * (t + 1) := Nat.mul_div_le _ _
      have hr : (9 : ℝ) * ((10 * (t + 1) / 9 : ℕ) : ℝ) ≤ 10 * ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      linarith
  have hc_pos : (0 : ℝ) < c := by dsimp only [c]; split_ifs <;> norm_num
  have hcol_ne : ∀ i : Fin n, g i ≠ 0 := fun i h0 => by
    have hli := isMds_linearIndependent_of_le g hmds (by omega) (show ({i} : Finset (Fin n)).card ≤ 3 by simp)
    have hz := Fintype.linearIndependent_iff.mp hli (fun _ => 1) (by simp [h0]) ⟨i, by simp⟩
    exact one_ne_zero hz
  have hbound_pair : n ≤ (J + 2).choose 2 ∧
      ∀ (e : ℕ) (f : MvPolynomial (Fin 3) F), 1 ≤ e →
        f ∈ MvPolynomial.homogeneousSubmodule (Fin 3) F e → f ≠ 0 →
        ∀ M : Finset (Fin n), (∀ i ∈ M, MvPolynomial.eval (g i) f = 0) →
          M.card ≤ (J + 2).choose 2 - (J + 2 - e).choose 2 := by
    by_cases htd : t < d
    · have hsurj_J : Function.Surjective (homogEval g J) := by
        by_cases hodd : Odd q
        · have hj_eq : J = t + 1 := by simp [J, hodd]
          rw [hj_eq]
          exact thm2_odd_interp hodd g hmds3 hn5 htd
        · have heven : Even q := Nat.not_odd_iff_even.mp hodd
          have hn6 : 6 ≤ n := by simpa [hodd] using hn
          have hj_eq : J = 10 * (t + 1) / 9 := by simp [J, hodd]
          obtain ⟨j, hjJ, hsurj_j⟩ := thm2_even_interp heven g hmds3 hn6 htd
          exact homogEval_surjective_of_le g hcol_ne (by omega : j ≤ J) hsurj_j
      have hdim : n ≤ (J + 2).choose 2 := by
        have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin 3) F J) :=
          (homogeneousSubmodule_finite_and_finrank F (by norm_num : 1 ≤ 3) J).1
        have h := LinearMap.finrank_range_le (homogEval g J)
        rw [LinearMap.range_eq_top.mpr hsurj_J, finrank_top, Module.finrank_pi_fintype,
            finrank_homogeneousSubmodule_eq F (by norm_num : 1 ≤ 3) J] at h
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Module.finrank_self, mul_one] at h
        exact h
      refine ⟨hdim, fun e f _ hf_hom hf_ne M hvan => ?_⟩
      have hb := hypersurface_card_bound g (by norm_num : 1 ≤ 3) J e hsurj_J f hf_hom hf_ne M hvan
      by_cases heJ : e ≤ J
      · rwa [ite_eq_left heJ, show J - e + 3 - 1 = J + 2 - e by omega] at hb
      · rw [ite_eq_right heJ, Nat.sub_zero] at hb
        rw [Nat.choose_eq_zero_of_lt (by omega : J + 2 - e < 2), Nat.sub_zero]
        exact hb
    · -- `t ≥ d`: direct binomial bounds!
      have hJ_ge_n2 : n - 2 ≤ J := by omega
      have hdim : n ≤ (J + 2).choose 2 := by
        calc n ≤ n.choose 2 := by
              rw [Nat.choose_two_right]
              exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (Nat.mul_le_mul_left n (by omega))
          _ ≤ (J + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
      refine ⟨hdim, fun e f he hf_hom hf_ne M hvan => ?_⟩
      by_cases he1 : e = 1
      · subst he1
        have hM_le2 : M.card ≤ 2 := by
          by_contra hgt
          obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq (show 3 ≤ M.card by omega)
          have htop := isMds_colSpan_eq_top g hmds hScard
          have hf1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_hom
          have hmon : ∀ d ∈ f.support, ∃ r0 : Fin 3, d = Finsupp.single r0 1 := fun d hd => by
            have hdeg : ∑ r : Fin 3, d r = 1 := by
              have := hf1 (MvPolynomial.mem_support_iff.mp hd)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
              simpa using this
            have hex : ∃ r0 : Fin 3, d r0 ≠ 0 := by
              by_contra ha; push Not at ha; simp [ha] at hdeg
            obtain ⟨r0, hr0⟩ := hex
            refine ⟨r0, Finsupp.ext fun r => ?_⟩
            by_cases h : r = r0
            · subst h
              have hle := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              simp; omega
            · have hpair : d r + d r0 ≤ ∑ x : Fin 3, d x := by
                calc d r + d r0 = ∑ x ∈ ({r, r0} : Finset (Fin 3)), d x :=
                      (Finset.sum_pair h).symm
                  _ ≤ ∑ x : Fin 3, d x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              simp [h]; omega
          have hps : ∀ (r0 : Fin 3) (w : Fin 3 → F),
              ∏ x : Fin 3, w x ^ (Finsupp.single r0 1) x = w r0 := fun r0 w => by
            rw [Finset.prod_eq_single r0]
            · simp
            · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
            · intro h; exact absurd (Finset.mem_univ r0) h
          let L : (Fin 3 → F) →ₗ[F] F :=
            { toFun := fun v => MvPolynomial.eval v f
              map_add' := fun u v => by
                rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq',
                    ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun d hd => ?_
                obtain ⟨r0, rfl⟩ := hmon d hd
                simp only [Pi.add_apply, hps]; ring
              map_smul' := fun a v => by
                simp only [RingHom.id_apply, smul_eq_mul, MvPolynomial.eval_eq', Finset.mul_sum]
                refine Finset.sum_congr rfl fun d hd => ?_
                obtain ⟨r0, rfl⟩ := hmon d hd
                simp only [Pi.smul_apply, smul_eq_mul, hps]; ring }
          have hker : colSpan g S ≤ LinearMap.ker L := by
            rw [colSpan, Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            exact hvan i (hSM hi)
          rw [htop, top_le_iff] at hker
          apply hf_ne
          ext d; rw [AddMonoidAlgebra.coeff_zero]
          by_cases hd : d ∈ f.support
          · obtain ⟨r0, rfl⟩ := hmon d hd
            have h0 : MvPolynomial.eval (Pi.single r0 1 : Fin 3 → F) f = 0 := by
              have hmem : (Pi.single r0 1 : Fin 3 → F) ∈ LinearMap.ker L := by rw [hker]; trivial
              exact hmem
            rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single r0 1)] at h0
            · rw [hps, Pi.single_eq_same, mul_one] at h0; exact h0
            · intro d' hd' hne
              obtain ⟨r1, rfl⟩ := hmon d' hd'
              have hr : r1 ≠ r0 := fun h => hne (by subst h; rfl)
              rw [hps, Pi.single_eq_of_ne hr, mul_zero]
            · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
          · exact MvPolynomial.notMem_support_iff.mp hd
        have hdiff : (J + 2).choose 2 - (J + 1).choose 2 = J + 1 := by
          have h := Nat.choose_succ_succ (J + 1) 1
          simp only [Nat.succ_eq_add_one, Nat.choose_one_right] at h
          rw [show J + 1 + 1 = J + 2 by omega, show (1 : ℕ) + 1 = 2 by norm_num] at h
          omega
        rw [show J + 2 - 1 = J + 1 by omega, hdiff]
        omega
      · have he2 : 2 ≤ e := by omega
        have hM_le_n : M.card ≤ n := (Finset.card_le_univ M).trans (by simp)
        by_cases heJ : e ≤ J
        · have hle : (J + 2 - e).choose 2 ≤ J.choose 2 := Nat.choose_le_choose 2 (by omega)
          have hdiff : (J + 2).choose 2 - J.choose 2 = 2 * J + 1 := by
            have h1 := Nat.choose_succ_succ (J + 1) 1
            have h2 := Nat.choose_succ_succ J 1
            simp only [Nat.succ_eq_add_one, Nat.choose_one_right] at h1 h2
            rw [show J + 1 + 1 = J + 2 by omega, show (1 : ℕ) + 1 = 2 by norm_num] at h1
            rw [show (1 : ℕ) + 1 = 2 by norm_num] at h2
            omega
          omega
        · rw [Nat.choose_eq_zero_of_lt (by omega : J + 2 - e < 2), Nat.sub_zero]
          exact hM_le_n.trans hdim
  refine ⟨hbound_pair.1, ?_, hbound_pair.2⟩
  -- Solve `(J + 2)(J + 1) ≥ 2n` for `J ≥ (√(8n + 1) - 3) / 2`!
  have hmul : 2 * n ≤ (J + 2) * (J + 1) := by
    have hch := Nat.choose_two_right (J + 2)
    rw [show J + 2 - 1 = J + 1 by omega] at hch
    have hdvd : 2 ∣ (J + 2) * (J + 1) := by
      rcases Nat.even_or_odd J with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(m + 1) * (J + 1), by rw [hm]; ring⟩
      · exact ⟨(J + 2) * (m + 1), by rw [hm]; ring⟩
    have := Nat.mul_le_mul_left 2 hbound_pair.1
    rw [hch, Nat.mul_div_cancel' hdvd] at this
    exact this
  have hsq : (8 * (n : ℝ) + 1) ≤ (2 * (J : ℝ) + 3) ^ 2 := by
    have hreal : (2 * n : ℝ) ≤ ((J + 2) * (J + 1) : ℝ) := by exact_mod_cast hmul
    nlinarith
  have hsqrt : Real.sqrt (8 * (n : ℝ) + 1) ≤ 2 * (J : ℝ) + 3 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  have hJ_ge : (Real.sqrt (8 * (n : ℝ) + 1) - 3) / 2 ≤ (J : ℝ) := by linarith
  have hqt : (q : ℝ) = ((n - 2).choose 2 : ℝ) + ((t + 1 : ℕ) : ℝ) := by
    have : q = (n - 2).choose 2 + (t + 1) := by omega
    exact_mod_cast this
  rw [hqt]
  have hdiv : (Real.sqrt (8 * (n : ℝ) + 1) - 3) / (2 * c) ≤ ((t + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (Real.sqrt (8 * (n : ℝ) + 1) - 3) ≤ 2 * (J : ℝ) := by linarith
    have h2 : 2 * (J : ℝ) ≤ 2 * c * ((t + 1 : ℕ) : ℝ) := by linarith
    linarith
  linarith

/-- Concrete dimension-3 exclusions from Theorem 2:
no `[6, 3]_7`, `[7, 3]_{11}`, `[8, 3]_{16}`, `[8, 3]_{17}`, or `[9, 3]_{23}` `MDS(3)` code exists. -/
theorem thm2_no_6_3_7 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 7) (g : Fin 6 → Fin 3 → F) : ¬ IsMds3 g := fun hg => by
  have hodd : Odd 7 := ⟨3, by norm_num⟩
  have h := (thm2_dim3_bounds g hg (by rw [hq, if_pos hodd]; norm_num)).1
  simp only [hq, if_pos hodd] at h
  exact absurd h (by decide)

theorem thm2_no_7_3_11 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 11) (g : Fin 7 → Fin 3 → F) : ¬ IsMds3 g := fun hg => by
  have hodd : Odd 11 := ⟨5, by norm_num⟩
  have h := (thm2_dim3_bounds g hg (by rw [hq, if_pos hodd]; norm_num)).1
  simp only [hq, if_pos hodd] at h
  exact absurd h (by decide)

theorem thm2_no_8_3_16 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 16) (g : Fin 8 → Fin 3 → F) : ¬ IsMds3 g := fun hg => by
  have hnotodd : ¬ Odd 16 := by decide
  have h := (thm2_dim3_bounds g hg (by rw [hq, if_neg hnotodd]; norm_num)).1
  simp only [hq, if_neg hnotodd] at h
  exact absurd h (by decide)

theorem thm2_no_8_3_17 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 17) (g : Fin 8 → Fin 3 → F) : ¬ IsMds3 g := fun hg => by
  have hodd : Odd 17 := ⟨8, by norm_num⟩
  have h := (thm2_dim3_bounds g hg (by rw [hq, if_pos hodd]; norm_num)).1
  simp only [hq, if_pos hodd] at h
  exact absurd h (by decide)

theorem thm2_no_9_3_23 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 23) (g : Fin 9 → Fin 3 → F) : ¬ IsMds3 g := fun hg => by
  have hodd : Odd 23 := ⟨11, by norm_num⟩
  have h := (thm2_dim3_bounds g hg (by rw [hq, if_pos hodd]; norm_num)).1
  simp only [hq, if_pos hodd] at h
  exact absurd h (by decide)

end Theorem2

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
