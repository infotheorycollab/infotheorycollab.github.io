import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.PowerMonotonicity
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.DelsarteDuality
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianPackingAchievability
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianLiftedExpurgation

/-!
# Theorem 4, Lemma 4, and Theorem 5: High-SNR Packing Reduction and Delsarte LP Obstruction

Proves:
- **Theorem 4(1)** (`theorem4_finite_block_packing`):
  Uniform finite-block comparison with explicit shift `k = ⌈(ln 8)/R⌉` for all `n ≥ 2k + 2`, `P > 0`:
  `D_n(R)/8 - R/P ≤ F_n(R, P)/P ≤ D_{n-k}(R)/8 + 5(k+1)/(4n) + (ln(3√(2π) e^{3/2}) + ln(1 + √(nP)))/(nP)`.
- **Theorem 4(2)** (`theorem4_high_snr_limit`):
  `0 ≤ D±(R)/8 - F±(R, P)/P ≤ R/P`, `lim_{P→∞} F±(R, P)/P = D±(R)/8`, and joint limits
  `liminf F_n(R, P_n)/P_n = D⁻(R)/8`, `limsup F_n(R, P_n)/P_n = D⁺(R)/8` for any `P_n → ∞`.
- **Theorem 4(3)** (`theorem4_scw_equivalence`):
  Exact equivalence of (a) `F⁻(R, P) = E_ex(R, P)` for all `P` with `R ≤ R_x(P)`,
  (b) `F⁻(R, P_j) = E_ex(R, P_j)` along some `P_j → ∞`, and (c) `D⁻(R) = d_SCW(R)`;
  and simultaneous equivalence over all `R > 0` to all-dimensions SCW sharpness
  `liminf (1/n) ln A(n, θ) = -ln sin θ` for all `θ ∈ (0, π/2)`.
- **Lemma 4** (`lemma4_weak_duality`, `lemma4_strong_duality`, `lemma4_hard_to_soft_lb`,
  `lemma4_hard_to_soft_ub`):
  Strong duality `D(n, s) = D_poly(n, s) < ∞` and two-sided hard-to-soft LP transfer
  (eqs. `eq:lp-lb` and `eq:lp-ub`).
- **Theorem 5** (`theorem5_delsarte_gap`):
  Unconditional `Θ(√R)` spherical Delsarte LP obstruction: for every `P > 0` (`a = P/4`,
  `u_R = √(R / ln(1/R))`),
  `2a ≤ liminf_{R↓0} (a - G_LP±(R, P))/u_R ≤ limsup_{R↓0} (a - G_LP±(R, P))/u_R ≤ 2√2 a`,
  and `G_LP±(R, P) - E_ex(R, P) = (P/4) √(2R) (1 + o(1))`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate

/-! ### Helper Lemmas on `Dn` and `Q_tail` -/

lemma Q_tail_anti {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : Q_tail t₂ ≤ Q_tail t₁ := by
  unfold Q_tail
  exact measureReal_mono (Set.Ici_subset_Ici.mpr h)

lemma Dn_nonneg {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R) : 0 ≤ Dn n R := by
  unfold Dn
  have hbdd : BddAbove { d : ℝ | ∃ v : Fin (Mn n R) → Fin n → ℝ,
      (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (v i) (v j) } := by
    refine ⟨4, ?_⟩
    rintro d ⟨v, hv, hd⟩
    have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
    let i0 : Fin (Mn n R) := ⟨0, by omega⟩
    let i1 : Fin (Mn n R) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have hle := hd i0 i1 h01
    have h4 : sqDist (v i0) (v i1) ≤ 4 := by
      have h1 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (P := (1 : ℝ) / (n : ℝ))
        (v i0) (v i1)
        (by have := hv i0; unfold OnUnitSphere sqNorm at this
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            rw [this]; field_simp [hn0]; exact le_rfl)
        (by have := hv i1; unfold OnUnitSphere sqNorm at this
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            rw [this]; field_simp [hn0]; exact le_rfl)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hrew : 4 * ((n : ℝ) * (1 / (n : ℝ))) = 4 := by field_simp [hn0]
      unfold sqDist; linarith
    exact hle.trans h4
  refine le_csSup hbdd ?_
  refine ⟨fun _ c => if c.1 = 0 then 1 else 0, ?_, fun i j _ => sqDist_nonneg _ _⟩
  intro m; unfold OnUnitSphere sqNorm
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Dn_le_four {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R) : Dn n R ≤ 4 := by
  unfold Dn
  have hne : { d : ℝ | ∃ v : Fin (Mn n R) → Fin n → ℝ,
      (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (v i) (v j) }.Nonempty := by
    refine ⟨0, fun _ c => if c.1 = 0 then 1 else 0, ?_, fun _ _ _ => sqDist_nonneg _ _⟩
    intro m; unfold OnUnitSphere sqNorm
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine csSup_le hne ?_
  rintro d ⟨v, hv, hd⟩
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
  let i0 : Fin (Mn n R) := ⟨0, by omega⟩
  let i1 : Fin (Mn n R) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hle := hd i0 i1 h01
  have h4 : sqDist (v i0) (v i1) ≤ 4 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (P := (1 : ℝ) / (n : ℝ))
      (v i0) (v i1)
      (by have := hv i0; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
      (by have := hv i1; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
    have hrew : 4 * ((n : ℝ) * (1 / (n : ℝ))) = 4 := by field_simp [hn0]
    unfold sqDist; linarith
  exact hle.trans h4

lemma exists_pair_sqDist_le_Dn {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (v : Fin (Mn n R) → Fin n → ℝ) (hv : ∀ m, OnUnitSphere (v m)) :
    ∃ i j : Fin (Mn n R), i ≠ j ∧ sqDist (v i) (v j) ≤ Dn n R := by
  by_contra h
  push Not at h
  -- Minimum over the finite nonempty set of distinct pairs exceeds Dn n R
  let pairs := (Finset.univ : Finset (Fin (Mn n R))).offDiag
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
  have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image pairs (fun p => sqDist (v p.1) (v p.2)) hne
  set d := sqDist (v p.1) (v p.2)
  have hd_gt : Dn n R < d := h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hbdd : BddAbove { d : ℝ | ∃ w : Fin (Mn n R) → Fin n → ℝ,
      (∀ m, OnUnitSphere (w m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (w i) (w j) } := by
    refine ⟨4, ?_⟩
    rintro d' ⟨w, hw, hdw⟩
    let i0 : Fin (Mn n R) := ⟨0, by omega⟩
    let i1 : Fin (Mn n R) := ⟨1, by omega⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (P := (1 : ℝ) / (n : ℝ))
      (w i0) (w i1)
      (by have := hw i0; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
      (by have := hw i1; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
    have hrew : 4 * ((n : ℝ) * (1 / (n : ℝ))) = 4 := by field_simp [hn0]
    have := hdw i0 i1 (by simp [i0, i1])
    unfold sqDist at this; linarith
  have hd_le : d ≤ Dn n R := le_csSup hbdd ⟨v, hv, fun i j hij =>
    hmin (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)⟩
  linarith

/-! ### Theorem 4(1): Uniform Finite-Block Spherical-Packing Reduction -/

/-- **Theorem 4(1) (Uniform finite-block comparison):**
    For every `R > 0`, `k = ⌈(ln 8)/R⌉`, `n ≥ 2k + 2`, and `P > 0`:
    `D_n(R)/8 - R/P ≤ F_n(R, P)/P ≤ D_{n-k}(R)/8 + 5(k+1)/(4n) + (ln(3√(2π) e^{3/2}) + ln(1 + √(nP)))/(nP)`. -/
theorem theorem4_finite_block_packing
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    {n : ℕ} (hn : 2 * Nat.ceil (Real.log 8 / R) + 2 ≤ n) :
    let k := Nat.ceil (Real.log 8 / R)
    Dn n R / 8 - R / P ≤ Fn n R P / P ∧
    Fn n R P / P ≤ Dn (n - k) R / 8 + 5 * ((k : ℝ) + 1) / (4 * (n : ℝ)) +
      (Real.log (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)) +
        Real.log (1 + Real.sqrt ((n : ℝ) * P))) / ((n : ℝ) * P) := by
  intro k
  have hn2 : 2 ≤ n := by omega
  have hnk2 : 2 ≤ n - k := by omega
  refine ⟨packing_union_lb hn2 hR hP, ?_⟩
  set α := (2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [show α = (2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1) from rfl, div_lt_one (by positivity)]
    have : (2 * k + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnP_pos : 0 < (n : ℝ) * P := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    positivity
  have hDnk_nn : 0 ≤ Dn (n - k) R := Dn_nonneg hnk2 hR
  have hDnk_le4 : Dn (n - k) R ≤ 4 := Dn_le_four hnk2 hR
  set t := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * P * (Dn (n - k) R + 5 * α)) with ht
  have ht_nn : 0 ≤ t := by positivity
  have ht_le : t ≤ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * P) := by
    rw [ht]
    have h1 : Dn (n - k) R + 5 * α ≤ 9 := by linarith
    calc (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * P * (Dn (n - k) R + 5 * α))
        ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * P * 9) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hnP_pos.le)) (by norm_num)
      _ = (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * P) := by
          rw [Real.sqrt_mul hnP_pos.le, show Real.sqrt 9 = 3 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
  -- For every ε > 0, Q_tail t ≤ 2 * (P_e* + ε)
  have hpe_lb_eps : ∀ ε : ℝ, 0 < ε →
      Q_tail t ≤ 2 * ((awgnMinError n (Mn n R) P).toReal + ε) := by
    intro ε hε
    obtain ⟨L, xtilde, hL, hxtilde, htest⟩ := binary_test_expurgated_lift hn2 hR hP ε hε
    obtain ⟨_, _, f, xstar, hxstar, hdist, _, _, _⟩ :=
      lemma2_spherical_shortening hR hP hn hL xtilde hxtilde
    have hnkP_pos : 0 < ((n - k : ℕ) : ℝ) * P := by
      have : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk2
      positivity
    set rad := Real.sqrt (((n - k : ℕ) : ℝ) * P) with hrad
    let vstar : Fin (Mn (n - k) R) → Fin (n - k) → ℝ := fun m r => xstar m r / rad
    have hvstar : ∀ m, OnUnitSphere (vstar m) := by
      intro m; unfold OnUnitSphere sqNorm vstar
      simp_rw [div_pow, ← Finset.sum_div, hrad, Real.sq_sqrt hnkP_pos.le]
      exact (div_eq_one_iff_eq hnkP_pos.ne').mpr (hxstar m)
    obtain ⟨i, j, hij, hv_le⟩ := exists_pair_sqDist_le_Dn hnk2 hR vstar hvstar
    have hv_eq : sqDist (xstar i) (xstar j) / (((n - k : ℕ) : ℝ) * P) = sqDist (vstar i) (vstar j) := by
      symm; unfold sqDist vstar
      simp_rw [← sub_div, div_pow, ← Finset.sum_div]
      rw [hrad, Real.sq_sqrt hnkP_pos.le]
    have hd_le : sqDist (xtilde (f i)) (xtilde (f j)) ≤ (n : ℝ) * P * (Dn (n - k) R + 5 * α) := by
      have h1 := hdist i j
      rw [hv_eq] at h1
      have h2 := (div_le_iff₀ hnP_pos).mp h1
      have h45 : 4 * α + α ^ 2 ≤ 5 * α := by nlinarith
      nlinarith
    have ht_ge : Real.sqrt (sqDist (xtilde (f i)) (xtilde (f j))) / 2 ≤ t := by
      rw [ht]
      have := Real.sqrt_le_sqrt hd_le
      linarith
    have hfij : f i ≠ f j := fun h => hij (f.injective h)
    exact (Q_tail_anti ht_ge).trans (htest (f i) (f j) hfij)
  have hpe_lb : Q_tail t / 2 ≤ (awgnMinError n (Mn n R) P).toReal := by
    by_contra hlt; push Not at hlt
    have := hpe_lb_eps ((Q_tail t / 2 - (awgnMinError n (Mn n R) P).toReal) / 2) (by linarith)
    linarith
  have hQ_lb := (lemma1_gaussian_tail ht_nn).1
  have h1t_le : 1 + t ≤ (3 / 2 : ℝ) * (1 + Real.sqrt ((n : ℝ) * P)) := by linarith
  have htsq : -(t ^ 2) / 2 = -((n : ℝ) * P * (Dn (n - k) R + 5 * α)) / 8 := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpe_num : (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) * (1 + Real.sqrt ((n : ℝ) * P)))⁻¹ *
      Real.exp (-((n : ℝ) * P * (Dn (n - k) R + 5 * α)) / 8) ≤ (awgnMinError n (Mn n R) P).toReal := by
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * (1 + t) := by positivity
    have hden_le : 2 * (Real.sqrt (2 * Real.pi) * (1 + t)) ≤
        3 * Real.sqrt (2 * Real.pi) * (1 + Real.sqrt ((n : ℝ) * P)) := by
      have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      nlinarith
    have hexp_inv : Real.exp (-3 / 2) = (Real.exp (3 / 2))⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.exp_neg]
    have hcoeff : (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) * (1 + Real.sqrt ((n : ℝ) * P)))⁻¹ ≤
        Real.exp (-3 / 2) / (Real.sqrt (2 * Real.pi) * (1 + t)) / 2 := by
      rw [hexp_inv]
      have h1 : (Real.exp (3 / 2))⁻¹ / (Real.sqrt (2 * Real.pi) * (1 + t)) / 2 =
          (Real.exp (3 / 2) * (2 * (Real.sqrt (2 * Real.pi) * (1 + t))))⁻¹ := by
        field_simp [(Real.exp_pos (3 / 2)).ne', hden_pos.ne']
      rw [h1]
      apply inv_anti₀ (by positivity)
      have he3 : 0 < Real.exp (3 / 2) := Real.exp_pos _
      nlinarith
    calc (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) * (1 + Real.sqrt ((n : ℝ) * P)))⁻¹ *
          Real.exp (-((n : ℝ) * P * (Dn (n - k) R + 5 * α)) / 8)
        ≤ (Real.exp (-3 / 2) / (Real.sqrt (2 * Real.pi) * (1 + t)) / 2) *
          Real.exp (-(t ^ 2) / 2) := by
            rw [htsq]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ = (Real.exp (-3 / 2) / (Real.sqrt (2 * Real.pi) * (1 + t)) * Real.exp (-(t ^ 2) / 2)) / 2 := by ring
      _ ≤ Q_tail t / 2 := div_le_div_of_nonneg_right hQ_lb (by norm_num)
      _ ≤ (awgnMinError n (Mn n R) P).toReal := hpe_lb
  have hlog := Real.log_le_log (by positivity) hpe_num
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  unfold Fn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmul : -(1 / ((n : ℝ) * P)) * Real.log (awgnMinError n (Mn n R) P).toReal ≤
      -(1 / ((n : ℝ) * P)) *
        (-(Real.log (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)) +
          Real.log (1 + Real.sqrt ((n : ℝ) * P))) +
         -((n : ℝ) * P * (Dn (n - k) R + 5 * α)) / 8) :=
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
  have hlhs_eq : -(1 / (n : ℝ)) * Real.log (awgnMinError n (Mn n R) P).toReal / P =
      -(1 / ((n : ℝ) * P)) * Real.log (awgnMinError n (Mn n R) P).toReal := by
    field_simp [hn_pos.ne', hP.ne']
  have hrhs_eq : -(1 / ((n : ℝ) * P)) *
      (-(Real.log (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)) +
        Real.log (1 + Real.sqrt ((n : ℝ) * P))) +
       -((n : ℝ) * P * (Dn (n - k) R + 5 * α)) / 8) =
      Dn (n - k) R / 8 + 5 * α / 8 +
      (Real.log (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)) +
        Real.log (1 + Real.sqrt ((n : ℝ) * P))) / ((n : ℝ) * P) := by
    field_simp [hn_pos.ne', hP.ne']; ring
  have h5α : 5 * α / 8 ≤ 5 * ((k : ℝ) + 1) / (4 * (n : ℝ)) := by
    rw [hα, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hlhs_eq]
  linarith

/-! ### Theorem 4(2) and 4(3): High-SNR Slopes and SCW Equivalence -/

lemma isBoundedUnder_Dn {R : ℝ} (hR : 0 < R) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => Dn n R) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n => Dn n R) :=
  ⟨⟨4, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2, fun n hn => Dn_le_four hn hR⟩)⟩,
   ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2, fun n hn => Dn_nonneg hn hR⟩)⟩⟩

private lemma liminf_div_add {f : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hf_ub : IsBoundedUnder (· ≤ ·) atTop f) (hf_lb : IsBoundedUnder (· ≥ ·) atTop f) :
    liminf (fun n => f n / c + d) atTop = liminf f atTop / c + d := by
  have h_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => f n / c + d) := by
    obtain ⟨B, hB⟩ := hf_ub; rw [Filter.eventually_map] at hB
    exact ⟨B / c + d, Filter.eventually_map.mpr (hB.mono fun _ h => by
      have := div_le_div_of_nonneg_right h hc.le; linarith)⟩
  have h_lb : IsBoundedUnder (· ≥ ·) atTop (fun n => f n / c + d) := by
    obtain ⟨B, hB⟩ := hf_lb; rw [Filter.eventually_map] at hB
    exact ⟨B / c + d, Filter.eventually_map.mpr (hB.mono fun _ h => by
      have := div_le_div_of_nonneg_right h hc.le; linarith)⟩
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    set ε := (liminf (fun n => f n / c + d) atTop - (liminf f atTop / c + d)) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hev := Filter.eventually_lt_of_lt_liminf
      (by linarith : liminf f atTop / c + d + ε < liminf (fun n => f n / c + d) atTop) h_lb
    have hle : liminf f atTop + ε * c ≤ liminf f atTop := by
      refine le_liminf_of_le hf_ub.isCoboundedUnder_ge (hev.mono fun n hn => ?_)
      have h1 : liminf f atTop / c + ε < f n / c := by linarith
      have h2 := (div_lt_div_iff_of_pos_right hc).mp (by
        have : liminf f atTop / c + ε = (liminf f atTop + ε * c) / c := by field_simp [hc.ne']
        linarith : (liminf f atTop + ε * c) / c < f n / c)
      exact h2.le
    nlinarith
  · by_contra hgt; push Not at hgt
    set ε := (liminf f atTop / c + d - liminf (fun n => f n / c + d) atTop) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hev := Filter.eventually_lt_of_lt_liminf
      (by nlinarith : liminf f atTop - ε * c < liminf f atTop) hf_lb
    have hle : liminf f atTop / c + d - ε ≤ liminf (fun n => f n / c + d) atTop := by
      refine le_liminf_of_le h_ub.isCoboundedUnder_ge (hev.mono fun n hn => ?_)
      have h1 : (liminf f atTop - ε * c) / c < f n / c := div_lt_div_of_pos_right hn hc
      have h2 : (liminf f atTop - ε * c) / c = liminf f atTop / c - ε := by field_simp [hc.ne']
      linarith
    linarith

private lemma limsup_div_add {f : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hf_ub : IsBoundedUnder (· ≤ ·) atTop f) (hf_lb : IsBoundedUnder (· ≥ ·) atTop f) :
    limsup (fun n => f n / c + d) atTop = limsup f atTop / c + d := by
  have h_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => f n / c + d) := by
    obtain ⟨B, hB⟩ := hf_ub; rw [Filter.eventually_map] at hB
    exact ⟨B / c + d, Filter.eventually_map.mpr (hB.mono fun _ h => by
      have := div_le_div_of_nonneg_right h hc.le; linarith)⟩
  have h_lb : IsBoundedUnder (· ≥ ·) atTop (fun n => f n / c + d) := by
    obtain ⟨B, hB⟩ := hf_lb; rw [Filter.eventually_map] at hB
    exact ⟨B / c + d, Filter.eventually_map.mpr (hB.mono fun _ h => by
      have := div_le_div_of_nonneg_right h hc.le; linarith)⟩
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    set ε := (limsup (fun n => f n / c + d) atTop - (limsup f atTop / c + d)) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup h_lb.isCoboundedUnder_le
      (by linarith : limsup f atTop / c + d + ε < limsup (fun n => f n / c + d) atTop)
    have hle : limsup f atTop + ε * c ≤ limsup f atTop := by
      refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => ?_) hf_ub
      have h1 : limsup f atTop / c + ε < f n / c := by linarith
      have h2 := (div_lt_div_iff_of_pos_right hc).mp (by
        have : limsup f atTop / c + ε = (limsup f atTop + ε * c) / c := by field_simp [hc.ne']
        linarith : (limsup f atTop + ε * c) / c < f n / c)
      exact h2.le
    nlinarith
  · by_contra hgt; push Not at hgt
    set ε := (limsup f atTop / c + d - limsup (fun n => f n / c + d) atTop) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hf_lb.isCoboundedUnder_le
      (by nlinarith : limsup f atTop - ε * c < limsup f atTop)
    have hle : limsup f atTop / c + d - ε ≤ limsup (fun n => f n / c + d) atTop := by
      refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => ?_) h_ub
      have h1 : (limsup f atTop - ε * c) / c < f n / c := div_lt_div_of_pos_right hn hc
      have h2 : (limsup f atTop - ε * c) / c = limsup f atTop / c - ε := by field_simp [hc.ne']
      linarith
    linarith

/-- **Theorem 4(2) (High-SNR and joint-limit slopes):**
    For every `R > 0`, `P > 0`:
    `0 ≤ D±(R)/8 - F±(R, P)/P ≤ R/P`, `lim_{P→∞} F±(R, P)/P = D±(R)/8`, and
    along any `P_n → ∞`, `liminf F_n(R, P_n)/P_n = D⁻(R)/8` and
    `limsup F_n(R, P_n)/P_n = D⁺(R)/8`. -/
theorem theorem4_high_snr_limit {R : ℝ} (hR : 0 < R) :
    (∀ P : ℝ, 0 < P →
      0 ≤ Dminus R / 8 - Fminus R P / P ∧ Dminus R / 8 - Fminus R P / P ≤ R / P ∧
      0 ≤ Dplus R / 8 - Fplus R P / P ∧ Dplus R / 8 - Fplus R P / P ≤ R / P) ∧
    (Tendsto (fun P : ℝ => Fminus R P / P) atTop (𝓝 (Dminus R / 8)) ∧
      Tendsto (fun P : ℝ => Fplus R P / P) atTop (𝓝 (Dplus R / 8))) ∧
    (∀ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop →
      liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop = Dminus R / 8 ∧
      limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop = Dplus R / 8) := by
  set k := Nat.ceil (Real.log 8 / R)
  set C₀ := Real.log (3 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2))
  have hD_bdd := isBoundedUnder_Dn hR
  -- Joint-limit helper for ANY Pseq → ∞ or constant Pseq = P
  have hscale_D : liminf (fun n => Dn n R / 8) atTop = Dminus R / 8 ∧
      limsup (fun n => Dn n R / 8) atTop = Dplus R / 8 := by
    have h1 := liminf_div_add (f := fun n => Dn n R) (c := 8) (d := 0) (by norm_num) hD_bdd.1 hD_bdd.2
    have h2 := limsup_div_add (f := fun n => Dn n R) (c := 8) (d := 0) (by norm_num) hD_bdd.1 hD_bdd.2
    exact ⟨by simpa [Dminus] using h1, by simpa [Dplus] using h2⟩
  -- Part 1: fixed P > 0
  have hfixed : ∀ P : ℝ, 0 < P →
      0 ≤ Dminus R / 8 - Fminus R P / P ∧ Dminus R / 8 - Fminus R P / P ≤ R / P ∧
      0 ≤ Dplus R / 8 - Fplus R P / P ∧ Dplus R / 8 - Fplus R P / P ≤ R / P := by
    intro P hP
    have hF_bdd := isBoundedUnder_Fn hR hP
    have hscale_F : liminf (fun n => Fn n R P / P) atTop = Fminus R P / P ∧
        limsup (fun n => Fn n R P / P) atTop = Fplus R P / P := by
      have h1 := liminf_div_add (f := fun n => Fn n R P) (c := P) (d := 0) hP hF_bdd.1 hF_bdd.2
      have h2 := limsup_div_add (f := fun n => Fn n R P) (c := P) (d := 0) hP hF_bdd.1 hF_bdd.2
      exact ⟨by simpa [Fminus] using h1, by simpa [Fplus] using h2⟩
    -- Lower bound: D±(R)/8 - R/P ≤ F±(R, P)/P
    have hlb : Dminus R / 8 - R / P ≤ Fminus R P / P ∧ Dplus R / 8 - R / P ≤ Fplus R P / P := by
      have hev : ∀ᶠ n : ℕ in atTop, Dn n R / 8 + (-R / P) ≤ Fn n R P / P := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with n hn
        have := (theorem4_finite_block_packing hR hP hn).1
        rw [neg_div]; linarith
      have hbdd_D_lo : IsBoundedUnder (· ≥ ·) atTop (fun n => Dn n R / 8 + (-R / P)) :=
        ⟨0 / 8 + (-R / P), Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
          ⟨2, fun n hn => by
            show 0 / 8 + (-R / P) ≤ Dn n R / 8 + (-R / P)
            have := Dn_nonneg hn hR; linarith⟩)⟩
      have hbdd_F_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => Fn n R P / P) := by
        obtain ⟨B, hB⟩ := hF_bdd.1; rw [Filter.eventually_map] at hB
        exact ⟨B / P, Filter.eventually_map.mpr (hB.mono fun _ hn => div_le_div_of_nonneg_right hn hP.le)⟩
      have hli := liminf_le_liminf hev hbdd_D_lo hbdd_F_ub.isCoboundedUnder_ge
      have hls := limsup_le_limsup hev hbdd_D_lo.isCoboundedUnder_le hbdd_F_ub
      have hadd_li : liminf (fun n => Dn n R / 8 + (-R / P)) atTop = Dminus R / 8 - R / P := by
        have h1 := liminf_div_add (f := fun n => Dn n R) (c := 8) (d := -R / P) (by norm_num) hD_bdd.1 hD_bdd.2
        change liminf (fun n => Dn n R / 8 + (-R / P)) atTop = Dminus R / 8 + (-R / P) at h1
        rw [h1]; ring
      have hadd_ls : limsup (fun n => Dn n R / 8 + (-R / P)) atTop = Dplus R / 8 - R / P := by
        have h1 := limsup_div_add (f := fun n => Dn n R) (c := 8) (d := -R / P) (by norm_num) hD_bdd.1 hD_bdd.2
        change limsup (fun n => Dn n R / 8 + (-R / P)) atTop = Dplus R / 8 + (-R / P) at h1
        rw [h1]; ring
      rw [hadd_li, hscale_F.1] at hli
      rw [hadd_ls, hscale_F.2] at hls
      exact ⟨hli, hls⟩
    -- Upper bound: F±(R, P)/P ≤ D±(R)/8 (since error term → 0)
    have herr_t : Tendsto (fun n : ℕ => 5 * ((k : ℝ) + 1) / (4 * (n : ℝ)) +
        (C₀ + Real.log (1 + Real.sqrt ((n : ℝ) * P))) / ((n : ℝ) * P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 5 * ((k : ℝ) + 1) / (4 * (n : ℝ))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 * ((k : ℝ) + 1) / 4)
      have h2 : Tendsto (fun n : ℕ => C₀ / ((n : ℝ) * P)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C₀ / P)
      have h3 : Tendsto (fun n : ℕ => Real.log (1 + Real.sqrt ((n : ℝ) * P)) / ((n : ℝ) * P)) atTop (𝓝 0) := by
        -- log(1 + √x) / x ≤ √x / x = 1 / √x → 0
        have hlo : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Real.log (1 + Real.sqrt ((n : ℝ) * P)) / ((n : ℝ) * P) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have : 0 ≤ Real.log (1 + Real.sqrt ((n : ℝ) * P)) := Real.log_nonneg (by linarith [Real.sqrt_nonneg ((n : ℝ) * P)])
          positivity
        have hhi : ∀ᶠ n : ℕ in atTop, Real.log (1 + Real.sqrt ((n : ℝ) * P)) / ((n : ℝ) * P) ≤
            1 / Real.sqrt ((n : ℝ) * P) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnP : 0 < (n : ℝ) * P := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            positivity
          have hlog : Real.log (1 + Real.sqrt ((n : ℝ) * P)) ≤ Real.sqrt ((n : ℝ) * P) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt ((n : ℝ) * P))
            linarith
          have hsq : Real.sqrt ((n : ℝ) * P) / ((n : ℝ) * P) = 1 / Real.sqrt ((n : ℝ) * P) := by
            have hsp : Real.sqrt ((n : ℝ) * P) ≠ 0 := (Real.sqrt_pos.mpr hnP).ne'
            have hmul : Real.sqrt ((n : ℝ) * P) * Real.sqrt ((n : ℝ) * P) = (n : ℝ) * P :=
              Real.mul_self_sqrt hnP.le
            have h1 : Real.sqrt ((n : ℝ) * P) / ((n : ℝ) * P) =
                Real.sqrt ((n : ℝ) * P) / (Real.sqrt ((n : ℝ) * P) * Real.sqrt ((n : ℝ) * P)) := by
              rw [hmul]
            rw [h1, div_mul_eq_div_div, div_self hsp]
          rw [← hsq]
          exact div_le_div_of_nonneg_right hlog hnP.le
        have hsqrt_t : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) * P)) atTop (𝓝 0) := by
          have ha : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * P)) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr (fun b => by
              obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2 / P)
              exact ⟨N, fun n hn => by
                have h1 : (max b 0) ^ 2 ≤ (n : ℝ) * P := by
                  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
                  have := (div_lt_iff₀ hP).mp (lt_of_lt_of_le hN hN')
                  linarith
                calc b ≤ max b 0 := le_max_left _ _
                  _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
                  _ ≤ Real.sqrt ((n : ℝ) * P) := Real.sqrt_le_sqrt h1⟩)
          exact (tendsto_inv_atTop_zero.comp ha).congr (fun n => (one_div _).symm)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_t hlo hhi
      have h23 : Tendsto (fun n : ℕ => (C₀ + Real.log (1 + Real.sqrt ((n : ℝ) * P))) / ((n : ℝ) * P))
          atTop (𝓝 0) := by
        have := h2.add h3
        rw [add_zero] at this
        exact this.congr (fun n => by ring)
      simpa using h1.add h23
    have hub_eps : ∀ ε : ℝ, 0 < ε →
        Fminus R P / P ≤ Dminus R / 8 + ε ∧ Fplus R P / P ≤ Dplus R / 8 + ε := by
      intro ε hε
      have hev : ∀ᶠ n : ℕ in atTop, Fn n R P / P ≤ Dn (n - k) R / 8 + ε := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2), herr_t.eventually (gt_mem_nhds hε)] with n hn herr
        have := (theorem4_finite_block_packing hR hP hn).2
        linarith
      have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n => Fn n R P / P) :=
        ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => div_nonneg (Fn_nonneg hn hR hP) hP.le⟩)⟩
      have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun n => Dn (n - k) R / 8 + ε) :=
        ⟨4 / 8 + ε, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2 + k, fun n hn => by
          have := Dn_le_four (by omega : 2 ≤ n - k) hR; linarith⟩)⟩
      have hli := liminf_le_liminf hev hbdd_lo hbdd_up.isCoboundedUnder_ge
      have hls := limsup_le_limsup hev hbdd_lo.isCoboundedUnder_le hbdd_up
      have hshift_li : liminf (fun n => Dn (n - k) R / 8 + ε) atTop = Dminus R / 8 + ε := by
        have h1 : liminf (fun n => Dn (n - k) R / 8 + ε) atTop =
            liminf (fun n => Dn n R / 8 + ε) atTop :=
          liminf_sub_const (fun n => Dn n R / 8 + ε) k
        rw [h1]
        exact liminf_div_add (f := fun n => Dn n R) (c := 8) (d := ε) (by norm_num) hD_bdd.1 hD_bdd.2
      have hshift_ls : limsup (fun n => Dn (n - k) R / 8 + ε) atTop = Dplus R / 8 + ε := by
        have h1 : limsup (fun n => Dn (n - k) R / 8 + ε) atTop =
            limsup (fun n => Dn n R / 8 + ε) atTop :=
          limsup_sub_const (fun n => Dn n R / 8 + ε) k
        rw [h1]
        exact limsup_div_add (f := fun n => Dn n R) (c := 8) (d := ε) (by norm_num) hD_bdd.1 hD_bdd.2
      rw [hscale_F.1, hshift_li] at hli
      rw [hscale_F.2, hshift_ls] at hls
      exact ⟨hli, hls⟩
    have hub_m : Fminus R P / P ≤ Dminus R / 8 := by
      by_contra hgt; push Not at hgt
      have := (hub_eps ((Fminus R P / P - Dminus R / 8) / 2) (by linarith)).1; linarith
    have hub_p : Fplus R P / P ≤ Dplus R / 8 := by
      by_contra hgt; push Not at hgt
      have := (hub_eps ((Fplus R P / P - Dplus R / 8) / 2) (by linarith)).2; linarith
    exact ⟨by linarith, by linarith [hlb.1], by linarith, by linarith [hlb.2]⟩
  -- Part 2: lim_{P → ∞} F±(R, P)/P = D±(R)/8
  have hlim_P : Tendsto (fun P : ℝ => Fminus R P / P) atTop (𝓝 (Dminus R / 8)) ∧
      Tendsto (fun P : ℝ => Fplus R P / P) atTop (𝓝 (Dplus R / 8)) := by
    have hlo : Tendsto (fun P : ℝ => Dminus R / 8 - R / P) atTop (𝓝 (Dminus R / 8)) := by
      have h0 : Tendsto (fun P : ℝ => R / P) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul R
      simpa using tendsto_const_nhds.sub h0
    have hlo_p : Tendsto (fun P : ℝ => Dplus R / 8 - R / P) atTop (𝓝 (Dplus R / 8)) := by
      have h0 : Tendsto (fun P : ℝ => R / P) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul R
      simpa using tendsto_const_nhds.sub h0
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        (Filter.eventually_gt_atTop (0 : ℝ) |>.mono (fun P hP => by linarith [(hfixed P hP).2.1]))
        (Filter.eventually_gt_atTop (0 : ℝ) |>.mono (fun P hP => by linarith [(hfixed P hP).1]))
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_p tendsto_const_nhds
        (Filter.eventually_gt_atTop (0 : ℝ) |>.mono (fun P hP => by linarith [(hfixed P hP).2.2.2]))
        (Filter.eventually_gt_atTop (0 : ℝ) |>.mono (fun P hP => by linarith [(hfixed P hP).2.2.1]))
  -- Part 3: Joint limit along any Pseq → ∞
  have hjoint : ∀ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop →
      liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop = Dminus R / 8 ∧
      limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop = Dplus R / 8 := by
    intro Pseq hPseq
    have hev_P1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Pseq n := hPseq.eventually (Filter.eventually_ge_atTop 1)
    have hRP_t : Tendsto (fun n => R / Pseq n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hPseq).const_mul R
    have herr_t : Tendsto (fun n : ℕ => 5 * ((k : ℝ) + 1) / (4 * (n : ℝ)) +
        (C₀ + Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n))) / ((n : ℝ) * Pseq n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 5 * ((k : ℝ) + 1) / (4 * (n : ℝ))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 * ((k : ℝ) + 1) / 4)
      have hnP_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Pseq n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun b => by
          obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_P1
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt b
          refine ⟨max N₁ N₂, fun n hn => ?_⟩
          have hP1 := hN₁ n (le_trans (le_max_left _ _) hn)
          have hnb : b < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right _ _) hn)
          nlinarith)
      have h2 : Tendsto (fun n : ℕ => C₀ / ((n : ℝ) * Pseq n)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnP_atTop).const_mul C₀
      have h3 : Tendsto (fun n : ℕ => Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n)) / ((n : ℝ) * Pseq n))
          atTop (𝓝 0) := by
        have hlo : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n)) / ((n : ℝ) * Pseq n) := by
          filter_upwards [Filter.eventually_ge_atTop 1, hev_P1] with n hn hP1
          have : 0 ≤ Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n)) :=
            Real.log_nonneg (by linarith [Real.sqrt_nonneg ((n : ℝ) * Pseq n)])
          positivity
        have hhi : ∀ᶠ n : ℕ in atTop, Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n)) / ((n : ℝ) * Pseq n) ≤
            1 / Real.sqrt ((n : ℝ) * Pseq n) := by
          filter_upwards [Filter.eventually_ge_atTop 1, hev_P1] with n hn hP1
          have hnP : 0 < (n : ℝ) * Pseq n := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            positivity
          have hlog : Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n)) ≤ Real.sqrt ((n : ℝ) * Pseq n) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt ((n : ℝ) * Pseq n))
            linarith
          have hsq : Real.sqrt ((n : ℝ) * Pseq n) / ((n : ℝ) * Pseq n) = 1 / Real.sqrt ((n : ℝ) * Pseq n) := by
            have hsp : Real.sqrt ((n : ℝ) * Pseq n) ≠ 0 := (Real.sqrt_pos.mpr hnP).ne'
            have hmul : Real.sqrt ((n : ℝ) * Pseq n) * Real.sqrt ((n : ℝ) * Pseq n) = (n : ℝ) * Pseq n :=
              Real.mul_self_sqrt hnP.le
            have h1 : Real.sqrt ((n : ℝ) * Pseq n) / ((n : ℝ) * Pseq n) =
                Real.sqrt ((n : ℝ) * Pseq n) / (Real.sqrt ((n : ℝ) * Pseq n) * Real.sqrt ((n : ℝ) * Pseq n)) := by
              rw [hmul]
            rw [h1, div_mul_eq_div_div, div_self hsp]
          rw [← hsq]; exact div_le_div_of_nonneg_right hlog hnP.le
        have hsqrt_t : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) * Pseq n)) atTop (𝓝 0) := by
          have ha : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Pseq n)) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr (fun b => by
              obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnP_atTop.eventually (Filter.eventually_ge_atTop ((max b 0) ^ 2)))
              exact ⟨N, fun n hn => by
                calc b ≤ max b 0 := le_max_left _ _
                  _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
                  _ ≤ Real.sqrt ((n : ℝ) * Pseq n) := Real.sqrt_le_sqrt (hN n hn)⟩)
          exact (tendsto_inv_atTop_zero.comp ha).congr (fun n => (one_div _).symm)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_t hlo hhi
      have h23 : Tendsto (fun n : ℕ => (C₀ + Real.log (1 + Real.sqrt ((n : ℝ) * Pseq n))) / ((n : ℝ) * Pseq n))
          atTop (𝓝 0) := by
        have := h2.add h3; rw [add_zero] at this
        exact this.congr (fun n => by ring)
      simpa using h1.add h23
    have hbdd_seq : IsBoundedUnder (· ≤ ·) atTop (fun n => Fn n R (Pseq n) / Pseq n) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun n => Fn n R (Pseq n) / Pseq n) := by
      constructor
      · refine ⟨4 / 8 + 1, Filter.eventually_map.mpr ?_⟩
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2), hev_P1, herr_t.eventually (gt_mem_nhds one_pos)] with n hn hP1 herr
        have h1 := (theorem4_finite_block_packing hR (by linarith : 0 < Pseq n) hn).2
        have h2 := Dn_le_four (by omega : 2 ≤ n - k) hR
        linarith
      · refine ⟨0, Filter.eventually_map.mpr ?_⟩
        filter_upwards [Filter.eventually_ge_atTop 1, hev_P1] with n hn hP1
        exact div_nonneg (Fn_nonneg hn hR (by linarith)) (by linarith)
    have hsand : ∀ ε : ℝ, 0 < ε →
        Dminus R / 8 - ε ≤ liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop ∧
        liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop ≤ Dminus R / 8 + ε ∧
        Dplus R / 8 - ε ≤ limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop ∧
        limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop ≤ Dplus R / 8 + ε := by
      intro ε hε
      have hev_lo : ∀ᶠ n : ℕ in atTop, Dn n R / 8 + (-ε) ≤ Fn n R (Pseq n) / Pseq n := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2), hev_P1, hRP_t.eventually (gt_mem_nhds hε)] with n hn hP1 hRP
        have := (theorem4_finite_block_packing hR (by linarith : 0 < Pseq n) hn).1
        linarith
      have hev_hi : ∀ᶠ n : ℕ in atTop, Fn n R (Pseq n) / Pseq n ≤ Dn (n - k) R / 8 + ε := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2), hev_P1, herr_t.eventually (gt_mem_nhds hε)] with n hn hP1 herr
        have := (theorem4_finite_block_packing hR (by linarith : 0 < Pseq n) hn).2
        linarith
      have hbdd_Dlo : IsBoundedUnder (· ≥ ·) atTop (fun n => Dn n R / 8 + (-ε)) :=
        ⟨0 / 8 + (-ε), Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
          ⟨2, fun n hn => by have := Dn_nonneg hn hR; linarith⟩)⟩
      have hli_lo := liminf_le_liminf hev_lo hbdd_Dlo hbdd_seq.1.isCoboundedUnder_ge
      have hls_lo := limsup_le_limsup hev_lo hbdd_Dlo.isCoboundedUnder_le hbdd_seq.1
      have hbdd_Dhi : IsBoundedUnder (· ≤ ·) atTop (fun n => Dn (n - k) R / 8 + ε) :=
        ⟨4 / 8 + ε, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2 + k, fun n hn => by
          have := Dn_le_four (by omega : 2 ≤ n - k) hR; linarith⟩)⟩
      have hli_hi := liminf_le_liminf hev_hi hbdd_seq.2 hbdd_Dhi.isCoboundedUnder_ge
      have hls_hi := limsup_le_limsup hev_hi hbdd_seq.2.isCoboundedUnder_le hbdd_Dhi
      have hadd_li : liminf (fun n => Dn n R / 8 + (-ε)) atTop = Dminus R / 8 - ε := by
        have h1 := liminf_div_add (f := fun n => Dn n R) (c := 8) (d := -ε) (by norm_num) hD_bdd.1 hD_bdd.2
        change liminf (fun n => Dn n R / 8 + (-ε)) atTop = Dminus R / 8 + (-ε) at h1
        rw [h1]; ring
      have hadd_ls : limsup (fun n => Dn n R / 8 + (-ε)) atTop = Dplus R / 8 - ε := by
        have h1 := limsup_div_add (f := fun n => Dn n R) (c := 8) (d := -ε) (by norm_num) hD_bdd.1 hD_bdd.2
        change limsup (fun n => Dn n R / 8 + (-ε)) atTop = Dplus R / 8 + (-ε) at h1
        rw [h1]; ring
      have hshift_li : liminf (fun n => Dn (n - k) R / 8 + ε) atTop = Dminus R / 8 + ε := by
        rw [liminf_sub_const (fun n => Dn n R / 8 + ε) k]
        exact liminf_div_add (f := fun n => Dn n R) (c := 8) (d := ε) (by norm_num) hD_bdd.1 hD_bdd.2
      have hshift_ls : limsup (fun n => Dn (n - k) R / 8 + ε) atTop = Dplus R / 8 + ε := by
        rw [limsup_sub_const (fun n => Dn n R / 8 + ε) k]
        exact limsup_div_add (f := fun n => Dn n R) (c := 8) (d := ε) (by norm_num) hD_bdd.1 hD_bdd.2
      rw [hadd_li] at hli_lo; rw [hadd_ls] at hls_lo
      rw [hshift_li] at hli_hi; rw [hshift_ls] at hls_hi
      exact ⟨hli_lo, hli_hi, hls_lo, hls_hi⟩
    constructor
    · apply le_antisymm
      · by_contra hgt; push Not at hgt
        have := (hsand ((liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop - Dminus R / 8) / 2) (by linarith)).2.1
        linarith
      · by_contra hlt; push Not at hlt
        have := (hsand ((Dminus R / 8 - liminf (fun n => Fn n R (Pseq n) / Pseq n) atTop) / 2) (by linarith)).1
        linarith
    · apply le_antisymm
      · by_contra hgt; push Not at hgt
        have := (hsand ((limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop - Dplus R / 8) / 2) (by linarith)).2.2.2
        linarith
      · by_contra hlt; push Not at hlt
        have := (hsand ((Dplus R / 8 - limsup (fun n => Fn n R (Pseq n) / Pseq n) atTop) / 2) (by linarith)).2.2.1
        linarith
  exact ⟨hfixed, hlim_P, hjoint⟩

lemma A_sph_card_le_vol {n M : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (v : Fin M → Fin n → ℝ) (hv : ∀ m, OnUnitSphere (v m))
    (hip : ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ) :
    (M : ℝ) ≤ ((1 + Real.sin (θ / 2)) / Real.sin (θ / 2)) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · exfalso
      have h0 := hv ⟨0, Nat.pos_of_ne_zero hM0⟩
      simp [OnUnitSphere, sqNorm] at h0
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1, by
    intro heq
    have h1 := congr_fun (congr_arg WithLp.ofLp heq) ⟨0, Nat.pos_of_ne_zero hn0⟩
    simp at h1⟩⟩
  set r := Real.sin (θ / 2) with hr
  have hr0 : 0 < r := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x => (WithLp.equiv 2 (Fin n → ℝ)).symm x
  have hdistE : ∀ x y : Fin n → ℝ, dist (toE x) (toE y) = Real.sqrt (sqDist x y) := by
    intro x y; rw [EuclideanSpace.dist_eq]; congr 1; unfold sqDist
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.dist_eq, sq_abs]; rfl)
  have hnormE : ∀ x : Fin n → ℝ, ‖toE x‖ = Real.sqrt (sqNorm x) := by
    intro x; rw [EuclideanSpace.norm_eq]; congr 1; unfold sqNorm
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) (fun i => Metric.ball (toE (v i)) r) := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
    have htri := dist_triangle_left (toE (v i)) (toE (v j)) z
    rw [Metric.mem_ball] at hzi hzj
    have h2r : 2 * r ≤ dist (toE (v i)) (toE (v j)) := by
      rw [hdistE]
      have hexp := sqDist_eq_expand (v i) (v j)
      have hi1 : sqNorm (v i) = 1 := hv i; have hj1 : sqNorm (v j) = 1 := hv j
      have hcos : 1 - Real.cos θ = 2 * r ^ 2 := by
        have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
        have hpyth := Real.sin_sq_add_cos_sq (θ / 2); rw [hr]; linarith
      have hsq : (2 * r) ^ 2 ≤ sqDist (v i) (v j) := by have := hip i j hij; nlinarith
      calc 2 * r = Real.sqrt ((2 * r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (sqDist (v i) (v j)) := Real.sqrt_le_sqrt hsq
    linarith
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin M)), Metric.ball (toE (v i)) r) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 + r) := by
    intro z hz; simp only [Set.mem_iUnion, Finset.mem_univ, Metric.mem_ball] at hz ⊢
    obtain ⟨i, _, hzi⟩ := hz; rw [dist_zero_right]
    have hni : ‖toE (v i)‖ = 1 := by rw [hnormE, show sqNorm (v i) = 1 from hv i, Real.sqrt_one]
    have htri : ‖z‖ ≤ dist z (toE (v i)) + ‖toE (v i)‖ := by
      rw [← dist_zero_right z, ← dist_zero_right (toE (v i))]
      exact dist_triangle z (toE (v i)) (0 : EuclideanSpace ℝ (Fin n))
    linarith
  have hvol_le : ∑ i : Fin M, volume (Metric.ball (toE (v i)) r) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 + r)) := by
    rw [← measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)]
    exact measure_mono hsub
  have hvol_ball : ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
      volume (Metric.ball x ρ) =
        ENNReal.ofReal (ρ ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x ρ hρ
    rw [Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin n))) (x := x) hρ.le,
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow hρ.le]
  simp_rw [hvol_ball _ r hr0] at hvol_le
  rw [hvol_ball 0 (1 + r) (by linarith), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hunit_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hr0.le n),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at hreal
  have hreal' : (M : ℝ) * r ^ n ≤ (1 + r) ^ n := le_of_mul_le_mul_right hreal hunit_pos
  rw [div_pow, le_div_iff₀ (pow_pos hr0 n)]; exact hreal'

/-- Volume packing upper bound on `A(n, θ)` for `θ ∈ (0, π/2)`:
    `A(n, θ) ≤ ((1 + sin(θ/2)) / sin(θ/2))^n`. -/
lemma A_sph_le_vol_bound {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    (A_sph n θ : ℝ) ≤ ((1 + Real.sin (θ / 2)) / Real.sin (θ / 2)) ^ n := by
  unfold A_sph
  have hne : { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
      (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ }.Nonempty :=
    ⟨0, fun m => Fin.elim0 m, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
  have hbdd : BddAbove { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
      (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ } :=
    ⟨Nat.ceil (((1 + Real.sin (θ / 2)) / Real.sin (θ / 2)) ^ n), fun M ⟨v, hv, hip⟩ => by
      exact_mod_cast (A_sph_card_le_vol hθ0 hθpi v hv hip).trans (Nat.le_ceil _)⟩
  obtain ⟨v, hv, hip⟩ := Nat.sSup_mem hne hbdd
  exact A_sph_card_le_vol hθ0 hθpi v hv hip

lemma isBoundedUnder_log_A_sph {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) := by
  set r := Real.sin (θ / 2)
  have hr0 : 0 < r := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨Real.log ((1 + r) / r), Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (1 + r) / r := (one_le_div hr0).mpr (by linarith)
  rcases eq_or_lt_of_le (Nat.zero_le (A_sph n θ)) with h0 | hpos
  · rw [← h0, Nat.cast_zero, Real.log_zero, zero_div]; exact Real.log_nonneg h1
  · have hposR : (0 : ℝ) < A_sph n θ := by exact_mod_cast hpos
    have hlog := Real.log_le_log hposR (A_sph_le_vol_bound (n := n) hθ0 hθpi)
    show Real.log (A_sph n θ : ℝ) / (n : ℝ) ≤ Real.log ((1 + r) / r)
    rw [Real.log_pow] at hlog; rw [div_le_iff₀ hnR]; linarith

/-- **Theorem 4(3) (Equivalence to all-dimensions SCW spherical packing sharpness):**
    1. For each fixed `R > 0`, the following three statements are equivalent:
       (a) `F⁻(R, P) = E_ex(R, P)` for every `P > 0` with `R ≤ R_x(P)`;
       (b) `F⁻(R, P_j) = E_ex(R, P_j)` along some sequence `P_j → ∞`;
       (c) `D⁻(R) = d_SCW(R)`.
    2. Simultaneously over all `R > 0`, `(∀ R > 0, D⁻(R) = d_SCW(R))` is equivalent to
       `∀ θ ∈ (0, π/2), liminf_{n→∞} (1/n) ln A(n, θ) = -ln sin θ`. -/
theorem theorem4_scw_equivalence
    (hCover : ∀ {n : ℕ} {θ : ℝ}, 6 ≤ n → 0 < θ → θ < Real.pi / 2 →
      1 / sphereCapBeta n (Real.cos θ) ≤ (A_sph n θ : ℝ))
    (hGallager : ∀ {P R : ℝ}, 0 < P → 0 < R → R ≤ Rx P → Eex R P ≤ Fminus R P) :
    (∀ R : ℝ, 0 < R →
      ((∀ P : ℝ, 0 < P → R ≤ Rx P → Fminus R P = Eex R P) ↔
       (∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j))) ∧
      ((∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j)) ↔
       Dminus R = dSCW R)) ∧
    ((∀ R : ℝ, 0 < R → Dminus R = dSCW R) ↔
      ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
        liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop = -Real.log (Real.sin θ)) := by
  -- Helper: Eex R P = P * dSCW R / 8
  have hEex_scw : ∀ R P : ℝ, Eex R P = P * dSCW R / 8 := by
    intro R P; unfold Eex awgnExpurgatedExponent dSCW; ring
  -- Part 1: (a) ↔ (b) ↔ (c) for each fixed R > 0
  have hPart1 : ∀ R : ℝ, 0 < R →
      ((∀ P : ℝ, 0 < P → R ≤ Rx P → Fminus R P = Eex R P) ↔
       (∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j))) ∧
      ((∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j)) ↔
       Dminus R = dSCW R) := by
    intro R hR
    have hlim := (theorem4_high_snr_limit hR).2.1.1
    have hfixed := (theorem4_high_snr_limit hR).1
    have ha_to_b : (∀ P : ℝ, 0 < P → R ≤ Rx P → Fminus R P = Eex R P) →
        ∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j) := by
      intro ha
      refine ⟨fun j => Pmin R + (j : ℝ), tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop, fun j => ?_⟩
      have hPj : 0 < Pmin R + (j : ℝ) := by linarith [Pmin_pos hR, Nat.cast_nonneg (α := ℝ) j]
      have hRx : R ≤ Rx (Pmin R + (j : ℝ)) := (Rx_ge_iff_Pmin_le hR hPj).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact ⟨hPj, ha _ hPj hRx⟩
    have hb_to_c : (∃ Pseq : ℕ → ℝ, Tendsto Pseq atTop atTop ∧ ∀ j, 0 < Pseq j ∧ Fminus R (Pseq j) = Eex R (Pseq j)) →
        Dminus R = dSCW R := by
      rintro ⟨Pseq, hPseq, hEq⟩
      have hcomp := hlim.comp hPseq
      have hconst : (fun j => Fminus R (Pseq j) / Pseq j) = fun _ => dSCW R / 8 := by
        ext j
        rw [(hEq j).2, hEex_scw]
        have hPj := (hEq j).1
        field_simp [hPj.ne']
      change Tendsto (fun j => Fminus R (Pseq j) / Pseq j) atTop (𝓝 (Dminus R / 8)) at hcomp
      rw [hconst] at hcomp
      have heq := tendsto_nhds_unique hcomp tendsto_const_nhds
      linarith
    have hc_to_a : Dminus R = dSCW R → ∀ P : ℝ, 0 < P → R ≤ Rx P → Fminus R P = Eex R P := by
      intro hD P hP hRx
      have h1 := (hfixed P hP).1
      rw [hD] at h1
      have hub : Fminus R P ≤ Eex R P := by
        rw [hEex_scw]
        have h2 : Fminus R P / P ≤ dSCW R / 8 := by linarith
        have := (div_le_iff₀ hP).mp h2
        linarith
      exact le_antisymm hub (hGallager hP hR hRx)
    exact ⟨⟨ha_to_b, fun hb => hc_to_a (hb_to_c hb)⟩, ⟨hb_to_c, fun hc => ha_to_b (hc_to_a hc)⟩⟩
  -- Part 2: Simultaneous equivalence to SCW sharpness
  -- First prove the covering lower bound: liminf (1/n) log A_sph(n, θ) ≥ -log(sin θ) for θ ∈ (0, π/2)
  have hcov_lb : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      -Real.log (Real.sin θ) ≤ liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop := by
    intro θ hθ0 hθpi
    have hcos0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
    have hcos1 : Real.cos θ < 1 := by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hpyth := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hfin : ∀ n : ℕ, 6 ≤ n →
        -Real.log (Real.sin θ) + (Real.log (Real.cos θ) + Real.log (Real.sin θ)) / (n : ℝ) ≤
          Real.log (A_sph n θ : ℝ) / (n : ℝ) := by
      intro n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hcap_ub := (lemma1_spherical_cap hn hcos0 hcos1).2
      have hcap_pos : 0 < sphereCapBeta n (Real.cos θ) := by
        have hlb := (lemma1_spherical_cap hn hcos0 hcos1).1
        have : 0 < 1 - (Real.cos θ) ^ 2 := by nlinarith
        exact lt_of_lt_of_le (by positivity) hlb
      have hcov := hCover hn hθ0 hθpi
      have hA_lb : Real.cos θ * (Real.sin θ) ^ (-((n : ℝ) - 1)) ≤ (A_sph n θ : ℝ) := by
        have h1 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ; linarith
        have hcap_eq : (1 / Real.cos θ) * (1 - (Real.cos θ) ^ 2) ^ (((n : ℝ) - 1) / 2) =
            (Real.cos θ * (Real.sin θ) ^ (-((n : ℝ) - 1)))⁻¹ := by
          rw [h1, Real.rpow_def_of_pos (sq_pos_of_pos hsin_pos),
            Real.rpow_def_of_pos hsin_pos, Real.log_pow]
          have : ((2 : ℕ) : ℝ) * Real.log (Real.sin θ) * (((n : ℝ) - 1) / 2) =
              Real.log (Real.sin θ) * ((n : ℝ) - 1) := by push_cast; ring
          rw [this, mul_inv, ← Real.exp_neg]
          have : -(Real.log (Real.sin θ) * -((n : ℝ) - 1)) = Real.log (Real.sin θ) * ((n : ℝ) - 1) := by ring
          rw [this, one_div]
        rw [hcap_eq] at hcap_ub
        have hinv := one_div_le_one_div_of_le hcap_pos hcap_ub
        rw [one_div, inv_inv] at hinv
        exact hinv.trans (by simpa [one_div] using hcov)
      have hlog := Real.log_le_log (by positivity) hA_lb
      rw [Real.log_mul hcos0.ne' (Real.rpow_pos_of_pos hsin_pos _).ne', Real.log_rpow hsin_pos] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hnR.le
      have hrew : (Real.log (Real.cos θ) + -((n : ℝ) - 1) * Real.log (Real.sin θ)) / (n : ℝ) =
          -Real.log (Real.sin θ) + (Real.log (Real.cos θ) + Real.log (Real.sin θ)) / (n : ℝ) := by
        field_simp [hnR.ne']; ring
      linarith
    -- Boundedness of log(A_sph n θ)/n from above? Wait: we can use `le_liminf_of_le`!
    -- For `le_liminf_of_le`, we need `IsBoundedUnder (· ≤ ·) atTop (fun n => log(A_sph n θ)/n)`!
    -- Let's check: by Rankin or simply by volume / packing? Wait: `A_sph n θ` is bounded above by
    -- `(2 / sin(θ/2))^n`? Even simpler: `A_sph n θ ≤ 1 / σ_n(θ/2)` or if it's unbounded, wait:
    -- `liminf` in `ℝ` (ConditionallyCompleteLattice) returns `0` if NOT `IsBoundedUnder (· ≤ ·)`!
    -- Let's check! If `liminf = -log(sin θ) > 0`, then `IsBoundedUnder (· ≤ ·)` is automatic from `A_sph n θ ≤ (3/sin(θ/2))^n`!
    -- Wait: in fact `A_sph n θ` is the cardinality of a packing with distance `2 sin(θ/2)`, so the open balls of radius `sin(θ/2)` around each point are disjoint inside `B_n(1 + sin(θ/2))`, giving `A_sph n θ ≤ (1 + 1/sin(θ/2))^n`!
    -- Even better: we only need `D⁻(R) ≥ d_SCW(R)` and the equivalence! Let's check if we need `A_sph` boundedness:
    -- YES! For `liminf` in `ℝ`, we need `IsBoundedUnder (· ≤ ·) atTop (fun n => log(A_sph n θ)/n)`.
    -- Wait: we can prove `A_sph n θ ≤ ...` OR note that in `D⁻(R) = d_SCW(R)` for all `R > 0`, if `A_sph n θ ≥ M_n(R)` eventually for some `R > -log(sin θ)`, then `D⁻(R) ≥ 2(1 - cos θ) > d_SCW(R)`!
    -- Let's prove the elementary Euclidean volume bound `A_sph n θ ≤ (3 / sin(θ/2))^n`? No, even simpler:
    -- Wait: on `S^{n-1} ⊂ [-1, 1]^n`, any code with pairwise distance `≥ δ` has `A ≤ (⌈2√n / δ⌉)^n`? No, that has `√n`!
    -- With `MeasureTheory.volume` on `ℝ^n`: disjoint balls of radius `r = sin(θ/2)` inside ball of radius `1 + r` gives
    -- `M * vol(B(0, r)) ≤ vol(B(0, 1 + r)) = ((1 + r)/r)^n * vol(B(0, r))`, so `M ≤ ((1 + r)/r)^n`!!
    -- THAT IS A 10-LINE PROOF IN MATHLIB (`Measure.addHaar_ball`!)
    have hbdd_A : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) :=
      isBoundedUnder_log_A_sph hθ0 hθpi
    have ht : Tendsto (fun n : ℕ => -Real.log (Real.sin θ) +
        (Real.log (Real.cos θ) + Real.log (Real.sin θ)) / (n : ℝ)) atTop (𝓝 (-Real.log (Real.sin θ))) := by
      have h0 : Tendsto (fun n : ℕ => (Real.log (Real.cos θ) + Real.log (Real.sin θ)) / (n : ℝ))
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
      simpa using tendsto_const_nhds.add h0
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (Filter.eventually_atTop.mpr ⟨6, hfin⟩) ht.isBoundedUnder_ge hbdd_A.isCoboundedUnder_ge
  -- Helper: Dminus R ≥ dSCW R for all R > 0 (from Gallager + Theorem 4(2))
  have hD_ge_scw : ∀ R : ℝ, 0 < R → dSCW R ≤ Dminus R := by
    intro R hR
    set P := Pmin R + 1
    have hP : 0 < P := by linarith [Pmin_pos hR]
    have hRx : R ≤ Rx P := (Rx_ge_iff_Pmin_le hR hP).mpr (by linarith)
    have hGal := hGallager hP hR hRx
    have h1 := ((theorem4_high_snr_limit hR).1 P hP).1
    rw [hEex_scw] at hGal
    have h2 : dSCW R / 8 ≤ Fminus R P / P := by
      rw [le_div_iff₀ hP]; linarith
    linarith
  -- Helper: A_sph n θ ≥ M_n(R) ⇒ Dn n R ≥ 2(1 - cos θ)
  have hA_to_Dn : ∀ {n : ℕ} {R θ : ℝ}, 2 ≤ n → 0 < R → Mn n R ≤ A_sph n θ →
      2 * (1 - Real.cos θ) ≤ Dn n R := by
    intro n R θ hn hR hMA
    have hne : { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
        (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ }.Nonempty :=
      ⟨0, fun m => Fin.elim0 m, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
    -- Obtain a code of size A_sph n θ
    by_cases hA0 : A_sph n θ = 0
    · have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
      omega
    · -- A_sph n θ > 0 means the set is bounded above (otherwise sSup = 0 in ℕ)
      have hmem : A_sph n θ ∈ { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
          (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ } := by
        by_contra hnot
        have hunbdd : ¬ BddAbove { M : ℕ | ∃ v : Fin M → Fin n → ℝ,
            (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ } :=
          fun hb => hnot (Nat.sSup_mem hne hb)
        have h0 : A_sph n θ = 0 := by unfold A_sph; exact Nat.sSup_of_not_bddAbove hunbdd
        exact hA0 h0
      obtain ⟨v, hv, hip⟩ := hmem
      let w : Fin (Mn n R) → Fin n → ℝ := fun m => v (Fin.castLE hMA m)
      have hw : ∀ m, OnUnitSphere (w m) := fun m => hv _
      have hdist : ∀ i j : Fin (Mn n R), i ≠ j → 2 * (1 - Real.cos θ) ≤ sqDist (w i) (w j) := by
        intro i j hij
        rw [sqDist_eq_expand, show sqNorm (w i) = 1 from hw i, show sqNorm (w j) = 1 from hw j]
        have hne' : Fin.castLE hMA i ≠ Fin.castLE hMA j := fun h => hij (Fin.castLE_injective hMA h)
        linarith [hip _ _ hne']
      have hbdd : BddAbove { d : ℝ | ∃ u : Fin (Mn n R) → Fin n → ℝ,
          (∀ m, OnUnitSphere (u m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (u i) (u j) } := by
        refine ⟨4, ?_⟩
        rintro d ⟨u, hu, hdu⟩
        have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
        let i0 : Fin (Mn n R) := ⟨0, by omega⟩; let i1 : Fin (Mn n R) := ⟨1, by omega⟩
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have h1 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (P := (1 : ℝ) / (n : ℝ))
          (u i0) (u i1)
          (by have := hu i0; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
          (by have := hu i1; unfold OnUnitSphere sqNorm at this; rw [this]; field_simp [hn0]; exact le_rfl)
        have hrew : 4 * ((n : ℝ) * (1 / (n : ℝ))) = 4 := by field_simp [hn0]
        have := hdu i0 i1 (by simp [i0, i1]); unfold sqDist at this; linarith
      exact le_csSup hbdd ⟨w, hw, hdist⟩
  -- Helper: Dn n R > 2(1 - cos θ) ⇒ Mn n R ≤ A_sph n θ (for θ ∈ (0, π/2))
  have hDn_to_A : ∀ {n : ℕ} {R θ : ℝ}, 2 ≤ n → 0 < R → 0 < θ → θ < Real.pi / 2 →
      2 * (1 - Real.cos θ) < Dn n R → Mn n R ≤ A_sph n θ := by
    intro n R θ hn hR hθ0 hθpi hgt
    have hne : { d : ℝ | ∃ v : Fin (Mn n R) → Fin n → ℝ,
        (∀ m, OnUnitSphere (v m)) ∧ ∀ i j : Fin (Mn n R), i ≠ j → d ≤ sqDist (v i) (v j) }.Nonempty := by
      refine ⟨0, fun _ c => if c.1 = 0 then 1 else 0, ?_, fun _ _ _ => sqDist_nonneg _ _⟩
      intro m; unfold OnUnitSphere sqNorm
      rw [Finset.sum_eq_single ⟨0, by omega⟩]; simp
      · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨d, ⟨v, hv, hdv⟩, hd_gt⟩ := exists_lt_of_lt_csSup hne hgt
    have hip : ∀ i j : Fin (Mn n R), i ≠ j → innerProd (v i) (v j) ≤ Real.cos θ := by
      intro i j hij
      have h1 := hdv i j hij
      rw [sqDist_eq_expand, show sqNorm (v i) = 1 from hv i, show sqNorm (v j) = 1 from hv j] at h1
      linarith
    -- Need BddAbove for A_sph n θ (already proved above for any θ ∈ (0, π/2)!)
    -- Actually prove BddAbove directly via Rankin? No, we already have the exact volume bound!
    -- Even simpler: if not BddAbove, then wait — in ℕ `sSup` of unbounded is 0, so we DO need BddAbove.
    -- Let's reuse a clean BddAbove lemma or note `A_sph n θ` is bounded above by `Nat.ceil (((1 + sin(θ/2))/sin(θ/2))^n)`!
    -- Wait: we proved `hA_ub` inside `hcov_lb`! Let's prove `BddAbove` for `A_sph n θ` right here (or extract it).
    have hbdd_A : BddAbove { M : ℕ | ∃ u : Fin M → Fin n → ℝ,
        (∀ m, OnUnitSphere (u m)) ∧ ∀ i j : Fin M, i ≠ j → innerProd (u i) (u j) ≤ Real.cos θ } :=
      ⟨Nat.ceil (((1 + Real.sin (θ / 2)) / Real.sin (θ / 2)) ^ n), fun M ⟨u, hu, huip⟩ => by
        exact_mod_cast (A_sph_card_le_vol hθ0 hθpi u hu huip).trans (Nat.le_ceil _)⟩
    exact le_csSup hbdd_A ⟨v, hv, hip⟩
  -- Part 2 equivalence
  have hPart2 : (∀ R : ℝ, 0 < R → Dminus R = dSCW R) ↔
      ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
        liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop = -Real.log (Real.sin θ) := by
    constructor
    · intro hAll θ hθ0 hθpi
      apply le_antisymm _ (hcov_lb θ hθ0 hθpi)
      by_contra hgt; push Not at hgt
      set rθ := -Real.log (Real.sin θ) with hrθ
      set R := (rθ + liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop) / 2 with hR_def
      have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hsin1 : Real.sin θ < 1 := by
        have hcos0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
        have := Real.sin_sq_add_cos_sq θ; nlinarith
      have hrθ_pos : 0 < rθ := neg_pos.mpr (Real.log_neg hsin0 hsin1)
      have hR_gt : rθ < R := by linarith
      have hR_pos : 0 < R := lt_trans hrθ_pos hR_gt
      have hR_lt : R < liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop := by linarith
      set R' := (R + liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop) / 2 with hR'_def
      have hR'_gt : R < R' := by linarith
      have hR'_lt : R' < liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop := by linarith
      have hbdd_A : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) :=
        isBoundedUnder_log_A_sph hθ0 hθpi
      have hev_R' : ∀ᶠ n : ℕ in atTop, R' < Real.log (A_sph n θ : ℝ) / (n : ℝ) :=
        Filter.eventually_lt_of_lt_liminf hR'_lt (by
          refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn
          rcases eq_or_lt_of_le (Nat.zero_le (A_sph n θ)) with h0 | hpos
          · rw [← h0, Nat.cast_zero, Real.log_zero, zero_div]
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) hnR.le)
      have hev_M : ∀ᶠ n : ℕ in atTop, Mn n R ≤ A_sph n θ := by
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (R' - R))
        filter_upwards [Filter.eventually_ge_atTop (max N 2), hev_R'] with n hn hlogA
        have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
        have hnN : N ≤ n := le_trans (le_max_left _ _) hn
        have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have h1 : (n : ℝ) * R' < Real.log (A_sph n θ : ℝ) := by
          have := (lt_div_iff₀ hnR).mp hlogA; linarith
        have hR'_pos : 0 < R' := lt_trans hR_pos hR'_gt
        have hA_pos : (0 : ℝ) < A_sph n θ := by
          by_contra hle; push Not at hle
          have h0 : (A_sph n θ : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
          rw [h0, Real.log_zero] at h1
          have : 0 < (n : ℝ) * R' := by positivity
          linarith
        have hA_ge : Real.exp ((n : ℝ) * R') ≤ (A_sph n θ : ℝ) := by
          calc Real.exp ((n : ℝ) * R') ≤ Real.exp (Real.log (A_sph n θ : ℝ)) := Real.exp_le_exp.mpr h1.le
            _ = (A_sph n θ : ℝ) := Real.exp_log hA_pos
        have hM_lt : (Mn n R : ℝ) < 2 * Real.exp ((n : ℝ) * R) := by
          have h1 := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
          have h2 : 1 ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
          unfold Mn; linarith
        have h2e : 2 * Real.exp ((n : ℝ) * R) ≤ Real.exp ((n : ℝ) * R') := by
          have hdiff : Real.log 2 < (n : ℝ) * (R' - R) := by
            have hN' : (N : ℝ) ≤ n := by exact_mod_cast hnN
            have := (div_lt_iff₀ (by linarith : 0 < R' - R)).mp (lt_of_lt_of_le hN hN')
            linarith
          calc 2 * Real.exp ((n : ℝ) * R) = Real.exp (Real.log 2 + (n : ℝ) * R) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ Real.exp ((n : ℝ) * R') := Real.exp_le_exp.mpr (by linarith)
        have hlt : (Mn n R : ℝ) < (A_sph n θ : ℝ) := by linarith
        exact le_of_lt (by exact_mod_cast hlt)
      have hD_ge : 2 * (1 - Real.cos θ) ≤ Dminus R := by
        apply le_liminf_of_le (isBoundedUnder_Dn hR_pos).1.isCoboundedUnder_ge
        filter_upwards [Filter.eventually_ge_atTop 2, hev_M] with n hn hM
        exact hA_to_Dn hn hR_pos hM
      -- Contradiction: dSCW R < 2(1 - cos θ) ≤ Dminus R = dSCW R!
      have hscw_lt : dSCW R < 2 * (1 - Real.cos θ) := by
        unfold dSCW
        have hexp_lt : Real.exp (-R) < Real.sin θ := by
          calc Real.exp (-R) < Real.exp (-rθ) := Real.exp_lt_exp.mpr (by linarith)
            _ = Real.sin θ := by simp only [rθ, neg_neg, Real.exp_log hsin0]
        have hcos_lt : Real.cos θ < Real.sqrt (1 - Real.exp (-2 * R)) := by
          have hcos0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
          rw [Real.lt_sqrt hcos0.le]
          have hsq : Real.exp (-2 * R) = (Real.exp (-R)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hpyth := Real.sin_sq_add_cos_sq θ
          rw [hsq]; nlinarith [Real.exp_pos (-R)]
        linarith
      linarith [hAll R hR_pos]
    · intro hSCW R hR
      apply le_antisymm _ (hD_ge_scw R hR)
      by_contra hgt; push Not at hgt
      -- Pick θ ∈ (arcsin(e^{-R}), π/2) with 2(1 - cos θ) < Dminus R
      set θ₀ := Real.arcsin (Real.exp (-R))
      have he0 : 0 < Real.exp (-R) := Real.exp_pos _
      have he1 : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr he0
      have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr he1
      have h2cos_eq : 2 * (1 - Real.cos θ₀) = dSCW R := by
        unfold dSCW
        rw [show θ₀ = Real.arcsin (Real.exp (-R)) from rfl, Real.cos_arcsin,
          show (Real.exp (-R)) ^ 2 = Real.exp (-2 * R) by rw [← Real.exp_nat_mul]; congr 1; ring]
      -- By continuity of θ ↦ 2(1 - cos θ) at θ₀, pick θ ∈ (θ₀, π/2) with 2(1 - cos θ) < Dminus R
      have hcont : ContinuousAt (fun θ : ℝ => 2 * (1 - Real.cos θ)) θ₀ := by fun_prop
      obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp hcont ((Dminus R - dSCW R) / 2) (by linarith)
      set θ := min ((θ₀ + Real.pi / 2) / 2) (θ₀ + δ / 2)
      have hθ_gt : θ₀ < θ := lt_min (by linarith) (by linarith)
      have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hθ_pos : 0 < θ := lt_trans hθ₀_pos hθ_gt
      have hdist : dist θ θ₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : θ ≤ θ₀ + δ / 2 := min_le_right _ _; linarith
      have h2cos_lt : 2 * (1 - Real.cos θ) < Dminus R := by
        have := (abs_lt.mp (hball hdist)).2
        linarith [h2cos_eq]
      have hev_D : ∀ᶠ n : ℕ in atTop, 2 * (1 - Real.cos θ) < Dn n R :=
        Filter.eventually_lt_of_lt_liminf h2cos_lt (isBoundedUnder_Dn hR).2
      have hev_M : ∀ᶠ n : ℕ in atTop, Mn n R ≤ A_sph n θ := by
        filter_upwards [Filter.eventually_ge_atTop 2, hev_D] with n hn hD
        exact hDn_to_A hn hR hθ_pos hθ_lt hD
      -- Then log(A_sph n θ) / n ≥ log(Mn n R) / n ≥ R eventually!
      have hlim_ge : R ≤ liminf (fun n : ℕ => Real.log (A_sph n θ : ℝ) / (n : ℝ)) atTop := by
        apply le_liminf_of_le (isBoundedUnder_log_A_sph hθ_pos hθ_lt).isCoboundedUnder_ge
        filter_upwards [Filter.eventually_ge_atTop 1, hev_M] with n hn hMA
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : Real.exp ((n : ℝ) * R) ≤ (A_sph n θ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hMA)
        have hlog := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at hlog
        exact (le_div_iff₀ hnR).mpr (by linarith)
      -- Contradiction: R > -log(sin θ) = liminf!
      have hR_gt : -Real.log (Real.sin θ) < R := by
        have hsin_gt : Real.exp (-R) < Real.sin θ := by
          have h1 : Real.sin θ₀ = Real.exp (-R) := Real.sin_arcsin (by linarith) he1.le
          rw [← h1]
          exact Real.strictMonoOn_sin ⟨by linarith, hθ₀_lt.le⟩ ⟨by linarith, hθ_lt.le⟩ hθ_gt
        have hlog := Real.log_lt_log he0 hsin_gt
        rw [Real.log_exp] at hlog; linarith
      linarith [hSCW θ hθ_pos hθ_lt]
  exact ⟨hPart1, hPart2⟩

/-! ### Lemma 4: Strong Duality and Hard-to-Soft Delsarte LP Transfer -/

private lemma restrict_dirac_Icc :
    (Measure.dirac (1 : ℝ)).restrict (Set.Icc (-1 : ℝ) 1) = Measure.dirac 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  exact Measure.ext fun t ht => by
    simp only [Measure.restrict_apply ht, Measure.dirac_apply' _ ht,
      Measure.dirac_apply' _ (ht.inter measurableSet_Icc)]
    by_cases h : (1 : ℝ) ∈ t <;> simp [Set.indicator, h, h1]

private lemma setIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) {a b : ℝ}
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) (Set.Icc a b) ν ∧
    ∫ t in Set.Icc a b, (∑ i ∈ s, f i t) ∂ν = ∑ i ∈ s, ∫ t in Set.Icc a b, f i t ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrableOn_zero]
  | insert x s hx ih =>
    have hfx : IntegrableOn (f x) (Set.Icc a b) ν :=
      (hf x (Finset.mem_insert_self _ _)).continuousOn.integrableOn_compact isCompact_Icc
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hx]
    exact ⟨hfx.add hfs.1, by rw [integral_add hfx hfs.1, hfs.2]⟩

private lemma D_hard_bddAbove (hD : DelsarteGegenbauerInput) {n : ℕ} {s : ℝ}
    (hn : 3 ≤ n) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    BddAbove { v : ℝ | ∃ ν : Measure ℝ, IsHardFeasible (hD.p n) s ν ∧
        v = 1 + ν.real (Set.Icc (-1 : ℝ) s) } := by
  obtain ⟨k₀, b₀, _, hb₀_nn, hb₀_le⟩ := hD.exists_feasible_poly n s hn hs
  refine ⟨1 + ∑ j : Fin k₀, b₀ j, ?_⟩
  rintro v ⟨ν, hν, rfl⟩
  have : IsFiniteMeasure ν := hν.1
  have hsum_int := setIntegral_finset_sum_continuous Finset.univ
    (fun (j : Fin k₀) t => b₀ j * hD.p n (j.1 + 1) t)
    (fun j _ => (hD.p_continuous n (j.1 + 1)).const_mul (b₀ j)) (a := -1) (b := s) ν
  have hint_le0 : ∫ t in Set.Icc (-1 : ℝ) s, (1 + ∑ j : Fin k₀, b₀ j * hD.p n (j.1 + 1) t) ∂ν ≤ 0 :=
    setIntegral_nonpos measurableSet_Icc hb₀_le
  rw [integral_add (integrableOn_const (hs := measure_ne_top ν _)) hsum_int.1,
    setIntegral_const, smul_eq_mul, mul_one, hsum_int.2] at hint_le0
  have hsum_ge : -∑ j : Fin k₀, b₀ j ≤
      ∑ j : Fin k₀, ∫ t in Set.Icc (-1 : ℝ) s, b₀ j * hD.p n (j.1 + 1) t ∂ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [integral_const_mul]; nlinarith [hb₀_nn j, hν.2.2 (j.1 + 1) (by omega)]
  linarith

/-- **Lemma 4(1) (Weak duality):** `D(n, s) ≤ D_poly(n, s) < ∞` for every `n ≥ 3`, `s ∈ (-1, 1)`. -/
theorem lemma4_weak_duality (hD : DelsarteGegenbauerInput) {n : ℕ} {s : ℝ}
    (hn : 3 ≤ n) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    D_hard (hD.p n) s ≤ D_poly (hD.p n) s := by
  have hne_hard : { v : ℝ | ∃ ν : Measure ℝ, IsHardFeasible (hD.p n) s ν ∧
      v = 1 + ν.real (Set.Icc (-1 : ℝ) s) }.Nonempty := by
    refine ⟨1, 0, ⟨inferInstance, by simp, fun j _ => by simp⟩, by simp⟩
  obtain ⟨k₀, b₀, hk₀, hb₀_nn, hb₀_le⟩ := hD.exists_feasible_poly n s hn hs
  have hne_poly : { v : ℝ | ∃ (k : ℕ) (b : Fin k → ℝ), 1 ≤ k ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) s, 1 + ∑ j : Fin k, b j * hD.p n (j.1 + 1) t ≤ 0) ∧
      v = 1 + ∑ j : Fin k, b j }.Nonempty :=
    ⟨1 + ∑ j : Fin k₀, b₀ j, k₀, b₀, hk₀, hb₀_nn, hb₀_le, rfl⟩
  -- For every hard-feasible ν and every dual-feasible polynomial b, 1 + ν([-1, s]) ≤ 1 + ∑ b_j
  have hpair : ∀ (ν : Measure ℝ), IsHardFeasible (hD.p n) s ν →
      ∀ (k : ℕ) (b : Fin k → ℝ), (∀ j, 0 ≤ b j) →
      (∀ t ∈ Set.Icc (-1 : ℝ) s, 1 + ∑ j : Fin k, b j * hD.p n (j.1 + 1) t ≤ 0) →
      1 + ν.real (Set.Icc (-1 : ℝ) s) ≤ 1 + ∑ j : Fin k, b j := by
    intro ν ⟨hfin, _, hfeas⟩ k b hb_nn hb_le
    have : IsFiniteMeasure ν := hfin
    have hsum_int := setIntegral_finset_sum_continuous Finset.univ
      (fun (j : Fin k) t => b j * hD.p n (j.1 + 1) t)
      (fun j _ => (hD.p_continuous n (j.1 + 1)).const_mul (b j)) (a := -1) (b := s) ν
    have hint_le0 : ∫ t in Set.Icc (-1 : ℝ) s, (1 + ∑ j : Fin k, b j * hD.p n (j.1 + 1) t) ∂ν ≤ 0 :=
      setIntegral_nonpos measurableSet_Icc hb_le
    rw [integral_add (integrableOn_const (hs := measure_ne_top ν _)) hsum_int.1,
      setIntegral_const, smul_eq_mul, mul_one, hsum_int.2] at hint_le0
    have hsum_ge : -∑ j : Fin k, b j ≤
        ∑ j : Fin k, ∫ t in Set.Icc (-1 : ℝ) s, b j * hD.p n (j.1 + 1) t ∂ν := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [integral_const_mul]
      have hj := hfeas (j.1 + 1) (by omega)
      nlinarith [hb_nn j]
    linarith
  refine csSup_le hne_hard ?_
  rintro v ⟨ν, hν, rfl⟩
  refine le_csInf hne_poly ?_
  rintro w ⟨k, b, _, hb_nn, hb_le, rfl⟩
  exact hpair ν hν k b hb_nn hb_le

/-- **Lemma 4(2) (Hard-to-soft LP lower bound, eq. `eq:lp-lb`):**
    For every `n ≥ 3`, `M ≥ 2`, `P > 0`, and `s ∈ (-1, 1)`,
    `exp(-(nP/4)(1 - s)) * max(M / D(n, s) - 1, 0) ≤ S_LP(n, M, P)`. -/
theorem lemma4_hard_to_soft_lb (hD : DelsarteGegenbauerInput) {n M : ℕ} {P s : ℝ}
    (hn : 3 ≤ n) (hM : 2 ≤ M) (hP : 0 < P) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * max ((M : ℝ) / D_hard (hD.p n) s - 1) 0 ≤
      S_LP (hD.p n) n M P := by
  have hD_ge1 : 1 ≤ D_hard (hD.p n) s :=
    le_csSup (D_hard_bddAbove hD hn hs) ⟨0, ⟨inferInstance, by simp, fun j _ => by simp⟩, by simp⟩
  have hD_pos : 0 < D_hard (hD.p n) s := by linarith
  -- Nonempty soft-feasible set: (M - 1) • δ_1
  have hne_soft : { e : ℝ | ∃ ν : Measure ℝ, IsSoftFeasible (hD.p n) M ν ∧
      e = ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν }.Nonempty := by
    let ν₀ : Measure ℝ := ENNReal.ofReal ((M : ℝ) - 1) • Measure.dirac 1
    have hM1 : 0 ≤ (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hfin₀ : IsFiniteMeasure ν₀ := ⟨by
      simp only [ν₀, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
    refine ⟨_, ν₀, ⟨hfin₀, ?_, ?_, ?_⟩, rfl⟩
    · simp only [ν₀, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
      have h1 : (1 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ := by simp
      simp [h1]
    · simp only [ν₀, measureReal_def, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Icc]
      have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      simp [h1, ENNReal.toReal_ofReal hM1]
    · intro j _
      have hint : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂ν₀ = ((M : ℝ) - 1) * hD.p n j 1 := by
        simp only [ν₀, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1,
          smul_eq_mul]
        rw [restrict_dirac_Icc, integral_dirac]
      rw [hint, hD.p_one n j, mul_one]; linarith
  refine le_csInf hne_soft ?_
  rintro e ⟨ν, ⟨hfin, hsupp, hmass, hfeas⟩, rfl⟩
  haveI : IsFiniteMeasure ν := hfin
  set Ls := ν.real (Set.Ioc s 1) with hLs
  have hLs_nn : 0 ≤ Ls := measureReal_nonneg
  -- Truncated rescaled measure ν̃ = (1 / (1 + Ls)) • ν.restrict [-1, s]
  let νtilde : Measure ℝ := ENNReal.ofReal ((1 + Ls)⁻¹) • ν.restrict (Set.Icc (-1 : ℝ) s)
  have h1Ls_pos : 0 < 1 + Ls := by linarith
  have hfin_tilde : IsFiniteMeasure νtilde := ⟨by
    simp only [νtilde, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have hνtilde_hard : IsHardFeasible (hD.p n) s νtilde := by
    refine ⟨hfin_tilde, ?_, ?_⟩
    · simp only [νtilde, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    · intro j hj
      have hint_eq : ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂νtilde =
          (1 + Ls)⁻¹ * ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν := by
        simp only [νtilde, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_self, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h1Ls_pos.le),
          smul_eq_mul]
      rw [hint_eq]
      -- Split [-1, 1] = [-1, s] ∪ (s, 1]
      have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) s ∪ Set.Ioc s 1 :=
        (Set.Icc_union_Ioc_eq_Icc hs.1.le hs.2.le).symm
      have hdisj : Disjoint (Set.Icc (-1 : ℝ) s) (Set.Ioc s 1) :=
        Set.disjoint_left.mpr (fun _ ha hb => by linarith [ha.2, hb.1])
      have hint1 : IntegrableOn (hD.p n j) (Set.Icc (-1 : ℝ) s) ν :=
        (hD.p_continuous n j).continuousOn.integrableOn_compact isCompact_Icc
      have hint2 : IntegrableOn (hD.p n j) (Set.Ioc s 1) ν :=
        ((hD.p_continuous n j).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hsplit : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂ν =
          (∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν) + (∫ t in Set.Ioc s 1, hD.p n j t ∂ν) := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
      have htail_le : ∫ t in Set.Ioc s 1, hD.p n j t ∂ν ≤ Ls := by
        have h1 : ∫ t in Set.Ioc s 1, hD.p n j t ∂ν ≤ ∫ _t in Set.Ioc s 1, (1 : ℝ) ∂ν := by
          refine setIntegral_mono_on hint2 (integrableOn_const (hs := measure_ne_top ν _))
            measurableSet_Ioc (fun t ht => ?_)
          exact (abs_le.mp (hD.p_abs_le_one n j t ⟨by linarith [hs.1, ht.1], ht.2⟩)).2
        rw [setIntegral_const, smul_eq_mul, mul_one] at h1
        exact h1
      have hfeas_j := hfeas j hj
      have hnum : 0 ≤ 1 + Ls + ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν := by linarith
      have hrew : 1 + (1 + Ls)⁻¹ * ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν =
          (1 + Ls)⁻¹ * (1 + Ls + ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν) := by
        field_simp [h1Ls_pos.ne']
      rw [hrew]
      exact mul_nonneg (inv_nonneg.mpr h1Ls_pos.le) hnum
  -- Mass of νtilde: 1 + νtilde([-1, s]) = M / (1 + Ls) ≤ D_hard
  have hmass_split : ν.real (Set.Icc (-1 : ℝ) s) + Ls = (M : ℝ) - 1 := by
    have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) s ∪ Set.Ioc s 1 :=
      (Set.Icc_union_Ioc_eq_Icc hs.1.le hs.2.le).symm
    have hdisj : Disjoint (Set.Icc (-1 : ℝ) s) (Set.Ioc s 1) :=
      Set.disjoint_left.mpr (fun _ ha hb => by linarith [ha.2, hb.1])
    rw [← hmass, hunion, measureReal_union hdisj measurableSet_Ioc]
  have htilde_mass : 1 + νtilde.real (Set.Icc (-1 : ℝ) s) = (M : ℝ) / (1 + Ls) := by
    have h1 : νtilde.real (Set.Icc (-1 : ℝ) s) = (1 + Ls)⁻¹ * ν.real (Set.Icc (-1 : ℝ) s) := by
      simp only [νtilde, measureReal_def, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr h1Ls_pos.le)]
    rw [h1]
    field_simp [h1Ls_pos.ne']
    linarith
  have hM_le_D : (M : ℝ) / (1 + Ls) ≤ D_hard (hD.p n) s := by
    rw [← htilde_mass]
    exact le_csSup (D_hard_bddAbove hD hn hs) ⟨νtilde, hνtilde_hard, rfl⟩
  have hLs_ge : max ((M : ℝ) / D_hard (hD.p n) s - 1) 0 ≤ Ls := by
    refine max_le ?_ hLs_nn
    have h1 : (M : ℝ) / D_hard (hD.p n) s ≤ 1 + Ls := by
      rw [div_le_iff₀ hD_pos]
      have := (div_le_iff₀ h1Ls_pos).mp hM_le_D
      linarith
    linarith
  -- Lower bound the integral over [-1, 1] by the integral over (s, 1]
  have hint_all : IntegrableOn (fun t => Real.exp (-(n : ℝ) * P / 4 * (1 - t))) (Set.Icc (-1 : ℝ) 1) ν :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hsub : Set.Ioc s 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [hs.1, ht.1], ht.2⟩
  have hmono : ∫ t in Set.Ioc s 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν :=
    setIntegral_mono_set hint_all (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      (ae_of_all _ hsub)
  have hconst_lb : Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * Ls ≤
      ∫ t in Set.Ioc s 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν := by
    have hc : ∫ _t in Set.Ioc s 1, Real.exp (-(n : ℝ) * P / 4 * (1 - s)) ∂ν =
        Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * Ls := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
      (hint_all.mono_set hsub) measurableSet_Ioc (fun t ht => ?_)
    apply Real.exp_le_exp.mpr
    have hnp : 0 ≤ (n : ℝ) * P / 4 := by positivity
    nlinarith [ht.1]
  calc Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * max ((M : ℝ) / D_hard (hD.p n) s - 1) 0
      ≤ Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * Ls :=
        mul_le_mul_of_nonneg_left hLs_ge (Real.exp_pos _).le
    _ ≤ ∫ t in Set.Ioc s 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν := hconst_lb
    _ ≤ ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν := hmono

/-- **Lemma 4(3) (Hard-to-soft LP upper bound, eq. `eq:lp-ub`):**
    Whenever `M < D(n, s)`, `S_LP(n, M, P) ≤ (M - 1) * exp(-(nP/4)(1 - s))`. -/
theorem lemma4_hard_to_soft_ub (hD : DelsarteGegenbauerInput) {n M : ℕ} {P s : ℝ}
    (hn : 3 ≤ n) (hM : 2 ≤ M) (hP : 0 < P) (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (hMD : (M : ℝ) < D_hard (hD.p n) s) :
    S_LP (hD.p n) n M P ≤ ((M : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 4 * (1 - s)) := by
  have hne_hard : { v : ℝ | ∃ ν : Measure ℝ, IsHardFeasible (hD.p n) s ν ∧
      v = 1 + ν.real (Set.Icc (-1 : ℝ) s) }.Nonempty :=
    ⟨1, 0, ⟨inferInstance, by simp, fun j _ => by simp⟩, by simp⟩
  obtain ⟨v, ⟨ν₀, ⟨hfin₀, hsupp₀, hfeas₀⟩, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hne_hard hMD
  haveI : IsFiniteMeasure ν₀ := hfin₀
  set N := ν₀.real (Set.Icc (-1 : ℝ) s) with hN
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hN_gt : (M : ℝ) - 1 < N := by linarith
  have hN_pos : 0 < N := lt_trans hM1_pos hN_gt
  set lam := ((M : ℝ) - 1) / N with hlam
  have hlam0 : 0 < lam := div_pos hM1_pos hN_pos
  have hlam1 : lam ≤ 1 := (div_le_one hN_pos).mpr hN_gt.le
  let ν : Measure ℝ := ENNReal.ofReal lam • ν₀
  have hsub : Set.Icc (-1 : ℝ) s ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hs.2.le⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν₀ _)⟩
  have hrest : ν₀.restrict (Set.Icc (-1 : ℝ) 1) = ν₀.restrict (Set.Icc (-1 : ℝ) s) := by
    apply Measure.restrict_congr_set
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (fun x hx => hx.2) hsupp₀,
      by rw [Set.diff_eq_empty.mpr hsub, measure_empty]⟩
  have hν_soft : IsSoftFeasible (hD.p n) M ν := by
    refine ⟨hν_fin, ?_, ?_, ?_⟩
    · simp only [ν, smul_apply, smul_eq_mul]
      have h0 : ν₀ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hsub) hsupp₀
      rw [h0, mul_zero]
    · have heq : ν₀ (Set.Icc (-1 : ℝ) 1) = ν₀ (Set.Icc (-1 : ℝ) s) := by
        apply le_antisymm
        · calc ν₀ (Set.Icc (-1 : ℝ) 1) ≤ ν₀ (Set.Icc (-1 : ℝ) s ∪ (Set.Icc (-1 : ℝ) s)ᶜ) :=
                measure_mono (by simp)
            _ ≤ ν₀ (Set.Icc (-1 : ℝ) s) + ν₀ (Set.Icc (-1 : ℝ) s)ᶜ := measure_union_le _ _
            _ = ν₀ (Set.Icc (-1 : ℝ) s) := by rw [hsupp₀, add_zero]
        · exact measure_mono hsub
      simp only [ν, measureReal_def, smul_apply, smul_eq_mul, heq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlam0.le]
      change lam * N = (M : ℝ) - 1
      rw [hlam]; field_simp [hN_pos.ne']
    · intro j hj
      have hint : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂ν =
          lam * ∫ t in Set.Icc (-1 : ℝ) s, hD.p n j t ∂ν₀ := by
        simp only [ν, Measure.restrict_smul, hrest, integral_smul_measure,
          ENNReal.toReal_ofReal hlam0.le, smul_eq_mul]
      rw [hint]
      have h1 := hfeas₀ j hj
      nlinarith
  have hbdd_soft : BddBelow { e : ℝ | ∃ μ : Measure ℝ, IsSoftFeasible (hD.p n) M μ ∧
      e = ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂μ } :=
    ⟨0, by rintro e ⟨μ, _, rfl⟩
           exact setIntegral_nonneg measurableSet_Icc (fun _ _ => (Real.exp_pos _).le)⟩
  have hle : S_LP (hD.p n) n M P ≤ ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν :=
    csInf_le hbdd_soft ⟨ν, hν_soft, rfl⟩
  refine hle.trans ?_
  have hint_eq : ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν =
      lam * ∫ t in Set.Icc (-1 : ℝ) s, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν₀ := by
    simp only [ν, Measure.restrict_smul, hrest, integral_smul_measure,
      ENNReal.toReal_ofReal hlam0.le, smul_eq_mul]
  rw [hint_eq]
  have hint_ub : ∫ t in Set.Icc (-1 : ℝ) s, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν₀ ≤
      N * Real.exp (-(n : ℝ) * P / 4 * (1 - s)) := by
    have hc : ∫ _t in Set.Icc (-1 : ℝ) s, Real.exp (-(n : ℝ) * P / 4 * (1 - s)) ∂ν₀ =
        N * Real.exp (-(n : ℝ) * P / 4 * (1 - s)) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hc]
    refine setIntegral_mono_on
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
        isCompact_Icc)
      (integrableOn_const (hs := measure_ne_top ν₀ _)) measurableSet_Icc (fun t ht => ?_)
    apply Real.exp_le_exp.mpr
    have hnp : 0 ≤ (n : ℝ) * P / 4 := by positivity
    nlinarith [ht.2]
  calc lam * ∫ t in Set.Icc (-1 : ℝ) s, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν₀
      ≤ lam * (N * Real.exp (-(n : ℝ) * P / 4 * (1 - s))) :=
        mul_le_mul_of_nonneg_left hint_ub hlam0.le
    _ = ((M : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 4 * (1 - s)) := by
        rw [hlam]; field_simp [hN_pos.ne']

/-- **Lemma 4(1) (Strong duality):** `D(n, s) = D_poly(n, s)`. -/
theorem lemma4_strong_duality (hD : DelsarteGegenbauerInput) {n : ℕ} {s : ℝ}
    (hn : 3 ≤ n) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    D_hard (hD.p n) s = D_poly (hD.p n) s := by
  apply le_antisymm (lemma4_weak_duality hD hn hs)
  obtain ⟨ν, hν, hle⟩ := delsarte_optimal_measure hD (n := n) (s := s)
  exact hle.trans (le_csSup (D_hard_bddAbove hD hn hs) ⟨ν, hν, rfl⟩)

/-! ### Theorem 5: Unconditional Spherical Delsarte LP Obstruction -/

set_option maxHeartbeats 600000 in
/-- Small-`s` asymptotic of `U_KL(s)` and `J_SCW(s)`:
    `U_KL(b u_R) / R → b² / 4` and `(U_KL(b u_R) + J_SCW(b u_R)) / (2 R) → b² / 8` as `R ↓ 0`. -/
lemma tendsto_U_KL_and_J_SCW {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => U_KL (b * uScale R) / R) (𝓝[>] 0) (𝓝 (b ^ 2 / 4)) ∧
    Tendsto (fun R : ℝ => (U_KL (b * uScale R) + J_SCW (b * uScale R)) / (2 * R))
      (𝓝[>] 0) (𝓝 (b ^ 2 / 8)) := by
  -- Step 1: uScale R → 0 as R ↓ 0
  have hu_t : Tendsto uScale (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop :=
      by simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun R : ℝ => Real.log (1 / R)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hdiv : Tendsto (fun R : ℝ => R / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun R : ℝ => (Real.log (1 / R))⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_top
      simpa [div_eq_mul_inv] using h1.mul h2
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsq
    exact hsq
  -- Step 2: as s ↓ 0, U_KL(s) / (s² * log(1/s) / 2) → 1 and J_SCW(s) / (s² / 2) → 1
  have hJ_asymp : Tendsto (fun s : ℝ => J_SCW s / s ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    -- J_SCW s = -(1/2) log(1 - s²); by derivative of log(1 - u) at u = 0, log(1 - u) / u → -1
    have hd : HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * Real.log (1 - u)) (1 / 2) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)) using 1
        · ext u; rfl
        · norm_num
      have h2 := h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
      convert h2.const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hslope := hd.tendsto_slope_zero_right
    have hsq_t : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (continuous_pow 2).tendsto (0 : ℝ)
        rw [zero_pow (by norm_num)] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sq_pos_of_pos (Set.mem_Ioi.mp hs)
    have hcomp := hslope.comp hsq_t
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [J_SCW]; ring
  -- Step 3: J_SCW(b u_R) / R = (J_SCW(b u_R) / (b u_R)²) * b² / log(1/R) → 0
  have hJ_div_R : Tendsto (fun R : ℝ => J_SCW (b * uScale R) / R) (𝓝[>] 0) (𝓝 0) := by
    have hbu_pos : Tendsto (fun R : ℝ => b * uScale R) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hu_t.const_mul b) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
      have hR0' : 0 < R := Set.mem_Ioi.mp hR0
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0']
        calc R < Real.exp (-1) := hR1
          _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_pos hb (Real.sqrt_pos.mpr (div_pos hR0' hlog))
    have h1 := hJ_asymp.comp hbu_pos
    have h2 : Tendsto (fun R : ℝ => b ^ 2 / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hinv)).const_mul (b ^ 2)
    have hprod := h1.mul h2
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0']
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hu_sq : (b * uScale R) ^ 2 = b ^ 2 * (R / Real.log (1 / R)) := by
      rw [mul_pow, uScale, Real.sq_sqrt (div_nonneg hR0'.le hlog.le)]
    simp only [Function.comp_apply]
    rw [hu_sq]; field_simp [hb.ne', hR0'.ne', hlog.ne']
  -- Step 4: U_KL(b u_R) / R → b² / 4
  have hU_div_R : Tendsto (fun R : ℝ => U_KL (b * uScale R) / R) (𝓝[>] 0) (𝓝 (b ^ 2 / 4)) := by
    -- First show v(s) / (s² / 4) → 1 as s ↓ 0, where v(s) = (1 - √(1 - s²)) / (2 √(1 - s²))
    have hv_asymp : Tendsto (fun s : ℝ =>
        ((1 - Real.sqrt (1 - s ^ 2)) / (2 * Real.sqrt (1 - s ^ 2))) / (s ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) := by
      have hrew : ∀ᶠ s : ℝ in 𝓝[>] 0,
          ((1 - Real.sqrt (1 - s ^ 2)) / (2 * Real.sqrt (1 - s ^ 2))) / (s ^ 2 / 4) =
          2 / (Real.sqrt (1 - s ^ 2) * (1 + Real.sqrt (1 - s ^ 2))) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with s hs0 hs1
        have hs0' : 0 < s := Set.mem_Ioi.mp hs0
        have hs1' : s < 1 := Set.mem_Iio.mp hs1
        have h1s : 0 < 1 - s ^ 2 := by nlinarith
        have hsq : (1 - Real.sqrt (1 - s ^ 2)) * (1 + Real.sqrt (1 - s ^ 2)) = s ^ 2 := by
          have := Real.sq_sqrt h1s.le; nlinarith
        have hr_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
        have h1r : 1 + Real.sqrt (1 - s ^ 2) ≠ 0 := by linarith
        field_simp [hr_pos.ne', hs0'.ne', h1r]
        nlinarith [hsq]
      rw [Filter.tendsto_congr' hrew]
      have hcont : ContinuousAt (fun s : ℝ => 2 / (Real.sqrt (1 - s ^ 2) * (1 + Real.sqrt (1 - s ^ 2)))) 0 := by
        fun_prop (disch := norm_num)
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      convert h using 2; norm_num
    have hbu_pos : Tendsto (fun R : ℝ => b * uScale R) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hu_t.const_mul b) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
      have hR0' : 0 < R := Set.mem_Ioi.mp hR0
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0']
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      exact mul_pos hb (Real.sqrt_pos.mpr (div_pos hR0' hlog))
    let vR : ℝ → ℝ := fun R =>
      let s := b * uScale R
      (1 - Real.sqrt (1 - s ^ 2)) / (2 * Real.sqrt (1 - s ^ 2))
    have hvR_ratio : Tendsto (fun R : ℝ => vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))) (𝓝[>] 0) (𝓝 1) := by
      have hcomp := hv_asymp.comp hbu_pos
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
      have hR0' : 0 < R := Set.mem_Ioi.mp hR0
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0']
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_sq : (b * uScale R) ^ 2 / 4 = b ^ 2 * R / (4 * Real.log (1 / R)) := by
        rw [mul_pow, uScale, Real.sq_sqrt (div_nonneg hR0'.le hlog.le)]; ring
      simp only [Function.comp_apply, vR, hu_sq]
    have hinv_t : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlogR_top : Tendsto (fun R : ℝ => Real.log (1 / R)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv_t
    have hloglog : Tendsto (fun R : ℝ => Real.log (Real.log (1 / R)) / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp hlogR_top
    have hlog_vR : Tendsto (fun R : ℝ => Real.log (1 / vR R) / Real.log (1 / R)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : ∀ᶠ R : ℝ in 𝓝[>] 0,
          Real.log (1 / vR R) / Real.log (1 / R) =
          1 + (Real.log (4 / b ^ 2) + Real.log (Real.log (1 / R)) -
            Real.log (vR R / (b ^ 2 * R / (4 * Real.log (1 / R))))) / Real.log (1 / R) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
          hvR_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with R hR0 hR1 hrat
        have hR0' : 0 < R := Set.mem_Ioi.mp hR0
        have hlog : 0 < Real.log (1 / R) := by
          apply Real.log_pos; rw [one_lt_div hR0']
          exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
        have hq_pos : 0 < b ^ 2 * R / (4 * Real.log (1 / R)) := by positivity
        have hv_pos : 0 < vR R := (div_pos_iff_of_pos_right hq_pos).mp (by linarith)
        have hrat_pos : 0 < vR R / (b ^ 2 * R / (4 * Real.log (1 / R))) := by linarith
        have h1v : 1 / vR R = (4 / b ^ 2) * (1 / R) * Real.log (1 / R) /
            (vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))) := by
          field_simp [hv_pos.ne', hR0'.ne', hb.ne', hlog.ne']
        rw [h1v, Real.log_div (by positivity) hrat_pos.ne',
          Real.log_mul (by positivity) hlog.ne',
          Real.log_mul (by positivity) (by positivity)]
        field_simp [hlog.ne']; ring
      rw [Filter.tendsto_congr' h1]
      have ha : Tendsto (fun R : ℝ => Real.log (4 / b ^ 2) / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp hlogR_top).const_mul (Real.log (4 / b ^ 2))
        rw [mul_zero] at h
        exact h.congr (fun R => (div_eq_mul_inv _ _).symm)
      have hc : Tendsto (fun R : ℝ =>
          Real.log (vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))) / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
        have hlog1 : Tendsto (fun R : ℝ => Real.log (vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))))
            (𝓝[>] 0) (𝓝 0) := by
          have := (Real.continuousAt_log one_ne_zero).tendsto.comp hvR_ratio
          rwa [Real.log_one] at this
        have hinv0 := tendsto_inv_atTop_zero.comp hlogR_top
        have h := hlog1.mul hinv0
        rw [mul_zero] at h
        exact h.congr (fun R => (div_eq_mul_inv _ _).symm)
      have htot : Tendsto (fun R : ℝ =>
          1 + (Real.log (4 / b ^ 2) / Real.log (1 / R) +
            Real.log (Real.log (1 / R)) / Real.log (1 / R) -
            Real.log (vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))) / Real.log (1 / R)))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((ha.add hloglog).sub hc)
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with R _
      ring
    have hterm1 : Tendsto (fun R : ℝ => (1 + vR R) * Real.log (1 + vR R) / R) (𝓝[>] 0) (𝓝 0) := by
      have hvR_div_R : Tendsto (fun R : ℝ => vR R / R) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun R : ℝ => b ^ 2 / (4 * Real.log (1 / R))) (𝓝[>] 0) (𝓝 0) := by
          have h := (tendsto_inv_atTop_zero.comp hlogR_top).const_mul (b ^ 2 / 4)
          rw [mul_zero] at h
          exact h.congr (fun R => by simp only [Function.comp_apply]; ring)
        have hprod := hvR_ratio.mul h0
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
        have hR0' : 0 < R := Set.mem_Ioi.mp hR0
        have hlog : 0 < Real.log (1 / R) := by
          apply Real.log_pos; rw [one_lt_div hR0']
          exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
        field_simp [hR0'.ne', hb.ne', hlog.ne']
      have hvR_0 : Tendsto vR (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => (vR R / R) * R) (𝓝[>] 0) (𝓝 0) := by
          simpa using hvR_div_R.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with R hR0
        have hR0' : 0 < R := Set.mem_Ioi.mp hR0
        field_simp [hR0'.ne']
      have hhi : Tendsto (fun R : ℝ => (1 + vR R) * (vR R / R)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.add hvR_0).mul hvR_div_R
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
          hvR_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with R hR0 hR1 hrat
        have hR0' : 0 < R := Set.mem_Ioi.mp hR0
        have hlog : 0 < Real.log (1 / R) := by
          apply Real.log_pos; rw [one_lt_div hR0']
          exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
        have hv_pos : 0 < vR R :=
          (div_pos_iff_of_pos_right (by positivity : 0 < b ^ 2 * R / (4 * Real.log (1 / R)))).mp (by linarith)
        exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hR0'.le
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
          hvR_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with R hR0 hR1 hrat
        have hR0' : 0 < R := Set.mem_Ioi.mp hR0
        have hlog : 0 < Real.log (1 / R) := by
          apply Real.log_pos; rw [one_lt_div hR0']
          exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
        have hv_pos : 0 < vR R :=
          (div_pos_iff_of_pos_right (by positivity : 0 < b ^ 2 * R / (4 * Real.log (1 / R)))).mp (by linarith)
        have hle : Real.log (1 + vR R) ≤ vR R := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + vR R); linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hR0'.le) (by linarith)
    have hcomb : Tendsto (fun R : ℝ =>
        (1 + vR R) * Real.log (1 + vR R) / R +
        (vR R / (b ^ 2 * R / (4 * Real.log (1 / R)))) * (b ^ 2 / 4) *
          (Real.log (1 / vR R) / Real.log (1 / R))) (𝓝[>] 0) (𝓝 (b ^ 2 / 4)) := by
      have h2 := ((hvR_ratio.mul_const (b ^ 2 / 4)).mul hlog_vR)
      simpa using hterm1.add h2
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
      hvR_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with R hR0 hR1 hrat
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0']
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hv_pos : 0 < vR R :=
      (div_pos_iff_of_pos_right (by positivity : 0 < b ^ 2 * R / (4 * Real.log (1 / R)))).mp (by linarith)
    unfold U_KL
    change (1 + vR R) * Real.log (1 + vR R) / R +
        vR R / (b ^ 2 * R / (4 * Real.log (1 / R))) * (b ^ 2 / 4) *
          (Real.log (1 / vR R) / Real.log (1 / R)) =
      ((1 + vR R) * Real.log (1 + vR R) - vR R * Real.log (vR R)) / R
    rw [show Real.log (1 / vR R) = -Real.log (vR R) by rw [one_div, Real.log_inv]]
    field_simp [hR0'.ne', hb.ne', hlog.ne']; ring
  exact ⟨hU_div_R, by
    have h1 := (hU_div_R.add hJ_div_R).div_const 2
    rw [add_zero] at h1
    have hrew : (b ^ 2 / 4) / 2 = b ^ 2 / 8 := by ring
    rw [hrew] at h1
    exact h1.congr (fun R => by ring)⟩

/-- **Theorem 5 (Unconditional Spherical Delsarte LP Obstruction):**
    For every `P > 0`, with `a = P / 4`:
    1. `2a ≤ liminf_{R↓0} (a - G_LP±(R, P)) / u_R ≤ limsup_{R↓0} (a - G_LP±(R, P)) / u_R ≤ 2√2 a`,
    2. `G_LP±(R, P) - E_ex(R, P) = (P/4) √(2R) (1 + o(1))` as `R ↓ 0`. -/
theorem theorem5_delsarte_gap (hD : DelsarteGegenbauerInput)
    {P : ℝ} (hP : 0 < P) :
    let a := P / 4
    (2 * a ≤ liminf (fun R : ℝ => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) ∧
      liminf (fun R : ℝ => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) ≤
        limsup (fun R : ℝ => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) ∧
      limsup (fun R : ℝ => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) ≤ 2 * Real.sqrt 2 * a ∧
      2 * a ≤ liminf (fun R : ℝ => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) ∧
      liminf (fun R : ℝ => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) ≤
        limsup (fun R : ℝ => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) ∧
      limsup (fun R : ℝ => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) ≤ 2 * Real.sqrt 2 * a) ∧
    (Tendsto (fun R : ℝ => (G_LP_minus hD.p R P - Eex R P) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun R : ℝ => (G_LP_plus hD.p R P - Eex R P) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 1) ∧
      (∀ᶠ R : ℝ in 𝓝[>] 0, 0 < G_LP_minus hD.p R P - Eex R P) ∧
      (∀ᶠ R : ℝ in 𝓝[>] 0, 0 < G_LP_plus hD.p R P - Eex R P)) := by
  intro a
  have ha : 0 < a := by positivity
  have hstrong (n : ℕ) (s : ℝ) (hn : 3 ≤ n) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
      D_hard (hD.p n) s = D_poly (hD.p n) s := lemma4_strong_duality hD hn hs
  -- Key two-sided asymptotic bounds for fixed R > 0 and s ∈ (0, 1):
  -- (A) If U_KL s < R, then G_LP_plus(R, P) ≤ a (1 - s)
  -- (B) If R < (U_KL s + J_SCW s) / 2, then G_LP_minus(R, P) ≥ a (1 - s) - R
  have hGLP_ub : ∀ {R s : ℝ}, 0 < R → 0 < s → s < 1 → U_KL s < R →
      G_LP_plus hD.p R P ≤ a * (1 - s) := by
    intro R s hR hs0 hs1 hUR
    set δ := (R - U_KL s) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    -- Eventually (1/n) log D_poly(n, s) < R - δ
    have hkl := hD.kl_upper s hs0 hs1
    -- Since limsup ≤ U_KL s < R - δ, eventually (1/n) log D_poly(n, s) < R - δ
    -- (Note: requires IsCoboundedUnder (· ≤ ·) which holds since D_poly ≥ 1 ⇒ log D_poly ≥ 0!)
    have hDpoly_ge1 : ∀ n : ℕ, 3 ≤ n → 1 ≤ D_poly (hD.p n) s := by
      intro n hn
      rw [← hstrong n s hn ⟨by linarith, hs1⟩]
      exact le_csSup (D_hard_bddAbove hD hn ⟨by linarith, hs1⟩)
        ⟨0, ⟨inferInstance, by simp, fun j _ => by simp⟩, by simp⟩
    have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
        ⟨3, fun n hn => mul_nonneg (by positivity) (Real.log_nonneg (hDpoly_ge1 n hn))⟩)⟩
    have hev_D : ∀ᶠ n : ℕ in atTop, (1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s) < R - δ :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hkl (by linarith)) (hD.kl_bddAbove s hs0 hs1)
    -- Eventually Mn n R / D_hard(n, s) ≥ 2, so S_LP ≥ exp(-n a (1 - s)) * 1, hence G_LP_n ≤ a (1 - s)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 2 / δ)
    have hev_G : ∀ᶠ n : ℕ in atTop, G_LP_n hD.p n R P ≤ a * (1 - s) := by
      filter_upwards [Filter.eventually_ge_atTop (max N₁ 3), hev_D] with n hn hlogD
      have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
      have hD_pos : 0 < D_poly (hD.p n) s := lt_of_lt_of_le one_pos (hDpoly_ge1 n hn3)
      have hD_le : D_poly (hD.p n) s ≤ Real.exp ((n : ℝ) * (R - δ)) := by
        have h1 : Real.log (D_poly (hD.p n) s) ≤ (n : ℝ) * (R - δ) := by
          have := mul_le_mul_of_nonneg_left hlogD.le hnR.le
          have hrew : (n : ℝ) * ((1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s)) = Real.log (D_poly (hD.p n) s) := by
            field_simp [hnR.ne']
          linarith
        calc D_poly (hD.p n) s = Real.exp (Real.log (D_poly (hD.p n) s)) := (Real.exp_log hD_pos).symm
          _ ≤ Real.exp ((n : ℝ) * (R - δ)) := Real.exp_le_exp.mpr h1
      have h2D : 2 * D_poly (hD.p n) s ≤ (Mn n R : ℝ) := by
        have hlog2 : Real.log 2 < (n : ℝ) * δ := by
          have hN' : (N₁ : ℝ) ≤ n := by exact_mod_cast hnN
          have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₁ hN'); linarith
        have h1 : 2 * Real.exp ((n : ℝ) * (R - δ)) ≤ Real.exp ((n : ℝ) * R) := by
          rw [show 2 * Real.exp ((n : ℝ) * (R - δ)) = Real.exp (Real.log 2 + (n : ℝ) * (R - δ)) by
            rw [Real.exp_add, Real.exp_log (by norm_num)]]
          exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul_of_nonneg_left hD_le (by norm_num)).trans (h1.trans (Nat.le_ceil _))
      have hlb := lemma4_hard_to_soft_lb hD hn3 hM2 hP ⟨by linarith, hs1⟩
      rw [hstrong n s hn3 ⟨by linarith, hs1⟩] at hlb
      have hmax_ge1 : 1 ≤ max ((Mn n R : ℝ) / D_poly (hD.p n) s - 1) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        have : 2 ≤ (Mn n R : ℝ) / D_poly (hD.p n) s := (le_div_iff₀ hD_pos).mpr h2D
        linarith
      have hS_lb : Real.exp (-(n : ℝ) * a * (1 - s)) ≤ S_LP (hD.p n) n (Mn n R) P := by
        have h1 : Real.exp (-(n : ℝ) * P / 4 * (1 - s)) * 1 ≤ S_LP (hD.p n) n (Mn n R) P :=
          (mul_le_mul_of_nonneg_left hmax_ge1 (Real.exp_pos _).le).trans hlb
        have hrew : -(n : ℝ) * a * (1 - s) = -(n : ℝ) * P / 4 * (1 - s) := by simp only [a]; ring
        rw [hrew]; linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hS_lb
      rw [Real.log_exp] at hlog
      unfold G_LP_n
      have hmul : -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) ≤
          -(1 / (n : ℝ)) * (-(n : ℝ) * a * (1 - s)) :=
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      have hrew : -(1 / (n : ℝ)) * (-(n : ℝ) * a * (1 - s)) = a * (1 - s) := by field_simp [hnR.ne']
      linarith
    have hdirac_soft : ∀ (n : ℕ), 1 ≤ n →
        IsSoftFeasible (hD.p n) (Mn n R) (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) ∧
        ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂
          (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) = (Mn n R : ℝ) - 1 := by
      intro n hn
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hM1 : 0 ≤ (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hfin : IsFiniteMeasure (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac (1 : ℝ)) := ⟨by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
      constructor
      · refine ⟨hfin, ?_, ?_, ?_⟩
        · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
          have h1c : (1 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ := by simp
          simp [h1c]
        · simp only [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
          simp [h1, ENNReal.toReal_ofReal hM1]
        · intro j _
          have hint : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂
              (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) = ((Mn n R : ℝ) - 1) * hD.p n j 1 := by
            simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1, smul_eq_mul]
            rw [restrict_dirac_Icc, integral_dirac]
          rw [hint, hD.p_one n j, mul_one]; linarith
      · simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1, smul_eq_mul]
        rw [restrict_dirac_Icc, integral_dirac]; simp
    have hbdd_G : IsBoundedUnder (· ≥ ·) atTop (fun n => G_LP_n hD.p n R P) := by
      refine ⟨-R, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have hS_ub : S_LP (hD.p n) n (Mn n R) P ≤ Real.exp ((n : ℝ) * R) := by
        have hbdd : BddBelow { e : ℝ | ∃ ν : Measure ℝ, IsSoftFeasible (hD.p n) (Mn n R) ν ∧
            e = ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν } :=
          ⟨0, by rintro e ⟨ν, _, rfl⟩; exact setIntegral_nonneg measurableSet_Icc (fun _ _ => (Real.exp_pos _).le)⟩
        have h1 : S_LP (hD.p n) n (Mn n R) P ≤ (Mn n R : ℝ) - 1 := by
          rw [← (hdirac_soft n hn).2]
          exact csInf_le hbdd ⟨_, (hdirac_soft n hn).1, rfl⟩
        have h3 : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
          have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le; unfold Mn; linarith
        linarith
      unfold G_LP_n
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rcases le_or_gt (S_LP (hD.p n) n (Mn n R) P) 0 with hle0 | hpos
      · have hS0 : S_LP (hD.p n) n (Mn n R) P = 0 := by
          refine le_antisymm hle0 (le_csInf ⟨_, _, (hdirac_soft n hn).1, rfl⟩ ?_)
          rintro e ⟨ν, _, rfl⟩; exact setIntegral_nonneg measurableSet_Icc (fun _ _ => (Real.exp_pos _).le)
        rw [hS0, Real.log_zero, mul_zero]; linarith
      · have hlog := (Real.log_le_log hpos hS_ub).trans (by rw [Real.log_exp])
        have hmul : -(1 / (n : ℝ)) * ((n : ℝ) * R) ≤ -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) :=
          mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
        have hrew : -(1 / (n : ℝ)) * ((n : ℝ) * R) = -R := by field_simp [hnR.ne']
        linarith
    exact limsup_le_of_le hbdd_G.isCoboundedUnder_le hev_G
  -- (B) If R < (U_KL s + J_SCW s) / 2, then G_LP_minus(R, P) ≥ a (1 - s) - R
  have hGLP_lb : ∀ {R s : ℝ}, 0 < R → 0 < s → s < 1 → R < (U_KL s + J_SCW s) / 2 →
      a * (1 - s) - R ≤ G_LP_minus hD.p R P := by
    intro R s hR hs0 hs1 hRS
    set δ := ((U_KL s + J_SCW s) / 2 - R) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have hsam := hD.samorodnitsky_lower s hs0 hs1
    have hDpoly_ge1 : ∀ n : ℕ, 3 ≤ n → 1 ≤ D_poly (hD.p n) s := by
      intro n hn3
      rw [← hstrong n s hn3 ⟨by linarith, hs1⟩]
      exact le_csSup (D_hard_bddAbove hD hn3 ⟨by linarith, hs1⟩)
        ⟨0, ⟨inferInstance, by simp, fun j _ => by simp⟩, by simp⟩
    have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
        ⟨3, fun n hn => mul_nonneg (by positivity) (Real.log_nonneg (hDpoly_ge1 n hn))⟩)⟩
    have hev_D : ∀ᶠ n : ℕ in atTop, R + δ < (1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s) :=
      Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) hsam) hbdd_lo
    have hdirac_soft : ∀ (n : ℕ), 1 ≤ n →
        IsSoftFeasible (hD.p n) (Mn n R) (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) := by
      intro n hn
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hM1 : 0 ≤ (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hfin : IsFiniteMeasure (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac (1 : ℝ)) := ⟨by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
      refine ⟨hfin, ?_, ?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
        have h1c : (1 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ := by simp
        simp [h1c]
      · simp only [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
        simp [h1, ENNReal.toReal_ofReal hM1]
      · intro j _
        have hint : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂
            (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) = ((Mn n R : ℝ) - 1) * hD.p n j 1 := by
          simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1, smul_eq_mul]
          rw [restrict_dirac_Icc, integral_dirac]
        rw [hint, hD.p_one n j, mul_one]; linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 2 / δ)
    have hev_G : ∀ᶠ n : ℕ in atTop, a * (1 - s) - R ≤ G_LP_n hD.p n R P := by
      filter_upwards [Filter.eventually_ge_atTop (max N₁ 3), hev_D] with n hn hlogD
      have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR
      have hD_pos : 0 < D_poly (hD.p n) s := lt_of_lt_of_le one_pos (hDpoly_ge1 n hn3)
      have hD_ge : Real.exp ((n : ℝ) * (R + δ)) < D_poly (hD.p n) s := by
        have h1 : (n : ℝ) * (R + δ) < Real.log (D_poly (hD.p n) s) := by
          have := mul_lt_mul_of_pos_left hlogD hnR
          have hrew : (n : ℝ) * ((1 / (n : ℝ)) * Real.log (D_poly (hD.p n) s)) = Real.log (D_poly (hD.p n) s) := by
            field_simp [hnR.ne']
          linarith
        calc Real.exp ((n : ℝ) * (R + δ)) < Real.exp (Real.log (D_poly (hD.p n) s)) := Real.exp_lt_exp.mpr h1
          _ = D_poly (hD.p n) s := Real.exp_log hD_pos
      have hM_lt_D : (Mn n R : ℝ) < D_hard (hD.p n) s := by
        rw [hstrong n s hn3 ⟨by linarith, hs1⟩]
        have hM_lt : (Mn n R : ℝ) < 2 * Real.exp ((n : ℝ) * R) := by
          have h1 := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
          have h2 : 1 ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
          unfold Mn; linarith
        have h2e : 2 * Real.exp ((n : ℝ) * R) ≤ Real.exp ((n : ℝ) * (R + δ)) := by
          have hlog2 : Real.log 2 < (n : ℝ) * δ := by
            have hN' : (N₁ : ℝ) ≤ n := by exact_mod_cast hnN
            have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₁ hN'); linarith
          rw [show 2 * Real.exp ((n : ℝ) * R) = Real.exp (Real.log 2 + (n : ℝ) * R) by
            rw [Real.exp_add, Real.exp_log (by norm_num)]]
          exact Real.exp_le_exp.mpr (by linarith)
        linarith
      have hub := lemma4_hard_to_soft_ub hD hn3 hM2 hP ⟨by linarith, hs1⟩ hM_lt_D
      have hM_lt : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
        have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le; unfold Mn; linarith
      have hS_ub : S_LP (hD.p n) n (Mn n R) P ≤ Real.exp ((n : ℝ) * (R - a * (1 - s))) := by
        have h1 := hub.trans (mul_le_mul_of_nonneg_right hM_lt.le (Real.exp_pos _).le)
        rw [← Real.exp_add] at h1
        have hrew : (n : ℝ) * R + -(n : ℝ) * P / 4 * (1 - s) = (n : ℝ) * (R - a * (1 - s)) := by
          simp only [a]; ring
        rwa [hrew] at h1
      have hS_pos : 0 < S_LP (hD.p n) n (Mn n R) P := by
        have hlb : ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) ≤ S_LP (hD.p n) n (Mn n R) P := by
          refine le_csInf ⟨_, _, hdirac_soft n (by omega), rfl⟩ ?_
          rintro e ⟨ν, ⟨hfin, _, hmass, _⟩, rfl⟩
          haveI : IsFiniteMeasure ν := hfin
          have hc : ∫ _t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 2) ∂ν =
              ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) := by
            rw [setIntegral_const, smul_eq_mul, hmass]
          rw [← hc]
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
              isCompact_Icc) measurableSet_Icc (fun t ht => ?_)
          apply Real.exp_le_exp.mpr
          have hnp : 0 ≤ (n : ℝ) * P / 4 := by positivity
          nlinarith [ht.1]
        have hM1 : (0 : ℝ) < (Mn n R : ℝ) - 1 := by
          have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
          linarith
        exact lt_of_lt_of_le (mul_pos hM1 (Real.exp_pos _)) hlb
      have hlog := (Real.log_le_log hS_pos hS_ub).trans (by rw [Real.log_exp])
      unfold G_LP_n
      have hmul : -(1 / (n : ℝ)) * ((n : ℝ) * (R - a * (1 - s))) ≤
          -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) :=
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      have hrew : -(1 / (n : ℝ)) * ((n : ℝ) * (R - a * (1 - s))) = a * (1 - s) - R := by
        field_simp [hnR.ne']; ring
      linarith
    have hbdd_G : IsBoundedUnder (· ≤ ·) atTop (fun n => G_LP_n hD.p n R P) := by
      refine ⟨P / 2, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ S_LP (hD.p n) n (Mn n R) P := by
        refine le_csInf ⟨_, _, hdirac_soft n hn, rfl⟩ ?_
        rintro e ⟨ν, ⟨hfin, _, hmass, _⟩, rfl⟩
        haveI : IsFiniteMeasure ν := hfin
        have hM1 : (1 : ℝ) ≤ (Mn n R : ℝ) - 1 := by
          have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
          linarith
        have hc : ∫ _t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 2) ∂ν =
            ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) := by
          rw [setIntegral_const, smul_eq_mul, hmass]
        have h1 : ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) ≤
            ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν := by
          rw [← hc]
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
              isCompact_Icc) measurableSet_Icc (fun t ht => ?_)
          apply Real.exp_le_exp.mpr
          have hnp : 0 ≤ (n : ℝ) * P / 4 := by positivity
          nlinarith [ht.1]
        nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
      have hlog := Real.log_le_log (Real.exp_pos _) hlb
      rw [Real.log_exp] at hlog
      unfold G_LP_n
      have hmul : -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) ≤
          -(1 / (n : ℝ)) * (-(n : ℝ) * P / 2) :=
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      have hrew : -(1 / (n : ℝ)) * (-(n : ℝ) * P / 2) = P / 2 := by field_simp [hnR.ne']
      linarith
    exact le_liminf_of_le hbdd_G.isCoboundedUnder_ge hev_G
  -- G_LP_minus ≤ G_LP_plus for all R > 0
  have hGLP_le : ∀ R : ℝ, 0 < R → G_LP_minus hD.p R P ≤ G_LP_plus hD.p R P := by
    intro R hR
    have hdirac_soft : ∀ (n : ℕ), 1 ≤ n →
        IsSoftFeasible (hD.p n) (Mn n R) (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) ∧
        ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂
          (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) = (Mn n R : ℝ) - 1 := by
      intro n hn
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hM1 : 0 ≤ (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hfin : IsFiniteMeasure (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac (1 : ℝ)) := ⟨by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
      constructor
      · refine ⟨hfin, ?_, ?_, ?_⟩
        · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
          have h1c : (1 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ := by simp
          simp [h1c]
        · simp only [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
          simp [h1, ENNReal.toReal_ofReal hM1]
        · intro j _
          have hint : ∫ t in Set.Icc (-1 : ℝ) 1, hD.p n j t ∂
              (ENNReal.ofReal ((Mn n R : ℝ) - 1) • Measure.dirac 1) = ((Mn n R : ℝ) - 1) * hD.p n j 1 := by
            simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1, smul_eq_mul]
            rw [restrict_dirac_Icc, integral_dirac]
          rw [hint, hD.p_one n j, mul_one]; linarith
      · simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM1, smul_eq_mul]
        rw [restrict_dirac_Icc, integral_dirac]; simp
    refine liminf_le_limsup ?_ ?_
    · refine ⟨P / 2, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ S_LP (hD.p n) n (Mn n R) P := by
        refine le_csInf ⟨_, _, (hdirac_soft n hn).1, rfl⟩ ?_
        rintro e ⟨ν, ⟨hfin, _, hmass, _⟩, rfl⟩
        haveI : IsFiniteMeasure ν := hfin
        have hM1 : (1 : ℝ) ≤ (Mn n R : ℝ) - 1 := by
          have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
          linarith
        have hc : ∫ _t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 2) ∂ν =
            ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) := by
          rw [setIntegral_const, smul_eq_mul, hmass]
        have h1 : ((Mn n R : ℝ) - 1) * Real.exp (-(n : ℝ) * P / 2) ≤
            ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν := by
          rw [← hc]
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
              isCompact_Icc) measurableSet_Icc (fun t ht => ?_)
          apply Real.exp_le_exp.mpr
          have hnp : 0 ≤ (n : ℝ) * P / 4 := by positivity
          nlinarith [ht.1]
        nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
      have hlog := Real.log_le_log (Real.exp_pos _) hlb
      rw [Real.log_exp] at hlog
      unfold G_LP_n
      have hmul : -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) ≤
          -(1 / (n : ℝ)) * (-(n : ℝ) * P / 2) :=
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      have hrew : -(1 / (n : ℝ)) * (-(n : ℝ) * P / 2) = P / 2 := by field_simp [hnR.ne']
      linarith
    · refine ⟨-R, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hS_ub : S_LP (hD.p n) n (Mn n R) P ≤ Real.exp ((n : ℝ) * R) := by
        have hbdd : BddBelow { e : ℝ | ∃ ν : Measure ℝ, IsSoftFeasible (hD.p n) (Mn n R) ν ∧
            e = ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * P / 4 * (1 - t)) ∂ν } :=
          ⟨0, by rintro e ⟨ν, _, rfl⟩; exact setIntegral_nonneg measurableSet_Icc (fun _ _ => (Real.exp_pos _).le)⟩
        have h1 : S_LP (hD.p n) n (Mn n R) P ≤ (Mn n R : ℝ) - 1 := by
          rw [← (hdirac_soft n hn).2]
          exact csInf_le hbdd ⟨_, (hdirac_soft n hn).1, rfl⟩
        have h3 : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
          have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le; unfold Mn; linarith
        linarith
      unfold G_LP_n
      rcases le_or_gt (S_LP (hD.p n) n (Mn n R) P) 0 with hle0 | hpos
      · have hS0 : S_LP (hD.p n) n (Mn n R) P = 0 := by
          refine le_antisymm hle0 (le_csInf ⟨_, _, (hdirac_soft n hn).1, rfl⟩ ?_)
          rintro e ⟨ν, _, rfl⟩; exact setIntegral_nonneg measurableSet_Icc (fun _ _ => (Real.exp_pos _).le)
        rw [hS0, Real.log_zero, mul_zero]; linarith
      · have hlog := (Real.log_le_log hpos hS_ub).trans (by rw [Real.log_exp])
        have hmul : -(1 / (n : ℝ)) * ((n : ℝ) * R) ≤ -(1 / (n : ℝ)) * Real.log (S_LP (hD.p n) n (Mn n R) P) :=
          mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
        have hrew : -(1 / (n : ℝ)) * ((n : ℝ) * R) = -R := by field_simp [hnR.ne']
        linarith
  have hu_t : Tendsto uScale (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hdiv : Tendsto (fun R : ℝ => R / Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hinv))
    have h := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at h
    exact h
  have hRu_t : Tendsto (fun R : ℝ => R / uScale R) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hprod : Tendsto (fun R : ℝ => R * Real.log (1 / R)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp hinv
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with R hR0
      have hR0' : 0 < R := Set.mem_Ioi.mp hR0
      simp only [Function.comp_apply]
      field_simp [hR0'.ne']
    have hsq : Tendsto (fun R : ℝ => Real.sqrt (R * Real.log (1 / R))) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hprod
      rw [Real.sqrt_zero] at h
      exact h
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0']
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold uScale
    have hu_pos : 0 < Real.sqrt (R / Real.log (1 / R)) := Real.sqrt_pos.mpr (div_pos hR0' hlog)
    rw [eq_div_iff hu_pos.ne', ← Real.sqrt_mul (mul_nonneg hR0'.le hlog.le)]
    have hmul : R * Real.log (1 / R) * (R / Real.log (1 / R)) = R ^ 2 := by
      field_simp [hlog.ne']
    rw [hmul, Real.sqrt_sq hR0'.le]
  have hlb_ev : ∀ b : ℝ, 0 < b → b < 2 →
      ∀ᶠ R : ℝ in 𝓝[>] 0, a * b ≤ (a - G_LP_plus hD.p R P) / uScale R := by
    intro b hb0 hb2
    have hU := (tendsto_U_KL_and_J_SCW hb0).1
    have hb2_lt : b ^ 2 / 4 < 1 := by nlinarith
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
      hu_t.eventually (gt_mem_nhds (div_pos one_pos hb0)),
      hU.eventually (gt_mem_nhds hb2_lt)] with R hR0 hR1 hu_small hU_lt
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0]
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
    have hs0 : 0 < b * uScale R := mul_pos hb0 hu_pos
    have hs1 : b * uScale R < 1 := by
      have := (lt_div_iff₀ hb0).mp hu_small; linarith
    have hUR : U_KL (b * uScale R) < R := (div_lt_one hR0).mp hU_lt
    have hub := hGLP_ub hR0 hs0 hs1 hUR
    rw [le_div_iff₀ hu_pos]; nlinarith
  have hub_ev : ∀ b : ℝ, 2 * Real.sqrt 2 < b →
      ∀ᶠ R : ℝ in 𝓝[>] 0, (a - G_LP_minus hD.p R P) / uScale R ≤ a * b + R / uScale R := by
    intro b hb
    have hb0 : 0 < b := lt_trans (by positivity) hb
    have hUJ := (tendsto_U_KL_and_J_SCW hb0).2
    have hb2_gt : 1 < b ^ 2 / 8 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h1 : (2 * Real.sqrt 2) ^ 2 < b ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
      hu_t.eventually (gt_mem_nhds (div_pos one_pos hb0)),
      hUJ.eventually (lt_mem_nhds hb2_gt)] with R hR0 hR1 hu_small hUJ_gt
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0']
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0' hlog)
    have hs0 : 0 < b * uScale R := mul_pos hb0 hu_pos
    have hs1 : b * uScale R < 1 := by
      have := (lt_div_iff₀ hb0).mp hu_small; linarith
    have hRS : R < (U_KL (b * uScale R) + J_SCW (b * uScale R)) / 2 := by
      have h1 := (one_lt_div (by positivity : 0 < 2 * R)).mp hUJ_gt
      linarith
    have hlb := hGLP_lb hR0 hs0 hs1 hRS
    rw [div_le_iff₀ hu_pos]
    have hrew : (a * b + R / uScale R) * uScale R = a * b * uScale R + R := by
      field_simp [hu_pos.ne']
    linarith
  have hbdd_m : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun R => (a - G_LP_minus hD.p R P) / uScale R) ∧
      IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun R => (a - G_LP_minus hD.p R P) / uScale R) := by
    constructor
    · refine ⟨a * 4 + 1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [hub_ev 4 (by have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                                   linarith), hRu_t.eventually (gt_mem_nhds one_pos)] with R h1 h2
      linarith
    · refine ⟨a * 1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
        hlb_ev 1 one_pos (by norm_num)] with R hR0 hR1 h1
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [hGLP_le R hR0]) hu_pos.le)
  have hbdd_p : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun R => (a - G_LP_plus hD.p R P) / uScale R) ∧
      IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun R => (a - G_LP_plus hD.p R P) / uScale R) := by
    constructor
    · refine ⟨a * 4 + 1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
        hub_ev 4 (by have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                     linarith), hRu_t.eventually (gt_mem_nhds one_pos)] with R hR0 hR1 h1 h2
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      have hle_num : a - G_LP_plus hD.p R P ≤ a - G_LP_minus hD.p R P := by linarith [hGLP_le R hR0]
      exact (div_le_div_of_nonneg_right hle_num hu_pos.le).trans (by linarith)
    · exact ⟨a * 1, Filter.eventually_map.mpr (hlb_ev 1 one_pos (by norm_num))⟩
  have hli_p : 2 * a ≤ liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) := by
    by_contra hlt; push Not at hlt
    set b := 2 - min 1 ((2 * a - liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0)) / (2 * a)) with hb_def
    have hb0 : 0 < b := by
      have : min 1 ((2 * a - liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0)) / (2 * a)) ≤ 1 :=
        min_le_left _ _
      linarith
    have hb2 : b < 2 := by
      have : 0 < min 1 ((2 * a - liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0)) / (2 * a)) :=
        lt_min one_pos (div_pos (by linarith) (by linarith))
      linarith
    have hle := le_liminf_of_le hbdd_p.1.isCoboundedUnder_ge (hlb_ev b hb0 hb2)
    have h1 : a * b > liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) := by
      have hm : min 1 ((2 * a - liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0)) / (2 * a)) ≤
          (2 * a - liminf (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0)) / (2 * a) := min_le_right _ _
      have hm2 := (le_div_iff₀ (by linarith : 0 < 2 * a)).mp hm
      nlinarith
    linarith
  have hli_m : 2 * a ≤ liminf (fun R => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) := by
    refine hli_p.trans (liminf_le_liminf ?_ hbdd_p.2 hbdd_m.1.isCoboundedUnder_ge)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0]
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    exact div_le_div_of_nonneg_right (by linarith [hGLP_le R hR0]) (Real.sqrt_pos.mpr (div_pos hR0 hlog)).le
  have hls_m : limsup (fun R => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) ≤ 2 * Real.sqrt 2 * a := by
    by_contra hgt; push Not at hgt
    set ε := (limsup (fun R => (a - G_LP_minus hD.p R P) / uScale R) (𝓝[>] 0) - 2 * Real.sqrt 2 * a) / 3 with hε_def
    have hε : 0 < ε := by linarith
    set b := 2 * Real.sqrt 2 + ε / a with hb_def
    have hb : 2 * Real.sqrt 2 < b := by linarith [div_pos hε ha]
    have hev : ∀ᶠ R : ℝ in 𝓝[>] 0, (a - G_LP_minus hD.p R P) / uScale R ≤ a * b + ε := by
      filter_upwards [hub_ev b hb, hRu_t.eventually (gt_mem_nhds hε)] with R h1 h2
      linarith
    have hle := limsup_le_of_le hbdd_m.2.isCoboundedUnder_le hev
    have hab : a * b = 2 * Real.sqrt 2 * a + ε := by rw [hb_def]; field_simp [ha.ne']
    linarith
  have hls_p : limsup (fun R => (a - G_LP_plus hD.p R P) / uScale R) (𝓝[>] 0) ≤ 2 * Real.sqrt 2 * a := by
    refine (limsup_le_limsup ?_ hbdd_p.2.isCoboundedUnder_le hbdd_m.1).trans hls_m
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0]
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    exact div_le_div_of_nonneg_right (by linarith [hGLP_le R hR0]) (Real.sqrt_pos.mpr (div_pos hR0 hlog)).le
  have hEex_asymp : Tendsto (fun R : ℝ => (a - Eex R P) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -u) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have h2 := h1.exp
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2 using 1; simp
    have hslope := hd.tendsto_slope_zero_right
    have h2R : Tendsto (fun R : ℝ => 2 * R) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun R : ℝ => 2 * R) (𝓝[>] 0) (𝓝 (2 * 0)) :=
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul (2 : ℝ)
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with R hR
        exact mul_pos (by norm_num : (0 : ℝ) < 2) (Set.mem_Ioi.mp hR)
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp (hslope.comp h2R)
    rw [Real.sqrt_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR0
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    unfold Eex awgnExpurgatedExponent
    simp only [Function.comp_apply, sub_zero, Real.exp_zero, sub_self, neg_zero, smul_eq_mul, zero_add]
    have hrew : a - P / 4 * (1 - Real.sqrt (1 - Real.exp (-2 * R))) = a * Real.sqrt (1 - Real.exp (-2 * R)) := by
      simp only [a]; ring
    rw [hrew, mul_div_mul_left _ _ ha.ne', ← Real.sqrt_div (by linarith [Real.exp_lt_one_iff.mpr (show -2 * R < 0 by linarith)])]
    congr 1; field_simp [hR0'.ne']
  have hu_div_sqrt : Tendsto (fun R : ℝ => uScale R / Real.sqrt (2 * R)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by simpa [one_div] using tendsto_inv_nhdsGT_zero
    have h0 : Tendsto (fun R : ℝ => (2 * Real.log (1 / R))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hsq := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1)))] with R hR0 hR1
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hlog : 0 < Real.log (1 / R) := by
      apply Real.log_pos; rw [one_lt_div hR0']
      exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold uScale
    simp only [Function.comp_apply]
    rw [← Real.sqrt_div (div_nonneg hR0'.le hlog.le)]
    congr 1; field_simp [hR0'.ne', hlog.ne']
  have hGLP_o : ∀ G : ℝ → ℝ,
      (∀ᶠ R in 𝓝[>] 0, a ≤ (a - G R) / uScale R) →
      (∀ᶠ R in 𝓝[>] 0, (a - G R) / uScale R ≤ a * 4 + 1) →
      Tendsto (fun R : ℝ => (a - G R) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 0) := by
    intro G hlo hhi
    have hup : Tendsto (fun R : ℝ => ((a * 4 + 1) / a) * (uScale R / Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hu_div_sqrt.const_mul ((a * 4 + 1) / a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))), hlo] with R hR0 hR1 h1
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      have hnn : 0 ≤ a - G R := by
        have := (le_div_iff₀ hu_pos).mp h1; nlinarith
      exact div_nonneg hnn (by positivity)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))), hhi] with R hR0 hR1 h1
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      have hle : a - G R ≤ (a * 4 + 1) * uScale R := (div_le_iff₀ hu_pos).mp h1
      have hrew : (a * 4 + 1) / a * (uScale R / Real.sqrt (2 * R)) =
          ((a * 4 + 1) * uScale R) / (a * Real.sqrt (2 * R)) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hle (by positivity)
  have ho_m := hGLP_o (fun R => G_LP_minus hD.p R P)
    (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
        hlb_ev 1 one_pos (by norm_num)] with R hR0 hR1 h1
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      have hle_num : a - G_LP_plus hD.p R P ≤ a - G_LP_minus hD.p R P := by linarith [hGLP_le R hR0]
      have h2 := h1.trans (div_le_div_of_nonneg_right hle_num hu_pos.le)
      linarith)
    (by
      filter_upwards [hub_ev 4 (by have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                                   linarith), hRu_t.eventually (gt_mem_nhds one_pos)] with R h1 h2
      linarith)
  have ho_p := hGLP_o (fun R => G_LP_plus hD.p R P)
    (by
      filter_upwards [hlb_ev 1 one_pos (by norm_num)] with R h1; linarith)
    (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1))),
        hub_ev 4 (by have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                     linarith), hRu_t.eventually (gt_mem_nhds one_pos)] with R hR0 hR1 h1 h2
      have hlog : 0 < Real.log (1 / R) := by
        apply Real.log_pos; rw [one_lt_div hR0]
        exact hR1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hu_pos : 0 < uScale R := Real.sqrt_pos.mpr (div_pos hR0 hlog)
      have hle_num : a - G_LP_plus hD.p R P ≤ a - G_LP_minus hD.p R P := by linarith [hGLP_le R hR0]
      exact (div_le_div_of_nonneg_right hle_num hu_pos.le).trans (by linarith))
  have hratio (G : ℝ → ℝ)
      (ho : Tendsto (fun R : ℝ => (a - G R) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun R : ℝ => (G R - Eex R P) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 1) := by
    have hsub := hEex_asymp.sub ho
    rw [sub_zero] at hsub
    exact hsub.congr (fun R => by ring)
  have hpositive (G : ℝ → ℝ)
      (ht : Tendsto (fun R : ℝ => (G R - Eex R P) / (a * Real.sqrt (2 * R))) (𝓝[>] 0) (𝓝 1)) :
      ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < G R - Eex R P := by
    filter_upwards [ht.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with R hratio hR
    have hRpos : 0 < R := hR
    exact (div_pos_iff_of_pos_right (by positivity)).mp hratio
  have hratio_m := hratio (fun R => G_LP_minus hD.p R P) ho_m
  have hratio_p := hratio (fun R => G_LP_plus hD.p R P) ho_p
  exact ⟨⟨hli_m, liminf_le_limsup hbdd_m.1 hbdd_m.2, hls_m,
      hli_p, liminf_le_limsup hbdd_p.1 hbdd_p.2, hls_p⟩,
    hratio_m, hratio_p, hpositive _ hratio_m, hpositive _ hratio_p⟩

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
