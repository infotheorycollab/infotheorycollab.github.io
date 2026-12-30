import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.PairSlice

/-!
# The charge of coordinate `j` (Lemma 6, equations (charge-j) and the
derivative bound)

With `T_ij = E[Z k²]` the expected squared local covariance of `(X_i, X_j)`:

* `charge_upper`: `E[(m_i - α_ij)²] ≤ u²/(1-u) · T_ij` when every label in
  the support has reliability at most `u < 1`;
* `charge_lower`: `ν(a₀) c (1-t) t²/4 · T_ij ≤ E[m_j²(1 - m_j²)]` when label
  `a₀` has reliability `t`;
* `deriv_term_abs`: along a path of laws supported on reliabilities `≤ u`,
  the derivative of `E[m_i²]` through coordinate `j ≠ i` is at most
  `u²/(1-u) · T_ij` in absolute value, and through `j = i` it vanishes.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Charge

open CodeModel Interp LocalPair PairSlice Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

variable {r : K → ℝ} {ν : K → ℝ} {i j : Fin ℓ}

/-- `T_ij = E[Z k²]`, sliced at `i, j` with reference output `o₀`. -/
noncomputable def covT (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ)
    (o₀ : K × ZMod 2) : ℝ :=
  ∑ ω, if ω i = o₀ ∧ ω j = o₀ then lw2 ν i j ω / Fintype.card C *
    covSq (mZ r C i j ω) (mI r C i j ω) (mJ r C i j ω) (mIJ r C i j ω) else 0

theorem lw2_nonneg (hν : LawOK ν) (ω : Obs ℓ K) : 0 ≤ lw2 ν i j ω :=
  Finset.prod_nonneg fun k _ => hν.1 _

theorem slice_weight_nonneg (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    0 ≤ lw2 ν i j ω / Fintype.card C :=
  div_nonneg (lw2_nonneg hν ω) (card_code_pos C).le

theorem covT_nonneg (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ))
    (o₀ : K × ZMod 2) : 0 ≤ covT ν r C i j o₀ := by
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · refine mul_nonneg (slice_weight_nonneg hν C ω) (covSq_nonneg ?_)
    simpa using mom_cells (i := i) (j := j) hr C ω 0 0 (by simp) (by simp)
  · exact le_refl 0

/-- Moment bounds used when `Z = 0`. -/
theorem mom_zero (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K)
    (hZ : mZ r C i j ω = 0) : mI r C i j ω = 0 ∧ mJ r C i j ω = 0 := by
  have h1 := mom_cells (i := i) (j := j) hr C ω 1 0 (by simp) (by simp)
  have h2 := mom_cells (i := i) (j := j) hr C ω (-1) 0 (by simp) (by simp)
  have h3 := mom_cells (i := i) (j := j) hr C ω 0 1 (by simp) (by simp)
  have h4 := mom_cells (i := i) (j := j) hr C ω 0 (-1) (by simp) (by simp)
  rw [hZ] at h1 h2 h3 h4
  constructor <;> linarith

theorem mZ_nonneg (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    0 ≤ mZ r C i j ω := by
  simpa using mom_cells (i := i) (j := j) hr C ω 0 0 (by simp) (by simp)

theorem label_var {Z XI XJ XIJ : ℝ} (hZ : 0 < Z) (ρ : ℝ) :
    ∑ s : ZMod 2, (Z + ρ * sgn s * XJ) / 2 *
      ((XI + ρ * sgn s * XIJ) / (Z + ρ * sgn s * XJ) - XI / Z) ^ 2 =
        Z * varAt (XI / Z) (XJ / Z) (XIJ / Z) ρ := by
  have h := two_sign_var hZ (XI / Z) (XJ / Z) (XIJ / Z) ρ
  simp only [div_mul_cancel₀ _ hZ.ne'] at h
  exact h

theorem label_second {Z XI XJ XIJ : ℝ} (hZ : 0 < Z) (ρ : ℝ)
    (hc : Cells (XI / Z) (XJ / Z) (XIJ / Z)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ s : ZMod 2, (Z + ρ * sgn s * XJ) / 2 *
      ((XI + ρ * sgn s * XIJ) / (Z + ρ * sgn s * XJ)) ^ 2 =
        Z * ((XI / Z) ^ 2 + varAt (XI / Z) (XJ / Z) (XIJ / Z) ρ) := by
  have h := two_sign_second hZ (XI / Z) (XJ / Z) (XIJ / Z) ρ hc hρ0 hρ1
  simp only [div_mul_cancel₀ _ hZ.ne'] at h
  exact h

theorem label_soft {Z XI XJ XIJ : ℝ} (hZ : 0 < Z) (t : ℝ) :
    ∑ s : ZMod 2, (Z + t * sgn s * XI) / 2 *
      g ((XJ + t * sgn s * XIJ) / (Z + t * sgn s * XI)) =
        Z * ((1 + t * (XI / Z)) / 2 * g ((XJ / Z + t * (XIJ / Z)) / (1 + t * (XI / Z))) +
          (1 - t * (XI / Z)) / 2 * g ((XJ / Z - t * (XIJ / Z)) / (1 - t * (XI / Z)))) := by
  have h := two_sign_soft hZ (XI / Z) (XJ / Z) (XIJ / Z) t
  simp only [div_mul_cancel₀ _ hZ.ne'] at h
  exact h

/-- Splitting a sum over outputs into labels and signs. -/
theorem sum_obs (Φ : K × ZMod 2 → ℝ) : ∑ o : K × ZMod 2, Φ o = ∑ a, ∑ s : ZMod 2, Φ (a, s) :=
  Fintype.sum_prod_type _

theorem covSq_eq {Z XI XJ XIJ : ℝ} :
    covSq Z XI XJ XIJ = Z * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 := rfl

/-- **Upper charge bound.** -/
theorem charge_upper (hij : i ≠ j) (hν : LawOK ν) (hr : RelOK r) {u : ℝ} (hu : u < 1)
    (hsupp : ∀ a, ν a ≠ 0 → r a ≤ u) (C : Submodule (ZMod 2) (Word ℓ)) (o₀ : K × ZMod 2) :
    expect ν r C (fun ω => (ext r C i ω - alpha2 r C i j ω) ^ 2) ≤
      u ^ 2 / (1 - u) * covT ν r C i j o₀ := by
  rw [expect_pair hij C o₀, covT, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  swap
  · simp
  set Z := mZ r C i j ω
  set XI := mI r C i j ω
  set XJ := mJ r C i j ω
  set XIJ := mIJ r C i j ω
  have hw := slice_weight_nonneg (i := i) (j := j) hν C ω
  have hu0 : 0 < 1 - u := by linarith
  have hZ0 : 0 ≤ Z := mZ_nonneg hr C ω
  have hF : ∀ oi oj : K × ZMod 2, (ext r C i (upd2 ω i j oi oj) - alpha2 r C i j (upd2 ω i j oi oj)) ^ 2
      = ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ) - XI / Z) ^ 2 := by
    intro oi oj
    rw [ext_i_upd2 hij, alpha2_upd2 hij, alpha2_eq hij]
  simp_rw [hF]
  have hin : ∑ oi : K × ZMod 2, ∑ oj : K × ZMod 2, ν oi.1 * ν oj.1 * pw Z XI XJ XIJ (sr r oi) (sr r oj) *
      ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ) - XI / Z) ^ 2 =
      ∑ a, ν a * ∑ s : ZMod 2, (Z + r a * sgn s * XJ) / 2 *
        ((XI + r a * sgn s * XIJ) / (Z + r a * sgn s * XJ) - XI / Z) ^ 2 := by
    rw [(inner_blind_i (r := r) ν hν.2 Z XI XJ XIJ
      (fun oj => ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ) - XI / Z) ^ 2) :), sum_obs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [sr]; ring
  rw [hin]
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hc := cells_of_mom hZ (fun σ₁ σ₂ h₁ h₂ => mom_cells (i := i) (j := j) hr C ω σ₁ σ₂ h₁ h₂)
    have hle : ∑ a, ν a * ∑ s : ZMod 2, (Z + r a * sgn s * XJ) / 2 *
        ((XI + r a * sgn s * XIJ) / (Z + r a * sgn s * XJ) - XI / Z) ^ 2 ≤
        ∑ a, ν a * (u ^ 2 / (1 - u) * covSq Z XI XJ XIJ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [label_var hZ]
      by_cases ha : ν a = 0
      · simp [ha]
      · have hra := hsupp a ha
        have hr0 := (hr a).1
        have hv := local_upper hc hr0 hra hu
        refine mul_le_mul_of_nonneg_left ?_ (hν.1 a)
        rw [covSq_eq]
        have hsq : r a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hra 2
        have hk := sq_nonneg (XIJ / Z - XI / Z * (XJ / Z))
        calc Z * varAt (XI / Z) (XJ / Z) (XIJ / Z) (r a)
            ≤ Z * (r a ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u)) :=
              mul_le_mul_of_nonneg_left hv hZ.le
          _ ≤ Z * (u ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u)) := by
              refine mul_le_mul_of_nonneg_left ?_ hZ.le
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hk) hu0.le
          _ = u ^ 2 / (1 - u) * (Z * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2) := by ring
    rw [← Finset.sum_mul, hν.2, one_mul] at hle
    calc lw2 ν i j ω / Fintype.card C * _ ≤ lw2 ν i j ω / Fintype.card C *
          (u ^ 2 / (1 - u) * covSq Z XI XJ XIJ) := mul_le_mul_of_nonneg_left hle hw
      _ = u ^ 2 / (1 - u) * (lw2 ν i j ω / Fintype.card C * covSq Z XI XJ XIJ) := by ring
  · have hXJ : XJ = 0 := (mom_zero (i := i) (j := j) hr C ω hZ.symm).2
    rw [← hZ, hXJ]
    simp only [zero_add, mul_zero, zero_div, zero_mul, Finset.sum_const_zero, mul_zero]
    have h2 : (0 : ℝ) ≤ u ^ 2 / (1 - u) := div_nonneg (sq_nonneg u) hu0.le
    exact mul_nonneg h2 (mul_nonneg hw (by simp [covSq]))

theorem g_nonneg_of_abs {m : ℝ} (hm : |m| ≤ 1) : 0 ≤ g m := by
  unfold g
  have : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
  exact mul_nonneg (sq_nonneg m) (by linarith)

/-- **Lower charge bound.** -/
theorem charge_lower (hij : i ≠ j) (hν : LawOK ν) (hr : RelOK r) {a₀ : K} {t : ℝ}
    (ht : r a₀ = t) (ht0 : 0 < t) (ht1 : t < 1) (C : Submodule (ZMod 2) (Word ℓ))
    (o₀ : K × ZMod 2) :
    ν a₀ * (cst t * (1 - t) * t ^ 2 / 4) * covT ν r C i j o₀ ≤
      expect ν r C (fun ω => g (ext r C j ω)) := by
  rw [expect_pair hij C o₀, covT, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  swap
  · simp
  set Z := mZ r C i j ω
  set XI := mI r C i j ω
  set XJ := mJ r C i j ω
  set XIJ := mIJ r C i j ω
  have hw := slice_weight_nonneg (i := i) (j := j) hν C ω
  have hZ0 : 0 ≤ Z := mZ_nonneg hr C ω
  have hF : ∀ oi oj : K × ZMod 2, g (ext r C j (upd2 ω i j oi oj)) =
      g ((XJ + sr r oi * XIJ) / (Z + sr r oi * XI)) := by
    intro oi oj; rw [ext_j_upd2 hij]
  have hgnn : ∀ oi : K × ZMod 2, 0 ≤ g ((XJ + sr r oi * XIJ) / (Z + sr r oi * XI)) := by
    intro oi
    have := abs_ext_le hr C j (upd2 ω i j oi o₀)
    rw [ext_j_upd2 hij] at this
    exact g_nonneg_of_abs this
  have hpw : ∀ oi : K × ZMod 2, 0 ≤ (Z + sr r oi * XI) / 2 := by
    intro oi
    have hs : |sr r oi| ≤ 1 := by
      unfold sr; rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (hr _).1]; exact (hr _).2
    have := mom_cells (i := i) (j := j) hr C ω (sr r oi) 0 hs (by simp)
    simp only [zero_mul, add_zero, mul_zero] at this
    linarith
  simp_rw [hF]
  rw [(inner_blind_j (r := r) hν.2 Z XI XJ XIJ
    (fun oi => g ((XJ + sr r oi * XIJ) / (Z + sr r oi * XI))) :), sum_obs]
  have hterm : ∀ a, 0 ≤ ν a * ∑ s : ZMod 2, (Z + sr r (a, s) * XI) / 2 *
      g ((XJ + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XI)) := by
    intro a
    refine mul_nonneg (hν.1 a) (Finset.sum_nonneg fun s _ => mul_nonneg (hpw _) (hgnn _))
  have hsingle := Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ a₀)
  have hrw : ∑ a, ∑ s : ZMod 2, ν (a, s).1 * ((Z + sr r (a, s) * XI) / 2) *
      g ((XJ + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XI)) =
      ∑ a, ν a * ∑ s : ZMod 2, (Z + sr r (a, s) * XI) / 2 *
        g ((XJ + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XI)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hrw]
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hc := cells_of_mom hZ (fun σ₁ σ₂ h₁ h₂ => mom_cells (i := i) (j := j) hr C ω σ₁ σ₂ h₁ h₂)
    have hloc := local_lower hc ht0 ht1
    have e₀ : ∑ s : ZMod 2, (Z + sr r (a₀, s) * XI) / 2 *
        g ((XJ + sr r (a₀, s) * XIJ) / (Z + sr r (a₀, s) * XI)) =
        Z * ((1 + t * (XI / Z)) / 2 * g ((XJ / Z + t * (XIJ / Z)) / (1 + t * (XI / Z))) +
          (1 - t * (XI / Z)) / 2 * g ((XJ / Z - t * (XIJ / Z)) / (1 - t * (XI / Z)))) := by
      rw [← label_soft hZ t]
      simp only [sr, ht]
    rw [e₀] at hsingle
    have hlow : ν a₀ * (cst t * (1 - t) * t ^ 2 / 4) * covSq Z XI XJ XIJ ≤
        ν a₀ * (Z * ((1 + t * (XI / Z)) / 2 * g ((XJ / Z + t * (XIJ / Z)) / (1 + t * (XI / Z))) +
          (1 - t * (XI / Z)) / 2 * g ((XJ / Z - t * (XIJ / Z)) / (1 - t * (XI / Z))))) := by
      rw [covSq_eq]
      have := mul_le_mul_of_nonneg_left hloc hZ.le
      have h2 := mul_le_mul_of_nonneg_left this (hν.1 a₀)
      calc ν a₀ * (cst t * (1 - t) * t ^ 2 / 4) * (Z * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2)
          = ν a₀ * (Z * (cst t * (1 - t) * t ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / 4)) := by
            ring
        _ ≤ _ := h2
    calc ν a₀ * (cst t * (1 - t) * t ^ 2 / 4) * (lw2 ν i j ω / Fintype.card C * covSq Z XI XJ XIJ)
        = lw2 ν i j ω / Fintype.card C * (ν a₀ * (cst t * (1 - t) * t ^ 2 / 4) *
            covSq Z XI XJ XIJ) := by ring
      _ ≤ lw2 ν i j ω / Fintype.card C * _ :=
          mul_le_mul_of_nonneg_left (hlow.trans hsingle) hw
  · have hcz : covSq Z XI XJ XIJ = 0 := by rw [covSq_eq, ← hZ, zero_mul]
    rw [hcz, mul_zero, mul_zero]
    exact mul_nonneg hw (Finset.sum_nonneg fun a _ => hterm a)

/-- The derivative of `E[m_i²]` through coordinate `i` itself vanishes. -/
theorem deriv_term_self (hν : LawOK ν) (hr : RelOK r) (d : K → ℝ) (hd : ∑ a, d a = 0)
    (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) :
    ∑ ω, d (ω i).1 * lwRest ν i ω * (mass r ∅ C ω / Fintype.card C * ext r C i ω ^ 2) = 0 := by
  obtain ⟨o₀⟩ := nonempty_obs hν
  rw [sum_dlw_slice ν d i o₀]
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs
  · have h : ∑ o : K × ZMod 2, d o.1 * (mass r ∅ C (Function.update ω i o) / Fintype.card C *
        ext r C i (Function.update ω i o) ^ 2) =
        ext r C i ω ^ 2 / Fintype.card C * ∑ a, d a * ∑ s : ZMod 2,
          mass r ∅ C (Function.update ω i (a, s)) := by
      rw [sum_obs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ext_update]; ring
    rw [h]
    have hs : ∀ a, ∑ s : ZMod 2, mass r ∅ C (Function.update ω i (a, s)) = massR r C i ω := by
      intro a
      simp_rw [mass_update_obs hr C i ω a, ← Finset.sum_mul]
      have := bsw_sum (r a * ext r C i ω) 0
      simp only [add_zero] at this
      rw [this, one_mul]
    simp_rw [hs, ← Finset.sum_mul, hd, zero_mul, mul_zero]
  · rfl

/-- **Derivative through coordinate `j ≠ i`.** -/
theorem deriv_term_abs (hij : i ≠ j) {ν₀ ν₁ : K → ℝ} (hν : LawOK ν) (hr : RelOK r)
    {u : ℝ} (hu : u < 1) (hs₀ : ∀ a, ν₀ a ≠ 0 → r a ≤ u) (hs₁ : ∀ a, ν₁ a ≠ 0 → r a ≤ u)
    (h₀ : LawOK ν₀) (h₁ : LawOK ν₁) (C : Submodule (ZMod 2) (Word ℓ)) (o₀ : K × ZMod 2) :
    |∑ ω, (ν₁ (ω j).1 - ν₀ (ω j).1) * lwRest ν j ω *
        (mass r ∅ C ω / Fintype.card C * ext r C i ω ^ 2)| ≤
      u ^ 2 / (1 - u) * covT ν r C i j o₀ := by
  rw [sum_pair_split hij o₀, covT, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  split_ifs with hω
  swap
  · simp
  set Z := mZ r C i j ω
  set XI := mI r C i j ω
  set XJ := mJ r C i j ω
  set XIJ := mIJ r C i j ω
  have hw := slice_weight_nonneg (i := i) (j := j) hν C ω
  have hu0 : 0 < 1 - u := by linarith
  have hZ0 : 0 ≤ Z := mZ_nonneg hr C ω
  have hF : ∀ oi oj : K × ZMod 2,
      (ν₁ (upd2 ω i j oi oj j).1 - ν₀ (upd2 ω i j oi oj j).1) * lwRest ν j (upd2 ω i j oi oj) *
        (mass r ∅ C (upd2 ω i j oi oj) / Fintype.card C * ext r C i (upd2 ω i j oi oj) ^ 2) =
      lw2 ν i j ω / Fintype.card C * (ν oi.1 * (ν₁ oj.1 - ν₀ oj.1) *
        pw Z XI XJ XIJ (sr r oi) (sr r oj) * ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ)) ^ 2) := by
    intro oi oj
    rw [upd2_j, lwRest_upd2 hij, mass_upd2 hij, ext_i_upd2 hij]
    ring
  simp_rw [hF, ← Finset.mul_sum]
  rw [(inner_blind_i (r := r) (ν := ν) (fun a => ν₁ a - ν₀ a) hν.2 Z XI XJ XIJ
    (fun oj => ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ)) ^ 2) :), sum_obs]
  rw [abs_mul, abs_of_nonneg hw]
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hc := cells_of_mom hZ (fun σ₁ σ₂ h₁ h₂ => mom_cells (i := i) (j := j) hr C ω σ₁ σ₂ h₁ h₂)
    set V : K → ℝ := fun a => varAt (XI / Z) (XJ / Z) (XIJ / Z) (r a)
    set B := u ^ 2 / (1 - u) * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2
    have hB : ∀ a, (ν₀ a ≠ 0 ∨ ν₁ a ≠ 0) → 0 ≤ V a ∧ V a ≤ B := by
      intro a ha
      have hra : r a ≤ u := ha.elim (hs₀ a) (hs₁ a)
      have hr0 := (hr a).1
      refine ⟨varAt_nonneg hc hr0 (lt_of_le_of_lt hra hu), ?_⟩
      have hv := local_upper hc hr0 hra hu
      have hsq : r a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hra 2
      have hk := sq_nonneg (XIJ / Z - XI / Z * (XJ / Z))
      calc V a ≤ r a ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u) := hv
        _ ≤ u ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hk) hu0.le
        _ = B := by ring
    have hterm : ∀ a, ∑ s : ZMod 2, (ν₁ (a, s).1 - ν₀ (a, s).1) *
        ((Z + sr r (a, s) * XJ) / 2) * ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 =
        Z * (XI / Z) ^ 2 * (ν₁ a - ν₀ a) + Z * (ν₁ a * V a - ν₀ a * V a) := by
      intro a
      by_cases h0 : ν₀ a = 0 ∧ ν₁ a = 0
      · simp [h0.1, h0.2]
      · have ha : ν₀ a ≠ 0 ∨ ν₁ a ≠ 0 := by tauto
        have hra : r a < 1 := lt_of_le_of_lt (ha.elim (hs₀ a) (hs₁ a)) hu
        have := label_second hZ (r a) hc (hr a).1 hra
        have e : ∑ s : ZMod 2, (Z + sr r (a, s) * XJ) / 2 *
            ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 =
            Z * ((XI / Z) ^ 2 + V a) := by
          simp only [sr]; exact this
        have e2 : ∑ s : ZMod 2, (ν₁ (a, s).1 - ν₀ (a, s).1) * ((Z + sr r (a, s) * XJ) / 2) *
            ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 =
            (ν₁ a - ν₀ a) * ∑ s : ZMod 2, (Z + sr r (a, s) * XJ) / 2 *
              ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [e2, e]; ring
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, h₀.2, h₁.2, sub_self, mul_zero, zero_add, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    have hS : ∀ (μ : K → ℝ), LawOK μ → (∀ a, μ a ≠ 0 → r a ≤ u) →
        0 ≤ ∑ a, μ a * V a ∧ ∑ a, μ a * V a ≤ B := by
      intro μ hμ hsμ
      have hle : ∀ a, 0 ≤ μ a * V a ∧ μ a * V a ≤ μ a * B := by
        intro a
        by_cases hz : μ a = 0
        · simp [hz]
        · have hra := hsμ a hz
          have hV : 0 ≤ V a ∧ V a ≤ B := by
            have hr0 := (hr a).1
            refine ⟨varAt_nonneg hc hr0 (lt_of_le_of_lt hra hu), ?_⟩
            have hv := local_upper hc hr0 hra hu
            have hsq : r a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hra 2
            have hk := sq_nonneg (XIJ / Z - XI / Z * (XJ / Z))
            calc V a ≤ r a ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u) := hv
              _ ≤ u ^ 2 * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2 / (1 - u) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hk) hu0.le
              _ = B := by ring
          exact ⟨mul_nonneg (hμ.1 a) hV.1, mul_le_mul_of_nonneg_left hV.2 (hμ.1 a)⟩
      refine ⟨Finset.sum_nonneg fun a _ => (hle a).1, ?_⟩
      calc ∑ a, μ a * V a ≤ ∑ a, μ a * B := Finset.sum_le_sum fun a _ => (hle a).2
        _ = B := by rw [← Finset.sum_mul, hμ.2, one_mul]
    obtain ⟨a0, a1⟩ := hS ν₀ h₀ hs₀
    obtain ⟨b0, b1⟩ := hS ν₁ h₁ hs₁
    have habs : |Z * (∑ a, ν₁ a * V a - ∑ a, ν₀ a * V a)| ≤ Z * B := by
      rw [abs_mul, abs_of_pos hZ]
      refine mul_le_mul_of_nonneg_left ?_ hZ.le
      rw [abs_le]; constructor <;> linarith
    calc lw2 ν i j ω / Fintype.card C * |Z * (∑ a, ν₁ a * V a - ∑ a, ν₀ a * V a)|
        ≤ lw2 ν i j ω / Fintype.card C * (Z * B) := mul_le_mul_of_nonneg_left habs hw
      _ = u ^ 2 / (1 - u) * (lw2 ν i j ω / Fintype.card C * covSq Z XI XJ XIJ) := by
          rw [covSq_eq]; ring
  · have hXJ : XJ = 0 := (mom_zero (i := i) (j := j) hr C ω hZ.symm).2
    rw [← hZ, hXJ]
    simp only [zero_add, mul_zero, zero_div, zero_mul, Finset.sum_const_zero, abs_zero]
    have h2 : (0 : ℝ) ≤ u ^ 2 / (1 - u) := div_nonneg (sq_nonneg u) hu0.le
    exact mul_nonneg h2 (mul_nonneg hw (by simp [covSq]))

end Charge
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
