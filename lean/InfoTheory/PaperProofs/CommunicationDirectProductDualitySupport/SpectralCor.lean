import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SpectralDyadic
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Exponents
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.DualityCor
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Floor

/-! Corollary 1 (Explicit Spectral Exponent Bounds and Inner Product `IP_n`):
* Part 1 (`spectral_implicit`): `1 - G(e) ≤ (2 + √2) σ 2^(T/2) + (r + 2 e) / (T - 1 - 1 / ln 2)`
  for `e = E_f^{Bob}(r)`, `r ≥ 0`, `T ≥ 3`.
* Part 2 (`spectral_nonasymp`, `spectral_nonasymp_floor`): for `m = ⌊2 log₂(1/σ)⌋ ≥ 15`,
  `α ∈ [0, 1)`, and `k ≥ 1`,
  `-(1/k) log₂ p_k^{Bob}(⌊k α m⌋) ≥ E_f^{Bob}(α m) ≥ χ(1 - α) - η(m)`.
* Part 3 (`ip_spectral_norm`, `ip_neff`, `ip_bracket`, `ip_bracket_floor`):
  for `IP_n` under `U_n × U_n`, `σ = 2^{-n/2}`, `n_eff = n`, and for `n ≥ 15`, `α ∈ [0, 1)`, `k ≥ 1`,
  `χ(1 - α) - η(n) ≤ E_{IP_n}^{Bob}(α n) ≤ 1 - α` and
  `E_{IP_n}^{Bob}(α n) ≤ -(1/k) log₂ p_k^{Bob}(⌊k α n⌋)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-! ### Helper lemmas on `Gfun` -/

lemma Gfun_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Gfun s ≤ Gfun t := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Gfun
  by_cases ht : t ≤ Real.log 2 / 2
  · have hs' : s ≤ Real.log 2 / 2 := hst.trans ht
    rw [if_pos hs', if_pos ht]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · push_neg at ht
    rw [if_neg (not_le.mpr ht)]
    by_cases hs' : s ≤ Real.log 2 / 2
    · rw [if_pos hs']
      have h1 : Real.sqrt (2 * Real.log 2 * s) ≤ s + Real.log 2 / 2 := by
        have := add_sqrt_le_Gfun (h := 0) (d := s) le_rfl hs
        -- Wait: simpler via AM-GM directly
        have hsq : (Real.sqrt (2 * Real.log 2 * s)) ^ 2 = 2 * Real.log 2 * s :=
          Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (s - Real.log 2 / 2), Real.sqrt_nonneg (2 * Real.log 2 * s)]
      linarith
    · rw [if_neg hs']; linarith

lemma Gfun_continuous : Continuous Gfun := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Continuous (fun s : ℝ => Real.sqrt (2 * Real.log 2 * s)) := by fun_prop
  have h2 : Continuous (fun s : ℝ => s + Real.log 2 / 2) := by fun_prop
  unfold Gfun
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun s hs => ?_
  rw [hs]
  have : 2 * Real.log 2 * (Real.log 2 / 2) = (Real.log 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq hL.le]; ring

/-! ### Corollary 1, Part 1 -/

/-- **Corollary 1, Part 1 (`eq:spectral-implicit`).**
For any total Boolean function `f`, product distribution `μX × μY`, rate `r ≥ 0`, and integer
`T ≥ 3`, `e := E_f^{Bob}(r)` satisfies
`1 - G(e) ≤ (2 + √2) σ 2^(T/2) + (r + 2 e) / (T - 1 - 1 / ln 2)`. -/
theorem spectral_implicit [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) {r : ℝ} (hr : 0 ≤ r) (T : ℕ) (hT : 3 ≤ T) :
    let e := Ef f .bobOnly r
    1 - Gfun e ≤ (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
      (r + 2 * e) / ((T : ℝ) - 1 - 1 / Real.log 2) := by
  intro e
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (T : ℝ) - 1 - 1 / Real.log 2 := by
    have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hT3 : (3 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
    have h1 : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hL]; linarith
    linarith
  -- For every `δ > 0`, find `A : AuxSeq (μX.prod μY)` with `max(L, U - r) < e + δ`.
  have happrox : ∀ δ : ℝ, 0 < δ →
      1 - Gfun (e + δ) ≤ (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
        (r + 2 * (e + δ)) / ((T : ℝ) - 1 - 1 / Real.log 2) := by
    intro δ hδ
    have hmu_le : EfMu f .bobOnly (μX.prod μY) r ≤ e := by
      show EfMu f .bobOnly (μX.prod μY) r ≤ Ef f .bobOnly r
      rw [Ef_eq_sSup_EfMu]
      exact le_csSup ⟨1, by rintro _ ⟨μ, rfl⟩; exact EfMu_le_one f .bobOnly μ hr⟩
        ⟨μX.prod μY, rfl⟩
    have hlt : EfMu f .bobOnly (μX.prod μY) r < e + δ := by linarith
    unfold EfMu at hlt
    have hne : (Set.range fun A : AuxSeq (μX.prod μY) =>
        max (A.L f .bobOnly) (A.U f .bobOnly - r)).Nonempty :=
      ⟨_, ⟨AuxSeq.empty (μX.prod μY), rfl⟩⟩
    obtain ⟨_, ⟨A, rfl⟩, hA⟩ := exists_lt_of_csInf_lt hne hlt
    have hL_le : A.L f .bobOnly ≤ e + δ := (le_max_left _ _).trans hA.le
    have hU_le : A.U f .bobOnly ≤ r + (e + δ) := by
      have := (le_max_right (A.L f .bobOnly) (A.U f .bobOnly - r)).trans hA.le; linarith
    set h := A.hY f
    set d := condMutualInfo (A.P.map fun ω => (A.X ω, A.Y ω, A.full ω))
    have hh0 : 0 ≤ h := condEntropy_nonneg _
    have hd0 : 0 ≤ d := condMutualInfo_nonneg _
    have hprod_mi : mutualInfo (A.P.map fun ω => (A.X ω, A.Y ω)) = 0 := by
      rw [A.law]; exact mutualInfo_prod_zero μX μY
    have hcorr : d ≤ A.L f .bobOnly - h := by
      have := A.corr_creation f .bobOnly
      rw [hprod_mi, sub_zero] at this
      exact this
    have hhd_le : h + d ≤ e + δ := by linarith
    have hG_le : h + Real.sqrt (2 * Real.log 2 * d) ≤ Gfun (e + δ) :=
      (add_sqrt_le_Gfun hh0 hd0).trans (Gfun_mono (add_nonneg hh0 hd0) hhd_le)
    have hspec := spectral_dyadic f μX μY A T hT
    have hnum : A.U f .bobOnly + A.L f .bobOnly - 2 * h - 2 * d ≤ r + 2 * (e + δ) := by linarith
    have hdiv : (A.U f .bobOnly + A.L f .bobOnly - 2 * h - 2 * d) / ((T : ℝ) - 1 - 1 / Real.log 2) ≤
        (r + 2 * (e + δ)) / ((T : ℝ) - 1 - 1 / Real.log 2) :=
      div_le_div_of_nonneg_right hnum hden.le
    linarith
  -- Send `δ → 0+` using continuity of `Gfun`.
  let lhs : ℝ → ℝ := fun δ => 1 - Gfun (e + δ)
  let rhs : ℝ → ℝ := fun δ =>
    (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
      (r + 2 * (e + δ)) / ((T : ℝ) - 1 - 1 / Real.log 2)
  have hlhs_cont : ContinuousAt lhs 0 := by
    refine Continuous.continuousAt ?_
    exact continuous_const.sub (Gfun_continuous.comp (continuous_const.add continuous_id))
  have hrhs_cont : ContinuousAt rhs 0 := by
    refine Continuous.continuousAt ?_
    exact continuous_const.add
      ((continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))).div_const _)
  -- Use `le_of_tendsto_of_tendsto` with `Eventually` on `nhdsWithin 0 (Set.Ioi 0)`
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), lhs δ ≤ rhs δ :=
    eventually_nhdsWithin_of_forall fun δ hδ => happrox δ hδ
  have hres := le_of_tendsto_of_tendsto
    (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds) hev
  simpa [lhs, rhs] using hres

/-! ### Corollary 1, Part 2 -/

/-- Effective dimension `n_eff(σ) = ⌊2 log₂(1/σ)⌋`. -/
def neff (σ : ℝ) : ℕ := ⌊2 * log2 (1 / σ)⌋₊

/-- `Δ(m) = 2 ⌈log₂((2 + √2) m)⌉ + 1 + 1 / ln 2`. -/
def specDelta (m : ℕ) : ℝ :=
  2 * (⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊ : ℝ) + 1 + 1 / Real.log 2

/-- `η(m) = (Δ(m) + 2) / (m - Δ(m)) + 1 / m`. -/
def specEta (m : ℕ) : ℝ :=
  (specDelta m + 2) / ((m : ℝ) - specDelta m) + 1 / (m : ℝ)

private lemma sq_le_two_pow_sub_eight : ∀ m : ℕ, 17 ≤ m → m ^ 2 ≤ 2 ^ (m - 8) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k + 1 - 8 = (k - 8) + 1 := by omega
    rw [h1, pow_succ]
    have h2 : (k + 1) ^ 2 ≤ k ^ 2 * 2 := by nlinarith
    exact h2.trans (Nat.mul_le_mul_right 2 ih)

private lemma two_add_sqrt2_lt_four : 2 + Real.sqrt 2 < 4 := by
  have : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma ceil_log2_bound {m : ℕ} (hm : 15 ≤ m) :
    2 * ⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊ + 3 ≤ m := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2s_pos : 0 < 2 + Real.sqrt 2 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases h17 : m < 17
  · -- `m ∈ {15, 16}`: `(2 + √2) m < 4 * 16 = 64 = 2^6`, so `⌈log2 ...⌉₊ ≤ 6`
    have hle6 : ⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊ ≤ 6 := by
      rw [Nat.ceil_le]
      unfold log2
      rw [div_le_iff₀ hL]
      have hprod : (2 + Real.sqrt 2) * (m : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by
        have hm16 : (m : ℝ) ≤ 16 := by exact_mod_cast (show m ≤ 16 by omega)
        have hlt := two_add_sqrt2_lt_four
        nlinarith
      have hlog := Real.log_le_log (mul_pos h2s_pos hm_pos) hprod
      rw [Real.log_pow] at hlog
      push_cast at hlog ⊢
      linarith
    omega
  · push_neg at h17
    -- `m ≥ 17`: `m^2 ≤ 2^(m - 8)`, so `(2 + √2) m ≤ 4 m ≤ 2^((m - 4)/2) ≤ 2^((m - 3)/2)`
    have hle : ⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊ ≤ (m - 3) / 2 := by
      rw [Nat.ceil_le]
      unfold log2
      rw [div_le_iff₀ hL]
      have hsq : ((m : ℝ) ^ 2) ≤ (2 : ℝ) ^ (m - 8) := by
        exact_mod_cast sq_le_two_pow_sub_eight m h17
      have hprod_sq : ((2 + Real.sqrt 2) * (m : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m - 4) := by
        have hlt := two_add_sqrt2_lt_four
        have h1 : ((2 + Real.sqrt 2) * (m : ℝ)) ^ 2 ≤ 16 * (m : ℝ) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [h2s_pos]) (sq_nonneg _)
        have h2 : (16 : ℝ) * (2 : ℝ) ^ (m - 8) = (2 : ℝ) ^ (m - 4) := by
          have : m - 4 = (m - 8) + 4 := by omega
          rw [this, pow_add]; norm_num; ring
        linarith
      have hpow_le : (2 : ℝ) ^ (m - 4) ≤ ((2 : ℝ) ^ ((m - 3) / 2)) ^ 2 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hprod : (2 + Real.sqrt 2) * (m : ℝ) ≤ (2 : ℝ) ^ ((m - 3) / 2) := by
        nlinarith [sq_nonneg ((2 + Real.sqrt 2) * (m : ℝ) - (2 : ℝ) ^ ((m - 3) / 2)),
          mul_pos h2s_pos hm_pos, pow_pos (show (0 : ℝ) < 2 by norm_num) ((m - 3) / 2)]
      have hlog := Real.log_le_log (mul_pos h2s_pos hm_pos) hprod
      rw [Real.log_pow] at hlog
      linarith
    omega

lemma specDelta_nonneg (m : ℕ) : 0 ≤ specDelta m := by
  unfold specDelta
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma specDelta_lt_self {m : ℕ} (hm : 15 ≤ m) : specDelta m < (m : ℝ) := by
  have hT := ceil_log2_bound hm
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hL]; linarith
  unfold specDelta
  have hT' : (2 * (⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊ : ℝ)) + 3 ≤ (m : ℝ) := by
    exact_mod_cast hT
  linarith

lemma specEta_nonneg {m : ℕ} (hm : 15 ≤ m) : 0 ≤ specEta m := by
  unfold specEta
  have h1 : 0 ≤ specDelta m := specDelta_nonneg m
  have h2 : 0 < (m : ℝ) - specDelta m := sub_pos.mpr (specDelta_lt_self hm)
  positivity

/-- **Corollary 1, Part 2 (`eq:spectral-nonasymp`, exponent bound).** -/
theorem spectral_nonasymp [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) (hσ : 0 < sigmaMu f μX μY)
    (hm : 15 ≤ neff (sigmaMu f μX μY)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    chi (1 - α) - specEta (neff (sigmaMu f μX μY)) ≤
      Ef f .bobOnly (α * (neff (sigmaMu f μX μY) : ℝ)) := by
  set σ := sigmaMu f μX μY
  set m := neff σ
  set c := ⌈log2 ((2 + Real.sqrt 2) * (m : ℝ))⌉₊
  set T := m - 2 * c
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2c : 2 * c + 3 ≤ m := ceil_log2_bound hm
  have hT3 : 3 ≤ T := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_eq : (T : ℝ) - 1 - 1 / Real.log 2 = (m : ℝ) - specDelta m := by
    unfold specDelta
    have hT_cast : (T : ℝ) = (m : ℝ) - 2 * (c : ℝ) := by
      have hle : 2 * c ≤ m := by omega
      simp only [T, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    rw [hT_cast]; ring
  have hden_pos : 0 < (m : ℝ) - specDelta m := sub_pos.mpr (specDelta_lt_self hm)
  -- Show `(2 + √2) σ 2^(T/2) ≤ 1 / m`
  have hspec_term : (2 + Real.sqrt 2) * σ * (2 : ℝ) ^ ((T : ℝ) / 2) ≤ 1 / (m : ℝ) := by
    have hm_le : (m : ℝ) ≤ 2 * log2 (1 / σ) := by
      apply Nat.floor_le
      by_contra hneg
      push_neg at hneg
      have hm0 : m = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hT_cast : (T : ℝ) = (m : ℝ) - 2 * (c : ℝ) := by
      have hle : 2 * c ≤ m := by omega
      simp only [T, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    have hc_ge : log2 ((2 + Real.sqrt 2) * (m : ℝ)) ≤ (c : ℝ) := Nat.le_ceil _
    have hexp : (T : ℝ) / 2 ≤ log2 (1 / ((2 + Real.sqrt 2) * σ * (m : ℝ))) := by
      have h2s : 0 < 2 + Real.sqrt 2 := by positivity
      have hlog_eq : log2 (1 / ((2 + Real.sqrt 2) * σ * (m : ℝ))) =
          log2 (1 / σ) - log2 ((2 + Real.sqrt 2) * (m : ℝ)) := by
        unfold log2
        rw [one_div, Real.log_inv, one_div, Real.log_inv]
        have hmul : (2 + Real.sqrt 2) * σ * (m : ℝ) = σ * ((2 + Real.sqrt 2) * (m : ℝ)) := by ring
        rw [hmul, Real.log_mul hσ.ne' (mul_pos h2s hm_pos).ne']
        ring
      rw [hlog_eq, hT_cast]
      linarith
    have hpow : (2 : ℝ) ^ ((T : ℝ) / 2) ≤ 1 / ((2 + Real.sqrt 2) * σ * (m : ℝ)) := by
      have h2 : (2 : ℝ) ^ log2 (1 / ((2 + Real.sqrt 2) * σ * (m : ℝ))) =
          1 / ((2 + Real.sqrt 2) * σ * (m : ℝ)) :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [← h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (2 + Real.sqrt 2) * σ by positivity)
    refine hmul.trans (le_of_eq ?_)
    field_simp [hσ.ne', hm_pos.ne', (show (2 : ℝ) + Real.sqrt 2 ≠ 0 by positivity)]
  -- Apply Part 1 with `r = α * m`
  have hr0 : 0 ≤ α * (m : ℝ) := mul_nonneg hα0 hm_pos.le
  have hpart1 := spectral_implicit f μX μY hr0 T hT3
  dsimp only at hpart1
  set e := Ef f .bobOnly (α * (m : ℝ))
  have he0 : 0 ≤ e := Ef_nonneg f .bobOnly hr0
  have he1 : e ≤ 1 := Ef_le_one f .bobOnly hr0
  rw [hden_eq] at hpart1
  have hfrac : (α * (m : ℝ) + 2 * e) / ((m : ℝ) - specDelta m) ≤
      α + (specDelta m + 2) / ((m : ℝ) - specDelta m) := by
    have h1 : (α * (m : ℝ) + 2 * e) / ((m : ℝ) - specDelta m) ≤
        (α * (m : ℝ) + 2) / ((m : ℝ) - specDelta m) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2 : (α * (m : ℝ) + 2) / ((m : ℝ) - specDelta m) =
        α + (α * specDelta m + 2) / ((m : ℝ) - specDelta m) := by
      field_simp [hden_pos.ne']; ring
    have h3 : α * specDelta m + 2 ≤ specDelta m + 2 := by
      nlinarith [specDelta_nonneg m]
    have h4 : (α * specDelta m + 2) / ((m : ℝ) - specDelta m) ≤
        (specDelta m + 2) / ((m : ℝ) - specDelta m) :=
      div_le_div_of_nonneg_right h3 hden_pos.le
    linarith
  have hG : 1 - α - specEta m ≤ Gfun e := by
    unfold specEta; linarith
  exact chi_inversion he0 hα1.le (specEta_nonneg hm) hG

/-- **Corollary 1, Part 2 (`eq:spectral-nonasymp`, full finite-`k` chain).** -/
theorem spectral_nonasymp_floor [Nonempty 𝒳] [Nonempty 𝒴] {k : ℕ} [NeZero k]
    (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴)
    (hσ : 0 < sigmaMu f μX μY) (hm : 15 ≤ neff (sigmaMu f μX μY))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let m := neff (sigmaMu f μX μY)
    chi (1 - α) - specEta m ≤ Ef f .bobOnly (α * (m : ℝ)) ∧
    Ef f .bobOnly (α * (m : ℝ)) ≤
      -(1 / (k : ℝ)) * log2 (pk f .bobOnly k ⌊(k : ℝ) * (α * (m : ℝ))⌋₊) := by
  intro m
  refine ⟨spectral_nonasymp f μX μY hσ hm hα0 hα1, ?_⟩
  exact converse_floor (k := k) f .bobOnly (α * (m : ℝ)) (mul_nonneg hα0 (Nat.cast_nonneg _))

/-! ### Corollary 1, Part 3: Inner Product `IP_n` -/

/-- Inner Product `IP_n(x, y) = ⨁_{i=1}^n x_i y_i` on `{0, 1}^n × {0, 1}^n`. -/
def ipF (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i && y i).card % 2 = 1)

/-- Uniform distribution `U_n` on `{0, 1}^n`. -/
def unifBits (n : ℕ) : ProbDist (Fin n → Bool) where
  pmf _ := (2 : ℝ) ^ (-(n : ℝ))
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    simp

private lemma pmSign_ipF (n : ℕ) (x y : Fin n → Bool) :
    pmSign (ipF n x y) = ∏ i : Fin n, pmSign (x i && y i) := by
  unfold ipF pmSign
  set S := Finset.univ.filter fun i : Fin n => x i && y i
  have hprod : (∏ i : Fin n, if (x i && y i) = true then (-1 : ℝ) else 1) = (-1 : ℝ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => (x i && y i) = true)]
    have h1 : (∏ i ∈ S, if (x i && y i) = true then (-1 : ℝ) else 1) = (-1 : ℝ) ^ S.card := by
      have : ∀ i ∈ S, (if (x i && y i) = true then (-1 : ℝ) else 1) = -1 := fun i hi => by
        rw [if_pos (Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(x i && y i) = true),
        if (x i && y i) = true then (-1 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [if_neg (Finset.mem_filter.mp hi).2]
    rw [show Finset.univ.filter (fun i : Fin n => (x i && y i) = true) = S from rfl, h1, h2, mul_one]
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one S.card with h0 | h1
  · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
  · simp only [h1, decide_true, ↓reduceIte]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm

private lemma hadamard_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, pmSign (ipF n x y) * pmSign (ipF n x y') =
      if y = y' then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, pmSign (ipF n x y) * pmSign (ipF n x y') =
      ∏ i : Fin n, pmSign (x i && xor (y i) (y' i)) := by
    intro x
    rw [pmSign_ipF, pmSign_ipF, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> cases y' i <;> simp [pmSign]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => pmSign (b && xor (y i) (y' i)))]
  by_cases hy : y = y'
  · subst hy
    rw [if_pos rfl]
    have h2 : ∀ i : Fin n, ∑ b : Bool, pmSign (b && xor (y i) (y i)) = 2 := by
      intro i; rw [Fintype.sum_bool]; cases y i <;> simp [pmSign] <;> norm_num
    simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hy]
    have ⟨i, hi⟩ : ∃ i, y i ≠ y' i := by
      by_contra hall; push_neg at hall; exact hy (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Fintype.sum_bool]
    cases hy1 : y i <;> cases hy2 : y' i <;> simp [hy1, hy2] at hi <;> simp [pmSign]

/-- **Corollary 1, Part 3 (spectral norm of `IP_n`).**
`σ_{U_n × U_n}(IP_n) = 2^{-n/2}`. -/
theorem ip_spectral_norm (n : ℕ) :
    sigmaMu (ipF n) (unifBits n) (unifBits n) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2neg : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  apply le_antisymm
  · -- Upper bound `≤ 2^{-n/2}` via Hadamard orthogonality and Cauchy-Schwarz
    refine csSup_le ⟨0, ⟨fun _ => 0, fun _ => 0, by simp [l2NormSq], by simp [l2NormSq], by simp⟩⟩ ?_
    rintro s ⟨u, w, hu, hw, rfl⟩
    let v : (Fin n → Bool) → ℝ := fun x => ∑ y, pmSign (ipF n x y) * w y
    have hv_norm : ∑ x, (v x) ^ 2 = (2 : ℝ) ^ n * ∑ y, (w y) ^ 2 := by
      have h1 : ∀ x, (v x) ^ 2 = ∑ y, ∑ y', w y * w y' * (pmSign (ipF n x y) * pmSign (ipF n x y')) := by
        intro x; simp only [v, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∑ y, ∑ x, ∑ y', w y * w y' * (pmSign (ipF n x y) * pmSign (ipF n x y')) =
          ∑ y, ∑ y', w y * w y' * ∑ x, pmSign (ipF n x y) * pmSign (ipF n x y') := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => (Finset.mul_sum _ _ _).symm
      rw [h2]
      simp_rw [hadamard_orth]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp; ring
      · intro y' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool)) u v
    have hu_sum : ∑ x, (u x) ^ 2 ≤ (2 : ℝ) ^ n := by
      unfold l2NormSq unifBits at hu; dsimp only at hu
      rw [← Finset.mul_sum, h2neg, inv_mul_le_iff₀ h2n_pos] at hu
      linarith
    have hw_sum : ∑ y, (w y) ^ 2 ≤ (2 : ℝ) ^ n := by
      unfold l2NormSq unifBits at hw; dsimp only at hw
      rw [← Finset.mul_sum, h2neg, inv_mul_le_iff₀ h2n_pos] at hw
      linarith
    have hbilin : ∑ x, ∑ y, (unifBits n).pmf x * (unifBits n).pmf y * u x * pmSign (ipF n x y) * w y =
        ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ∑ x, u x * v x := by
      simp only [unifBits, h2neg, v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hbilin]
    have huv_sq : (∑ x, u x * v x) ^ 2 ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
      rw [hv_norm] at hcs
      have h1 : (∑ x, (u x) ^ 2) * ((2 : ℝ) ^ n * ∑ y, (w y) ^ 2) ≤
          (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) :=
        mul_le_mul hu_sum (mul_le_mul_of_nonneg_left hw_sum h2n_pos.le)
          (mul_nonneg h2n_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h2n_pos.le
      exact hcs.trans h1
    have hsq_le : (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ∑ x, u x * v x) ^ 2 ≤
        ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by
      have hR : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by push_cast; ring
        rw [this, h2neg]
      rw [hR, mul_pow, mul_pow]
      have h1 : (((2 : ℝ) ^ n)⁻¹) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x, u x * v x) ^ 2 ≤
          (((2 : ℝ) ^ n)⁻¹) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left huv_sq (by positivity)
      refine h1.trans (le_of_eq ?_)
      field_simp [h2n_pos.ne']
    nlinarith [sq_abs (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ∑ x, u x * v x),
      abs_nonneg (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ∑ x, u x * v x),
      Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-(n : ℝ) / 2)]
  · -- Lower bound `≥ 2^{-n/2}` via `u(x) = 2^{n/2} 1_{x = 0}`, `w(y) = 1`
    let z0 : Fin n → Bool := fun _ => false
    let u : (Fin n → Bool) → ℝ := fun x => if x = z0 then (2 : ℝ) ^ ((n : ℝ) / 2) else 0
    let w : (Fin n → Bool) → ℝ := fun _ => 1
    have hu : l2NormSq (unifBits n) u ≤ 1 := by
      unfold l2NormSq u
      rw [Finset.sum_eq_single z0]
      · simp only [↓reduceIte, unifBits]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        have : -(n : ℝ) + (n : ℝ) / 2 * (2 : ℕ) = 0 := by push_cast; ring
        rw [this, Real.rpow_zero]
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hw : l2NormSq (unifBits n) w ≤ 1 := by
      unfold l2NormSq w; simp [(unifBits n).sum_one]
    have hval : |∑ x, ∑ y, (unifBits n).pmf x * (unifBits n).pmf y * u x * pmSign (ipF n x y) * w y| =
        (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [Finset.sum_eq_single z0]
      · have hip0 : ∀ y, pmSign (ipF n z0 y) = 1 := by
          intro y; rw [pmSign_ipF]
          refine Finset.prod_eq_one fun i _ => by simp [z0, pmSign]
        simp only [u, w, ↓reduceIte, hip0, mul_one]
        have hsum : ∑ y, (unifBits n).pmf z0 * (unifBits n).pmf y * (2 : ℝ) ^ ((n : ℝ) / 2) =
            (unifBits n).pmf z0 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          have : ∑ y, (unifBits n).pmf z0 * (unifBits n).pmf y * (2 : ℝ) ^ ((n : ℝ) / 2) =
              ((unifBits n).pmf z0 * (2 : ℝ) ^ ((n : ℝ) / 2)) * ∑ y, (unifBits n).pmf y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [this, (unifBits n).sum_one, mul_one]
        rw [hsum]
        simp only [unifBits]
        rw [← Real.rpow_add (by norm_num)]
        have : -(n : ℝ) + (n : ℝ) / 2 = -(n : ℝ) / 2 := by ring
        rw [this, abs_of_pos (by positivity)]
      · intro x _ hne
        refine Finset.sum_eq_zero fun y _ => by simp [u, hne]
      · intro h; exact absurd (Finset.mem_univ z0) h
    exact le_csSup (sigmaMu_bddAbove (ipF n) (unifBits n) (unifBits n)) ⟨u, w, hu, hw, hval.symm⟩

/-- `n_eff(σ_{U_n × U_n}(IP_n)) = n`. -/
theorem ip_neff (n : ℕ) : neff (sigmaMu (ipF n) (unifBits n) (unifBits n)) = n := by
  rw [ip_spectral_norm]
  unfold neff
  have h1 : 1 / (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
  rw [h1]
  have h2 : log2 ((2 : ℝ) ^ ((n : ℝ) / 2)) = (n : ℝ) / 2 := by
    unfold log2
    rw [Real.log_rpow (by norm_num)]
    have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hL]
  rw [h2]
  have h3 : 2 * ((n : ℝ) / 2) = (n : ℝ) := by ring
  rw [h3, Nat.floor_natCast]

/-- **Corollary 1, Part 3 (`eq:ip-bracket`).**
For every `n ≥ 15` and `α ∈ [0, 1)`,
`χ(1 - α) - η(n) ≤ E_{IP_n}^{Bob}(α n) ≤ 1 - α`. -/
theorem ip_bracket {n : ℕ} (hn : 15 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    chi (1 - α) - specEta n ≤ Ef (ipF n) .bobOnly (α * (n : ℝ)) ∧
    Ef (ipF n) .bobOnly (α * (n : ℝ)) ≤ 1 - α := by
  constructor
  · have hσ : 0 < sigmaMu (ipF n) (unifBits n) (unifBits n) := by
      rw [ip_spectral_norm]; positivity
    have hm : neff (sigmaMu (ipF n) (unifBits n) (unifBits n)) = n := ip_neff n
    have h := spectral_nonasymp (ipF n) (unifBits n) (unifBits n) hσ (by rw [hm]; exact hn) hα0 hα1
    rwa [hm] at h
  · -- Upper bound `≤ 1 - α` by convexity between `r = 0` (`E ≤ 1`) and `r = n` (`E = 0`)
    have h0 : Ef (ipF n) .bobOnly 0 ≤ 1 := Ef_le_one (ipF n) .bobOnly le_rfl
    have hn_zero : Ef (ipF n) .bobOnly (n : ℝ) = 0 := by
      apply Ef_eq_zero_of_ge
      unfold rBound
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      unfold log2
      rw [Real.log_pow]
      have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hL]; exact le_rfl
    have hconv := Ef_convex (ipF n) .bobOnly
    have hcomb := hconv.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (Set.mem_Ici.mpr (Nat.cast_nonneg n))
      (show 0 ≤ 1 - α by linarith) hα0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
    rw [hn_zero, mul_zero, add_zero] at hcomb
    calc Ef (ipF n) .bobOnly (α * (n : ℝ))
        ≤ (1 - α) * Ef (ipF n) .bobOnly 0 := hcomb
      _ ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left h0 (by linarith)
      _ = 1 - α := mul_one _

/-- **Corollary 1, Part 3 (finite-`k` operational form).** -/
theorem ip_bracket_floor {n k : ℕ} [NeZero k] (hn : 15 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    chi (1 - α) - specEta n ≤ Ef (ipF n) .bobOnly (α * (n : ℝ)) ∧
    Ef (ipF n) .bobOnly (α * (n : ℝ)) ≤ 1 - α ∧
    Ef (ipF n) .bobOnly (α * (n : ℝ)) ≤
      -(1 / (k : ℝ)) * log2 (pk (ipF n) .bobOnly k ⌊(k : ℝ) * (α * (n : ℝ))⌋₊) := by
  obtain ⟨h1, h2⟩ := ip_bracket hn hα0 hα1
  exact ⟨h1, h2, converse_floor (k := k) (ipF n) .bobOnly (α * (n : ℝ))
    (mul_nonneg hα0 (Nat.cast_nonneg _))⟩

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
