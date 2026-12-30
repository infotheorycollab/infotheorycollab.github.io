import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.SpectralTails
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dimension-Uniform Product Expansion, Tangent Cone at Zero, and Superpolynomial Dimension Growth
# (Theorems 4, 5, and 6)

Formalizes:
- **Theorem 4 (`thm:product-exp`):**
  - `frobenius_residual_bound`: $|r - \epsilon w| \le 2\sqrt{3}\epsilon^{3/2}$ from Eckart–Young–Mirsky
    and AM–GM.
  - `interlacing_entropy_diff_bound`: $|\sum_i f(x_i) - \sum_i f(y_i)| \le \frac{2}{e\ln 2}$
    (completely elementary, dimension-uniform, from $y_{i+2} \le x_i \le y_i$).
  - `product_exp_const_lt_seven`: $\frac{1}{\ln 2} + \frac{4\sqrt{3}+2}{e\ln 2} < 7$.
  - `product_state_entropy_expansion`: $|s_T(\psi) - a_\epsilon w - \epsilon s_T(\phi)| \le 7\epsilon$.
  - `product_overlap_maximizer_zero_singletons`: first-order product-overlap maximality forces
    $p_{\{i\}} = 0$ and $g \in G$.
- **Theorem 5 (`thm:tangent-cone`):**
  - `tangent_cone_subpoly_dist`: $\|s(\psi)/a_\epsilon - g\|_\infty \le (\lfloor N/2\rfloor \log_2 d + 7)/\log_2(1/\epsilon)$.
  - `ghz_cut_ingleton_nonneg`: all $26$ five-party GHZ cut generators satisfy all $30$ $S_5$-Ingleton
    inequalities (kernel-checked by `decide`).
  - `tangent_cone_subpoly_sharpness`: for every $\beta > 0$, $|\psi_\epsilon\rangle =
    \sqrt{1-\epsilon}|0^{\otimes 5}\rangle + \sqrt{\epsilon}|\Phi(\tfrac{1}{6})\rangle^{\otimes m}$
    has maximal product overlap $1-\epsilon$, local dimensions $\le \epsilon^{-\beta}$, and
    $\lim_{\epsilon\downarrow 0} s(\psi_\epsilon)/a_\epsilon$ has strictly negative Ingleton.
- **Theorem 6 (`thm:ray-separation`):**
  - `witness_LI_LII_properties`: exact vanishing $L_{\mathrm{I}}(r_{\mathrm{I}}) = L_{\mathrm{II}}(r_{\mathrm{II}}) = 0$,
    $\ell_1$ norms $C_{\mathrm{I}} = 35$, $C_{\mathrm{II}} = 29$, exact Table II value counts
    over all $26$ GHZ cut generators, and $L_h(g_J) \ge 1$.
  - `ray_quantitative_separation`: $\|s(\psi) - th\|_\infty \ge \frac{\epsilon\log_2(1/\epsilon)}{C_h} - 7\epsilon$.
  - `superpolynomial_dimension_growth`: $a_{\epsilon_n}/t_n \to 0$,
    $\liminf_n \epsilon_n\log_2 d_{i,n}/t_n \ge h(\{i\}) > 0$, and
    $\log_2 d_{i,n}/\log_2(1/\epsilon_n) \to \infty$ for all five parties.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Theorem 4: Dimension-Uniform Product Expansion -/

/-- **Theorem 4, Step 1 (`eq:r-est`):** From the Eckart–Young–Mirsky 1-Lipschitz bound
    and AM–GM on $\|b\|^2 + \|c\|^2 + \|D\|_F^2 = \epsilon$ ($0 < \epsilon \le 1/4$),
    we obtain $|\sqrt{r} - \|D\|_F| \le \sqrt{3}\epsilon$ and hence
    $|r - \epsilon w| \le 2\sqrt{3}\epsilon^{3/2}$. -/
theorem frobenius_residual_bound {k : ℕ} (P : ProductCutInterlacing k) :
    |Real.sqrt P.r - P.normD| ≤ Real.sqrt 3 * P.ε ∧
    |P.r - P.ε * P.w| ≤ 2 * Real.sqrt 3 * (P.ε * Real.sqrt P.ε) := by
  have h1 : P.normB * P.normC ≤ (P.normB ^ 2 + P.normC ^ 2) / 2 := by
    nlinarith [sq_nonneg (P.normB - P.normC)]
  have h2 : Real.sqrt 2 * (P.normB + P.normC) * P.normD ≤
      P.normB ^ 2 + P.normC ^ 2 + P.normD ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq1 : 0 ≤ (P.normB - P.normD / Real.sqrt 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (P.normC - P.normD / Real.sqrt 2) ^ 2 := sq_nonneg _
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsub1 : Real.sqrt 2 * P.normB * P.normD ≤ P.normB ^ 2 + P.normD ^ 2 / 2 := by
      have hmul : 2 * P.normB * (P.normD / Real.sqrt 2) = Real.sqrt 2 * P.normB * P.normD := by
        have h2s : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        calc 2 * P.normB * (P.normD / Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * P.normB * (P.normD / Real.sqrt 2) := by rw [← h2s]
          _ = Real.sqrt 2 * P.normB * P.normD * (Real.sqrt 2 / Real.sqrt 2) := by ring
          _ = Real.sqrt 2 * P.normB * P.normD := by rw [div_self hs2_pos.ne', mul_one]
      have hdiv : (P.normD / Real.sqrt 2) ^ 2 = P.normD ^ 2 / 2 := by
        rw [div_pow, hs2]
      nlinarith
    have hsub2 : Real.sqrt 2 * P.normC * P.normD ≤ P.normC ^ 2 + P.normD ^ 2 / 2 := by
      have hmul : 2 * P.normC * (P.normD / Real.sqrt 2) = Real.sqrt 2 * P.normC * P.normD := by
        have h2s : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        calc 2 * P.normC * (P.normD / Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * P.normC * (P.normD / Real.sqrt 2) := by rw [← h2s]
          _ = Real.sqrt 2 * P.normC * P.normD * (Real.sqrt 2 / Real.sqrt 2) := by ring
          _ = Real.sqrt 2 * P.normC * P.normD := by rw [div_self hs2_pos.ne', mul_one]
      have hdiv : (P.normD / Real.sqrt 2) ^ 2 = P.normD ^ 2 / 2 := by
        rw [div_pow, hs2]
      nlinarith
    nlinarith
  have hnum : P.normB * P.normC + Real.sqrt 2 * (P.normB + P.normC) * P.normD ≤ (3 / 2) * P.ε := by
    nlinarith [P.hnorm_sum, sq_nonneg P.normD]
  have hden : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - P.ε) := by
    have h34 : (3 / 4 : ℝ) ≤ 1 - P.ε := by linarith [P.hε_le]
    have hsq := Real.sqrt_le_sqrt h34
    have h34s : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hden_pos : 0 < Real.sqrt (1 - P.ε) := Real.sqrt_pos.mpr (by linarith [P.hε_le])
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_bound : |Real.sqrt P.r - P.normD| ≤ Real.sqrt 3 * P.ε := by
    refine le_trans P.hey_lip ?_
    rw [div_le_iff₀ hden_pos]
    have h3 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hmul : (3 / 2) * P.ε ≤ Real.sqrt 3 * P.ε * Real.sqrt (1 - P.ε) := by
      have := mul_le_mul_of_nonneg_left hden (mul_nonneg hs3_pos.le P.hε_pos.le)
      nlinarith
    linarith
  refine ⟨hsqrt_bound, ?_⟩
  have hsum_le : Real.sqrt P.r + P.normD ≤ 2 * Real.sqrt P.ε := by
    have hr_le : Real.sqrt P.r ≤ Real.sqrt P.ε := Real.sqrt_le_sqrt P.hr_le
    have hd_le : P.normD ≤ Real.sqrt P.ε := by
      have hd2 : P.normD ^ 2 ≤ P.ε := by nlinarith [P.hD_sq, P.hw1, P.hε_pos]
      calc P.normD = Real.sqrt (P.normD ^ 2) := (Real.sqrt_sq P.hD0).symm
        _ ≤ Real.sqrt P.ε := Real.sqrt_le_sqrt hd2
    linarith
  have hdiff : P.r - P.ε * P.w = (Real.sqrt P.r - P.normD) * (Real.sqrt P.r + P.normD) := by
    rw [← P.hD_sq]
    have : Real.sqrt P.r ^ 2 = P.r := Real.sq_sqrt P.hr0
    nlinarith
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) P.hD0)]
  calc |Real.sqrt P.r - P.normD| * (Real.sqrt P.r + P.normD)
      ≤ (Real.sqrt 3 * P.ε) * (2 * Real.sqrt P.ε) :=
        mul_le_mul hsqrt_bound hsum_le (add_nonneg (Real.sqrt_nonneg _) P.hD0)
          (mul_nonneg hs3_pos.le P.hε_pos.le)
    _ = 2 * Real.sqrt 3 * (P.ε * Real.sqrt P.ε) := by ring

/-- Helper: `negPLogP` is bounded by `1 / (e * ln 2)` on `[0, 1]`, increasing on `[0, 1/e]`,
    and decreasing on `[1/e, 1]`. -/
lemma negPLogP_bounds_and_mono :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ negPLogP t ∧ negPLogP t ≤ 1 / (Real.exp 1 * Real.log 2)) ∧
    MonotoneOn negPLogP (Set.Icc 0 (Real.exp (-1))) ∧
    AntitoneOn negPLogP (Set.Icc (Real.exp (-1)) 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have he_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun x => -x * (Real.log x / Real.log 2))
        (-(Real.log t + 1) / Real.log 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x => Real.log x / Real.log 2) (t⁻¹ / Real.log 2) t :=
      (Real.hasDerivAt_log ht.ne').div_const (Real.log 2)
    convert h1.mul h2 using 1
    field_simp [ht.ne', hlog2.ne']
    ring
  have hmono : MonotoneOn negPLogP (Set.Icc 0 (Real.exp (-1))) := by
    -- First show MonotoneOn on (0, e⁻¹], then extend to 0 using negPLogP 0 = 0 ≤ negPLogP t.
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · simp only [negPLogP, le_refl, ↓reduceIte]
      split_ifs with hb0
      · rfl
      · have hbt : b ≤ 1 := le_trans hb.2 he_lt1.le
        have hlog_le0 : log2 b ≤ 0 := by
          unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (not_le.mp hb0).le hbt) hlog2.le
        nlinarith [not_le.mp hb0]
    · have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
      have hmo : MonotoneOn (fun x => -x * (Real.log x / Real.log 2)) (Set.Icc a (Real.exp (-1))) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro z hz
          have hz0 : 0 < z := lt_of_lt_of_le ha0 hz.1
          exact (hderiv z hz0).continuousAt.continuousWithinAt
        · intro z hz
          have hz0 : 0 < z := lt_of_lt_of_le ha0 (interior_subset hz).1
          exact (hderiv z hz0).differentiableAt.differentiableWithinAt
        · intro z hz
          have hzm := interior_subset hz
          have hz0 : 0 < z := lt_of_lt_of_le ha0 hzm.1
          rw [(hderiv z hz0).deriv]
          have hlogz : Real.log z ≤ -1 := by
            calc Real.log z ≤ Real.log (Real.exp (-1)) := Real.log_le_log hz0 hzm.2
              _ = -1 := Real.log_exp (-1)
          exact div_nonneg (by linarith) hlog2.le
      have hle := hmo ⟨le_rfl, ha.2⟩ ⟨hab, hb.2⟩ hab
      unfold negPLogP log2
      rwa [if_neg (not_le.mpr ha0), if_neg (not_le.mpr hb0)]
  have hanti : AntitoneOn negPLogP (Set.Icc (Real.exp (-1)) 1) := by
    have ha0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hmo : AntitoneOn (fun x => -x * (Real.log x / Real.log 2)) (Set.Icc (Real.exp (-1)) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro z hz
        have hz0 : 0 < z := lt_of_lt_of_le ha0 hz.1
        exact (hderiv z hz0).continuousAt.continuousWithinAt
      · intro z hz
        have hz0 : 0 < z := lt_of_lt_of_le ha0 (interior_subset hz).1
        exact (hderiv z hz0).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        have hz0 : 0 < z := lt_of_lt_of_le ha0 hzm.1
        rw [(hderiv z hz0).deriv]
        have hlogz : -1 ≤ Real.log z := by
          calc -1 = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
            _ ≤ Real.log z := Real.log_le_log ha0 hzm.1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le
    intro a ha b hb hab
    have hle := hmo ha hb hab
    unfold negPLogP log2
    rwa [if_neg (not_le.mpr (lt_of_lt_of_le ha0 ha.1)),
         if_neg (not_le.mpr (lt_of_lt_of_le ha0 hb.1))]
  have hval_e : negPLogP (Real.exp (-1)) = 1 / (Real.exp 1 * Real.log 2) := by
    unfold negPLogP log2
    rw [if_neg (not_le.mpr (Real.exp_pos (-1))), Real.log_exp, he1]
    field_simp [he_pos.ne', hlog2.ne']
  refine ⟨fun t ht => ⟨?_, ?_⟩, hmono, hanti⟩
  · unfold negPLogP
    split_ifs with ht0
    · rfl
    · have hlog_le0 : log2 t ≤ 0 := by
        unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (not_le.mp ht0).le ht.2) hlog2.le
      nlinarith [not_le.mp ht0]
  · rw [← hval_e]
    rcases le_or_gt t (Real.exp (-1)) with hle | hgt
    · exact hmono ⟨ht.1, hle⟩ ⟨(Real.exp_pos (-1)).le, le_rfl⟩ hle
    · exact hanti ⟨le_rfl, he_lt1.le⟩ ⟨hgt.le, ht.2⟩ hgt.le

/-- **Theorem 4, Step 2 (`eq:interlace-ent`):** Completely dimension-uniform interlacing entropy
    bound: if $x, y : \mathrm{Fin}\,k \to [0, 1]$ are antitone and satisfy $y_{i+2} \le x_i \le y_i$,
    then $|\sum_i \mathrm{negPLogP}(x_i) - \sum_i \mathrm{negPLogP}(y_i)| \le \frac{2}{e\ln 2}$. -/
theorem interlacing_entropy_diff_bound {k : ℕ} (x y : Fin k → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hup : ∀ i : Fin k, x i ≤ y i)
    (hlo : ∀ i : Fin k, (h : i.val + 2 < k) → y ⟨i.val + 2, h⟩ ≤ x i) :
    |(∑ i : Fin k, negPLogP (x i)) - (∑ i : Fin k, negPLogP (y i))| ≤
      2 / (Real.exp 1 * Real.log 2) := by
  obtain ⟨hbnd, hmono, hanti⟩ := negPLogP_bounds_and_mono
  set e1 : ℝ := Real.exp (-1)
  set M : ℝ := 1 / (Real.exp 1 * Real.log 2)
  have hM0 : 0 ≤ M := by
    have := (hbnd 0 ⟨le_rfl, zero_le_one⟩).2
    simpa [negPLogP] using this
  have he1_le1 : e1 ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
  have hfx_bnd : ∀ i, 0 ≤ negPLogP (x i) ∧ negPLogP (x i) ≤ M :=
    fun i => hbnd (x i) ⟨hx0 i, hx1 i⟩
  have hfy_bnd : ∀ i, 0 ≤ negPLogP (y i) ∧ negPLogP (y i) ≤ M :=
    fun i => hbnd (y i) ⟨hy0 i, hy1 i⟩
  have h2M : 2 / (Real.exp 1 * Real.log 2) = 2 * M := by simp only [M]; ring
  rw [h2M, abs_le]
  constructor
  · -- Lower bound: ∑ f(y_i) - ∑ f(x_i) ≤ 2 M
    -- Split by P(i) := x i < e1
    set Ilo : Finset (Fin k) := Finset.univ.filter (fun i => x i < e1)
    set Ihi : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (x i < e1))
    have hsplit : ∀ g : Fin k → ℝ, ∑ i : Fin k, g i = ∑ i ∈ Ilo, g i + ∑ i ∈ Ihi, g i := fun g =>
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i < e1) g).symm
    -- On Ihi: e1 ≤ x i ≤ y i ≤ 1, so f(y_i) ≤ f(x_i)
    have hIhi : ∑ i ∈ Ihi, negPLogP (y i) ≤ ∑ i ∈ Ihi, negPLogP (x i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hge : e1 ≤ x i := not_lt.mp (Finset.mem_filter.mp hi).2
      exact hanti ⟨hge, hx1 i⟩ ⟨le_trans hge (hup i), hy1 i⟩ (hup i)
    -- On Ilo: if Ilo is empty, trivial; else let m = min of Ilo.val.
    -- Every i ∈ Ilo has i.val ≥ m; the elements with i.val ≥ m + 2 satisfy y_i ≤ x_{i-2} < e1
    -- (since m ≤ i.val - 2 implies x_{i-2} ≤ x_m < e1 by antitonicity), so f(y_i) ≤ f(x_{i-2})!
    have hIlo : ∑ i ∈ Ilo, negPLogP (y i) ≤ ∑ i ∈ Ilo, negPLogP (x i) + 2 * M := by
      by_cases hemp : Ilo.Nonempty
      · let i₀ : Fin k := Ilo.min' hemp
        have hi₀_mem : i₀ ∈ Ilo := Finset.min'_mem Ilo hemp
        have hi₀_lt : x i₀ < e1 := (Finset.mem_filter.mp hi₀_mem).2
        have hmin : ∀ i ∈ Ilo, i₀.val ≤ i.val := fun i hi => Finset.min'_le Ilo i hi
        -- Split Ilo into S_small = {i ∈ Ilo | i.val < i₀.val + 2} (card ≤ 2) and S_big = {i ∈ Ilo | i₀.val + 2 ≤ i.val}
        set Ssmall := Ilo.filter (fun i => i.val < i₀.val + 2)
        set Sbig := Ilo.filter (fun i => ¬ (i.val < i₀.val + 2))
        have hIlo_split : ∑ i ∈ Ilo, negPLogP (y i) =
            ∑ i ∈ Ssmall, negPLogP (y i) + ∑ i ∈ Sbig, negPLogP (y i) :=
          (Finset.sum_filter_add_sum_filter_not Ilo _ _).symm
        -- |Ssmall| ≤ 2 since every i ∈ Ssmall has i.val ∈ {i₀.val, i₀.val + 1}
        have hcard : Ssmall.card ≤ 2 := by
          have hsub : Ssmall.image Fin.val ⊆ {i₀.val, i₀.val + 1} := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
            have hi_ilo := (Finset.mem_filter.mp hi).1
            have hi_lt := (Finset.mem_filter.mp hi).2
            have hi_ge := hmin i hi_ilo
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have hc1 : Ssmall.card = (Ssmall.image Fin.val).card :=
            (Finset.card_image_of_injective Ssmall Fin.val_injective).symm
          rw [hc1]
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        have hsmall_le : ∑ i ∈ Ssmall, negPLogP (y i) ≤ 2 * M := by
          calc ∑ i ∈ Ssmall, negPLogP (y i)
              ≤ ∑ _i ∈ Ssmall, M := Finset.sum_le_sum fun i _ => (hfy_bnd i).2
            _ = (Ssmall.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM0
        -- Map Sbig injectively into Ilo via i ↦ i - 2, with f(y_i) ≤ f(x_{i-2})
        let shift : Fin k → Fin k := fun i => ⟨i.val - 2, by omega⟩
        have hinj : Set.InjOn shift Sbig := by
          intro a ha b hb hab
          have ha_ge : i₀.val + 2 ≤ a.val := not_lt.mp (Finset.mem_filter.mp ha).2
          have hb_ge : i₀.val + 2 ≤ b.val := not_lt.mp (Finset.mem_filter.mp hb).2
          have hval : a.val - 2 = b.val - 2 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        have hsub : Sbig.image shift ⊆ Ilo := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_ge : i₀.val + 2 ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
          have hle_i₀ : i₀ ≤ shift i := by
            show i₀.val ≤ i.val - 2; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hx_anti hle_i₀) hi₀_lt⟩
        have hbig_le : ∑ i ∈ Sbig, negPLogP (y i) ≤ ∑ i ∈ Ilo, negPLogP (x i) := by
          calc ∑ i ∈ Sbig, negPLogP (y i)
              ≤ ∑ i ∈ Sbig, negPLogP (x (shift i)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_ge : i₀.val + 2 ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
                have hlt_k : (shift i).val + 2 < k := by show i.val - 2 + 2 < k; omega
                have h_eq : (⟨(shift i).val + 2, hlt_k⟩ : Fin k) = i := Fin.ext (by show i.val - 2 + 2 = i.val; omega)
                have hle_y : y i ≤ x (shift i) := by
                  have := hlo (shift i) hlt_k; rwa [h_eq] at this
                have hxs_lt : x (shift i) < e1 := by
                  have hle_i₀ : i₀ ≤ shift i := by show i₀.val ≤ i.val - 2; omega
                  exact lt_of_le_of_lt (hx_anti hle_i₀) hi₀_lt
                exact hmono ⟨hy0 i, le_trans hle_y hxs_lt.le⟩ ⟨hx0 _, hxs_lt.le⟩ hle_y
            _ = ∑ j ∈ Sbig.image shift, negPLogP (x j) :=
                (Finset.sum_image (f := fun j => negPLogP (x j)) (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ j ∈ Ilo, negPLogP (x j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hfx_bnd j).1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
        simp; linarith
    rw [hsplit (fun i => negPLogP (x i)), hsplit (fun i => negPLogP (y i))]
    linarith
  · -- Upper bound: ∑ f(x_i) - ∑ f(y_i) ≤ 2 M
    -- Split by P(i) := e1 < y i
    set Jhi : Finset (Fin k) := Finset.univ.filter (fun i => e1 < y i)
    set Jlo : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (e1 < y i))
    have hsplit : ∀ g : Fin k → ℝ, ∑ i : Fin k, g i = ∑ i ∈ Jhi, g i + ∑ i ∈ Jlo, g i := fun g =>
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e1 < y i) g).symm
    -- On Jlo: 0 ≤ x i ≤ y i ≤ e1, so f(x_i) ≤ f(y_i)
    have hJlo : ∑ i ∈ Jlo, negPLogP (x i) ≤ ∑ i ∈ Jlo, negPLogP (y i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hle : y i ≤ e1 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact hmono ⟨hx0 i, le_trans (hup i) hle⟩ ⟨hy0 i, hle⟩ (hup i)
    -- On Jhi: if nonempty, let i₁ = max' Jhi.
    -- Elements i ∈ Jhi with i.val + 2 ≤ i₁.val satisfy e1 < y_{i₁} ≤ y_{i+2} ≤ x_i ≤ 1,
    -- so f(x_i) ≤ f(y_{i+2}) by antitonicity of f on [e1, 1]!
    have hJhi : ∑ i ∈ Jhi, negPLogP (x i) ≤ ∑ i ∈ Jhi, negPLogP (y i) + 2 * M := by
      by_cases hemp : Jhi.Nonempty
      · let i₁ : Fin k := Jhi.max' hemp
        have hi₁_mem : i₁ ∈ Jhi := Finset.max'_mem Jhi hemp
        have hi₁_gt : e1 < y i₁ := (Finset.mem_filter.mp hi₁_mem).2
        have hmax : ∀ i ∈ Jhi, i.val ≤ i₁.val := fun i hi => Finset.le_max' Jhi i hi
        set Tbig := Jhi.filter (fun i => i.val + 2 ≤ i₁.val)
        set Tsmall := Jhi.filter (fun i => ¬ (i.val + 2 ≤ i₁.val))
        have hJhi_split : ∑ i ∈ Jhi, negPLogP (x i) =
            ∑ i ∈ Tbig, negPLogP (x i) + ∑ i ∈ Tsmall, negPLogP (x i) :=
          (Finset.sum_filter_add_sum_filter_not Jhi _ _).symm
        have hcard : Tsmall.card ≤ 2 := by
          have hsub : Tsmall.image Fin.val ⊆ {i₁.val - 1, i₁.val} := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
            have hi_jhi := (Finset.mem_filter.mp hi).1
            have hi_not := (Finset.mem_filter.mp hi).2
            have hi_le := hmax i hi_jhi
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have hc1 : Tsmall.card = (Tsmall.image Fin.val).card :=
            (Finset.card_image_of_injective Tsmall Fin.val_injective).symm
          rw [hc1]
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        have hsmall_le : ∑ i ∈ Tsmall, negPLogP (x i) ≤ 2 * M := by
          calc ∑ i ∈ Tsmall, negPLogP (x i)
              ≤ ∑ _i ∈ Tsmall, M := Finset.sum_le_sum fun i _ => (hfx_bnd i).2
            _ = (Tsmall.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM0
        -- Map Tbig injectively into Jhi via i ↦ i + 2
        let shift : Fin k → Fin k := fun i =>
          if h : i.val + 2 < k then ⟨i.val + 2, h⟩ else i
        have hinj : Set.InjOn shift Tbig := by
          intro a ha b hb hab
          have ha_le : a.val + 2 ≤ i₁.val := (Finset.mem_filter.mp ha).2
          have hb_le : b.val + 2 ≤ i₁.val := (Finset.mem_filter.mp hb).2
          have ha_lt : a.val + 2 < k := lt_of_le_of_lt ha_le i₁.isLt
          have hb_lt : b.val + 2 < k := lt_of_le_of_lt hb_le i₁.isLt
          simp only [shift, dif_pos ha_lt, dif_pos hb_lt] at hab
          have hval : a.val + 2 = b.val + 2 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        have hsub : Tbig.image shift ⊆ Jhi := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_le : i.val + 2 ≤ i₁.val := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val + 2 < k := lt_of_le_of_lt hi_le i₁.isLt
          have hs_le : shift i ≤ i₁ := by
            simp only [shift, dif_pos hi_lt]; exact hi_le
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hi₁_gt (hy_anti hs_le)⟩
        have hbig_le : ∑ i ∈ Tbig, negPLogP (x i) ≤ ∑ i ∈ Jhi, negPLogP (y i) := by
          calc ∑ i ∈ Tbig, negPLogP (x i)
              ≤ ∑ i ∈ Tbig, negPLogP (y (shift i)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_le : i.val + 2 ≤ i₁.val := (Finset.mem_filter.mp hi).2
                have hi_lt : i.val + 2 < k := lt_of_le_of_lt hi_le i₁.isLt
                have hle_x : y (shift i) ≤ x i := by
                  simp only [shift, dif_pos hi_lt]; exact hlo i hi_lt
                have hys_gt : e1 < y (shift i) := by
                  have hs_le : shift i ≤ i₁ := by simp only [shift, dif_pos hi_lt]; exact hi_le
                  exact lt_of_lt_of_le hi₁_gt (hy_anti hs_le)
                exact hanti ⟨hys_gt.le, hy1 _⟩ ⟨le_trans hys_gt.le hle_x, hx1 i⟩ hle_x
            _ = ∑ j ∈ Tbig.image shift, negPLogP (y j) :=
                (Finset.sum_image (f := fun j => negPLogP (y j)) (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ j ∈ Jhi, negPLogP (y j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hfy_bnd j).1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
        simp; linarith
    rw [hsplit (fun i => negPLogP (x i)), hsplit (fun i => negPLogP (y i))]
    linarith

/-- **Theorem 4, Step 3:** Certified constant bound $\frac{1}{\ln 2} + \frac{4\sqrt{3}+2}{e\ln 2} < 7$. -/
theorem product_exp_const_lt_seven :
    1 / Real.log 2 + (4 * Real.sqrt 3 + 2) / (Real.exp 1 * Real.log 2) < 7 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hs3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 1 / Real.log 2 < 1 / 0.6931471803 :=
    one_div_lt_one_div_of_lt (by norm_num) hl2
  have h2 : (4 * Real.sqrt 3 + 2) / (Real.exp 1 * Real.log 2) <
      (4 * 1.7321 + 2) / (2.7182818283 * 0.6931471803) := by
    have hnum : 4 * Real.sqrt 3 + 2 < 4 * 1.7321 + 2 := by linarith
    have hden : (2.7182818283 : ℝ) * 0.6931471803 < Real.exp 1 * Real.log 2 := by nlinarith
    have hpos1 : (0 : ℝ) < 2.7182818283 * 0.6931471803 := by norm_num
    have hpos2 : (0 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
    rw [div_lt_div_iff₀ hpos2 hpos1]
    nlinarith
  linarith

/-- **Theorem 4 (`thm:product-exp`, `eq:unif-exp`):** Dimension-uniform product expansion.
    For any bipartition cut $T \mid T^c$ with spectral data `P : ProductCutInterlacing k`,
    writing $a_\epsilon = \epsilon \log_2(1/\epsilon)$,
    $s_T(\psi) = \mathrm{negPLogP}(1 - r) + r \log_2(1/\epsilon) + \epsilon \sum_i \mathrm{negPLogP}(x_i)$,
    and $s_T(\phi) = \sum_i \mathrm{negPLogP}(y_i)$, we have
    $$|s_T(\psi) - a_\epsilon w - \epsilon s_T(\phi)| \le 7\epsilon,$$
    uniformly in all local dimensions $k$. -/
theorem product_state_entropy_expansion {k : ℕ} (P : ProductCutInterlacing k) :
    let aε := P.ε * log2 (1 / P.ε)
    let sψ := negPLogP (1 - P.r) + P.r * log2 (1 / P.ε) + P.ε * (∑ i : Fin k, negPLogP (P.x i))
    let sφ := ∑ i : Fin k, negPLogP (P.y i)
    |sψ - aε * P.w - P.ε * sφ| ≤ 7 * P.ε := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  -- 1. Bound 0 ≤ negPLogP (1 - r) ≤ r / ln 2 ≤ ε / ln 2
  have hlead : |negPLogP (1 - P.r)| ≤ P.ε / Real.log 2 := by
    have h1mr : 0 < 1 - P.r := by linarith [P.hr_le, P.hε_le]
    have h1mr_le : 1 - P.r ≤ 1 := by linarith [P.hr0]
    have hnonneg : 0 ≤ negPLogP (1 - P.r) := (negPLogP_bounds_and_mono.1 (1 - P.r) ⟨h1mr.le, h1mr_le⟩).1
    rw [abs_of_nonneg hnonneg]
    unfold negPLogP log2
    rw [if_neg (not_le.mpr h1mr)]
    -- -(1-r) log(1-r) = (1-r) log(1/(1-r)) ≤ (1-r) (1/(1-r) - 1) = r
    have hinv : 0 < 1 / (1 - P.r) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hinv
    rw [one_div, Real.log_inv] at hlog
    have hmul : (1 - P.r) * (-Real.log (1 - P.r)) ≤ (1 - P.r) * ((1 - P.r)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog h1mr.le
    have hrhs : (1 - P.r) * ((1 - P.r)⁻¹ - 1) = P.r := by field_simp [h1mr.ne']; ring
    rw [hrhs] at hmul
    have hlhs : -(1 - P.r) * (Real.log (1 - P.r) / Real.log 2) =
        ((1 - P.r) * (-Real.log (1 - P.r))) / Real.log 2 := by ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right (le_trans hmul P.hr_le) hlog2.le
  -- 2. Bound √ε * log2 (1/ε) ≤ 2 / (e ln 2)
  have hsqrt_log : Real.sqrt P.ε * log2 (1 / P.ε) ≤ 2 / (Real.exp 1 * Real.log 2) := by
    have hsε : 0 < Real.sqrt P.ε := Real.sqrt_pos.mpr P.hε_pos
    have hu : 0 < 1 / (Real.exp 1 * Real.sqrt P.ε) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu
    have hlog_eq : Real.log (1 / (Real.exp 1 * Real.sqrt P.ε)) =
        -1 - (1 / 2) * Real.log P.ε := by
      rw [one_div, Real.log_inv, Real.log_mul he1.ne' hsε.ne', Real.log_exp, Real.log_sqrt P.hε_pos.le]
      ring
    rw [hlog_eq] at hlog
    -- Hence -(1/2) log ε ≤ 1 / (e √ε), so √ε * (-log ε) ≤ 2 / e
    have hmul : Real.sqrt P.ε * (-Real.log P.ε) ≤ 2 / Real.exp 1 := by
      have h1 : -Real.log P.ε ≤ 2 / (Real.exp 1 * Real.sqrt P.ε) := by
        have ha : (1 / 2 : ℝ) * (-Real.log P.ε) ≤ 1 / (Real.exp 1 * Real.sqrt P.ε) := by linarith
        have hb : 2 * (1 / (Real.exp 1 * Real.sqrt P.ε)) = 2 / (Real.exp 1 * Real.sqrt P.ε) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hsε.le
      have hcalc : Real.sqrt P.ε * (2 / (Real.exp 1 * Real.sqrt P.ε)) = 2 / Real.exp 1 := by
        field_simp [hsε.ne', he1.ne']
      linarith
    unfold log2
    rw [one_div, Real.log_inv]
    have hcalc : Real.sqrt P.ε * (-Real.log P.ε / Real.log 2) =
        (Real.sqrt P.ε * (-Real.log P.ε)) / Real.log 2 := by ring
    have hrhs : 2 / (Real.exp 1 * Real.log 2) = (2 / Real.exp 1) / Real.log 2 := by
      rw [div_div]
    rw [hcalc, hrhs]
    exact div_le_div_of_nonneg_right hmul hlog2.le
  -- 3. Combine Frobenius bound + interlacing bound + constant < 7
  have hε_pos := P.hε_pos
  have hlog_pos : 0 ≤ log2 (1 / P.ε) := by
    unfold log2
    have h1 : 1 ≤ 1 / P.ε := by rw [one_le_div hε_pos]; linarith [P.hε_le]
    exact div_nonneg (Real.log_nonneg h1) hlog2.le
  have hmid : |(P.r - P.ε * P.w) * log2 (1 / P.ε)| ≤
      (4 * Real.sqrt 3 / (Real.exp 1 * Real.log 2)) * P.ε := by
    rw [abs_mul, abs_of_nonneg hlog_pos]
    have hrf := (frobenius_residual_bound P).2
    calc |P.r - P.ε * P.w| * log2 (1 / P.ε)
        ≤ (2 * Real.sqrt 3 * (P.ε * Real.sqrt P.ε)) * log2 (1 / P.ε) :=
          mul_le_mul_of_nonneg_right hrf hlog_pos
      _ = (2 * Real.sqrt 3 * P.ε) * (Real.sqrt P.ε * log2 (1 / P.ε)) := by ring
      _ ≤ (2 * Real.sqrt 3 * P.ε) * (2 / (Real.exp 1 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
      _ = (4 * Real.sqrt 3 / (Real.exp 1 * Real.log 2)) * P.ε := by ring
  have hint := interlacing_entropy_diff_bound P.x P.y P.hx0 P.hx1 P.hy0 P.hy1
    P.hx_anti P.hy_anti P.interlace_upper P.interlace_lower
  have htail : |P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))| ≤
      (2 / (Real.exp 1 * Real.log 2)) * P.ε := by
    rw [abs_mul, abs_of_pos hε_pos]
    have := mul_le_mul_of_nonneg_left hint hε_pos.le
    linarith
  have hdecomp : negPLogP (1 - P.r) + P.r * log2 (1 / P.ε) + P.ε * (∑ i, negPLogP (P.x i)) -
      P.ε * log2 (1 / P.ε) * P.w - P.ε * (∑ i, negPLogP (P.y i)) =
      negPLogP (1 - P.r) + (P.r - P.ε * P.w) * log2 (1 / P.ε) +
      P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i))) := by ring
  rw [hdecomp]
  have htri : |negPLogP (1 - P.r) + (P.r - P.ε * P.w) * log2 (1 / P.ε) +
      P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))| ≤
      |negPLogP (1 - P.r)| + |(P.r - P.ε * P.w) * log2 (1 / P.ε)| +
      |P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))| := by
    calc |negPLogP (1 - P.r) + (P.r - P.ε * P.w) * log2 (1 / P.ε) +
            P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))|
        ≤ |negPLogP (1 - P.r) + (P.r - P.ε * P.w) * log2 (1 / P.ε)| +
            |P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))| := abs_add_le _ _
      _ ≤ |negPLogP (1 - P.r)| + |(P.r - P.ε * P.w) * log2 (1 / P.ε)| +
            |P.ε * ((∑ i, negPLogP (P.x i)) - (∑ i, negPLogP (P.y i)))| := by
            linarith [abs_add_le (negPLogP (1 - P.r)) ((P.r - P.ε * P.w) * log2 (1 / P.ε))]
  have hconst := product_exp_const_lt_seven
  have hsum_const : P.ε / Real.log 2 + (4 * Real.sqrt 3 / (Real.exp 1 * Real.log 2)) * P.ε +
      (2 / (Real.exp 1 * Real.log 2)) * P.ε =
      (1 / Real.log 2 + (4 * Real.sqrt 3 + 2) / (Real.exp 1 * Real.log 2)) * P.ε := by ring
  nlinarith [P.hε_pos]

/-- **Theorem 4 (Product-overlap maximizer kills singletons):**
    If $\sqrt{1-\epsilon}\cos\theta + \sqrt{\epsilon}\,c\sin\theta \le \sqrt{1-\epsilon}$
    for all $\theta \in \mathbb{R}$ (with $0 < \epsilon < 1$ and $c \ge 0$), then $c = 0$. -/
theorem product_overlap_maximizer_zero_singletons {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc0 : 0 ≤ c)
    (hmax : ∀ θ : ℝ, Real.sqrt (1 - ε) * Real.cos θ + Real.sqrt ε * c * Real.sin θ ≤
      Real.sqrt (1 - ε)) :
    c = 0 := by
  by_contra hne
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
  -- Choose θ > 0 small enough that sin θ / (1 - cos θ) = cot(θ/2) > √(1-ε)/(√ε c)
  -- Simply take θ = min 1 (√ε * c / (2 * √(1 - ε))) > 0:
  -- since 1 - cos θ ≤ θ^2 / 2 and sin θ ≥ θ / 2 for θ ∈ (0, 1]!
  set a := Real.sqrt (1 - ε)
  set b := Real.sqrt ε * c
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := mul_pos (Real.sqrt_pos.mpr hε0) hc_pos
  set θ : ℝ := min 1 (b / (2 * a))
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθb : θ ≤ b / (2 * a) := min_le_right _ _
  -- Elementary bounds for θ ∈ (0, 1]: 1 - cos θ ≤ θ^2 / 2 and θ / 2 ≤ sin θ
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have hsin : θ / 2 ≤ Real.sin θ := by
    have hd : ∀ z : ℝ, HasDerivAt (fun w => Real.sin w - w / 2) (Real.cos z - 1 / 2) z := fun z => by
      have hhalf : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const (2 : ℝ)
      exact (Real.hasDerivAt_sin z).sub hhalf
    have hmono : MonotoneOn (fun w => Real.sin w - w / 2) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun z _ => (hd z).continuousAt.continuousWithinAt
      · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        rw [(hd z).deriv]
        have hc := Real.one_sub_sq_div_two_le_cos (x := z)
        have hz2 : z ^ 2 ≤ 1 := by nlinarith [hzm.1, hzm.2]
        linarith
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hθ0.le, hθ1⟩ hθ0.le
    simp at h0
    linarith
  have hval := hmax θ
  -- a * (1 - cos θ) ≥ b * sin θ gives a * θ^2 / 2 ≥ b * θ / 2, i.e., a * θ ≥ b,
  -- contradicting θ ≤ b / (2 a)!
  have h1 : b * Real.sin θ ≤ a * (1 - Real.cos θ) := by linarith
  have h2 : b * (θ / 2) ≤ a * (θ ^ 2 / 2) := by nlinarith
  have h3 : b ≤ a * θ := by nlinarith
  have h4 : a * θ ≤ b / 2 := by
    have := mul_le_mul_of_nonneg_left hθb ha.le
    have hcalc : a * (b / (2 * a)) = b / 2 := by field_simp [ha.ne']
    linarith
  linarith

/-! ### Theorem 5: Fixed-Dimension Tangent Cone at Zero and Sharpness -/

/-- Binary GHZ cut vector $g_J(T) = \mathbf{1}[0 < |J \cap T| < |J|]$ on $N$ parties. -/
def ghzCutZ {N : ℕ} (J T : Finset (Fin N)) : ℤ :=
  if 0 < (J ∩ T).card ∧ (J ∩ T).card < J.card then 1 else 0

def ghzCut {N : ℕ} (J T : Finset (Fin N)) : ℝ := ghzCutZ J T

/-- Four-party restriction of a five-party GHZ cut vector $g_J$ (`J ⊆ Fin 5`). -/
def ghzCut4Z (J : Finset (Fin 5)) (S : Finset (Fin 4)) : ℤ :=
  ghzCutZ J (S.image Fin.castSucc)

/-- **Theorem 5(1) (Subpolynomial dimension bound):**
    Under the Theorem 4 expansion $|s_T(\psi) - a_\epsilon g_T - \epsilon s_T(\phi)| \le 7\epsilon$
    and $0 \le s_T(\phi) \le \lfloor N/2\rfloor \log_2 d$, we have
    $$\left|\frac{s_T(\psi)}{a_\epsilon} - g_T\right| \le \frac{\lfloor N/2\rfloor \log_2 d + 7}{\log_2(1/\epsilon)}.$$ -/
theorem tangent_cone_subpoly_dist {ε sψ gT sφ d : ℝ} {N : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hexp : |sψ - (ε * log2 (1 / ε)) * gT - ε * sφ| ≤ 7 * ε)
    (hsφ0 : 0 ≤ sφ) (hsφ_ub : sφ ≤ ((N / 2 : ℕ) : ℝ) * log2 d) :
    |sψ / (ε * log2 (1 / ε)) - gT| ≤ (((N / 2 : ℕ) : ℝ) * log2 d + 7) / log2 (1 / ε) := by
  have hlog_pos : 0 < log2 (1 / ε) := by
    unfold log2
    exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr hε1))
      (Real.log_pos (by norm_num))
  have ha_pos : 0 < ε * log2 (1 / ε) := mul_pos hε0 hlog_pos
  have h1 : |sψ - (ε * log2 (1 / ε)) * gT| ≤ ε * (((N / 2 : ℕ) : ℝ) * log2 d + 7) := by
    have htri : |sψ - (ε * log2 (1 / ε)) * gT| ≤
        |sψ - (ε * log2 (1 / ε)) * gT - ε * sφ| + |ε * sφ| := by
      have := abs_add_le (sψ - (ε * log2 (1 / ε)) * gT - ε * sφ) (ε * sφ)
      simpa using this
    rw [abs_mul, abs_of_pos hε0, abs_of_nonneg hsφ0] at htri
    nlinarith
  have heq : sψ / (ε * log2 (1 / ε)) - gT = (sψ - (ε * log2 (1 / ε)) * gT) / (ε * log2 (1 / ε)) := by
    field_simp [ha_pos.ne']
  rw [heq, abs_div, abs_of_pos ha_pos, div_le_div_iff₀ ha_pos hlog_pos]
  nlinarith

def cutM (jM tM : ℕ) : ℤ :=
  let inter := jM &&& tM
  if inter ≠ 0 ∧ inter ≠ jM then 1 else 0

def cutMIng (jM : ℕ) (a b c d : Fin 5) : ℤ :=
  (cutM jM (bit5 a ||| bit5 c) + cutM jM (bit5 b ||| bit5 c) - cutM jM (bit5 c) - cutM jM (bit5 a ||| bit5 b ||| bit5 c)) +
  (cutM jM (bit5 a ||| bit5 d) + cutM jM (bit5 b ||| bit5 d) - cutM jM (bit5 d) - cutM jM (bit5 a ||| bit5 b ||| bit5 d)) +
  (cutM jM (bit5 c) + cutM jM (bit5 d) - cutM jM (bit5 c ||| bit5 d)) -
  (cutM jM (bit5 a) + cutM jM (bit5 b) - cutM jM (bit5 a ||| bit5 b))

/-- **Theorem 5(2a) (All 26 five-party GHZ cut generators satisfy all 30 $S_5$-Ingletons):**
    Exhaustive kernel check over all $J \subseteq \mathrm{Fin}\,5$ with $|J| \ge 2$ and all
    $120$ permutations $\pi \in S_5$. -/
theorem ghz_cut_ingleton_nonneg :
    ∀ J : Finset (Fin 5), 2 ≤ J.card →
    ∀ π : Equiv.Perm (Fin 5),
      0 ≤ ingleton5Z (permAct4Z π (ghzCut4Z J)) 0 1 2 3 := by
  have hfast : ∀ (J : Finset (Fin 5)), 2 ≤ J.card →
      ∀ (a b c d : Fin 5),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        0 ≤ (ghzCutZ J {a, c} + ghzCutZ J {b, c} - ghzCutZ J {c} - ghzCutZ J {a, b, c}) +
            (ghzCutZ J {a, d} + ghzCutZ J {b, d} - ghzCutZ J {d} - ghzCutZ J {a, b, d}) +
            (ghzCutZ J {c} + ghzCutZ J {d} - ghzCutZ J {c, d}) -
            (ghzCutZ J {a} + ghzCutZ J {b} - ghzCutZ J {a, b}) := by
    have hbit : ∀ (jM : Fin 32) (a b c d : Fin 5),
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → 0 ≤ cutMIng jM.val a b c d := by
      decide
    have hcut_eq : ∀ (J T : Finset (Fin 5)),
        ghzCutZ J T = cutM (∑ x ∈ J, bit5 x) (∑ x ∈ T, bit5 x) := by decide
    have hlt32 : ∀ J : Finset (Fin 5), (∑ x ∈ J, bit5 x) < 32 := by decide
    have h2b : ∀ x y : Fin 5, x ≠ y → (∑ z ∈ ({x, y} : Finset (Fin 5)), bit5 z) = (bit5 x ||| bit5 y) := by decide
    have h3b : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        (∑ w ∈ ({x, y, z} : Finset (Fin 5)), bit5 w) = (bit5 x ||| bit5 y ||| bit5 z) := by decide
    intro J _ a b c d hab hac had hbc hbd hcd
    simp only [hcut_eq, Finset.sum_singleton, h2b a c hac, h2b b c hbc, h2b a d had, h2b b d hbd,
      h2b c d hcd, h2b a b hab, h3b a b c hab hac hbc, h3b a b d hab had hbd]
    exact hbit ⟨∑ x ∈ J, bit5 x, hlt32 J⟩ a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hext_ghz : ∀ (J T : Finset (Fin 5)), fivePartyExtZ (ghzCut4Z J) T = ghzCutZ J T := by
    decide
  intro J hJ π
  unfold ingleton5Z
  dsimp only
  have h1 : ∀ a : Fin 5, fivePartyExtZ (permAct4Z π (ghzCut4Z J)) {a} = ghzCutZ J {π a} := fun a => by
    rw [fivePartyExtZ_permAct4Z, Finset.image_singleton, hext_ghz]
  have h2 : ∀ a b : Fin 5, fivePartyExtZ (permAct4Z π (ghzCut4Z J)) {a, b} = ghzCutZ J {π a, π b} := fun a b => by
    rw [fivePartyExtZ_permAct4Z, Finset.image_insert, Finset.image_singleton, hext_ghz]
  have h3 : ∀ a b c : Fin 5, fivePartyExtZ (permAct4Z π (ghzCut4Z J)) {a, b, c} = ghzCutZ J {π a, π b, π c} := fun a b c => by
    rw [fivePartyExtZ_permAct4Z, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hext_ghz]
  rw [h1 0, h1 1, h1 2, h1 3, h2 0 2, h2 1 2, h2 0 3, h2 1 3, h2 2 3, h2 0 1, h3 0 1 2, h3 0 1 3]
  exact hfast J hJ (π 0) (π 1) (π 2) (π 3)
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))

/-- **Theorem 5(2b) (Sharpness of the subpolynomial threshold via $|\Phi(1/6)\rangle^{\otimes m}$):**
    1. Cauchy–Schwarz maximal product overlap: for $\epsilon \in (0, 1/2)$ and
       $x_i, y_i \in [0, 1]$ with $x_i^2 + y_i^2 = 1$,
       $\sqrt{1-\epsilon}\prod_{i=1}^5 x_i + \sqrt{\epsilon}\prod_{i=1}^5 y_i \le \sqrt{1-\epsilon}$.
    2. For every $\beta > 0$, setting $m(\epsilon) = \lfloor \frac{\beta}{2\log_2 3}\log_2(1/\epsilon)\rfloor$,
       the limiting direction $v = g_{[5]} + \frac{\beta}{2\log_2 3} s(|\Phi(\tfrac{1}{6})\rangle)$
       has strictly negative Ingleton value $-\frac{\beta}{2\log_2 3}\log_2(9/8) < 0$
       (hence lies outside $\mathrm{cone}(G)$). -/
theorem tangent_cone_subpoly_sharpness {β : ℝ} (hβ : 0 < β) :
    (∀ {ε : ℝ} (x y : Fin 5 → ℝ), 0 < ε → ε < 1 / 2 →
      (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i, x i ^ 2 + y i ^ 2 = 1) →
      Real.sqrt (1 - ε) * (∏ i : Fin 5, x i) + Real.sqrt ε * (∏ i : Fin 5, y i) ≤
        Real.sqrt (1 - ε)) ∧
    (let v : Finset (Fin 4) → ℝ := fun S =>
        (ghzCut4Z Finset.univ S : ℝ) + (β / (2 * log2 3)) * phiEntropyVec (1 / 6) S;
      ingleton5 v 0 1 2 3 = -(β / (2 * log2 3)) * log2 (9 / 8) ∧
      ingleton5 v 0 1 2 3 < 0) := by
  constructor
  · intro ε x y hε0 hε1 hx0 hy0 hsq
    have hx_le1 : ∀ i, x i ≤ 1 := fun i => by nlinarith [hsq i, sq_nonneg (y i)]
    have hy_le1 : ∀ i, y i ≤ 1 := fun i => by nlinarith [hsq i, sq_nonneg (x i)]
    have hpx : ∏ i : Fin 5, x i ≤ x 0 * x 1 := by
      rw [Fin.prod_univ_five]
      have h23 : x 2 * x 3 ≤ 1 := mul_le_one₀ (hx_le1 2) (hx0 3) (hx_le1 3)
      have h234 : x 2 * x 3 * x 4 ≤ 1 := mul_le_one₀ h23 (hx0 4) (hx_le1 4)
      calc x 0 * x 1 * x 2 * x 3 * x 4
          = (x 0 * x 1) * (x 2 * x 3 * x 4) := by ring
        _ ≤ (x 0 * x 1) * 1 := mul_le_mul_of_nonneg_left h234 (mul_nonneg (hx0 0) (hx0 1))
        _ = x 0 * x 1 := mul_one _
    have hpy : ∏ i : Fin 5, y i ≤ y 0 * y 1 := by
      rw [Fin.prod_univ_five]
      have h23 : y 2 * y 3 ≤ 1 := mul_le_one₀ (hy_le1 2) (hy0 3) (hy_le1 3)
      have h234 : y 2 * y 3 * y 4 ≤ 1 := mul_le_one₀ h23 (hy0 4) (hy_le1 4)
      calc y 0 * y 1 * y 2 * y 3 * y 4
          = (y 0 * y 1) * (y 2 * y 3 * y 4) := by ring
        _ ≤ (y 0 * y 1) * 1 := mul_le_mul_of_nonneg_left h234 (mul_nonneg (hy0 0) (hy0 1))
        _ = y 0 * y 1 := mul_one _
    have hcs : x 0 * x 1 + y 0 * y 1 ≤ 1 := by
      have h1 : (x 0 * x 1 + y 0 * y 1) ^ 2 ≤ (x 0 ^ 2 + y 0 ^ 2) * (x 1 ^ 2 + y 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 * y 1 - y 0 * x 1)]
      rw [hsq 0, hsq 1, mul_one] at h1
      nlinarith [hx0 0, hx0 1, hy0 0, hy0 1]
    have hs_le : Real.sqrt ε ≤ Real.sqrt (1 - ε) := Real.sqrt_le_sqrt (by linarith)
    have hpy0 : 0 ≤ ∏ i : Fin 5, y i := Finset.prod_nonneg fun i _ => hy0 i
    calc Real.sqrt (1 - ε) * (∏ i : Fin 5, x i) + Real.sqrt ε * (∏ i : Fin 5, y i)
        ≤ Real.sqrt (1 - ε) * (x 0 * x 1) + Real.sqrt (1 - ε) * (y 0 * y 1) := by
          nlinarith [Real.sqrt_nonneg (1 - ε), Real.sqrt_nonneg ε]
      _ = Real.sqrt (1 - ε) * (x 0 * x 1 + y 0 * y 1) := by ring
      _ ≤ Real.sqrt (1 - ε) * 1 := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - ε) := mul_one _
  · dsimp only
    have hlin : ∀ (c : ℝ) (f g : Finset (Fin 4) → ℝ),
        ingleton5 (fun S => f S + c * g S) 0 1 2 3 =
          ingleton5 f 0 1 2 3 + c * ingleton5 g 0 1 2 3 := by
      intro c f g
      have hext : ∀ S, fivePartyExt (fun T => f T + c * g T) S =
          fivePartyExt f S + c * fivePartyExt g S := by
        intro S; unfold fivePartyExt; split_ifs <;> rfl
      unfold ingleton5; simp only [hext]; ring
    rw [hlin]
    have hghz0 : ingleton5 (fun S => (ghzCut4Z Finset.univ S : ℝ)) 0 1 2 3 = 0 := by
      have hZ : ingleton5Z (ghzCut4Z Finset.univ) 0 1 2 3 = 0 := by decide
      have hext : ∀ S, fivePartyExt (fun T => (ghzCut4Z Finset.univ T : ℝ)) S =
          (fivePartyExtZ (ghzCut4Z Finset.univ) S : ℝ) := by
        intro S; unfold fivePartyExt fivePartyExtZ; split_ifs <;> rfl
      have hcast : ingleton5 (fun S => (ghzCut4Z Finset.univ S : ℝ)) 0 1 2 3 =
          (ingleton5Z (ghzCut4Z Finset.univ) 0 1 2 3 : ℝ) := by
        unfold ingleton5 ingleton5Z; simp only [hext]; push_cast; ring
      rw [hcast, hZ]; norm_num
    rw [hghz0, zero_add, phi_one_sixth_witness.1]
    have hlog3 : 0 < log2 3 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    have hlog98 : 0 < log2 (9 / 8) := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    refine ⟨by ring, ?_⟩
    have : 0 < β / (2 * log2 3) * log2 (9 / 8) := by positivity
    linarith

/-! ### Theorem 6: Quantitative Separation and Superpolynomial Dimension Lower Bound -/

/-- The 15 canonical five-party cuts (5 singletons and 10 pairs of `Fin 5`). -/
def canonicalCuts5 : List (Finset (Fin 5)) :=
  [{0}, {1}, {2}, {3}, {4},
   {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- Five-party pure-state mutual information `I(X:Y)` on `s : Finset (Fin 5) → ℝ`. -/
def mi5 (s : Finset (Fin 5) → ℝ) (a b : Fin 5) : ℝ := s {a} + s {b} - s {a, b}

/-- Five-party pure-state conditional mutual information `I(a:b|c)` on `s : Finset (Fin 5) → ℝ`. -/
def cmi5 (s : Finset (Fin 5) → ℝ) (a b c : Fin 5) : ℝ :=
  s {a, c} + s {b, c} - s {c} - s {a, b, c}

/-- Canonical-cut representation of the 10-term SSA-nonnegative linear witness $L_{\mathrm{I}}$
    for `rayI` (`C_I = 35`) and $L_{\mathrm{II}}$ for `rayII` (`C_II = 29`). -/
def witnessLI (s : Finset (Fin 5) → ℝ) : ℝ :=
  cmi5 s 0 1 2 + cmi5 s 0 2 1 + cmi5 s 0 3 1 + cmi5 s 1 2 0 + cmi5 s 1 3 0 +
  mi5 s 2 3 + mi5 s 2 4 + mi5 s 3 4 + cmi5 s 0 4 1 + cmi5 s 1 4 0

def witnessLII (s : Finset (Fin 5) → ℝ) : ℝ :=
  cmi5 s 0 1 2 + cmi5 s 0 2 1 + cmi5 s 0 3 1 + cmi5 s 1 2 0 + cmi5 s 1 3 0 +
  mi5 s 2 3 + mi5 s 2 4 + mi5 s 3 4 + mi5 s 0 4 + mi5 s 1 4

/-- Integer versions of `witnessLI` and `witnessLII` on `Finset (Fin 5) → ℤ` for kernel `decide`. -/
def mi5Z (s : Finset (Fin 5) → ℤ) (a b : Fin 5) : ℤ := s {a} + s {b} - s {a, b}
def cmi5Z (s : Finset (Fin 5) → ℤ) (a b c : Fin 5) : ℤ :=
  s {a, c} + s {b, c} - s {c} - s {a, b, c}

def witnessLIZ (s : Finset (Fin 5) → ℤ) : ℤ :=
  cmi5Z s 0 1 2 + cmi5Z s 0 2 1 + cmi5Z s 0 3 1 + cmi5Z s 1 2 0 + cmi5Z s 1 3 0 +
  mi5Z s 2 3 + mi5Z s 2 4 + mi5Z s 3 4 + cmi5Z s 0 4 1 + cmi5Z s 1 4 0

def witnessLIIZ (s : Finset (Fin 5) → ℤ) : ℤ :=
  cmi5Z s 0 1 2 + cmi5Z s 0 2 1 + cmi5Z s 0 3 1 + cmi5Z s 1 2 0 + cmi5Z s 1 3 0 +
  mi5Z s 2 3 + mi5Z s 2 4 + mi5Z s 3 4 + mi5Z s 0 4 + mi5Z s 1 4

/-- Exact coefficients of `witnessLI` and `witnessLII` on the 15 canonical cuts
    (for any five-party pure-state symmetric function $s(T) = s(T^c)$). -/
def coeffLI (T : Finset (Fin 5)) : ℤ :=
  witnessLIZ (fun U => if U = T ∨ U = Tᶜ then 1 else 0)

def coeffLII (T : Finset (Fin 5)) : ℤ :=
  witnessLIIZ (fun U => if U = T ∨ U = Tᶜ then 1 else 0)

/-- **Theorem 6 (Witness properties & Table II):**
    1. $L_{\mathrm{I}}(r_{\mathrm{I}}) = 0$ and $L_{\mathrm{II}}(r_{\mathrm{II}}) = 0$.
    2. $\ell_1$ norms on the 15 canonical cuts: $\|L_{\mathrm{I}}\|_1 = 35$, $\|L_{\mathrm{II}}\|_1 = 29$.
    3. For every one of the 26 GHZ cut generators $g_J$ ($|J| \ge 2$), $L_{\mathrm{I}}(g_J) \ge 1$
       and $L_{\mathrm{II}}(g_J) \ge 1$, with exact Table II frequency counts
       `(2, 11, 11, 0, 0, 2)` and `(1, 10, 11, 1, 1, 2)`. -/
theorem witness_LI_LII_properties :
    witnessLIZ (fivePartyExtZ rayIZ) = 0 ∧
    witnessLIIZ (fivePartyExtZ rayIIZ) = 0 ∧
    (canonicalCuts5.map fun T => (coeffLI T).natAbs).sum = 35 ∧
    (canonicalCuts5.map fun T => (coeffLII T).natAbs).sum = 29 ∧
    (∀ J : Finset (Fin 5), 2 ≤ J.card →
      1 ≤ witnessLIZ (ghzCutZ J) ∧ 1 ≤ witnessLIIZ (ghzCutZ J)) ∧
    ([1, 2, 3, 4, 5, 6].map fun v =>
      (Finset.univ.filter fun J : Finset (Fin 5) =>
        2 ≤ J.card ∧ witnessLIZ (ghzCutZ J) = v).card) = [2, 11, 11, 0, 0, 2] ∧
    ([1, 2, 3, 4, 5, 6].map fun v =>
      (Finset.univ.filter fun J : Finset (Fin 5) =>
        2 ≤ J.card ∧ witnessLIIZ (ghzCutZ J) = v).card) = [1, 10, 11, 1, 1, 2] := by
  decide

/-- Helper: `witnessLI` and `witnessLII` are linear functionals of $\ell_1$ norm $35$ and $29$
    on five-party pure-state symmetric functions ($s(T) = s(T^c)$). -/
lemma witnessLI_eq_sum_canonical (s : Finset (Fin 5) → ℝ)
    (hsym : ∀ T : Finset (Fin 5), s Tᶜ = s T) :
    witnessLI s = (canonicalCuts5.map fun T => (coeffLI T : ℝ) * s T).sum := by
  have h012 : s {0, 1, 2} = s {3, 4} := by
    rw [show ({0, 1, 2} : Finset (Fin 5)) = ({3, 4} : Finset (Fin 5))ᶜ by decide, hsym]
  have h013 : s {0, 1, 3} = s {2, 4} := by
    rw [show ({0, 1, 3} : Finset (Fin 5)) = ({2, 4} : Finset (Fin 5))ᶜ by decide, hsym]
  have h014 : s {0, 1, 4} = s {2, 3} := by
    rw [show ({0, 1, 4} : Finset (Fin 5)) = ({2, 3} : Finset (Fin 5))ᶜ by decide, hsym]
  have h021 : ({0, 2, 1} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h031 : ({0, 3, 1} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h120 : ({1, 2, 0} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h130 : ({1, 3, 0} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h041 : ({0, 4, 1} : Finset (Fin 5)) = {0, 1, 4} := by decide
  have h140 : ({1, 4, 0} : Finset (Fin 5)) = {0, 1, 4} := by decide
  have h102 : ({1, 0, 2} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h103 : ({1, 0, 3} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h104 : ({1, 0, 4} : Finset (Fin 5)) = {0, 1, 4} := by decide
  have h10 : ({1, 0} : Finset (Fin 5)) = {0, 1} := by decide
  have h20 : ({2, 0} : Finset (Fin 5)) = {0, 2} := by decide
  have h21 : ({2, 1} : Finset (Fin 5)) = {1, 2} := by decide
  have h30 : ({3, 0} : Finset (Fin 5)) = {0, 3} := by decide
  have h31 : ({3, 1} : Finset (Fin 5)) = {1, 3} := by decide
  have h40 : ({4, 0} : Finset (Fin 5)) = {0, 4} := by decide
  have h41 : ({4, 1} : Finset (Fin 5)) = {1, 4} := by decide
  unfold witnessLI cmi5 mi5 canonicalCuts5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h021, h031, h120, h130, h041, h140, h102, h103, h104,
    h10, h20, h21, h30, h31, h40, h41, h012, h013, h014]
  have c0 : coeffLI {0} = -3 := by decide
  have c1 : coeffLI {1} = -3 := by decide
  have c2 : coeffLI {2} = 1 := by decide
  have c3 : coeffLI {3} = 2 := by decide
  have c4 : coeffLI {4} = 2 := by decide
  have c01 : coeffLI {0, 1} = 6 := by decide
  have c02 : coeffLI {0, 2} = 2 := by decide
  have c03 : coeffLI {0, 3} = 1 := by decide
  have c04 : coeffLI {0, 4} = 1 := by decide
  have c12 : coeffLI {1, 2} = 2 := by decide
  have c13 : coeffLI {1, 3} = 1 := by decide
  have c14 : coeffLI {1, 4} = 1 := by decide
  have c23 : coeffLI {2, 3} = -3 := by decide
  have c24 : coeffLI {2, 4} = -3 := by decide
  have c34 : coeffLI {3, 4} = -4 := by decide
  rw [c0, c1, c2, c3, c4, c01, c02, c03, c04, c12, c13, c14, c23, c24, c34]
  push_cast
  ring

lemma witnessLII_eq_sum_canonical (s : Finset (Fin 5) → ℝ)
    (hsym : ∀ T : Finset (Fin 5), s Tᶜ = s T) :
    witnessLII s = (canonicalCuts5.map fun T => (coeffLII T : ℝ) * s T).sum := by
  have h012 : s {0, 1, 2} = s {3, 4} := by
    rw [show ({0, 1, 2} : Finset (Fin 5)) = ({3, 4} : Finset (Fin 5))ᶜ by decide, hsym]
  have h013 : s {0, 1, 3} = s {2, 4} := by
    rw [show ({0, 1, 3} : Finset (Fin 5)) = ({2, 4} : Finset (Fin 5))ᶜ by decide, hsym]
  have h021 : ({0, 2, 1} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h031 : ({0, 3, 1} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h120 : ({1, 2, 0} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h130 : ({1, 3, 0} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h102 : ({1, 0, 2} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h103 : ({1, 0, 3} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have h10 : ({1, 0} : Finset (Fin 5)) = {0, 1} := by decide
  have h20 : ({2, 0} : Finset (Fin 5)) = {0, 2} := by decide
  have h21 : ({2, 1} : Finset (Fin 5)) = {1, 2} := by decide
  have h30 : ({3, 0} : Finset (Fin 5)) = {0, 3} := by decide
  have h31 : ({3, 1} : Finset (Fin 5)) = {1, 3} := by decide
  unfold witnessLII cmi5 mi5 canonicalCuts5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h021, h031, h120, h130, h102, h103, h10, h20, h21, h30, h31, h012, h013]
  have c0 : coeffLII {0} = -1 := by decide
  have c1 : coeffLII {1} = -1 := by decide
  have c2 : coeffLII {2} = 1 := by decide
  have c3 : coeffLII {3} = 2 := by decide
  have c4 : coeffLII {4} = 4 := by decide
  have c01 : coeffLII {0, 1} = 4 := by decide
  have c02 : coeffLII {0, 2} = 2 := by decide
  have c03 : coeffLII {0, 3} = 1 := by decide
  have c04 : coeffLII {0, 4} = -1 := by decide
  have c12 : coeffLII {1, 2} = 2 := by decide
  have c13 : coeffLII {1, 3} = 1 := by decide
  have c14 : coeffLII {1, 4} = -1 := by decide
  have c23 : coeffLII {2, 3} = -1 := by decide
  have c24 : coeffLII {2, 4} = -3 := by decide
  have c34 : coeffLII {3, 4} = -4 := by decide
  rw [c0, c1, c2, c3, c4, c01, c02, c03, c04, c12, c13, c14, c23, c24, c34]
  push_cast
  ring

/-- **Theorem 6(1) (`eq:quant-sep`):** Quantitative separation from $r_{\mathrm{I}}$ ($C_{\mathrm{I}} = 35$)
    and $r_{\mathrm{II}}$ ($C_{\mathrm{II}} = 29$).
    For any symmetric five-party entropy vector $s_\psi$ obeying the Theorem 4 expansion
    $|s_\psi(T) - a_\epsilon g(T) - \epsilon s_\phi(T)| \le 7\epsilon$ with $L_h(g) \ge 1$ and
    $L_h(s_\phi) \ge 0$, and any $t \ge 0$ and $\Delta \ge \max_{T \in \mathrm{canonicalCuts5}} |s_\psi(T) - t h(T)|$,
    we have $\Delta \ge \frac{a_\epsilon}{C_h} - 7\epsilon$. -/
theorem ray_quantitative_separation
    {isRayI : Bool}
    (sψ g sφ : Finset (Fin 5) → ℝ)
    (hsψ_sym : ∀ T, sψ Tᶜ = sψ T)
    (hg_sym : ∀ T, g Tᶜ = g T)
    (hsφ_sym : ∀ T, sφ Tᶜ = sφ T)
    {ε t Δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hexp : ∀ T ∈ canonicalCuts5, |sψ T - (ε * log2 (1 / ε)) * g T - ε * sφ T| ≤ 7 * ε)
    (hdist : ∀ T ∈ canonicalCuts5,
      |sψ T - t * (if isRayI then fivePartyExt rayI T else fivePartyExt rayII T)| ≤ Δ)
    (hLg : 1 ≤ if isRayI then witnessLI g else witnessLII g)
    (hLsφ : 0 ≤ if isRayI then witnessLI sφ else witnessLII sφ) :
    let Ch : ℝ := if isRayI then 35 else 29
    (ε * log2 (1 / ε)) / Ch - 7 * ε ≤ Δ := by
  dsimp only
  have ha_nonneg : 0 ≤ ε * log2 (1 / ε) := by
    apply mul_nonneg hε0.le
    unfold log2
    have h1 : 1 ≤ 1 / ε := by rw [one_le_div hε0]; linarith
    exact div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le
  -- Helper: bound |∑ c_T u_T| ≤ (∑ |c_T|) * B whenever ∀ T ∈ L, |u_T| ≤ B
  have hsum_abs : ∀ (L : List (Finset (Fin 5))) (c : Finset (Fin 5) → ℤ)
      (u : Finset (Fin 5) → ℝ) (B : ℝ),
      (∀ T ∈ L, |u T| ≤ B) →
      (L.map fun T => (c T : ℝ) * u T).sum ≤
        ((L.map fun T => (c T).natAbs).sum : ℝ) * B := by
    intro L c u B hB
    induction L with
    | nil => simp
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hT : (c T : ℝ) * u T ≤ ((c T).natAbs : ℝ) * B := by
        calc (c T : ℝ) * u T ≤ |(c T : ℝ) * u T| := le_abs_self _
          _ = |(c T : ℝ)| * |u T| := abs_mul _ _
          _ = ((c T).natAbs : ℝ) * |u T| := by
                have hab : |(c T : ℝ)| = ((c T).natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                rw [hab]
          _ ≤ ((c T).natAbs : ℝ) * B := mul_le_mul_of_nonneg_left (hB T (List.mem_cons_self ..)) (Nat.cast_nonneg _)
      have hrest := ih (fun U hU => hB U (List.mem_cons_of_mem _ hU))
      linarith
  have hray_sym : ∀ r : Finset (Fin 4) → ℝ, ∀ T : Finset (Fin 5),
      fivePartyExt r Tᶜ = fivePartyExt r T := by
    intro r T
    unfold fivePartyExt
    by_cases h4 : (4 : Fin 5) ∈ T
    · have h4c : (4 : Fin 5) ∉ Tᶜ := by simp [h4]
      rw [if_neg h4c, if_pos h4]
      congr 1; ext i; simp
    · have h4c : (4 : Fin 5) ∈ Tᶜ := by simp [h4]
      rw [if_pos h4c, if_neg h4]
      congr 1; ext i; simp
  cases isRayI
  · -- Ray II (C_II = 29)
    simp only [Bool.false_eq_true, ↓reduceIte] at hdist hLg hLsφ ⊢
    have hLray : witnessLII (fivePartyExt rayII) = 0 := by
      have hZ := witness_LI_LII_properties.2.1
      have hcast : witnessLII (fivePartyExt rayII) = (witnessLIIZ (fivePartyExtZ rayIIZ) : ℝ) := by
        have he : ∀ S, fivePartyExt rayII S = (fivePartyExtZ rayIIZ S : ℝ) := by
          intro S; unfold fivePartyExt fivePartyExtZ rayII; split_ifs <;> rfl
        unfold witnessLII witnessLIIZ cmi5 cmi5Z mi5 mi5Z; simp only [he]; push_cast; ring
      rw [hcast, hZ]; norm_num
    have hnorm := witness_LI_LII_properties.2.2.2.1
    have h1 : witnessLII sψ ≤ 29 * Δ := by
      have hsub : witnessLII sψ =
          (canonicalCuts5.map fun T => (coeffLII T : ℝ) * (sψ T - t * fivePartyExt rayII T)).sum := by
        have hlin : witnessLII (fun T => sψ T - t * fivePartyExt rayII T) =
            witnessLII sψ - t * witnessLII (fivePartyExt rayII) := by
          unfold witnessLII cmi5 mi5; ring
        have hsym_diff : ∀ T, (fun U => sψ U - t * fivePartyExt rayII U) Tᶜ =
            (fun U => sψ U - t * fivePartyExt rayII U) T := fun T => by
          simp only [hsψ_sym T, hray_sym rayII T]
        rw [← witnessLII_eq_sum_canonical _ hsym_diff, hlin, hLray, mul_zero, sub_zero]
      rw [hsub]
      have hb := hsum_abs canonicalCuts5 coeffLII (fun T => sψ T - t * fivePartyExt rayII T) Δ hdist
      rw [hnorm] at hb
      simpa using hb
    have h2 : (ε * log2 (1 / ε)) * witnessLII g + ε * witnessLII sφ - witnessLII sψ ≤ 29 * (7 * ε) := by
      set u : Finset (Fin 5) → ℝ := fun T => (ε * log2 (1 / ε)) * g T + ε * sφ T - sψ T
      have hu_sym : ∀ T, u Tᶜ = u T := fun T => by simp only [u, hg_sym T, hsφ_sym T, hsψ_sym T]
      have hu_bnd : ∀ T ∈ canonicalCuts5, |u T| ≤ 7 * ε := by
        intro T hT
        have := hexp T hT
        have heq : u T = -(sψ T - (ε * log2 (1 / ε)) * g T - ε * sφ T) := by simp only [u]; ring
        rw [heq, abs_neg]; exact this
      have hlin : witnessLII u =
          (ε * log2 (1 / ε)) * witnessLII g + ε * witnessLII sφ - witnessLII sψ := by
        unfold witnessLII cmi5 mi5; simp only [u]; ring
      rw [← hlin, witnessLII_eq_sum_canonical u hu_sym]
      have hb := hsum_abs canonicalCuts5 coeffLII u (7 * ε) hu_bnd
      rw [hnorm] at hb
      simpa using hb
    nlinarith
  · -- Ray I (C_I = 35)
    simp only [↓reduceIte] at hdist hLg hLsφ ⊢
    have hLray : witnessLI (fivePartyExt rayI) = 0 := by
      have hZ := witness_LI_LII_properties.1
      have hcast : witnessLI (fivePartyExt rayI) = (witnessLIZ (fivePartyExtZ rayIZ) : ℝ) := by
        have he : ∀ S, fivePartyExt rayI S = (fivePartyExtZ rayIZ S : ℝ) := by
          intro S; unfold fivePartyExt fivePartyExtZ rayI; split_ifs <;> rfl
        unfold witnessLI witnessLIZ cmi5 cmi5Z mi5 mi5Z; simp only [he]; push_cast; ring
      rw [hcast, hZ]; norm_num
    have hnorm := witness_LI_LII_properties.2.2.1
    have h1 : witnessLI sψ ≤ 35 * Δ := by
      have hsub : witnessLI sψ =
          (canonicalCuts5.map fun T => (coeffLI T : ℝ) * (sψ T - t * fivePartyExt rayI T)).sum := by
        have hlin : witnessLI (fun T => sψ T - t * fivePartyExt rayI T) =
            witnessLI sψ - t * witnessLI (fivePartyExt rayI) := by
          unfold witnessLI cmi5 mi5; ring
        have hsym_diff : ∀ T, (fun U => sψ U - t * fivePartyExt rayI U) Tᶜ =
            (fun U => sψ U - t * fivePartyExt rayI U) T := fun T => by
          simp only [hsψ_sym T, hray_sym rayI T]
        rw [← witnessLI_eq_sum_canonical _ hsym_diff, hlin, hLray, mul_zero, sub_zero]
      rw [hsub]
      have hb := hsum_abs canonicalCuts5 coeffLI (fun T => sψ T - t * fivePartyExt rayI T) Δ hdist
      rw [hnorm] at hb
      simpa using hb
    have h2 : (ε * log2 (1 / ε)) * witnessLI g + ε * witnessLI sφ - witnessLI sψ ≤ 35 * (7 * ε) := by
      set u : Finset (Fin 5) → ℝ := fun T => (ε * log2 (1 / ε)) * g T + ε * sφ T - sψ T
      have hu_sym : ∀ T, u Tᶜ = u T := fun T => by simp only [u, hg_sym T, hsφ_sym T, hsψ_sym T]
      have hu_bnd : ∀ T ∈ canonicalCuts5, |u T| ≤ 7 * ε := by
        intro T hT
        have := hexp T hT
        have heq : u T = -(sψ T - (ε * log2 (1 / ε)) * g T - ε * sφ T) := by simp only [u]; ring
        rw [heq, abs_neg]; exact this
      have hlin : witnessLI u =
          (ε * log2 (1 / ε)) * witnessLI g + ε * witnessLI sφ - witnessLI sψ := by
        unfold witnessLI cmi5 mi5; simp only [u]; ring
      rw [← hlin, witnessLI_eq_sum_canonical u hu_sym]
      have hb := hsum_abs canonicalCuts5 coeffLI u (7 * ε) hu_bnd
      rw [hnorm] at hb
      simpa using hb
    nlinarith

/-- **Theorem 6(2) (`eq:superpoly`):** Universal superpolynomial dimension lower bound on all
    five parties (covering both directional $t_n \downarrow 0$ and fixed-scale $t_n \equiv t > 0$
    approximations once $\epsilon_n \to 0^+$):
    if $\Delta_n / t_n \to 0$, $\epsilon_n \to 0^+$, $\Delta_n \ge a_{\epsilon_n} / C_h - 7\epsilon_n$,
    and $s_i(\psi_n) \le a_{\epsilon_n} + \epsilon_n \log_2 d_{i,n} + 7\epsilon_n$ with
    $s_i(\psi_n) / t_n \to h_i > 0$, then:
    1. $a_{\epsilon_n} / t_n \to 0$,
    2. for every $\eta > 0$, eventually $\epsilon_n \log_2 d_{i,n} / t_n \ge h_i - \eta$,
    3. $\log_2 d_{i,n} / \log_2(1 / \epsilon_n) \to +\infty$. -/
theorem superpolynomial_dimension_growth {Ch hi : ℝ} (hCh : 0 < Ch) (hhi : 0 < hi)
    (t ε Δ s d : ℕ → ℝ)
    (ht_pos : ∀ n, 0 < t n)
    (hε_pos : ∀ n, 0 < ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hΔ_tendsto : Tendsto (fun n => Δ n / t n) atTop (𝓝 0))
    (hs_tendsto : Tendsto (fun n => s n / t n) atTop (𝓝 hi))
    (hsep : ∀ᶠ n in atTop, (ε n * log2 (1 / ε n)) / Ch - 7 * ε n ≤ Δ n)
    (hdim : ∀ᶠ n in atTop, s n ≤ ε n * log2 (1 / ε n) + ε n * log2 (d n) + 7 * ε n) :
    Tendsto (fun n => (ε n * log2 (1 / ε n)) / t n) atTop (𝓝 0) ∧
    (∀ η > 0, ∀ᶠ n in atTop, hi - η ≤ (ε n * log2 (d n)) / t n) ∧
    Tendsto (fun n => log2 (d n) / log2 (1 / ε n)) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- First, log2 (1 / ε n) → +∞
  have hlog_atTop : Tendsto (fun n => log2 (1 / ε n)) atTop atTop := by
    have hinv : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto
          (Filter.Eventually.of_forall hε_pos))
    have hlog := Real.tendsto_log_atTop.comp hinv
    have heq : (fun n => log2 (1 / ε n)) = (fun n => (Real.log 2)⁻¹ * Real.log ((ε n)⁻¹)) := by
      funext n; unfold log2; rw [one_div]; ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hlog2) hlog
  -- For large n, log2 (1 / ε n) ≥ 14 * Ch, so a_ε / (2 Ch) ≤ a_ε / Ch - 7 ε ≤ Δ
  have ha_tendsto : Tendsto (fun n => (ε n * log2 (1 / ε n)) / t n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have h1 : ∀ᶠ n in atTop, 14 * Ch ≤ log2 (1 / ε n) :=
      hlog_atTop.eventually_ge_atTop (14 * Ch)
    have h2 : ∀ᶠ n in atTop, Δ n / t n < η / (2 * Ch) := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hΔ_tendsto) (η / (2 * Ch)) (by positivity)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; exact this.2⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsep.and (h1.and h2))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hsp, hlg, hdt⟩ := hN n hn
    have hlg_pos : 0 < log2 (1 / ε n) := by linarith
    have ha_pos : 0 < ε n * log2 (1 / ε n) := mul_pos (hε_pos n) hlg_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos ha_pos (ht_pos n))]
    -- 7 * ε n ≤ (ε n * log2 (1 / ε n)) / (2 * Ch)
    have h7 : 7 * ε n ≤ (ε n * log2 (1 / ε n)) / (2 * Ch) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hε_pos n]
    have hhalf : (ε n * log2 (1 / ε n)) / (2 * Ch) ≤ Δ n := by
      have : (ε n * log2 (1 / ε n)) / Ch = 2 * ((ε n * log2 (1 / ε n)) / (2 * Ch)) := by
        field_simp [hCh.ne']
      linarith
    have hdiv : (ε n * log2 (1 / ε n)) / t n ≤ 2 * Ch * (Δ n / t n) := by
      rw [div_le_iff₀ (ht_pos n)]
      have hcalc : 2 * Ch * (Δ n / t n) * t n = 2 * Ch * Δ n := by field_simp [(ht_pos n).ne']
      rw [hcalc]
      rw [div_le_iff₀ (by positivity)] at hhalf
      linarith
    have hmul : 2 * Ch * (Δ n / t n) < η := by
      have := mul_lt_mul_of_pos_left hdt (by positivity : 0 < 2 * Ch)
      have hcalc : 2 * Ch * (η / (2 * Ch)) = η := by field_simp [hCh.ne']
      linarith
    linarith
  -- Part 2: liminf ε_n log2 d_n / t_n ≥ h_i
  have hliminf : ∀ η > 0, ∀ᶠ n in atTop, hi - η ≤ (ε n * log2 (d n)) / t n := by
    intro η hη
    have hs_ev : ∀ᶠ n in atTop, hi - η / 2 ≤ s n / t n := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tendsto) (η / 2) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, abs_lt] at this; linarith⟩
    have ha_ev : ∀ᶠ n in atTop, (ε n * log2 (1 / ε n)) / t n ≤ η / 4 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tendsto) (η / 4) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
    have hlg_ev : ∀ᶠ n in atTop, 7 ≤ log2 (1 / ε n) := hlog_atTop.eventually_ge_atTop 7
    filter_upwards [hdim, hs_ev, ha_ev, hlg_ev] with n hdn hsn han hlgn
    have h7 : 7 * ε n ≤ ε n * log2 (1 / ε n) := by nlinarith [hε_pos n]
    have hdiv : s n / t n ≤ 2 * ((ε n * log2 (1 / ε n)) / t n) + (ε n * log2 (d n)) / t n := by
      have : s n ≤ 2 * (ε n * log2 (1 / ε n)) + ε n * log2 (d n) := by linarith
      have hq := div_le_div_of_nonneg_right this (ht_pos n).le
      have hrhs : (2 * (ε n * log2 (1 / ε n)) + ε n * log2 (d n)) / t n =
          2 * ((ε n * log2 (1 / ε n)) / t n) + (ε n * log2 (d n)) / t n := by ring
      linarith
    linarith
  -- Part 3: log2 (d n) / log2 (1 / ε n) → +∞
  have hsuper : Tendsto (fun n => log2 (d n) / log2 (1 / ε n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    set M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 := hliminf (hi / 2) (by linarith)
    have h2 : ∀ᶠ n in atTop, (ε n * log2 (1 / ε n)) / t n ≤ hi / (2 * M') := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tendsto) (hi / (2 * M')) (by positivity)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
    have h3 : ∀ᶠ n in atTop, 1 ≤ log2 (1 / ε n) := hlog_atTop.eventually_ge_atTop 1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hlb, hub, hlg⟩ := hN n hn
    have hlg_pos : 0 < log2 (1 / ε n) := by linarith
    have hratio : log2 (d n) / log2 (1 / ε n) =
        ((ε n * log2 (d n)) / t n) / ((ε n * log2 (1 / ε n)) / t n) := by
      field_simp [(hε_pos n).ne', (ht_pos n).ne', hlg_pos.ne']
    rw [hratio]
    have ha_pos : 0 < (ε n * log2 (1 / ε n)) / t n :=
      div_pos (mul_pos (hε_pos n) hlg_pos) (ht_pos n)
    have hge : M' ≤ ((ε n * log2 (d n)) / t n) / ((ε n * log2 (1 / ε n)) / t n) := by
      rw [le_div_iff₀ ha_pos]
      have hmul := mul_le_mul_of_nonneg_left hub hM'.le
      have hcalc : M' * (hi / (2 * M')) = hi / 2 := by field_simp [hM'.ne']
      linarith
    exact le_trans (le_max_left _ _) hge
  exact ⟨ha_tendsto, hliminf, hsuper⟩

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
