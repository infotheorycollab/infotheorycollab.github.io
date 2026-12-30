import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ScalarLi
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness

/-!
# High-Dimensional Sharpness for `n`-Fold Uniform Balls (Theorem 5(2))

Proves that for every `n ≥ 2` and `α > 1`, the `n`-fold convolution of i.i.d. uniform
Euclidean unit balls `X_1, ..., X_n ~ Unif(B_2^d)` attains the `n`-summand Ram–Sason
constant `c_*(α, n)` as `d → ∞`:
1. `iterConvDensity`: `n`-fold iterated convolution density `f^{*n}`.
2. `nfold_ram_sason_lower`: `cStarN α n ≤ N_α(f^{*n}) / (n * N_α(f))` for all `d ≥ 1`, `n ≥ 2`, `α > 1`
   (by induction on `n` using `sharp_young_nd_conv`).
3. Explicit closed-form Cholesky factor of the equiangular Gram matrix `G^* = (1 + 1/m) I_m - (1/m) J_m`.
4. Elementary second-moment / Markov lower bound on `I_{n, d}` in `ℝ^m × ℝ^{d - m}` proving
   `liminf_{d → ∞} (v_d g_{n, d}(0))^{1/d} ≥ L_n`.
5. Transverse factorization on the optimal spherical shell `‖x‖ ≈ n r_0^*` (`r_0^* = (1 + (n-1)α)^{-1/2}`),
   proving `thm_sharp_highd_nfold_balls` (**Theorem 5(2)**).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Section 1: Iterated convolution and `n`-summand Ram–Sason lower bound -/

/-- `(k + 1)`-fold convolution density `f^{*(k+1)}` on `ℝ^d`. -/
noncomputable def iterConvDensity {d : ℕ} : ℕ → Density d → Density d
  | 0, f => f
  | k + 1, f => convDensityD (iterConvDensity k f) f

lemma hasFiniteRenyiEntropy_iterConv {d : ℕ} {α : ℝ} (hα : 1 < α) (f : Density d)
    (hf : HasFiniteRenyiEntropy α f) : ∀ k : ℕ, HasFiniteRenyiEntropy α (iterConvDensity k f)
  | 0 => hf
  | k + 1 => (hasFiniteRenyiEntropy_conv hα (hasFiniteRenyiEntropy_iterConv hα f hf k) hf).1

/-- Exact constant identity for `n`-summand Sharp Young:
`((youngConst p_1)^n / youngConst α)^{-2 α / (α - 1)} = n * cStarN α n`,
where `p_1 = 1 / (1 - (1 - 1/α) / n)`. -/
lemma youngConst_nfold_eq_cStarN {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    let a := 1 - 1 / α
    let p1 := 1 / (1 - a / (n : ℝ))
    ((youngConst p1) ^ n / youngConst α) ^ (-(2 * α / (α - 1))) = (n : ℝ) * cStarN α n := by
  intro a p1
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have ha0 : 0 < a := aParam_pos hα
  have ha1 : a < 1 := aParam_lt_one hα
  have h1an : 0 < 1 - a / (n : ℝ) := by
    rw [sub_pos]; exact (div_lt_one hn0).mpr (lt_trans ha1 hn1)
  have hp1 : 1 < p1 := by
    dsimp only [p1]; rw [one_lt_div h1an]; rw [sub_lt_self_iff]; exact div_pos ha0 hn0
  have hC_pos : 0 < (youngConst p1) ^ n / youngConst α :=
    div_pos (pow_pos (youngConst_pos hp1) n) (youngConst_pos hα)
  have h1sub_pos : 0 < 1 - (α - 1) / ((n : ℝ) * α) := by
    have heq : 1 - (α - 1) / ((n : ℝ) * α) = 1 - a / (n : ℝ) := by
      dsimp only [a]; field_simp [hα0.ne', hn0.ne']
    rw [heq]; exact h1an
  have hrhs_pos : 0 < (n : ℝ) * cStarN α n := by
    unfold cStarN; exact mul_pos hn0 (mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos h1sub_pos _))
  have hlog_C : ∀ {s : ℝ}, 1 < s →
      Real.log (youngConst s) = (1 / 2) * ((1 / s) * Real.log s + (1 - 1 / s) * Real.log (1 - 1 / s)) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s - 1 := by linarith
    have hsp : 0 < s / (s - 1) := div_pos hs0 hs1
    have h1ms_eq : 1 - 1 / s = (s - 1) / s := by field_simp [hs0.ne']
    have hsp_inv : (s / (s - 1))⁻¹ = 1 - 1 / s := by rw [h1ms_eq, inv_div]
    unfold youngConst
    rw [Real.log_rpow (div_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hsp _)),
      Real.log_div (Real.rpow_pos_of_pos hs0 _).ne' (Real.rpow_pos_of_pos hsp _).ne',
      Real.log_rpow hs0, Real.log_rpow hsp]
    have hlog_sp : Real.log (s / (s - 1)) = -Real.log (1 - 1 / s) := by
      rw [← hsp_inv, Real.log_inv, neg_neg]
    have hexp_sp : 1 / (s / (s - 1)) = 1 - 1 / s := by rw [one_div, hsp_inv]
    rw [hlog_sp, hexp_sp]; ring
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hC_pos _))
    (Set.mem_Ioi.2 hrhs_pos) ?_
  rw [Real.log_rpow hC_pos, Real.log_div (pow_pos (youngConst_pos hp1) n).ne' (youngConst_pos hα).ne',
    Real.log_pow, hlog_C hp1, hlog_C hα]
  unfold cStarN
  rw [Real.log_mul hn0.ne' (mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos h1sub_pos _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hα0 _).ne' (Real.rpow_pos_of_pos h1sub_pos _).ne',
    Real.log_rpow hα0, Real.log_rpow h1sub_pos]
  have hp1_inv : 1 / p1 = 1 - a / (n : ℝ) := by dsimp only [p1]; rw [one_div_one_div]
  have h1p1 : 1 - (1 - a / (n : ℝ)) = a / (n : ℝ) := by ring
  have hlog_p1 : Real.log p1 = -Real.log (1 - a / (n : ℝ)) := by
    dsimp only [p1]; rw [one_div, Real.log_inv]
  have h1an_eq : 1 - (α - 1) / ((n : ℝ) * α) = 1 - a / (n : ℝ) := by
    dsimp only [a]; field_simp [hα0.ne', hn0.ne']
  rw [hp1_inv, h1p1, hlog_p1, h1an_eq, Real.log_div ha0.ne' hn0.ne']
  have h1α : 1 - 1 / α = a := rfl
  rw [h1α]
  have hfactor : -(2 * α / (α - 1)) = -(2 / a) := by
    dsimp only [a]; field_simp [hα0.ne', hα1.ne']
  rw [hfactor]
  have hα_exp : 1 / (α - 1) = (1 - a) / a := by dsimp only [a]; field_simp [hα0.ne', hα1.ne']; ring
  have hn_exp : (n : ℝ) * α / (α - 1) - 1 = (n : ℝ) / a - 1 := by
    dsimp only [a]; field_simp [hα0.ne', hα1.ne']
  have h1α_eq : 1 / α = 1 - a := by dsimp only [a]; ring
  rw [hα_exp, hn_exp, h1α_eq]
  field_simp [ha0.ne', hn0.ne']
  ring

/-- **`n`-summand Ram–Sason lower bound (via iterated `d`-dimensional Sharp Young):**
For any `d ≥ 1`, `n ≥ 2`, `α > 1`, and `f : Density d` with finite Rényi entropy,
`cStarN α n ≤ renyiPower α (iterConvDensity (n - 1) f) / ((n : ℝ) * renyiPower α f)`. -/
theorem nfold_ram_sason_lower {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    {f : Density d} (hf : HasFiniteRenyiEntropy α f) :
    cStarN α n ≤ renyiPower α (iterConvDensity (n - 1) f) / ((n : ℝ) * renyiPower α f) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  set a := 1 - 1 / α
  have ha0 : 0 < a := aParam_pos hα
  have ha1 : a < 1 := aParam_lt_one hα
  set p1 := 1 / (1 - a / (n : ℝ))
  have h1an : 0 < 1 - a / (n : ℝ) := by rw [sub_pos]; exact (div_lt_one hn0).mpr (lt_trans ha1 hn1)
  have hp1 : 1 < p1 := by dsimp only [p1]; rw [one_lt_div h1an]; rw [sub_lt_self_iff]; exact div_pos ha0 hn0
  -- Inductively prove for `k : ℕ` with `k + 1 ≤ n`:
  -- `(∫⁻ x, ENNReal.ofReal ((iterConvDensity k f).pdf x) ^ p_{k+1}) ^ (1 / p_{k+1})
  --   ≤ ENNReal.ofReal (((youngConst p1) ^ (k + 1) / youngConst p_{k+1}) ^ d) *
  --     ((∫⁻ x, ENNReal.ofReal (f.pdf x) ^ p1) ^ (1 / p1)) ^ (k + 1)`!
  let pk : ℕ → ℝ := fun k => 1 / (1 - ((k : ℝ) + 1) * (a / (n : ℝ)))
  have hpk_gt1 : ∀ k : ℕ, k + 1 ≤ n → 1 < pk k := fun k hk => by
    dsimp only [pk]
    have hkn : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk
    have hpos : 0 < 1 - ((k : ℝ) + 1) * (a / (n : ℝ)) := by
      have h1 : ((k : ℝ) + 1) * (a / (n : ℝ)) ≤ a := by
        calc ((k : ℝ) + 1) * (a / (n : ℝ)) ≤ (n : ℝ) * (a / (n : ℝ)) := by gcongr
          _ = a := mul_div_cancel₀ a hn0.ne'
      linarith
    rw [one_lt_div hpos, sub_lt_self_iff]
    exact mul_pos (by positivity) (div_pos ha0 hn0)
  have hind : ∀ k : ℕ, k + 1 ≤ n →
      (∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((iterConvDensity k f).pdf x) ^ pk k) ^ (1 / pk k) ≤
        ENNReal.ofReal (((youngConst p1) ^ (k + 1) / youngConst (pk k)) ^ d) *
        ((∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p1) ^ (1 / p1)) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp0_eq : pk 0 = p1 := by dsimp only [pk, p1]; norm_num
      rw [hp0_eq, pow_one, div_self (youngConst_pos hp1).ne', one_pow, ENNReal.ofReal_one, one_mul, pow_one]
      exact le_rfl
    | succ k ih =>
      intro hk
      have hk_le : k + 1 ≤ n := by omega
      have hih := ih hk_le
      have hpk_gt := hpk_gt1 k hk_le
      have hpks_gt := hpk_gt1 (k + 1) hk
      have hsum : 1 / pk k + 1 / p1 = 1 + 1 / pk (k + 1) := by
        dsimp only [pk, p1]
        rw [one_div_one_div, one_div_one_div, one_div_one_div]
        push_cast; ring
      have hsy := sharp_young_nd_conv hpk_gt hp1 hpks_gt hsum
        (iterConvDensity k f).integrable.aemeasurable.ennreal_ofReal
        f.integrable.aemeasurable.ennreal_ofReal
      -- Pointwise bound `ofReal ((g * f).pdf z) ≤ ∫⁻ y, ofReal (g.pdf y) * ofReal (f.pdf (z - y))`
      have hconv_pt : ∀ z : Fin d → ℝ,
          ENNReal.ofReal ((iterConvDensity (k + 1) f).pdf z) ≤
            ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((iterConvDensity k f).pdf y) * ENNReal.ofReal (f.pdf (z - y)) := fun z => by
        change ENNReal.ofReal (∫ y : Fin d → ℝ, (iterConvDensity k f).pdf y * f.pdf (z - y)) ≤ _
        have heq : (fun y : Fin d → ℝ => ENNReal.ofReal ((iterConvDensity k f).pdf y) * ENNReal.ofReal (f.pdf (z - y))) =
            fun y => ENNReal.ofReal ((iterConvDensity k f).pdf y * f.pdf (z - y)) :=
          funext fun y => (ENNReal.ofReal_mul ((iterConvDensity k f).nonneg y)).symm
        rw [heq]
        by_cases hint : Integrable (fun y : Fin d → ℝ => (iterConvDensity k f).pdf y * f.pdf (z - y)) volume
        · rw [ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun y => mul_nonneg ((iterConvDensity k f).nonneg y) (f.nonneg _))]
        · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
      have hlhs_le : (∫⁻ z : Fin d → ℝ, ENNReal.ofReal ((iterConvDensity (k + 1) f).pdf z) ^ pk (k + 1)) ^ (1 / pk (k + 1)) ≤
          (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((iterConvDensity k f).pdf y) *
            ENNReal.ofReal (f.pdf (z - y))) ^ pk (k + 1)) ^ (1 / pk (k + 1)) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hconv_pt z) (by linarith)) (by positivity)
      refine (hlhs_le.trans hsy).trans ?_
      have hstep := mul_le_mul_left
        (mul_le_mul_right hih (ENNReal.ofReal ((youngConst (pk k) * youngConst p1 / youngConst (pk (k + 1))) ^ d)))
        ((∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f.pdf y) ^ p1) ^ (1 / p1))
      refine hstep.trans_eq ?_
      have hC1_nn : 0 ≤ (youngConst (pk k) * youngConst p1 / youngConst (pk (k + 1))) ^ d :=
        pow_nonneg (div_nonneg (mul_nonneg (youngConst_pos hpk_gt).le (youngConst_pos hp1).le) (youngConst_pos hpks_gt).le) d
      have hC_alg : (youngConst (pk k) * youngConst p1 / youngConst (pk (k + 1))) ^ d *
          ((youngConst p1) ^ (k + 1) / youngConst (pk k)) ^ d =
          ((youngConst p1) ^ (k + 1 + 1) / youngConst (pk (k + 1))) ^ d := by
        rw [← mul_pow]
        congr 1
        have h1 : youngConst (pk k) ≠ 0 := (youngConst_pos hpk_gt).ne'
        have h2 : youngConst (pk (k + 1)) ≠ 0 := (youngConst_pos hpks_gt).ne'
        field_simp [h1, h2]
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC1_nn, hC_alg, mul_assoc, ← pow_succ]
  -- Evaluate at `k = n - 1` where `pk (n - 1) = α`!
  have hpk_top : pk (n - 1) = α := by
    dsimp only [pk]
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    rw [h1, mul_div_cancel₀ a hn0.ne']
    dsimp only [a]
    field_simp [hα0.ne']; ring
  have htop := hind (n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hpk_top] at htop
  -- Bound `(∫⁻ f^p1)^(1/p1) ≤ ofReal (renyiLAlpha α f ^ (1 / n))` using `density_Lp_le_LAlpha_rpow`!
  have hfp1 := density_Lp_le_LAlpha_rpow hα (div_pos one_pos hn0) ((div_lt_one hn0).mpr hn1) hf
  dsimp only at hfp1
  have hp1_eq : 1 / (1 - (1 - 1 / α) * (1 / (n : ℝ))) = p1 := by dsimp only [p1, a]; ring
  rw [hp1_eq] at hfp1
  have hLf_nn : 0 ≤ renyiLAlpha α f := Real.rpow_nonneg (renyiNormPow_nonneg α f) _
  have hfp1_pow : ((∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p1) ^ (1 / p1)) ^ n ≤
      ENNReal.ofReal (renyiLAlpha α f) := by
    refine (pow_le_pow_left' hfp1 n).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hLf_nn _) n,
      ← Real.rpow_natCast, ← Real.rpow_mul hLf_nn,
      one_div_mul_cancel hn0.ne', Real.rpow_one]
  -- Combine to get `renyiLAlpha α (iterConvDensity (n - 1) f) ≤ ((youngConst p1)^n / youngConst α)^d * renyiLAlpha α f`!
  have hfn := hasFiniteRenyiEntropy_iterConv hα f hf (n - 1)
  have hlhs_eq : ENNReal.ofReal (renyiLAlpha α (iterConvDensity (n - 1) f)) =
      (∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((iterConvDensity (n - 1) f).pdf x) ^ α) ^ (1 / α) := by
    unfold renyiLAlpha renyiNormPow
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg ((iterConvDensity (n - 1) f).nonneg x) α)
      (by positivity), ofReal_integral_eq_lintegral_ofReal hfn
      (Eventually.of_forall fun x => Real.rpow_nonneg ((iterConvDensity (n - 1) f).nonneg x) α)]
    congr 2; funext x; exact (ENNReal.ofReal_rpow_of_nonneg ((iterConvDensity (n - 1) f).nonneg x) hα0.le).symm
  have hC_pos : 0 < (youngConst p1) ^ n / youngConst α :=
    div_pos (pow_pos (youngConst_pos hp1) n) (youngConst_pos hα)
  have hbound_enn : ENNReal.ofReal (renyiLAlpha α (iterConvDensity (n - 1) f)) ≤
      ENNReal.ofReal (((youngConst p1) ^ n / youngConst α) ^ d * renyiLAlpha α f) := by
    rw [hlhs_eq]
    refine (htop.trans (mul_le_mul_right hfp1_pow _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hC_pos.le d)]
  have hbound_real : renyiLAlpha α (iterConvDensity (n - 1) f) ≤
      ((youngConst p1) ^ n / youngConst α) ^ d * renyiLAlpha α f :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hC_pos.le d)
      (Real.rpow_nonneg (renyiNormPow_nonneg α f) _))).mp hbound_enn
  -- Raise both sides to `-(2 α / (d (α - 1)))`!
  have hLf_pos : 0 < renyiLAlpha α f := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hf) _
  have hLfn_pos : 0 < renyiLAlpha α (iterConvDensity (n - 1) f) :=
    Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hfn) _
  set e : ℝ := 2 * α / ((d : ℝ) * (α - 1))
  have he_pos : 0 < e := by
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hpow := inv_anti₀ (Real.rpow_pos_of_pos hLfn_pos e) (Real.rpow_le_rpow hLfn_pos.le hbound_real he_pos.le)
  rw [← Real.rpow_neg hLfn_pos.le, ← Real.rpow_neg (by positivity)] at hpow
  rw [le_div_iff₀ (mul_pos hn0 (renyiPower_pos α f)),
    renyiPower_eq_LAlpha_rpow hd hα hfn, renyiPower_eq_LAlpha_rpow hd hα hf]
  refine le_trans (le_of_eq ?_) hpow
  rw [Real.mul_rpow (pow_nonneg hC_pos.le d) hLf_pos.le,
    ← Real.rpow_natCast _ d, ← Real.rpow_mul hC_pos.le]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_C : (d : ℝ) * -e = -(2 * α / (α - 1)) := by
    dsimp only [e]; field_simp [hd_ne, hα1.ne']
  rw [hexp_C, youngConst_nfold_eq_cStarN hα hn]
  ring

/-! ## Section 2: Explicit closed-form Cholesky factor of the equiangular Gram matrix `G^*` -/

/-- Diagonal entries `d_i` (`0 ≤ i < m`) of the Cholesky factor `L` of `G^* = (1 + 1/m) I_m - (1/m) J_m`. -/
noncomputable def choleskyDiag (m : ℕ) (i : ℕ) : ℝ :=
  Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) - i) / ((m : ℝ) * ((m : ℝ) - i + 1)))

/-- Strictly lower-triangular entries `c_i` (in column `i`, for all rows `j > i`) of `L`. -/
noncomputable def choleskyOff (m : ℕ) (i : ℕ) : ℝ :=
  -Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - i) * ((m : ℝ) - i + 1)))

lemma choleskyDiag_pos {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) : 0 < choleskyDiag m i := by
  unfold choleskyDiag
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmi : (0 : ℝ) < (m : ℝ) - i := by
    have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hi; linarith
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hmi) (mul_pos hm0 (by linarith)))

lemma choleskyDiag_sq {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) :
    (choleskyDiag m i) ^ 2 = ((m : ℝ) + 1) * ((m : ℝ) - i) / ((m : ℝ) * ((m : ℝ) - i + 1)) := by
  unfold choleskyDiag
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmi : (0 : ℝ) < (m : ℝ) - i := by have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hi; linarith
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hmi.le) (mul_nonneg hm0.le (by linarith)))

lemma choleskyOff_sq {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) :
    (choleskyOff m i) ^ 2 = ((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - i) * ((m : ℝ) - i + 1)) := by
  unfold choleskyOff
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmi : (0 : ℝ) < (m : ℝ) - i := by have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hi; linarith
  rw [neg_sq]
  exact Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg (mul_nonneg hm0.le hmi.le) (by linarith)))

/-- Key telescoping identity: `∑_{i < j} c_i^2 + d_j^2 = 1` for all `j < m`. -/
lemma cholesky_row_norm_sq {m : ℕ} (hm : 1 ≤ m) :
    ∀ j : ℕ, j < m → (∑ i ∈ Finset.range j, (choleskyOff m i) ^ 2) + (choleskyDiag m j) ^ 2 = 1 := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, choleskyDiag_sq hm hj, Nat.cast_zero, sub_zero]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm0, hm1]
  | succ j ih =>
    intro hj
    have hj_lt : j < m := by omega
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (choleskyOff m j) ^ 2 + (choleskyDiag m (j + 1)) ^ 2 = (choleskyDiag m j) ^ 2 := by
      rw [choleskyOff_sq hm hj_lt, choleskyDiag_sq hm hj, choleskyDiag_sq hm hj_lt]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmj : (m : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj_lt; linarith
      have hmj1 : (m : ℝ) - (j : ℝ) + 1 ≠ 0 := by
        have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj_lt; linarith
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsub : (m : ℝ) - ((j : ℝ) + 1) + 1 = (m : ℝ) - (j : ℝ) := by ring
      rw [hsub]
      field_simp [hm0, hmj, hmj1]; ring
    rw [hstep]
    exact ih hj_lt

/-- Off-diagonal Gram identity: `∑_{i < j} c_i^2 + d_j * c_j = -1 / m` for all `j < m`. -/
lemma cholesky_off_gram {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    (∑ i ∈ Finset.range j, (choleskyOff m i) ^ 2) + choleskyDiag m j * choleskyOff m j = -(1 / (m : ℝ)) := by
  have hrow := cholesky_row_norm_sq hm j hj
  have hdc : choleskyDiag m j * choleskyOff m j = -(((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - j + 1))) := by
    unfold choleskyDiag choleskyOff
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmj : (0 : ℝ) < (m : ℝ) - j := by have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj; linarith
    have hmj1 : (0 : ℝ) < (m : ℝ) - j + 1 := by linarith
    rw [mul_neg, ← Real.sqrt_mul (div_nonneg (mul_nonneg (by linarith) hmj.le) (mul_nonneg hm0.le hmj1.le))]
    congr 1
    have hsq : (((m : ℝ) + 1) * ((m : ℝ) - j) / ((m : ℝ) * ((m : ℝ) - j + 1))) *
        (((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - j) * ((m : ℝ) - j + 1))) =
        (((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - j + 1))) ^ 2 := by
      field_simp [hm0.ne', hmj.ne', hmj1.ne']
    rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) (mul_nonneg hm0.le hmj1.le))]
  have hsum_eq : (∑ i ∈ Finset.range j, (choleskyOff m i) ^ 2) = 1 - (choleskyDiag m j) ^ 2 := by linarith
  rw [hsum_eq, hdc, choleskyDiag_sq hm hj]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmj1 : (m : ℝ) - j + 1 ≠ 0 := by have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj; linarith
  field_simp [hm0, hmj1]; ring

/-- Total column-sum squared identity: `∑_{i < m} (d_i + (m - 1 - i) c_i)^2 = 1`. -/
lemma cholesky_col_sum_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, (choleskyDiag m i + ((m - 1 - i : ℕ) : ℝ) * choleskyOff m i) ^ 2 = 1 := by
  let L : ℕ → ℕ → ℝ := fun j i => if i < j then choleskyOff m i else if i = j then choleskyDiag m i else 0
  have hcol : ∀ i ∈ Finset.range m,
      ∑ j ∈ Finset.range m, L j i = choleskyDiag m i + ((m - 1 - i : ℕ) : ℝ) * choleskyOff m i := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsplit : ∑ j ∈ Finset.range m, L j i =
        L i i + ∑ j ∈ (Finset.range m).filter (fun j => i < j), L j i := by
      have h1 : ∑ j ∈ Finset.range m, L j i =
          (∑ j ∈ (Finset.range m).filter (fun j => i < j), L j i) +
          (∑ j ∈ (Finset.range m).filter (fun j => ¬ (i < j)), L j i) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1, add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        dsimp only [L]; rw [if_neg hj.2, if_neg (Ne.symm hne)]
      · intro hni; exfalso; apply hni
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi_lt, lt_irrefl i⟩
    rw [hsplit]
    have hLii : L i i = choleskyDiag m i := by dsimp only [L]; simp
    have hgt : ∀ j ∈ (Finset.range m).filter (fun j => i < j), L j i = choleskyOff m i := by
      intro j hj; simp only [Finset.mem_filter] at hj; dsimp only [L]; rw [if_pos hj.2]
    rw [hLii, Finset.sum_congr rfl hgt, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hcard : ((Finset.range m).filter (fun j => i < j)).card = m - 1 - i := by
      have heq : (Finset.range m).filter (fun j => i < j) = Finset.Ico (i + 1) m := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
    exact congrArg (Nat.cast (R := ℝ)) hcard
  have hgram : ∀ j ∈ Finset.range m, ∀ k ∈ Finset.range m,
      ∑ i ∈ Finset.range m, L j i * L k i = if j = k then 1 else -(1 / (m : ℝ)) := by
    intro j hj k hk
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hk_lt : k < m := Finset.mem_range.mp hk
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]
      have h1 : ∑ i ∈ Finset.range m, L j i * L j i =
          (∑ i ∈ Finset.range j, (choleskyOff m i) ^ 2) + (choleskyDiag m j) ^ 2 := by
        have hsub : Finset.range (j + 1) ⊆ Finset.range m := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun i _ hni => by
          have hge : j < i := by simp only [Finset.mem_range] at hni; omega
          dsimp only [L]; rw [if_neg (by omega), if_neg (by omega), mul_zero]),
          Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < j := Finset.mem_range.mp hi
          dsimp only [L]; rw [if_pos hilt, sq]
        · dsimp only [L]; simp [sq]
      rw [h1]; exact cholesky_row_norm_sq hm j hj_lt
    · rw [if_neg hjk]
      wlog hlt : j < k generalizing j k
      · rw [show (∑ i ∈ Finset.range m, L j i * L k i) = ∑ i ∈ Finset.range m, L k i * L j i from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        exact this k hk j hj hk_lt hj_lt (Ne.symm hjk) (by omega)
      have hsub : Finset.range (j + 1) ⊆ Finset.range m := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun i _ hni => by
        have hge : j < i := by simp only [Finset.mem_range] at hni; omega
        dsimp only [L]; rw [if_neg (by omega), if_neg (by omega), zero_mul]),
        Finset.sum_range_succ]
      have hhead : ∑ i ∈ Finset.range j, L j i * L k i = ∑ i ∈ Finset.range j, (choleskyOff m i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < j := Finset.mem_range.mp hi
        dsimp only [L]; rw [if_pos hilt, if_pos (hilt.trans hlt), sq]
      have htail : L j j * L k j = choleskyDiag m j * choleskyOff m j := by
        dsimp only [L]; rw [if_neg (lt_irrefl j), if_pos rfl, if_pos hlt]
      rw [hhead, htail]
      exact cholesky_off_gram hm hj_lt
  -- Now expand `∑_i (∑_j L j i)^2 = ∑_j ∑_k ∑_i L j i L k i = m * 1 + m*(m-1)*(-1/m) = 1`!
  calc ∑ i ∈ Finset.range m, (choleskyDiag m i + ((m - 1 - i : ℕ) : ℝ) * choleskyOff m i) ^ 2
      = ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range m, L j i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [hcol i hi]
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, L j i * L k i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range m, L j i * L k i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, (if j = k then (1 : ℝ) else -(1 / (m : ℝ))) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hgram j hj k hk
    _ = 1 := by
        have hinner : ∀ j ∈ Finset.range m,
            ∑ k ∈ Finset.range m, (if j = k then (1 : ℝ) else -(1 / (m : ℝ))) = 1 / (m : ℝ) := fun j hj => by
          have h1 : ∑ k ∈ Finset.range m, (if j = k then (1 : ℝ) else -(1 / (m : ℝ))) =
              ∑ k ∈ Finset.range m, ((if j = k then (1 + 1 / (m : ℝ)) else 0) - 1 / (m : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hj, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))

/-- Determinant / product of Cholesky diagonals:
`∏_{i < m} d_i = √((m + 1)^(m - 1) / m^m)` (= `L_{m + 1}`). -/
lemma cholesky_diag_prod {m : ℕ} (hm : 1 ≤ m) :
    ∏ i ∈ Finset.range m, choleskyDiag m i = Real.sqrt (((m : ℝ) + 1) ^ (m - 1) / (m : ℝ) ^ m) := by
  have hnn : ∀ i ∈ Finset.range m, 0 ≤ choleskyDiag m i := fun i _ => Real.sqrt_nonneg _
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range m, choleskyDiag m i := Finset.prod_nonneg hnn
  have hsq : (∏ i ∈ Finset.range m, choleskyDiag m i) ^ 2 = ((m : ℝ) + 1) ^ (m - 1) / (m : ℝ) ^ m := by
    rw [← Finset.prod_pow]
    have heq : ∀ i ∈ Finset.range m,
        (choleskyDiag m i) ^ 2 = (((m : ℝ) + 1) / (m : ℝ)) * (((m : ℝ) - i) / ((m : ℝ) - i + 1)) := fun i hi => by
      rw [choleskyDiag_sq hm (Finset.mem_range.mp hi)]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmi1 : (m : ℝ) - i + 1 ≠ 0 := by have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi); linarith
      field_simp [hm0, hmi1]
    rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    -- Telescope `∏_{i < m} ((m - i) / (m - i + 1)) = 1 / (m + 1)`!
    have htel : ∀ k : ℕ, k ≤ m →
        ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((m : ℝ) - i + 1)) = ((m : ℝ) - k + 1) / ((m : ℝ) + 1) := by
      intro k
      induction k with
      | zero => intro _; simp; exact (div_self (by positivity : (m : ℝ) + 1 ≠ 0)).symm
      | succ k ih =>
        intro hk
        rw [Finset.prod_range_succ, ih (by omega)]
        have h1 : (m : ℝ) - (k : ℝ) + 1 ≠ 0 := by
          have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have h2 : (m : ℝ) - ((k : ℝ) + 1) + 1 = (m : ℝ) - (k : ℝ) := by ring
        rw [h2]; field_simp [h1, (by positivity : (m : ℝ) + 1 ≠ 0)]
    rw [htel m le_rfl, sub_self, zero_add, div_pow]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpow_m : ((m : ℝ) + 1) ^ m = ((m : ℝ) + 1) ^ (m - 1) * ((m : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow_m]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    field_simp [hm1_ne, (pow_pos hm_pos m).ne']
  rw [← hsq, Real.sqrt_sq hprod_nn]

/-! ## Section 3: Origin-density lower bound via lower-triangular shear & second-moment Markov -/

/-- The origin-overlap set `{(y_0, ..., y_{m-1}) ∈ (B_2^d)^m | ∑_j y_j ∈ B_2^d}`. -/
def originOverlapSet (m d : ℕ) : Set (Fin m → Fin d → ℝ) :=
  { y : Fin m → Fin d → ℝ | (∀ j : Fin m, y j ∈ euclidBall d 1) ∧ (∑ j : Fin m, y j) ∈ euclidBall d 1 }

lemma measurableSet_originOverlapSet (m d : ℕ) : MeasurableSet (originOverlapSet m d) := by
  have h1 : MeasurableSet { y : Fin m → Fin d → ℝ | ∀ j : Fin m, y j ∈ euclidBall d 1 } := by
    have heq : { y : Fin m → Fin d → ℝ | ∀ j : Fin m, y j ∈ euclidBall d 1 } =
        ⋂ j : Fin m, (fun y : Fin m → Fin d → ℝ => y j) ⁻¹' (euclidBall d 1) := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun j => (measurableSet_euclidBall d 1).preimage (measurable_pi_apply j)
  have h2 : MeasurableSet { y : Fin m → Fin d → ℝ | (∑ j : Fin m, y j) ∈ euclidBall d 1 } :=
    (measurableSet_euclidBall d 1).preimage (by fun_prop)
  exact h1.inter h2

/-- Volume `I_{m + 1, d}` of the origin-overlap set in `(ℝ^d)^m`. -/
noncomputable def originOverlapVol (m d : ℕ) : ℝ :=
  ((volume : Measure (Fin m → Fin d → ℝ)) (originOverlapSet m d)).toReal

/-- Euclidean inner product on `Fin d → ℝ`. -/
def euclidDot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ k : Fin d, a k * b k

/-- Radial spherical shell `{z ∈ ℝ^d | r1 < ‖z‖ ≤ r2}`. -/
def euclidShell (d : ℕ) (r1 r2 : ℝ) : Set (Fin d → ℝ) :=
  euclidBall d r2 \ euclidBall d r1

lemma measurableSet_euclidShell (d : ℕ) (r1 r2 : ℝ) : MeasurableSet (euclidShell d r1 r2) :=
  (measurableSet_euclidBall d r2).diff (measurableSet_euclidBall d r1)

lemma euclidShell_measure_lt_top (d : ℕ) {r1 r2 : ℝ} (hr2 : 0 ≤ r2) :
    (volume : Measure (Fin d → ℝ)) (euclidShell d r1 r2) < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.sdiff_subset) (euclidBall_measure_lt_top d hr2)

lemma euclidShell_volume (d : ℕ) {r1 r2 : ℝ} (hr1 : 0 < r1) (hr12 : r1 ≤ r2) :
    ((volume : Measure (Fin d → ℝ)) (euclidShell d r1 r2)).toReal = (r2 ^ d - r1 ^ d) * ballVol d := by
  have hsub : euclidBall d r1 ⊆ euclidBall d r2 := by
    intro x hx
    have hx' : euclidNormSq x ≤ r1 ^ 2 := hx
    exact hx'.trans (by nlinarith)
  rw [euclidShell, measure_sdiff hsub (measurableSet_euclidBall d r1).nullMeasurableSet
      (euclidBall_measure_lt_top d hr1.le).ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) (euclidBall_measure_lt_top d (hr1.le.trans hr12)).ne,
    euclidBall_volume_scale d (hr1.trans_le hr12), euclidBall_volume_scale d hr1]
  ring

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Second-moment bound for the Euclidean inner product of two independent points in radial shells
`S1 = euclidShell d a1 b1` and `S2 = euclidShell d a2 b2` inside `B_2^d(1)`:
`∫ z1 in S1, ∫ z2 in S2, (euclidDot z1 z2)^2 ≤ (1 / d) * vol(S1) * vol(S2)`. -/
lemma shell_inner_prod_second_moment {d : ℕ} (hd : 1 ≤ d) {a1 b1 a2 b2 : ℝ}
    (hb1 : 0 ≤ b1) (hb1_le : b1 ≤ 1) (hb2 : 0 ≤ b2) (hb2_le : b2 ≤ 1) :
    let S1 := euclidShell d a1 b1
    let S2 := euclidShell d a2 b2
    (∫ z1 in S1, ∫ z2 in S2, (euclidDot z1 z2) ^ 2) ≤
      (1 / (d : ℝ)) * ((volume S1).toReal * (volume S2).toReal) := by
  intro S1 S2
  have hS1_meas : MeasurableSet S1 := measurableSet_euclidShell d a1 b1
  have hS2_meas : MeasurableSet S2 := measurableSet_euclidShell d a2 b2
  have hS1_fin : volume S1 < ⊤ := euclidShell_measure_lt_top d hb1
  have hS2_fin : volume S2 < ⊤ := euclidShell_measure_lt_top d hb2
  -- Helper: for any radial shell `S ⊆ B_2^d(1)` and any `k ≠ l`, `∫ z in S, z k * z l = 0` (by flipping coordinate `k`)!
  have hoff_zero : ∀ (S : Set (Fin d → ℝ)), MeasurableSet S → volume S < ⊤ →
      (∀ z, z ∈ S → euclidNormSq z ≤ 1) →
      (∀ (z : Fin d → ℝ) (k : Fin d), (fun i => if i = k then -z i else z i) ∈ S ↔ z ∈ S) →
      ∀ k l : Fin d, k ≠ l → ∫ z in S, z k * z l = 0 := by
    intro S hS_m _ _ hS_symm k l hkl
    let flip : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
      { toFun := fun z i => if i = k then -z i else z i
        invFun := fun z i => if i = k then -z i else z i
        left_inv := fun z => by funext i; by_cases hi : i = k <;> simp [hi]
        right_inv := fun z => by funext i; by_cases hi : i = k <;> simp [hi]
        measurable_toFun := measurable_pi_iff.mpr fun i => by
          change Measurable fun z : Fin d → ℝ => if i = k then -z i else z i
          by_cases hi : i = k
          · have heq : (fun z : Fin d → ℝ => if i = k then -z i else z i) = fun z => -z i := by funext z; simp [hi]
            rw [heq]; exact (measurable_pi_apply i).neg
          · have heq : (fun z : Fin d → ℝ => if i = k then -z i else z i) = fun z => z i := by funext z; simp [hi]
            rw [heq]; exact measurable_pi_apply i
        measurable_invFun := measurable_pi_iff.mpr fun i => by
          change Measurable fun z : Fin d → ℝ => if i = k then -z i else z i
          by_cases hi : i = k
          · have heq : (fun z : Fin d → ℝ => if i = k then -z i else z i) = fun z => -z i := by funext z; simp [hi]
            rw [heq]; exact (measurable_pi_apply i).neg
          · have heq : (fun z : Fin d → ℝ => if i = k then -z i else z i) = fun z => z i := by funext z; simp [hi]
            rw [heq]; exact measurable_pi_apply i }
    have hflip_mp : MeasurePreserving flip volume volume := by
      have h1 : ∀ i : Fin d, MeasurePreserving (fun t : ℝ => if i = k then -t else t) volume volume := fun i => by
        by_cases hi : i = k
        · have heq : (fun t : ℝ => if i = k then -t else t) = Neg.neg := by funext t; simp [hi]
          rw [heq]; exact Measure.measurePreserving_neg (volume : Measure ℝ)
        · have heq : (fun t : ℝ => if i = k then -t else t) = id := by funext t; simp [hi]
          rw [heq]; exact MeasurePreserving.id (volume : Measure ℝ)
      exact MeasureTheory.measurePreserving_pi (fun _ : Fin d => (volume : Measure ℝ))
        (fun _ : Fin d => (volume : Measure ℝ)) h1
    have hflip_int : ∫ z in S, z k * z l = ∫ z in S, -(z k * z l) := by
      rw [← integral_indicator hS_m, ← hflip_mp.integral_comp' (f := flip)
        (g := S.indicator fun z => z k * z l)]
      rw [← integral_indicator hS_m]
      congr 1; funext z
      have hmem : flip z ∈ S ↔ z ∈ S := hS_symm z k
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
        simp [flip, hkl.symm]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    rw [integral_neg] at hflip_int
    linarith
  -- Helper: for any radial shell `S ⊆ B_2^d(1)` and any `k : Fin d`,
  -- `∫ z in S, (z k)^2 ≤ (1 / d) * (volume S).toReal` (by coordinate-swap symmetry)!
  have hdiag_le : ∀ (S : Set (Fin d → ℝ)), MeasurableSet S → volume S < ⊤ →
      (∀ z, z ∈ S → euclidNormSq z ≤ 1) →
      (∀ (z : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), (z ∘ σ) ∈ S ↔ z ∈ S) →
      ∀ k : Fin d, ∫ z in S, (z k) ^ 2 ≤ (1 / (d : ℝ)) * (volume S).toReal := by
    intro S hS_m hS_fin hS_bdd hS_perm k
    have hswap : ∀ l : Fin d, ∫ z in S, (z l) ^ 2 = ∫ z in S, (z k) ^ 2 := fun l => by
      let σ : Equiv.Perm (Fin d) := Equiv.swap k l
      let eσ : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ
      have heσ_mp : MeasurePreserving eσ volume volume :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin d => (volume : Measure ℝ)) σ
      have heσ_val : ∀ z : Fin d → ℝ, eσ z = z ∘ σ.symm := fun z => by
        funext i; simp [eσ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [← integral_indicator hS_m, ← heσ_mp.integral_comp' (f := eσ) (g := S.indicator fun z => (z l) ^ 2),
        ← integral_indicator hS_m]
      congr 1; funext z
      have hmem : eσ z ∈ S ↔ z ∈ S := by rw [heσ_val]; exact hS_perm z σ.symm
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, heσ_val]
        simp [σ]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    have hint_sq : ∀ l : Fin d, IntegrableOn (fun z : Fin d → ℝ => (z l) ^ 2) S volume := fun l => by
      refine (integrableOn_const (C := (1 : ℝ)) hS_fin.ne).mono' ?_ ?_
      · exact ((continuous_apply l).pow 2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hS_m] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ l)).trans (hS_bdd z hz)
    have hsum : (d : ℝ) * (∫ z in S, (z k) ^ 2) = ∫ z in S, euclidNormSq z := by
      unfold euclidNormSq
      rw [integral_finset_sum' (μ := volume.restrict S) Finset.univ (fun l z => (z l) ^ 2)
        (fun l _ => hint_sq l)]
      simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle1 : ∫ z in S, euclidNormSq z ≤ (volume S).toReal := by
      calc ∫ z in S, euclidNormSq z
          ≤ ∫ _ in S, (1 : ℝ) :=
            setIntegral_mono_on (integrable_finset_sum' (μ := volume.restrict S) Finset.univ
              (fun l z => (z l) ^ 2) (fun l _ => hint_sq l))
              (integrableOn_const hS_fin.ne) hS_m fun z hz => hS_bdd z hz
        _ = (volume S).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_one]
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [one_div_mul_eq_div, le_div_iff₀' hd0]
    linarith
  -- Symmetry properties of `S1` and `S2`
  have hS1_bdd : ∀ z ∈ S1, euclidNormSq z ≤ 1 := fun z hz => hz.1.trans (by nlinarith)
  have hS2_bdd : ∀ z ∈ S2, euclidNormSq z ≤ 1 := fun z hz => hz.1.trans (by nlinarith)
  have hflip_norm : ∀ (z : Fin d → ℝ) (k : Fin d), euclidNormSq (fun i => if i = k then -z i else z i) = euclidNormSq z := by
    intro z k; unfold euclidNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k <;> simp [hi]
  have hperm_norm : ∀ (z : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), euclidNormSq (z ∘ σ) = euclidNormSq z := by
    intro z σ; unfold euclidNormSq
    exact Equiv.sum_comp σ fun i => (z i) ^ 2
  have hS1_flip : ∀ (z : Fin d → ℝ) (k : Fin d), (fun i => if i = k then -z i else z i) ∈ S1 ↔ z ∈ S1 := fun z k => by
    simp only [S1, euclidShell, Set.mem_diff, euclidBall, Set.mem_ofPred_eq, hflip_norm]
  have hS2_flip : ∀ (z : Fin d → ℝ) (k : Fin d), (fun i => if i = k then -z i else z i) ∈ S2 ↔ z ∈ S2 := fun z k => by
    simp only [S2, euclidShell, Set.mem_diff, euclidBall, Set.mem_ofPred_eq, hflip_norm]
  have hS1_perm : ∀ (z : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), (z ∘ σ) ∈ S1 ↔ z ∈ S1 := fun z σ => by
    simp only [S1, euclidShell, Set.mem_diff, euclidBall, Set.mem_ofPred_eq, hperm_norm]
  have hS2_perm : ∀ (z : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), (z ∘ σ) ∈ S2 ↔ z ∈ S2 := fun z σ => by
    simp only [S2, euclidShell, Set.mem_diff, euclidBall, Set.mem_ofPred_eq, hperm_norm]
  -- Expand `(euclidDot z1 z2)^2 = ∑_k ∑_l (z1 k * z1 l) * (z2 k * z2 l)` and integrate!
  have hint_kl : ∀ (S : Set (Fin d → ℝ)), MeasurableSet S → volume S < ⊤ →
      (∀ z ∈ S, euclidNormSq z ≤ 1) → ∀ k l : Fin d, IntegrableOn (fun z : Fin d → ℝ => z k * z l) S volume := by
    intro S hS_m hS_fin hS_b k l
    refine (integrableOn_const (C := (1 : ℝ)) hS_fin.ne).mono' ?_ ?_
    · exact ((continuous_apply k).mul (continuous_apply l)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hS_m] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      have hk : |z k| ≤ 1 := by
        have h1 : (z k) ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ k)).trans (hS_b z hz)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      have hl : |z l| ≤ 1 := by
        have h1 : (z l) ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ l)).trans (hS_b z hz)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      nlinarith [abs_nonneg (z k), abs_nonneg (z l)]
  have hexpand : ∀ z1 z2 : Fin d → ℝ,
      (euclidDot z1 z2) ^ 2 = ∑ k : Fin d, ∑ l : Fin d, (z1 k * z1 l) * (z2 k * z2 l) := fun z1 z2 => by
    unfold euclidDot
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hinner : ∀ z1 : Fin d → ℝ,
      (∫ z2 in S2, (euclidDot z1 z2) ^ 2) =
        ∑ k : Fin d, ∑ l : Fin d, (z1 k * z1 l) * (∫ z2 in S2, z2 k * z2 l) := fun z1 => by
    simp_rw [hexpand]
    rw [integral_finset_sum' (μ := volume.restrict S2) Finset.univ
      (fun k z2 => ∑ l : Fin d, (z1 k * z1 l) * (z2 k * z2 l)) fun k _ =>
        integrable_finset_sum' (μ := volume.restrict S2) Finset.univ
          (fun l z2 => (z1 k * z1 l) * (z2 k * z2 l)) fun l _ =>
            (hint_kl S2 hS2_meas hS2_fin hS2_bdd k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum' (μ := volume.restrict S2) Finset.univ
      (fun l z2 => (z1 k * z1 l) * (z2 k * z2 l)) fun l _ =>
        (hint_kl S2 hS2_meas hS2_fin hS2_bdd k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  simp_rw [hinner]
  rw [integral_finset_sum' (μ := volume.restrict S1) Finset.univ
    (fun k z1 => ∑ l : Fin d, (z1 k * z1 l) * (∫ z2 in S2, z2 k * z2 l)) fun k _ =>
      integrable_finset_sum' (μ := volume.restrict S1) Finset.univ
        (fun l z1 => (z1 k * z1 l) * (∫ z2 in S2, z2 k * z2 l)) fun l _ =>
          (hint_kl S1 hS1_meas hS1_fin hS1_bdd k l).mul_const _]
  have houter : ∀ k : Fin d,
      (∫ z1 in S1, ∑ l : Fin d, (z1 k * z1 l) * (∫ z2 in S2, z2 k * z2 l)) =
        (∫ z1 in S1, (z1 k) ^ 2) * (∫ z2 in S2, (z2 k) ^ 2) := fun k => by
    rw [integral_finset_sum' (μ := volume.restrict S1) Finset.univ
      (fun l z1 => (z1 k * z1 l) * (∫ z2 in S2, z2 k * z2 l)) fun l _ =>
        (hint_kl S1 hS1_meas hS1_fin hS1_bdd k l).mul_const _]
    rw [Finset.sum_eq_single k]
    · rw [integral_mul_const]
      have hsq1 : (fun z1 : Fin d → ℝ => z1 k * z1 k) = fun z1 => (z1 k) ^ 2 := funext fun z1 => (sq _).symm
      rw [hsq1]
    · intro l _ hlk
      simp only [hoff_zero S2 hS2_meas hS2_fin hS2_bdd hS2_flip k l hlk.symm, mul_zero, integral_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [houter]
  have hterm : ∀ k : Fin d,
      (∫ z1 in S1, (z1 k) ^ 2) * (∫ z2 in S2, (z2 k) ^ 2) ≤
        ((1 / (d : ℝ)) * (volume S1).toReal) * ((1 / (d : ℝ)) * (volume S2).toReal) := fun k =>
    mul_le_mul (hdiag_le S1 hS1_meas hS1_fin hS1_bdd hS1_perm k)
      (hdiag_le S2 hS2_meas hS2_fin hS2_bdd hS2_perm k)
      (setIntegral_nonneg hS2_meas fun _ _ => sq_nonneg _)
      (by positivity)
  calc ∑ k : Fin d, (∫ z1 in S1, (z1 k) ^ 2) * (∫ z2 in S2, (z2 k) ^ 2)
      ≤ ∑ _k : Fin d, ((1 / (d : ℝ)) * (volume S1).toReal) * ((1 / (d : ℝ)) * (volume S2).toReal) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (d : ℝ) * (((1 / (d : ℝ)) * (volume S1).toReal) * ((1 / (d : ℝ)) * (volume S2).toReal)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (1 / (d : ℝ)) * ((volume S1).toReal * (volume S2).toReal) := by
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]

/-- Lower-triangular unit-Jacobian shear on `(Fin m → Fin d → ℝ)`:
given measurable shifts `shift j : (Fin j → Fin d → ℝ) → (Fin d → ℝ)`,
`(T z)_j = z_j + shift j (fun i => z ⟨i, ...⟩)` is `MeasurePreserving` on `Fin m → Fin d → ℝ`! -/
lemma measurePreserving_lowerTriShear {d : ℕ} :
    ∀ (m : ℕ) (shift : ∀ j : Fin m, (Fin j.1 → Fin d → ℝ) → (Fin d → ℝ)),
      (∀ j : Fin m, Measurable (shift j)) →
      MeasurePreserving
        (fun z : Fin m → Fin d → ℝ => fun j : Fin m =>
          z j + shift j (fun i : Fin j.1 => z ⟨i.1, i.2.trans j.2⟩))
        (volume : Measure (Fin m → Fin d → ℝ))
        (volume : Measure (Fin m → Fin d → ℝ))
  | 0, shift, _ => by
    have heq : (fun z : Fin 0 → Fin d → ℝ => fun j : Fin 0 =>
        z j + shift j (fun i : Fin j.1 => z ⟨i.1, i.2.trans j.2⟩)) = id := by
      funext z j; exact Fin.elim0 j
    rw [heq]; exact MeasurePreserving.id _
  | m + 1, shift, hshift => by
    -- Split `Fin (m + 1) → Fin d → ℝ` into `(Fin d → ℝ) × (Fin m → Fin d → ℝ)` via `piFinSuccAbove (Fin.last m)`!
    let e : (Fin (m + 1) → Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin m → Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) (Fin.last m)
    have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) (Fin.last m)
    -- Apply IH on the first `m` coordinates `z' : Fin m → Fin d → ℝ`!
    let shift' : ∀ j : Fin m, (Fin j.1 → Fin d → ℝ) → (Fin d → ℝ) :=
      fun j => shift j.castSucc
    have hT' : MeasurePreserving
        (fun z' : Fin m → Fin d → ℝ => fun j : Fin m =>
          z' j + shift' j (fun i : Fin j.1 => z' ⟨i.1, i.2.trans j.2⟩)) volume volume :=
      measurePreserving_lowerTriShear m shift' (fun j => hshift j.castSucc)
    -- On `(Fin d → ℝ) × (Fin m → Fin d → ℝ)`, decompose into:
    -- Step 1: `(z_m, z') ↦ (z_m + shift (Fin.last m) z', z')` (translation in the first factor!)
    -- Step 2: `(y_m, z') ↦ (y_m, T' z')` (product of `id` and `T'`!)
    let S1 : (Fin d → ℝ) × (Fin m → Fin d → ℝ) → (Fin d → ℝ) × (Fin m → Fin d → ℝ) :=
      fun p => (p.1 + shift (Fin.last m) p.2, p.2)
    have hS1_meas : Measurable S1 :=
      (measurable_fst.add ((hshift (Fin.last m)).comp measurable_snd)).prodMk measurable_snd
    have hS1_mp : MeasurePreserving S1 (volume.prod volume) (volume.prod volume) := by
      refine ⟨hS1_meas, ?_⟩
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply hS1_meas (hA.prod hB)]
      have hpre : S1 ⁻¹' (A ×ˢ B) = { p | p.2 ∈ B ∧ p.1 + shift (Fin.last m) p.2 ∈ A } := by
        ext p; simp [S1, and_comm]
      have hpre_m : MeasurableSet { p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) | p.2 ∈ B ∧ p.1 + shift (Fin.last m) p.2 ∈ A } :=
        hpre ▸ (hA.prod hB).preimage hS1_meas
      rw [hpre, Measure.prod_apply_symm hpre_m]
      classical
      have hslice : ∀ z' : Fin m → Fin d → ℝ,
          volume { w : Fin d → ℝ | z' ∈ B ∧ w + shift (Fin.last m) z' ∈ A } =
            if z' ∈ B then volume A else 0 := fun z' => by
        by_cases hz : z' ∈ B
        · rw [if_pos hz]
          have hset : { w : Fin d → ℝ | z' ∈ B ∧ w + shift (Fin.last m) z' ∈ A } =
              (fun w => w + shift (Fin.last m) z') ⁻¹' A := by ext w; simp [hz]
          rw [hset]
          exact (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) _).measure_preimage hA.nullMeasurableSet
        · rw [if_neg hz]
          have hset : { w : Fin d → ℝ | z' ∈ B ∧ w + shift (Fin.last m) z' ∈ A } = ∅ := by ext w; simp [hz]
          rw [hset, measure_empty]
      have hind : (fun z' => volume { w : Fin d → ℝ | z' ∈ B ∧ w + shift (Fin.last m) z' ∈ A }) =
          B.indicator (fun _ => volume A) := by
        funext z'; rw [hslice z']; by_cases hz : z' ∈ B <;> simp [hz]
      change (∫⁻ z' : Fin m → Fin d → ℝ, volume { w | z' ∈ B ∧ w + shift (Fin.last m) z' ∈ A } ∂volume) = volume A * volume B
      rw [hind, lintegral_indicator hB, setLIntegral_const, mul_comm]
    let S2 : (Fin d → ℝ) × (Fin m → Fin d → ℝ) → (Fin d → ℝ) × (Fin m → Fin d → ℝ) :=
      Prod.map id (fun z' j => z' j + shift' j (fun i : Fin j.1 => z' ⟨i.1, i.2.trans j.2⟩))
    have hS2_mp : MeasurePreserving S2 (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id _).prod hT'
    have hcomp := (hmp_e.symm.comp (hS2_mp.comp (hS1_mp.comp hmp_e)))
    have hcomp_eq : (e.symm ∘ S2 ∘ S1 ∘ e) =
        fun z : Fin (m + 1) → Fin d → ℝ => fun j : Fin (m + 1) =>
          z j + shift j (fun i : Fin j.1 => z ⟨i.1, i.2.trans j.2⟩) := by
      funext z j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Function.comp_apply, S1, S2, Prod.map, id_eq, e, MeasurableEquiv.piFinSuccAbove]
        simp [Fin.insertNth_apply_same, Fin.removeNth]
        rfl
      · intro k
        simp only [Function.comp_apply, S1, S2, Prod.map, id_eq, e, MeasurableEquiv.piFinSuccAbove]
        simp [Fin.insertNth_apply_succAbove, Fin.removeNth, shift']
        rfl
    rwa [hcomp_eq] at hcomp

/-- **Origin-overlap volume lower bound (`eq:gnd0-lb`):**
For every `m ≥ 1` and `ε ∈ (0, 1/2)`, there exist `δ ∈ (0, 1/2)` and `D₀ : ℕ` such that for all `d ≥ D₀`,
`(1 / 2) * (1 - (1 - δ)^d)^m * ((1 - ε)^m * ∏_{i < m} choleskyDiag m i)^d * (ballVol d)^m ≤ originOverlapVol m d`. -/
theorem originOverlapVol_lower_bound {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
      (1 / 2 : ℝ) * (1 - (1 - δ) ^ d) ^ m *
        ((1 - ε) ^ m * ∏ i ∈ Finset.range m, choleskyDiag m i) ^ d * (ballVol d) ^ m ≤
        originOverlapVol m d := by
  -- Choose `δ ∈ (0, 1/2)` and `η > 0` small enough that `(1 - ε)^2 + O(δ) + O(η) ≤ 1`!
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_sq : (1 - ε) ^ 2 < 1 := by nlinarith
  set gap := (1 - (1 - ε) ^ 2) / 4
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  -- Upper bound `B_c := ∑ i ∈ Finset.range m, |choleskyOff m i| + 1` and lower bound `d_min := min_i choleskyDiag m i > 0`
  set Bc : ℝ := (∑ i ∈ Finset.range m, |choleskyOff m i|) + 1
  have hBc_pos : 0 < Bc := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have hd_pos_all : ∀ i : Fin m, 0 < choleskyDiag m i.1 := fun i => choleskyDiag_pos hm i.2
  -- Minimum of `choleskyDiag m i` over `Fin m`
  have hd_min_ex : ∃ dmin : ℝ, 0 < dmin ∧ ∀ i : Fin m, dmin ≤ choleskyDiag m i.1 := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m => choleskyDiag m i.1) hne
    exact ⟨choleskyDiag m i0.1, hd_pos_all i0, fun i => hi0 i (Finset.mem_univ i)⟩
  obtain ⟨dmin, hdmin_pos, hdmin_le⟩ := hd_min_ex
  have hd_le1 : ∀ i : Fin m, choleskyDiag m i.1 ≤ 1 := fun i => by
    have hsq := cholesky_row_norm_sq hm i.1 i.2
    have h1 : (choleskyDiag m i.1) ^ 2 ≤ 1 := by
      linarith [Finset.sum_nonneg (s := Finset.range i.1) (f := fun k => (choleskyOff m k) ^ 2) fun _ _ => sq_nonneg _]
    nlinarith [hd_pos_all i]
  -- Pick `δ = min (1 / 4) (gap / (4 * (m : ℝ) * Bc))` so `2 * (m : ℝ) * Bc * δ ≤ gap`!
  set δ := min (1 / 4 : ℝ) (gap / (4 * (m : ℝ) * Bc))
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_gap : 2 * (m : ℝ) * Bc * δ ≤ gap := by
    have h1 : δ ≤ gap / (4 * (m : ℝ) * Bc) := min_le_right _ _
    have h2 : 4 * (m : ℝ) * Bc * δ ≤ gap := (le_div_iff₀' (by positivity)).mp h1
    linarith [mul_pos (mul_pos hm0 hBc_pos) hδ0]
  -- Pick `η > 0` so that whenever `|euclidDot (z i) (z j)| ≤ η` for all `i ≠ j`,
  -- the cross-terms in `‖y_j‖^2` and `‖∑_j y_j‖^2` are bounded by `gap`!
  set Ccross : ℝ := ((m : ℝ) * Bc + 1) ^ 2 / (((1 - ε) * (1 - δ) * dmin) ^ 2)
  have hCcross_pos : 0 < Ccross := div_pos (by positivity) (sq_pos_of_pos (mul_pos (mul_pos h1mε_pos (by linarith)) hdmin_pos))
  set η := gap / (2 * Ccross)
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  -- Pick `D₀ = Nat.ceil (2 * (m : ℝ)^2 / η^2) + 1` so for all `d ≥ D₀`, `m^2 / (d * η^2) ≤ 1 / 2`!
  set D₀ := Nat.ceil (2 * (m : ℝ) ^ 2 / η ^ 2) + 1
  refine ⟨δ, ⟨hδ0, hδ_lt⟩, D₀, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := by dsimp only [D₀] at hd; omega
  have hd_ge_markov : 2 * (m : ℝ) ^ 2 / η ^ 2 ≤ (d : ℝ) := by
    have h1 : 2 * (m : ℝ) ^ 2 / η ^ 2 ≤ (Nat.ceil (2 * (m : ℝ) ^ 2 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (m : ℝ) ^ 2 / η ^ 2) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd)
    linarith only [h1, h2]
  have hprod_le1 : ∀ r : Fin m, ((1 - ε) * choleskyDiag m r.1) ^ 2 ≤ 1 := fun r => by
    have h1 : (1 - ε) * choleskyDiag m r.1 ≤ 1 :=
      mul_le_one₀ (by linarith only [hε0]) (hd_pos_all r).le (hd_le1 r)
    have h0 : 0 ≤ (1 - ε) * choleskyDiag m r.1 := mul_nonneg h1mε_pos.le (hd_pos_all r).le
    nlinarith only [h1, h0]
  -- Define shells `S_j = euclidShell d ((1 - ε) * (1 - δ) * d_j) ((1 - ε) * d_j)` and product `Sprod`!
  let S : Fin m → Set (Fin d → ℝ) := fun j =>
    euclidShell d ((1 - ε) * (1 - δ) * choleskyDiag m j.1) ((1 - ε) * choleskyDiag m j.1)
  let Sprod : Set (Fin m → Fin d → ℝ) := Set.univ.pi S
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j => measurableSet_euclidShell d _ _
  have hS_vol : ∀ j : Fin m, (volume (S j)).toReal =
      (1 - (1 - δ) ^ d) * ((1 - ε) * choleskyDiag m j.1) ^ d * ballVol d := fun j => by
    have hr1 : 0 < (1 - ε) * (1 - δ) * choleskyDiag m j.1 :=
      mul_pos (mul_pos h1mε_pos (by linarith)) (hd_pos_all j)
    have hr12 : (1 - ε) * (1 - δ) * choleskyDiag m j.1 ≤ (1 - ε) * choleskyDiag m j.1 := by
      have : (1 - ε) * (1 - δ) ≤ 1 - ε := by nlinarith
      exact mul_le_mul_of_nonneg_right this (hd_pos_all j).le
    rw [euclidShell_volume d hr1 hr12]
    have hpow : ((1 - ε) * (1 - δ) * choleskyDiag m j.1) ^ d =
        (1 - δ) ^ d * ((1 - ε) * choleskyDiag m j.1) ^ d := by
      rw [show (1 - ε) * (1 - δ) * choleskyDiag m j.1 = (1 - δ) * ((1 - ε) * choleskyDiag m j.1) by ring, mul_pow]
    rw [hpow]; ring
  have hSprod_vol : (volume Sprod).toReal =
      (1 - (1 - δ) ^ d) ^ m * ((1 - ε) ^ m * ∏ i ∈ Finset.range m, choleskyDiag m i) ^ d * (ballVol d) ^ m := by
    change ((Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (Set.univ.pi S)).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [hS_vol]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow_prod : ∏ x : Fin m, ((1 - ε) * choleskyDiag m x.1) ^ d =
        (∏ x : Fin m, ((1 - ε) * choleskyDiag m x.1)) ^ d :=
      Finset.prod_pow (Finset.univ : Finset (Fin m)) d (fun x : Fin m => (1 - ε) * choleskyDiag m x.1)
    rw [hpow_prod]
    have hprod_fin : ∏ j : Fin m, ((1 - ε) * choleskyDiag m j.1) =
        (1 - ε) ^ m * ∏ i ∈ Finset.range m, choleskyDiag m i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fin.prod_univ_eq_prod_range (fun i => choleskyDiag m i) m
    rw [hprod_fin]
  -- Define `Sgood := { z ∈ Sprod | ∀ i j : Fin m, i ≠ j → |euclidDot (z i) (z j)| ≤ η }`!
  let Sgood : Set (Fin m → Fin d → ℝ) :=
    Sprod ∩ { z : Fin m → Fin d → ℝ | ∀ i j : Fin m, i ≠ j → |euclidDot (z i) (z j)| ≤ η }
  have hSgood_vol : (1 / 2 : ℝ) * (volume Sprod).toReal ≤ (volume Sgood).toReal := by
    -- Complement `Sbad = Sprod \ Sgood ⊆ ⋃_{i ≠ j} { z ∈ Sprod | η < |euclidDot (z i) (z j)| }`!
    -- For each pair `i ≠ j`, Markov + `shell_inner_prod_second_moment` gives
    -- `vol({ z ∈ Sprod | η < |euclidDot (z i) (z j)| }) ≤ (1 / (d * η^2)) * vol(Sprod)`!
    let BadPair : Fin m → Fin m → Set (Fin m → Fin d → ℝ) := fun i j =>
      Sprod ∩ { z | η < |euclidDot (z i) (z j)| }
    have hBad_meas : ∀ i j, MeasurableSet (BadPair i j) := fun i j => by
      have hcont : Continuous (fun z : Fin m → Fin d → ℝ => |euclidDot (z i) (z j)|) := by
        unfold euclidDot; fun_prop
      exact (MeasurableSet.univ_pi hS_meas).inter (isOpen_lt continuous_const hcont).measurableSet
    have hSprod_fin : volume Sprod < ⊤ := by
      change (Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (Set.univ.pi S) < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun j _ =>
        euclidShell_measure_lt_top d (mul_nonneg h1mε_pos.le (hd_pos_all j).le)
    have hpair_bound : ∀ i j : Fin m, i ≠ j →
        (volume (BadPair i j)).toReal ≤ (1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal := fun i j hij => by
      -- Integrate `(euclidDot (z i) (z j))^2` over `Sprod`!
      have hint_Sprod : IntegrableOn (fun z : Fin m → Fin d → ℝ => (euclidDot (z i) (z j)) ^ 2) Sprod volume := by
        refine (integrableOn_const (C := (d : ℝ) ^ 2) hSprod_fin.ne).mono' ?_ ?_
        · exact (by unfold euclidDot; fun_prop : Continuous fun z : Fin m → Fin d → ℝ => (euclidDot (z i) (z j)) ^ 2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hS_meas)] with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hzi : euclidNormSq (z i) ≤ 1 := (hz i trivial).1.trans (hprod_le1 i)
          have hzj : euclidNormSq (z j) ≤ 1 := (hz j trivial).1.trans (hprod_le1 j)
          have hdot_le : |euclidDot (z i) (z j)| ≤ (d : ℝ) := by
            unfold euclidDot
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ k : Fin d, |z i k * z j k| ≤ ∑ _k : Fin d, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul]
                  have h1 : |z i k| ≤ 1 := by
                    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
                    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ k)).trans hzi)
                  have h2 : |z j k| ≤ 1 := by
                    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
                    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ k)).trans hzj)
                  nlinarith [abs_nonneg (z i k), abs_nonneg (z j k)]
              _ = (d : ℝ) := by simp
          nlinarith [sq_abs (euclidDot (z i) (z j)), abs_nonneg (euclidDot (z i) (z j))]
      -- Markov: `η^2 * vol(BadPair i j) ≤ ∫ z in Sprod, (euclidDot (z i) (z j))^2`
      have hmarkov : η ^ 2 * (volume (BadPair i j)).toReal ≤ ∫ z in Sprod, (euclidDot (z i) (z j)) ^ 2 := by
        calc η ^ 2 * (volume (BadPair i j)).toReal
            = ∫ _ in BadPair i j, η ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ z in BadPair i j, (euclidDot (z i) (z j)) ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSprod_fin).ne)
                (hint_Sprod.mono_set Set.inter_subset_left) (hBad_meas i j) fun z hz => ?_
              have hlt : η < |euclidDot (z i) (z j)| := hz.2
              nlinarith [sq_abs (euclidDot (z i) (z j)), hη_pos]
          _ ≤ ∫ z in Sprod, (euclidDot (z i) (z j)) ^ 2 :=
              setIntegral_mono_set hint_Sprod (Eventually.of_forall fun _ => sq_nonneg _)
                (Eventually.of_forall fun z hz => hz.1)
      -- Evaluate `∫ z in Sprod, (euclidDot (z i) (z j))^2 = (∫_{S i} ∫_{S j} dot^2) * ∏_{k ≠ i, j} vol(S k)`!
      -- Use `Measure.pi_eq` / `integral_fintype_prod` by splitting off `i` and `j` via `Finset`!
      -- Even simpler: integrate the indicator of `Sprod` by expanding `(euclidDot (z i) (z j))^2 = ∑_k ∑_l (z i k * z i l) * (z j k * z j l)`
      -- and using `MeasureTheory.integral_fintype_prod_eq_prod` directly on EACH `(k, l)` term!!
      have hfactor_int : (∫ z in Sprod, (euclidDot (z i) (z j)) ^ 2) =
          (∫ z1 in S i, ∫ z2 in S j, (euclidDot z1 z2) ^ 2) *
          ∏ r ∈ Finset.univ.erase i |>.erase j, (volume (S r)).toReal := by
        -- Expand both sides as `∑_k ∑_l` and match each product integral via `integral_fintype_prod_eq_prod`!
        have hexp : ∀ z : Fin m → Fin d → ℝ,
            (euclidDot (z i) (z j)) ^ 2 = ∑ k : Fin d, ∑ l : Fin d, (z i k * z i l) * (z j k * z j l) := fun z => by
          unfold euclidDot; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        have hterm_int : ∀ k l : Fin d,
            (∫ z in Sprod, (z i k * z i l) * (z j k * z j l)) =
              (∫ z1 in S i, z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l) *
              ∏ r ∈ (Finset.univ.erase i).erase j, (volume (S r)).toReal := fun k l => by
          rw [← integral_indicator (MeasurableSet.univ_pi hS_meas)]
          let F : Fin m → (Fin d → ℝ) → ℝ := fun r w =>
            if r = i then (S i).indicator (fun u => u k * u l) w
            else if r = j then (S j).indicator (fun u => u k * u l) w
            else (S r).indicator (fun _ => (1 : ℝ)) w
          have hprod_eq : Sprod.indicator (fun z : Fin m → Fin d → ℝ => (z i k * z i l) * (z j k * z j l)) =
              fun z => ∏ r : Fin m, F r (z r) := by
            funext z
            by_cases hz : z ∈ Sprod
            · rw [Set.indicator_of_mem hz]
              have hFval : ∀ r : Fin m, F r (z r) =
                  if r = i then z i k * z i l else if r = j then z j k * z j l else 1 := fun r => by
                dsimp only [F]
                split_ifs with h1 h2
                · subst h1; exact Set.indicator_of_mem (hz r trivial) _
                · subst h2; exact Set.indicator_of_mem (hz r trivial) _
                · exact Set.indicator_of_mem (hz r trivial) _
              simp_rw [hFval]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl,
                ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
                if_neg hij.symm, if_pos rfl]
              have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
                  (if r = i then z i k * z i l else if r = j then z j k * z j l else 1) = 1 :=
                Finset.prod_eq_one fun r hr => by
                  have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
                  have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                  rw [if_neg h2, if_neg h1]
              rw [hrest, mul_one]
            · rw [Set.indicator_of_notMem hz]
              simp only [Sprod, Set.mem_univ_pi, not_forall] at hz
              obtain ⟨r0, hr0⟩ := hz
              symm; refine Finset.prod_eq_zero (Finset.mem_univ r0) ?_
              dsimp only [F]; split_ifs with h1 h2
              · subst h1; exact Set.indicator_of_notMem hr0 _
              · subst h2; exact Set.indicator_of_notMem hr0 _
              · exact Set.indicator_of_notMem hr0 _
          rw [hprod_eq]
          change (∫ z : Fin m → Fin d → ℝ, ∏ r : Fin m, F r (z r)
            ∂(Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ)))) = _
          rw [MeasureTheory.integral_fintype_prod_eq_prod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hFi : ∫ w, F i w = ∫ z1 in S i, z1 k * z1 l := by
            simp only [F, if_pos rfl, integral_indicator (hS_meas i)]
          have hFj : ∫ w, F j w = ∫ z2 in S j, z2 k * z2 l := by
            have heq : F j = (S j).indicator (fun u => u k * u l) := by
              funext w; dsimp only [F]; rw [if_neg hij.symm, if_pos rfl]
            rw [heq, integral_indicator (hS_meas j)]
          have hFr : ∀ r ∈ (Finset.univ.erase i).erase j, ∫ w, F r w = (volume (S r)).toReal := fun r hr => by
            have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have heq : F r = (S r).indicator (fun _ => (1 : ℝ)) := by
              funext w; dsimp only [F]; rw [if_neg h2, if_neg h1]
            rw [heq, integral_indicator (hS_meas r), setIntegral_const, smul_eq_mul, Measure.real, mul_one]
          rw [hFi, hFj, Finset.prod_congr rfl hFr, mul_assoc]
        -- Sum over `k, l`!
        have hint_term : ∀ k l : Fin d,
            IntegrableOn (fun z : Fin m → Fin d → ℝ => (z i k * z i l) * (z j k * z j l)) Sprod volume := fun k l => by
          refine (integrableOn_const (C := (1 : ℝ)) hSprod_fin.ne).mono' ?_ ?_
          · exact (by fun_prop : Continuous fun z : Fin m → Fin d → ℝ => (z i k * z i l) * (z j k * z j l)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hS_meas)] with z hz
            have hbound : ∀ (r : Fin m) (a : Fin d), |z r a| ≤ 1 := fun r a => by
              have h1 : euclidNormSq (z r) ≤ 1 := (hz r trivial).1.trans (hprod_le1 r)
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
              exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans h1)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have h1 := mul_le_mul (hbound i k) (hbound i l) (abs_nonneg _) zero_le_one
            have h2 := mul_le_mul (hbound j k) (hbound j l) (abs_nonneg _) zero_le_one
            exact (mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by norm_num)
        simp_rw [hexp]
        rw [integral_finset_sum' (μ := volume.restrict Sprod) Finset.univ
          (fun k z => ∑ l : Fin d, (z i k * z i l) * (z j k * z j l)) fun k _ =>
            integrable_finset_sum' (μ := volume.restrict Sprod) Finset.univ
              (fun l z => (z i k * z i l) * (z j k * z j l)) fun l _ => hint_term k l]
        have hlhs_sum : (∑ k : Fin d, ∫ z in Sprod, ∑ l : Fin d, (z i k * z i l) * (z j k * z j l)) =
            (∑ k : Fin d, ∑ l : Fin d, (∫ z1 in S i, z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l)) *
            ∏ r ∈ (Finset.univ.erase i).erase j, (volume (S r)).toReal := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum' (μ := volume.restrict Sprod) Finset.univ
            (fun l z => (z i k * z i l) * (z j k * z j l)) fun l _ => hint_term k l,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => hterm_int k l
        rw [hlhs_sum]
        congr 1
        have hint_Si : ∀ k l : Fin d, IntegrableOn (fun u : Fin d → ℝ => u k * u l) (S i) volume := fun k l => by
          refine (integrableOn_const (C := (1 : ℝ)) (euclidShell_measure_lt_top d (mul_nonneg h1mε_pos.le (hd_pos_all i).le)).ne).mono'
            ((continuous_apply k).mul (continuous_apply l)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (hS_meas i)] with u hu
          have h1 : euclidNormSq u ≤ 1 := hu.1.trans (hprod_le1 i)
          rw [Real.norm_eq_abs, abs_mul]
          have hk : |u k| ≤ 1 := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
            exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ k)).trans h1)
          have hl : |u l| ≤ 1 := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
            exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ l)).trans h1)
          exact (mul_le_mul hk hl (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
        have hint_Sj : ∀ k l : Fin d, IntegrableOn (fun u : Fin d → ℝ => u k * u l) (S j) volume := fun k l => by
          refine (integrableOn_const (C := (1 : ℝ)) (euclidShell_measure_lt_top d (mul_nonneg h1mε_pos.le (hd_pos_all j).le)).ne).mono'
            ((continuous_apply k).mul (continuous_apply l)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (hS_meas j)] with u hu
          have h1 : euclidNormSq u ≤ 1 := hu.1.trans (hprod_le1 j)
          rw [Real.norm_eq_abs, abs_mul]
          have hk : |u k| ≤ 1 := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
            exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ k)).trans h1)
          have hl : |u l| ≤ 1 := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
            exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ l)).trans h1)
          exact (mul_le_mul hk hl (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
        have hinner2 : ∀ z1 : Fin d → ℝ,
            (∫ z2 in S j, (euclidDot z1 z2) ^ 2) =
              ∑ k : Fin d, ∑ l : Fin d, (z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l) := fun z1 => by
          have hexp2 : ∀ z2 : Fin d → ℝ, (euclidDot z1 z2) ^ 2 = ∑ k : Fin d, ∑ l : Fin d, (z1 k * z1 l) * (z2 k * z2 l) := fun z2 => by
            unfold euclidDot; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          simp_rw [hexp2]
          rw [integral_finset_sum' (μ := volume.restrict (S j)) Finset.univ
            (fun k z2 => ∑ l : Fin d, (z1 k * z1 l) * (z2 k * z2 l)) fun k _ =>
              integrable_finset_sum' (μ := volume.restrict (S j)) Finset.univ
                (fun l z2 => (z1 k * z1 l) * (z2 k * z2 l)) fun l _ =>
                  (hint_Sj k l).const_mul _]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum' (μ := volume.restrict (S j)) Finset.univ
            (fun l z2 => (z1 k * z1 l) * (z2 k * z2 l)) fun l _ =>
              (hint_Sj k l).const_mul _]
          exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
        simp_rw [hinner2]
        rw [integral_finset_sum' (μ := volume.restrict (S i)) Finset.univ
          (fun k z1 => ∑ l : Fin d, (z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l)) fun k _ =>
            integrable_finset_sum' (μ := volume.restrict (S i)) Finset.univ
              (fun l z1 => (z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l)) fun l _ =>
                (hint_Si k l).mul_const _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finset_sum' (μ := volume.restrict (S i)) Finset.univ
          (fun l z1 => (z1 k * z1 l) * (∫ z2 in S j, z2 k * z2 l)) fun l _ =>
            (hint_Si k l).mul_const _]
        exact Finset.sum_congr rfl fun l _ => (integral_mul_const _ _).symm
      -- Apply `shell_inner_prod_second_moment`!
      have h2m := shell_inner_prod_second_moment
        (a1 := (1 - ε) * (1 - δ) * choleskyDiag m i.1)
        (a2 := (1 - ε) * (1 - δ) * choleskyDiag m j.1) hd1
        (mul_nonneg h1mε_pos.le (hd_pos_all i).le) (by have h := hprod_le1 i; nlinarith only [h, h1mε_pos, hd_pos_all i])
        (mul_nonneg h1mε_pos.le (hd_pos_all j).le) (by have h := hprod_le1 j; nlinarith only [h, h1mε_pos, hd_pos_all j])
      have hprod_rest : ((volume (S i)).toReal * (volume (S j)).toReal) *
          ∏ r ∈ (Finset.univ.erase i).erase j, (volume (S r)).toReal = (volume Sprod).toReal := by
        change _ = ((Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (Set.univ.pi S)).toReal
        rw [Measure.pi_pi, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          mul_assoc]
      have htot : η ^ 2 * (volume (BadPair i j)).toReal ≤ (1 / (d : ℝ)) * (volume Sprod).toReal := by
        calc η ^ 2 * (volume (BadPair i j)).toReal
            ≤ ∫ z in Sprod, (euclidDot (z i) (z j)) ^ 2 := hmarkov
          _ = (∫ z1 in S i, ∫ z2 in S j, (euclidDot z1 z2) ^ 2) *
                ∏ r ∈ (Finset.univ.erase i).erase j, (volume (S r)).toReal := hfactor_int
          _ ≤ ((1 / (d : ℝ)) * ((volume (S i)).toReal * (volume (S j)).toReal)) *
                ∏ r ∈ (Finset.univ.erase i).erase j, (volume (S r)).toReal :=
              mul_le_mul_of_nonneg_right h2m (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
          _ = (1 / (d : ℝ)) * (volume Sprod).toReal := by rw [mul_assoc, hprod_rest]
      rw [show 1 / ((d : ℝ) * η ^ 2) * (volume Sprod).toReal = (1 / (d : ℝ) * (volume Sprod).toReal) / η ^ 2 by ring,
        le_div_iff₀' (sq_pos_of_pos hη_pos)]
      exact htot
    -- Union bound over all `i, j : Fin m` with `i ≠ j`!
    have hSbad_sub : Sprod \ Sgood ⊆ ⋃ i : Fin m, ⋃ j ∈ (Finset.univ.erase i), BadPair i j := by
      intro z ⟨hzS, hzng⟩
      simp only [Sgood, Set.mem_inter_iff, hzS, true_and, Set.mem_ofPred_eq, not_forall, not_le] at hzng
      obtain ⟨i, j, hij, hgt⟩ := hzng
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, ⟨hzS, hgt⟩⟩⟩
    have hSgood_meas : MeasurableSet Sgood := by
      have heq : Sgood = Sprod \ ⋃ i : Fin m, ⋃ j ∈ (Finset.univ.erase i), BadPair i j := by
        ext z
        constructor
        · rintro ⟨hzS, hall⟩
          refine ⟨hzS, fun hmem => ?_⟩
          simp only [Set.mem_iUnion] at hmem
          obtain ⟨i, j, hj, hbad⟩ := hmem
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          exact not_lt_of_ge (hall i j hij) hbad.2
        · rintro ⟨hzS, hno⟩
          refine ⟨hzS, fun i j hij => le_of_not_gt fun hgt => hno ?_⟩
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, ⟨hzS, hgt⟩⟩⟩
      rw [heq]
      exact (MeasurableSet.univ_pi hS_meas).diff
        (MeasurableSet.iUnion fun i => MeasurableSet.biUnion (Finset.univ.erase i).countable_toSet fun j _ => hBad_meas i j)
    have hbad_vol : (volume (Sprod \ Sgood)).toReal ≤ (1 / 2 : ℝ) * (volume Sprod).toReal := by
      have h1 : volume (Sprod \ Sgood) ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, volume (BadPair i j) := by
        refine (measure_mono hSbad_sub).trans ?_
        refine (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun i _ => measure_biUnion_finset_le (Finset.univ.erase i) (BadPair i)
      have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ =>
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSprod_fin).ne) h1
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ =>
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSprod_fin).ne)] at h2
      refine h2.trans ?_
      have hsum_le : ∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, volume (BadPair i j)).toReal ≤
          (m : ℝ) ^ 2 * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) := by
        have hinner_le : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, volume (BadPair i j)).toReal ≤
            (m : ℝ) * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) := fun i => by
          rw [ENNReal.toReal_sum fun j _ => (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSprod_fin).ne]
          calc ∑ j ∈ Finset.univ.erase i, (volume (BadPair i j)).toReal
              ≤ ∑ _j ∈ Finset.univ.erase i, ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) :=
                Finset.sum_le_sum fun j hj => hpair_bound i j (Finset.mem_erase.mp hj).1.symm
            _ = ((Finset.univ.erase i).card : ℝ) * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) := by
                gcongr
                have : (Finset.univ.erase i).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
                simpa using this
        calc ∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, volume (BadPair i j)).toReal
            ≤ ∑ _i : Fin m, (m : ℝ) * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) :=
              Finset.sum_le_sum fun i _ => hinner_le i
          _ = (m : ℝ) ^ 2 * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal) := by
              simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      refine hsum_le.trans ?_
      have hfrac : (m : ℝ) ^ 2 * (1 / ((d : ℝ) * η ^ 2)) ≤ 1 / 2 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have h1 : 2 * (m : ℝ) ^ 2 ≤ (d : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hd_ge_markov
        rw [show (m : ℝ) ^ 2 * (1 / ((d : ℝ) * η ^ 2)) = (m : ℝ) ^ 2 / ((d : ℝ) * η ^ 2) by ring,
          div_le_div_iff₀ (mul_pos hd_pos (sq_pos_of_pos hη_pos)) (by norm_num)]
        linarith
      calc (m : ℝ) ^ 2 * ((1 / ((d : ℝ) * η ^ 2)) * (volume Sprod).toReal)
          = ((m : ℝ) ^ 2 * (1 / ((d : ℝ) * η ^ 2))) * (volume Sprod).toReal := by ring
        _ ≤ (1 / 2 : ℝ) * (volume Sprod).toReal := mul_le_mul_of_nonneg_right hfrac ENNReal.toReal_nonneg
    have hdiff_eq : (volume (Sprod \ Sgood)).toReal = (volume Sprod).toReal - (volume Sgood).toReal := by
      rw [measure_sdiff Set.inter_subset_left hSgood_meas.nullMeasurableSet
          (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSprod_fin).ne,
        ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) hSprod_fin.ne]
    linarith
  -- Apply the lower-triangular shear `T(z)_j = z_j + ∑_{i < j} ((1 - ε) * choleskyOff m i) • ((euclidNorm (z i))⁻¹ • z i)`!
  let shift : ∀ j : Fin m, (Fin j.1 → Fin d → ℝ) → (Fin d → ℝ) := fun j prev =>
    ∑ i : Fin j.1, ((1 - ε) * choleskyOff m i.1) • ((euclidNorm (prev i))⁻¹ • prev i)
  have hshift_meas : ∀ j : Fin m, Measurable (shift j) := fun j => by
    dsimp only [shift]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hnorm_m : Measurable (fun prev : Fin j.1 → Fin d → ℝ => (euclidNorm (prev i))⁻¹) := by
      unfold euclidNorm euclidNormSq
      have hm1 : Measurable (fun prev : Fin j.1 → Fin d → ℝ => ∑ k : Fin d, (prev i k) ^ 2) :=
        Finset.measurable_sum Finset.univ fun k _ => ((measurable_pi_apply k).comp (measurable_pi_apply i)).pow_const 2
      exact (Real.continuous_sqrt.measurable.comp hm1).inv
    exact measurable_pi_iff.mpr fun k =>
      measurable_const.mul (hnorm_m.mul ((measurable_pi_apply k).comp (measurable_pi_apply i)))
  let T : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ) := fun z j =>
    z j + shift j (fun i : Fin j.1 => z ⟨i.1, i.2.trans j.2⟩)
  have hT_mp : MeasurePreserving T volume volume := measurePreserving_lowerTriShear m shift hshift_meas
  -- Show `Sgood ⊆ T ⁻¹' originOverlapSet m d`!
  have hT_sub : Sgood ⊆ T ⁻¹' originOverlapSet m d := by
    intro z ⟨hzS, hzdot⟩
    -- Unit vectors `w i = (euclidNorm (z i))⁻¹ • z i` have `euclidNormSq (w i) = 1` and `|euclidDot (w i) (w j)| ≤ η / (rmin^2)`!
    let rmin : ℝ := (1 - ε) * (1 - δ) * dmin
    have hrmin_pos : 0 < rmin := mul_pos (mul_pos h1mε_pos (by linarith)) hdmin_pos
    have hz_norm_lo : ∀ i : Fin m, (1 - ε) * (1 - δ) * choleskyDiag m i.1 < euclidNorm (z i) := fun i => by
      have hnot : ¬ (euclidNormSq (z i) ≤ ((1 - ε) * (1 - δ) * choleskyDiag m i.1) ^ 2) := (hzS i trivial).2
      push Not at hnot
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hnot
      rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg h1mε_pos.le (by linarith)) (hd_pos_all i).le)] at h1
    have hz_norm_hi : ∀ i : Fin m, euclidNorm (z i) ≤ (1 - ε) * choleskyDiag m i.1 := fun i => by
      have hle : euclidNormSq (z i) ≤ ((1 - ε) * choleskyDiag m i.1) ^ 2 := (hzS i trivial).1
      have h1 := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (mul_nonneg h1mε_pos.le (hd_pos_all i).le)] at h1
    have hz_norm_ge_rmin : ∀ i : Fin m, rmin ≤ euclidNorm (z i) := fun i =>
      le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hdmin_le i) (mul_nonneg h1mε_pos.le (by linarith))) (hz_norm_lo i))
    let w : Fin m → Fin d → ℝ := fun i => (euclidNorm (z i))⁻¹ • z i
    have hw_norm : ∀ i : Fin m, euclidNormSq (w i) = 1 := fun i => by
      have hpos : 0 < euclidNorm (z i) := lt_of_lt_of_le hrmin_pos (hz_norm_ge_rmin i)
      unfold euclidNormSq w
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change ((euclidNorm (z i))⁻¹) ^ 2 * euclidNormSq (z i) = 1
      rw [← euclidNorm_sq (z i), inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hpos).ne']
    have hw_dot : ∀ i j : Fin m, i ≠ j → |euclidDot (w i) (w j)| ≤ η / rmin ^ 2 := fun i j hij => by
      have h1 : euclidDot (w i) (w j) = (euclidNorm (z i))⁻¹ * (euclidNorm (z j))⁻¹ * euclidDot (z i) (z j) := by
        unfold euclidDot w
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, abs_mul, abs_mul, abs_inv, abs_inv,
        abs_of_pos (lt_of_lt_of_le hrmin_pos (hz_norm_ge_rmin i)),
        abs_of_pos (lt_of_lt_of_le hrmin_pos (hz_norm_ge_rmin j))]
      have hinv1 : (euclidNorm (z i))⁻¹ ≤ rmin⁻¹ := inv_anti₀ hrmin_pos (hz_norm_ge_rmin i)
      have hinv2 : (euclidNorm (z j))⁻¹ ≤ rmin⁻¹ := inv_anti₀ hrmin_pos (hz_norm_ge_rmin j)
      calc (euclidNorm (z i))⁻¹ * (euclidNorm (z j))⁻¹ * |euclidDot (z i) (z j)|
          ≤ (rmin⁻¹ * rmin⁻¹) * η :=
            mul_le_mul (mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (euclidNorm_nonneg _)) (inv_nonneg.mpr hrmin_pos.le))
              (hzdot i j hij) (abs_nonneg _) (by positivity)
        _ = η / rmin ^ 2 := by field_simp [hrmin_pos.ne']
    -- General norm-squared formula for any linear combination `∑_i a_i • w_i`!
    have hlincomb_sq : ∀ (a : Fin m → ℝ),
        euclidNormSq (∑ i : Fin m, a i • w i) ≤
          (∑ i : Fin m, (a i) ^ 2) + (∑ i : Fin m, |a i|) ^ 2 * (η / rmin ^ 2) := fun a => by
      have hexp : euclidNormSq (∑ i : Fin m, a i • w i) =
          ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * euclidDot (w i) (w j) := by
        unfold euclidNormSq euclidDot
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsq_k : ∀ k : Fin d, (∑ i : Fin m, a i * w i k) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * (w i k * w j k) := fun k => by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq_k]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hexp]
      have hsplit : ∀ i : Fin m,
          ∑ j : Fin m, (a i * a j) * euclidDot (w i) (w j) ≤
            (a i) ^ 2 + ∑ j : Fin m, |a i| * |a j| * (η / rmin ^ 2) := fun i => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : (a i * a i) * euclidDot (w i) (w i) = (a i) ^ 2 := by
          have hd_eq : euclidDot (w i) (w i) = euclidNormSq (w i) := by
            unfold euclidDot euclidNormSq; exact Finset.sum_congr rfl fun k _ => (sq _).symm
          rw [hd_eq, hw_norm i, mul_one, sq]
        rw [hdiag]
        refine add_le_add le_rfl ?_
        calc ∑ j ∈ Finset.univ.erase i, (a i * a j) * euclidDot (w i) (w j)
            ≤ ∑ j ∈ Finset.univ.erase i, |a i| * |a j| * (η / rmin ^ 2) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              calc (a i * a j) * euclidDot (w i) (w j)
                  ≤ |(a i * a j) * euclidDot (w i) (w j)| := le_abs_self _
                _ = |a i| * |a j| * |euclidDot (w i) (w j)| := by rw [abs_mul, abs_mul]
                _ ≤ |a i| * |a j| * (η / rmin ^ 2) :=
                    mul_le_mul_of_nonneg_left (hw_dot i j hne) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ ∑ j : Fin m, |a i| * |a j| * (η / rmin ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
                fun _ _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      calc ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * euclidDot (w i) (w j)
          ≤ ∑ i : Fin m, ((a i) ^ 2 + ∑ j : Fin m, |a i| * |a j| * (η / rmin ^ 2)) :=
            Finset.sum_le_sum fun i _ => hsplit i
        _ = (∑ i : Fin m, (a i) ^ 2) + (∑ i : Fin m, |a i|) ^ 2 * (η / rmin ^ 2) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [sq (∑ i : Fin m, |a i|), Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    -- Express `z j = euclidNorm (z j) • w j`!
    have hz_eq_w : ∀ j : Fin m, z j = euclidNorm (z j) • w j := fun j => by
      have hpos : 0 < euclidNorm (z j) := lt_of_lt_of_le hrmin_pos (hz_norm_ge_rmin j)
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    -- Check Part A: `T z j ∈ euclidBall d 1` for every `j : Fin m`!
    have hPartA : ∀ j : Fin m, T z j ∈ euclidBall d 1 := fun j => by
      let a : Fin m → ℝ := fun i =>
        if i.1 < j.1 then (1 - ε) * choleskyOff m i.1 else if i = j then euclidNorm (z j) else 0
      have hTz_eq : T z j = ∑ i : Fin m, a i • w i := by
        dsimp only [T, shift]
        rw [hz_eq_w j]
        have hsplit : ∑ i : Fin m, a i • w i =
            a j • w j + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < j.1), a i • w i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < j.1), add_comm]
          congr 1
          rw [Finset.sum_eq_single j]
          · intro i hi hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            dsimp only [a]; rw [if_neg hi, if_neg hne, zero_smul]
          · intro hni; exfalso; apply hni; simp
        rw [hsplit]
        have haj : a j = euclidNorm (z j) := by dsimp only [a]; simp
        rw [haj]
        congr 1
        refine (Finset.sum_bij (fun (i : Fin j.1) _ => (⟨i.1, i.2.trans j.2⟩ : Fin m))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_))
        dsimp only [a, w]; rw [if_pos i.2]
      show euclidNormSq (T z j) ≤ 1 ^ 2
      rw [hTz_eq, one_pow]
      refine (hlincomb_sq a).trans ?_
      have hsum_sq : ∑ i : Fin m, (a i) ^ 2 ≤ (1 - ε) ^ 2 := by
        have h1 : ∑ i : Fin m, (a i) ^ 2 =
            (euclidNorm (z j)) ^ 2 + ∑ i ∈ Finset.range j.1, ((1 - ε) * choleskyOff m i) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < j.1), add_comm]
          congr 1
          · rw [Finset.sum_eq_single j]
            · dsimp only [a]; simp
            · intro i hi hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              dsimp only [a]; rw [if_neg hi, if_neg hne, zero_pow two_ne_zero]
            · intro hni; exfalso; apply hni; simp
          · refine Finset.sum_bij (fun i _ => i.1)
              (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_range.mp hk).trans j.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
              (fun i hi => by dsimp only [a]; rw [if_pos (Finset.mem_filter.mp hi).2])
        rw [h1]
        have hnz : (euclidNorm (z j)) ^ 2 ≤ ((1 - ε) * choleskyDiag m j.1) ^ 2 :=
          pow_le_pow_left₀ (euclidNorm_nonneg _) (hz_norm_hi j) 2
        have hrow := cholesky_row_norm_sq hm j.1 j.2
        have h2 : ∑ i ∈ Finset.range j.1, ((1 - ε) * choleskyOff m i) ^ 2 =
            (1 - ε) ^ 2 * ∑ i ∈ Finset.range j.1, (choleskyOff m i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        rw [h2]
        have hmpow : ((1 - ε) * choleskyDiag m j.1) ^ 2 = (1 - ε) ^ 2 * (choleskyDiag m j.1) ^ 2 := mul_pow _ _ 2
        nlinarith only [hnz, hrow, hmpow]
      have hsum_abs : ∑ i : Fin m, |a i| ≤ (m : ℝ) * Bc + 1 := by
        have h1 : ∑ i : Fin m, |a i| ≤ euclidNorm (z j) + ∑ i ∈ Finset.range m, |choleskyOff m i| := by
          calc ∑ i : Fin m, |a i|
              ≤ ∑ i : Fin m, (if i = j then euclidNorm (z j) else |choleskyOff m i.1|) := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp only [a]
                by_cases hij : i = j
                · subst hij
                  simp only [lt_irrefl, ↓reduceIte, abs_of_nonneg (euclidNorm_nonneg _), le_rfl]
                · simp only [hij, ↓reduceIte]
                  by_cases hlt : i.1 < j.1
                  · rw [if_pos hlt, abs_mul, abs_of_pos h1mε_pos]
                    exact (mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 by linarith only [hε0]) (abs_nonneg _)).trans_eq (one_mul |choleskyOff m i.1|)
                  · rw [if_neg hlt, abs_zero]; exact abs_nonneg _
            _ ≤ euclidNorm (z j) + ∑ i : Fin m, |choleskyOff m i.1| := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl]
                refine add_le_add le_rfl ?_
                calc ∑ i ∈ Finset.univ.erase j, (if i = j then euclidNorm (z j) else |choleskyOff m i.1|)
                    = ∑ i ∈ Finset.univ.erase j, |choleskyOff m i.1| :=
                      Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
                  _ ≤ ∑ i : Fin m, |choleskyOff m i.1| :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
            _ = euclidNorm (z j) + ∑ i ∈ Finset.range m, |choleskyOff m i| := by
                congr 1; exact Fin.sum_univ_eq_sum_range (fun i => |choleskyOff m i|) m
        have hzj_le1 : euclidNorm (z j) ≤ 1 :=
          (hz_norm_hi j).trans (mul_le_one₀ (by linarith only [hε0]) (hd_pos_all j).le (hd_le1 j))
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, |choleskyOff m i| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp only [Bc]
        nlinarith only [h1, hzj_le1, hm_ge1, hsum_nn]
      have hcross_le : (∑ i : Fin m, |a i|) ^ 2 * (η / rmin ^ 2) ≤ gap := by
        have hsq_le : (∑ i : Fin m, |a i|) ^ 2 ≤ ((m : ℝ) * Bc + 1) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_abs 2
        calc (∑ i : Fin m, |a i|) ^ 2 * (η / rmin ^ 2)
            ≤ ((m : ℝ) * Bc + 1) ^ 2 * (η / rmin ^ 2) := mul_le_mul_of_nonneg_right hsq_le (by positivity)
          _ = Ccross * η := by dsimp only [Ccross, rmin]; ring
          _ = gap / 2 := by dsimp only [η]; field_simp [hCcross_pos.ne']
          _ ≤ gap := by linarith only [hgap_pos]
      dsimp only [gap] at hcross_le; linarith only [hsum_sq, hcross_le, h1mε_sq]
    -- Check Part B: `∑ j, T z j ∈ euclidBall d 1`!
    have hPartB : (∑ j : Fin m, T z j) ∈ euclidBall d 1 := by
      let b : Fin m → ℝ := fun i =>
        euclidNorm (z i) + ((m - 1 - i.1 : ℕ) : ℝ) * ((1 - ε) * choleskyOff m i.1)
      have hsum_eq : (∑ j : Fin m, T z j) = ∑ i : Fin m, b i • w i := by
        -- Expand `T z j = euclidNorm (z j) • w j + ∑_{i < j} ((1 - ε) * c_i) • w_i` and swap sums!
        have h1 : ∀ j : Fin m, T z j =
            euclidNorm (z j) • w j +
            ∑ i : Fin m, (if i.1 < j.1 then ((1 - ε) * choleskyOff m i.1) • w i else 0) := fun j => by
          dsimp only [T, shift]
          conv_lhs => arg 1; rw [hz_eq_w j]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (i : Fin j.1) _ => (⟨i.1, i.2.trans j.2⟩ : Fin m))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        conv_lhs => arg 2; rw [smul_smul]
        rw [← add_smul]
        congr 1
        dsimp only [b]; congr 2
        have hcard : (Finset.univ.filter fun j : Fin m => i.1 < j.1).card = m - 1 - i.1 := by
          have hbij : (Finset.univ.filter fun j : Fin m => i.1 < j.1).card =
              (Finset.Ico (i.1 + 1) m).card := by
            refine Finset.card_bij (fun j _ => j.1)
              (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.2⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 < k; have := (Finset.mem_Ico.mp hk).1; omega⟩, rfl⟩)
          rw [hbij, Nat.card_Ico]; omega
        rw [hcard]
      show euclidNormSq (∑ j : Fin m, T z j) ≤ 1 ^ 2
      rw [hsum_eq, one_pow]
      refine (hlincomb_sq b).trans ?_
      -- Compare `b i` with `b_ideal i := (1 - ε) * (choleskyDiag m i + (m - 1 - i) * choleskyOff m i)`:
      -- `|b i - b_ideal i| = |(1 - ε) d_i - ‖z_i‖| ≤ (1 - ε) δ d_i ≤ δ`!
      let b0 : Fin m → ℝ := fun i =>
        (1 - ε) * (choleskyDiag m i.1 + ((m - 1 - i.1 : ℕ) : ℝ) * choleskyOff m i.1)
      have hb_diff : ∀ i : Fin m, |b i - b0 i| ≤ δ := fun i => by
        have heq : b i - b0 i = euclidNorm (z i) - (1 - ε) * choleskyDiag m i.1 := by dsimp only [b, b0]; ring
        rw [heq, abs_of_nonpos (sub_nonpos.mpr (hz_norm_hi i)), neg_sub]
        have hlo := hz_norm_lo i
        have hd1 : choleskyDiag m i.1 ≤ 1 := hd_le1 i
        have hmul1 : (1 - ε) * choleskyDiag m i.1 ≤ 1 := mul_le_one₀ (by linarith only [hε0]) (hd_pos_all i).le hd1
        nlinarith only [hlo, hmul1, hδ0]
      have hsum_b0_sq : ∑ i : Fin m, (b0 i) ^ 2 = (1 - ε) ^ 2 := by
        dsimp only [b0]
        simp_rw [mul_pow, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun i => (choleskyDiag m i + ((m - 1 - i : ℕ) : ℝ) * choleskyOff m i) ^ 2) m,
          cholesky_col_sum_sq hm, mul_one]
      have hsum_b_abs : ∑ i : Fin m, |b i| ≤ (m : ℝ) * Bc := by
        calc ∑ i : Fin m, |b i|
            ≤ ∑ i : Fin m, (1 + (m : ℝ) * |choleskyOff m i.1|) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hzi : euclidNorm (z i) ≤ 1 :=
                (hz_norm_hi i).trans (mul_le_one₀ (by linarith only [hε0]) (hd_pos_all i).le (hd_le1 i))
              have hmi : ((m - 1 - i.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 - i.1 ≤ m)
              dsimp only [b]
              calc |euclidNorm (z i) + ((m - 1 - i.1 : ℕ) : ℝ) * ((1 - ε) * choleskyOff m i.1)|
                  ≤ |euclidNorm (z i)| + |((m - 1 - i.1 : ℕ) : ℝ) * ((1 - ε) * choleskyOff m i.1)| := abs_add_le _ _
                _ = euclidNorm (z i) + ((m - 1 - i.1 : ℕ) : ℝ) * ((1 - ε) * |choleskyOff m i.1|) := by
                    rw [abs_of_nonneg (euclidNorm_nonneg _), abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                      abs_of_pos h1mε_pos]
                _ ≤ 1 + (m : ℝ) * |choleskyOff m i.1| := by
                    refine add_le_add hzi ?_
                    have h1 : (1 - ε) * |choleskyOff m i.1| ≤ |choleskyOff m i.1| := by
                      nlinarith only [abs_nonneg (choleskyOff m i.1), hε0]
                    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
                      (mul_le_mul_of_nonneg_right hmi (abs_nonneg _))
          _ = (m : ℝ) * Bc := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => |choleskyOff m i|) m]
              dsimp only [Bc]; ring
      have hsum_b0_abs : ∑ i : Fin m, |b0 i| ≤ (m : ℝ) * Bc := by
        calc ∑ i : Fin m, |b0 i|
            ≤ ∑ i : Fin m, (1 + (m : ℝ) * |choleskyOff m i.1|) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hmi : ((m - 1 - i.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 - i.1 ≤ m)
              dsimp only [b0]
              rw [abs_mul, abs_of_pos h1mε_pos]
              calc (1 - ε) * |choleskyDiag m i.1 + ((m - 1 - i.1 : ℕ) : ℝ) * choleskyOff m i.1|
                  ≤ 1 * (|choleskyDiag m i.1| + |((m - 1 - i.1 : ℕ) : ℝ) * choleskyOff m i.1|) :=
                    mul_le_mul (by linarith only [hε0]) (abs_add_le _ _) (abs_nonneg _) zero_le_one
                _ = choleskyDiag m i.1 + ((m - 1 - i.1 : ℕ) : ℝ) * |choleskyOff m i.1| := by
                    rw [one_mul, abs_of_pos (hd_pos_all i), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                _ ≤ 1 + (m : ℝ) * |choleskyOff m i.1| :=
                    add_le_add (hd_le1 i) (mul_le_mul_of_nonneg_right hmi (abs_nonneg _))
          _ = (m : ℝ) * Bc := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => |choleskyOff m i|) m]
              dsimp only [Bc]; ring
      have hsum_b_tight : ∑ i : Fin m, (b i) ^ 2 ≤ (1 - ε) ^ 2 + gap := by
        have hdiff_sum : ∑ i : Fin m, (b i) ^ 2 - ∑ i : Fin m, (b0 i) ^ 2 ≤ 2 * (m : ℝ) * Bc * δ := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i : Fin m, ((b i) ^ 2 - (b0 i) ^ 2)
              ≤ ∑ i : Fin m, δ * (|b i| + |b0 i|) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1 : (b i) ^ 2 - (b0 i) ^ 2 = (b i - b0 i) * (b i + b0 i) := by ring
                rw [h1]
                calc (b i - b0 i) * (b i + b0 i) ≤ |(b i - b0 i) * (b i + b0 i)| := le_abs_self _
                  _ = |b i - b0 i| * |b i + b0 i| := abs_mul _ _
                  _ ≤ δ * (|b i| + |b0 i|) :=
                      mul_le_mul (hb_diff i) (abs_add_le _ _) (abs_nonneg _) hδ0.le
            _ = δ * ((∑ i : Fin m, |b i|) + (∑ i : Fin m, |b0 i|)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ δ * ((m : ℝ) * Bc + (m : ℝ) * Bc) :=
                mul_le_mul_of_nonneg_left (add_le_add hsum_b_abs hsum_b0_abs) hδ0.le
            _ = 2 * (m : ℝ) * Bc * δ := by ring
        linarith only [hsum_b0_sq, hdiff_sum, hδ_gap]
      have hcross_b : (∑ i : Fin m, |b i|) ^ 2 * (η / rmin ^ 2) ≤ gap := by
        have hsq_le : (∑ i : Fin m, |b i|) ^ 2 ≤ ((m : ℝ) * Bc + 1) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith only [hsum_b_abs]) 2
        calc (∑ i : Fin m, |b i|) ^ 2 * (η / rmin ^ 2)
            ≤ ((m : ℝ) * Bc + 1) ^ 2 * (η / rmin ^ 2) := mul_le_mul_of_nonneg_right hsq_le (by positivity)
          _ = Ccross * η := by dsimp only [Ccross, rmin]; ring
          _ = gap / 2 := by dsimp only [η]; field_simp [hCcross_pos.ne']
          _ ≤ gap := by linarith only [hgap_pos]
      dsimp only [gap] at hsum_b_tight hcross_b; linarith only [hsum_b_tight, hcross_b, h1mε_sq]
    exact ⟨hPartA, hPartB⟩
  -- Conclude `vol(originOverlapSet m d) ≥ vol(Sgood) ≥ (1/2) vol(Sprod)`!
  have hvol_le : volume Sgood ≤ volume (originOverlapSet m d) := by
    rw [← hT_mp.measure_preimage (measurableSet_originOverlapSet m d).nullMeasurableSet]
    exact measure_mono hT_sub
  have hov_fin : volume (originOverlapSet m d) < ⊤ := by
    have hsub : originOverlapSet m d ⊆ Set.univ.pi fun _ : Fin m => euclidBall d 1 :=
      fun y hy j _ => hy.1 j
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    change (Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (Set.univ.pi fun _ => euclidBall d 1) < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => euclidBall_measure_lt_top d zero_le_one
  have hreal := ENNReal.toReal_mono hov_fin.ne hvol_le
  rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), ← hSprod_vol]
  exact hSgood_vol.trans hreal

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
