import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.RateDist
import Lean

/-!
# Third-order lossy compression of the binary symmetric Markov source

`Mstar p n D ε` is the least size of a codebook in `{0,1}^n` whose probability of exceeding Hamming
distortion `D` is at most `ε`, for `n` consecutive symbols of the stationary binary symmetric Markov
source with flip probability `p`. Logarithms are natural.

* `sphere_identity`: the reconstruction law of Hamming spheres;
* `third_order_expansion`: `|ln M* - L_n(D)| ≤ K` uniformly for `D ∈ [d₀, D_c]`, `ε ∈ [ε₀, 1-ε₀]`,
  with `L_n(D) = n (h(p) - h(D)) + √(nV) Q⁻¹(ε) + ½ ln n`;
* `converse`: the lower bound on every compact subset of `(0, 1/2)`;
* `achievability`: the upper bound up to `D_c + δ₀`, with penalty `C₇ n (D-D_c)₊²`;
* `excess_over_slb`: `R(D) = h(p) - h(D)` on `[0, D_c]` and `≤ h(p) - h(D) + C (D-D_c)²` just above;
* `window_expansion`: the expansion centred at `n R(D)` up to `D_c + A n^{-1/2}`;
* `dispersion`: the Gaussian second-order limit.
-/

open scoped BigOperators Real Topology
open Finset Filter InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- **Lemma 1(a), sphere identity:** the reconstruction law of a Hamming sphere about `x` is the
posterior probability of `K = j` times `P_n(x)`, divided by the weight of the sphere. -/
theorem sphere_identity {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd0 : 0 < d) (hd : d < 1 / 2)
    {n : ℕ} (j : ℕ) (x : Word n) :
    ∑ y : Word n, (if hammingDist x y = j then Qlaw p d y else 0) =
      postK p d n j x * bsmsPmf p n x / wt d n j := by
  have hP : 0 < bsmsPmf p n x := bsmsPmf_pos hp0 (by linarith) x
  have hw := wt_pos hd0 (by linarith : d < 1) n j
  rw [postK, div_mul_cancel₀ _ hP.ne', eq_div_iff hw.ne', sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : hammingDist x y = j
  · rw [if_pos hy, if_pos hy, sum_h_jointW, hy]
  · rw [if_neg hy, if_neg hy, zero_mul]

/-- **Theorem 1 (third-order expansion).** -/
theorem third_order_expansion {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {ε₀ : ℝ} (hε : 0 < ε₀)
    {d₀ : ℝ} (h0 : 0 < d₀) (h1 : d₀ ≤ criticalDistortion p) :
    ∃ K : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D, d₀ ≤ D → D ≤ criticalDistortion p →
      ∀ ε, ε₀ ≤ ε → ε ≤ 1 - ε₀ → |Real.log (Mstar p n D ε) - Lexp p n D ε| ≤ K := by
  obtain ⟨K₁, n₁, hc⟩ := converse hp0 hp hε h0 (criticalDistortion_lt_half hp0 hp)
  obtain ⟨K₂, hK₂, n₂, ha⟩ := achievability hp0 hp hε h0 h1
  have hδ : 0 ≤ δ₀ p d₀ := le_min (by positivity) (by linarith [Dc_lt hp0 hp])
  refine ⟨max K₁ K₂, max n₁ n₂, fun n hn D hD0 hD1 ε hε1 hε2 => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hc n ((le_max_left _ _).trans hn) D hD0 hD1 ε hε1 hε2
    linarith [le_max_left K₁ K₂]
  · have := ha n ((le_max_right _ _).trans hn) D hD0 (by linarith) ε hε1 hε2
    rw [max_eq_left (by linarith)] at this
    norm_num at this
    linarith [le_max_right K₁ K₂]

/-- **Proposition 1 (excess over the Shannon lower bound)**, with `C_p = 6/(p D_c (1-D_c))` and
`δ_c = min{p D_c/8, (p-D_c)/2}`. -/
theorem excess_over_slb {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    (∀ D, 0 ≤ D → D ≤ criticalDistortion p →
      Rnat p hp0.le (by linarith) D = Real.binEntropy p - Real.binEntropy D) ∧
    ∀ D, criticalDistortion p ≤ D →
      D ≤ criticalDistortion p +
        min (p * criticalDistortion p / 8) ((p - criticalDistortion p) / 2) →
      Real.binEntropy p - Real.binEntropy D ≤ Rnat p hp0.le (by linarith) D ∧
      Rnat p hp0.le (by linarith) D ≤ Real.binEntropy p - Real.binEntropy D +
        6 / (p * criticalDistortion p * (1 - criticalDistortion p)) *
          (D - criticalDistortion p) ^ 2 := by
  have hc := criticalDistortion_pos hp0 hp
  refine ⟨fun D h1 h2 => gray_formula hp0 hp h1 h2, fun D h1 h2 => ⟨?_, ?_⟩⟩
  · have := min_le_right (p * criticalDistortion p / 8) ((p - criticalDistortion p) / 2)
    exact slb_nats _ _ (by linarith) (by linarith)
  · have := Rnat_le hp0 hp hc le_rfl h1 h2
    rwa [max_eq_right (by linarith)] at this

/-- **Corollary 2 (window above the critical distortion).** -/
theorem window_expansion {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {ε₀ : ℝ} (hε : 0 < ε₀)
    {d₀ : ℝ} (h0 : 0 < d₀) (h1 : d₀ ≤ criticalDistortion p) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D, d₀ ≤ D →
      D ≤ criticalDistortion p + A / Real.sqrt n → ∀ ε, ε₀ ≤ ε → ε ≤ 1 - ε₀ →
      |Real.log (Mstar p n D ε) - n * Rnat p hp0.le (by linarith) D -
        Real.sqrt (n * V p) * Qinv ε - Real.log n / 2| ≤ K := by
  have hDp := Dc_lt hp0 hp
  have hδ : 0 < δ₀ p d₀ := lt_min (by positivity) (by linarith)
  have hδ2 : δ₀ p d₀ ≤ (p - criticalDistortion p) / 2 := min_le_right _ _
  have h7 := C₇_pos hp0 h0 (by linarith [criticalDistortion_lt_half hp0 hp] : d₀ < 1)
  obtain ⟨K₁, n₁, hc⟩ := converse hp0 hp hε h0
    (by linarith : criticalDistortion p + δ₀ p d₀ < 1 / 2)
  obtain ⟨K₂, hK₂, n₂, ha⟩ := achievability hp0 hp hε h0 h1
  obtain ⟨n₃, hn3⟩ := exists_nat_ge ((A / δ₀ p d₀) ^ 2)
  refine ⟨|K₁| + K₂ + C₇ p d₀ * A ^ 2, max (max n₁ n₂) (max n₃ 1),
    fun n hn D hD0 hD1 ε hε1 hε2 => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3' : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnpos : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hwin : A / Real.sqrt n ≤ δ₀ p d₀ := by
    have h2 := Real.le_sqrt_of_sq_le (hn3.trans (by exact_mod_cast hn3' : (n₃ : ℝ) ≤ n))
    rw [div_le_iff₀ hδ] at h2
    rw [div_le_iff₀ hsn]; linarith
  have hDu : D ≤ criticalDistortion p + δ₀ p d₀ := by linarith
  have g1 := hc n hn1 D hD0 hDu ε hε1 hε2
  have g2 := ha n hn2 D hD0 hDu ε hε1 hε2
  have hRl := mul_le_mul_of_nonneg_left (slb_nats hp0.le (by linarith : p ≤ 1)
    (by linarith : 0 ≤ D) (by linarith : D ≤ 1 / 2)) hnR.le
  have hRu := mul_le_mul_of_nonneg_left (Rnat_le hp0 hp h0 h1 hD0 hDu) hnR.le
  set m := max 0 (D - criticalDistortion p) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hmA : m ≤ A / Real.sqrt n := max_le (by positivity) (by linarith)
  have hnm : n * m ^ 2 ≤ A ^ 2 := by
    have h3 := pow_le_pow_left₀ hm0 hmA 2
    rw [div_pow, Real.sq_sqrt hnR.le, le_div_iff₀ hnR] at h3
    linarith
  have hCm := mul_le_mul_of_nonneg_left hnm h7.le
  have hCm0 : 0 ≤ C₇ p d₀ * (n * m ^ 2) := by positivity
  have e : n * (Real.binEntropy p - Real.binEntropy D + C₇ p d₀ * m ^ 2) =
    n * (Real.binEntropy p - Real.binEntropy D) + C₇ p d₀ * (n * m ^ 2) := by ring
  rw [e] at hRu
  rw [Lexp] at g1 g2
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [le_abs_self K₁]
  · linarith [abs_nonneg K₁]

/-- **Corollary 1 (dispersion).** For `0 < D ≤ D_c` and `0 < ε < 1`,
`(ln M*(n,D,ε) - n R(D))/√n → √V Q⁻¹(ε)`. -/
theorem dispersion {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {D : ℝ} (hD0 : 0 < D)
    (hD : D ≤ criticalDistortion p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => (Real.log (Mstar p n D ε) - n * Rnat p hp0.le (by linarith) D) /
      Real.sqrt n) atTop (𝓝 (Real.sqrt (V p) * Qinv ε)) := by
  obtain ⟨K, n₀, h⟩ := third_order_expansion hp0 hp (ε₀ := min ε (1 - ε))
    (lt_min hε0 (by linarith)) hD0 hD
  rw [gray_formula hp0 hp hD0.le hD]
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (Real.log n / 2 + |K|) / Real.sqrt n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp hs).add (hs.const_div_atTop |K|)
    rw [add_zero] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp]
    rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlog
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hb := h n ((le_max_left _ _).trans hn) D le_rfl hD ε (min_le_left _ _)
    (by linarith [min_le_right ε (1 - ε)])
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have e : (Real.log (Mstar p n D ε) - n * (Real.binEntropy p - Real.binEntropy D)) /
      Real.sqrt n - Real.sqrt (V p) * Qinv ε =
      ((Real.log (Mstar p n D ε) - Lexp p n D ε) + Real.log n / 2) / Real.sqrt n := by
    rw [Lexp, Real.sqrt_mul hnR.le]; field_simp; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hsn]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ) / 2)]
  linarith [hb.trans (le_abs_self K)]

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-! ### Axiom guard -/

open Lean InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion in
run_cmd do
  for result in [``bsmsPmf_eq, ``info_eq, ``V_pos, ``prod_bsc, ``log_wt', ``one_sub_two_Dc, ``Dc_eq,
      ``Dc_lt, ``Dc_quarter, ``A_nonneg_iff, ``G_rank_one, ``sum_y_jointW, ``sum_h_jointW,
      ``sum_hx, ``sum_y_Qlaw, ``sum_Qlaw, ``Qlaw_nonneg, ``qe_flip, ``qe_mem, ``jointW_factor,
      ``half_prod_T, ``hx_factor, ``G_div_T_ge, ``path_law, ``sphere_identity, ``norm_Psi_le, ``trans_atom_le, ``joint_atom_le,
      ``binom_lower, ``sum_errors_eq_coeff, ``pb_lower, ``Q_Qinv, ``Qinv_unique, ``sum_trans,
      ``tail_berryEsseen, ``score_quantiles, ``centre_shift, ``random_coding, ``Mstar_spec,
      ``Mstar_le, ``ball_mass, ``converse, ``bad_mass, ``good_atom, ``posterior_shell,
      ``code_exists, ``achievability, ``code_rate, ``slb_nats, ``Rnat_le, ``gray_formula,
      ``third_order_expansion, ``excess_over_slb, ``window_expansion, ``dispersion] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
