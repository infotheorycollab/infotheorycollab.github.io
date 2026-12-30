import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoAndStrongSecrecy
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.TruncatedPoisson
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianHelper

/-!
# Section III: Reverse-Degraded Local Expansion (Theorem 1), Noiseless-Sum Deficit (Theorem 2), and Cubic Deficit (Theorem 3(2) eq. (8))

First-principles Lean 4 proofs of:
* **Theorem 1 (`theorem1_converse`, `theorem1_achievability`, `theorem1_rev_deg`)**:
  Exact quadratic and cubic expansion
  `C_s(d) = (V / 2) (d² / D + 2 w τ² d³ / D²) + O(d⁴ ln(1 / |d|))`
  as `d → 0` under both weak and strong secrecy for `τ ∈ (0, 1)`.
* **Theorem 2 (`theorem2_part1`, `theorem2_part2_asymp`, `theorem2_part2_ratio`,
  `theorem2_part3`)**:
  Noiseless-sum eavesdropper (`τ = 0`): `C_0(d) ≤ C(V d²)` for all `d ∈ ℝ`,
  `C_0(d) = C(V d²) + O(d⁴ ln(1 / |d|))`, `lim_{d → 0} C_0(d) / C_s(d) = D`,
  and discrete-sum rate bound `R ≤ C_0(d) ≤ C(V d²)`.
* **Theorem 3(2) Cubic Deficit (`theorem3_part2_deficit`)**:
  `C_s(-u) - C_G(-u) = V (1 - w) (1 + τ²) / (4 D²) * u³ + O(u⁴ ln(1 / u))` as `u ↓ 0`.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### Theorem 1 Converse -/

/-- Exact variance identity at `k = 1 + w d`:
`(1 - k)² P + (1 + d - k)² Q = V d²`. -/
lemma sato_num_at_opt_k {P Q d : ℝ} (hS : P + Q ≠ 0) :
    let w := w_param P Q
    let k := 1 + w * d
    (1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q = V_param P Q * d ^ 2 := by
  intro w k
  dsimp [k, w, w_param, V_param]
  field_simp [hS]
  ring

set_option maxHeartbeats 400000 in
/-- **Theorem 1 Converse**: For `P, Q > 0` and `τ ∈ [0, 1)`, there exist `δ₀ > 0` and `K_c ≥ 0`
such that for all `|d| ≤ δ₀`,
`C_s_weak(d) ≤ (V / 2) (d² / D + 2 w τ² d³ / D²) + K_c d⁴`. -/
theorem theorem1_converse_of_sato {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (rate : ℝ → ℝ)
    (hSato : ∀ d k : ℝ, |k| * τ < 1 →
      rate d ≤ C (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2))) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    ∃ (δ₀ K_c : ℝ), 0 < δ₀ ∧ 0 ≤ K_c ∧ ∀ d : ℝ, |d| ≤ δ₀ →
      rate d ≤
        (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) + K_c * d ^ 4 := by
  intro V w D
  have hS : 0 < P + Q := by linarith
  have hV : 0 < V := V_pos hP hQ
  have hw0 : 0 < w := w_pos hP hQ
  have hw1 : w < 1 := w_lt_one hP hQ
  have hD : 0 < D := D_pos hτ0 hτ1
  -- Choose δ₀ small enough that |1 + w d| τ < 1 and D_k := 1 - (1 + w d)² τ² ≥ D / 2
  set δ₀ : ℝ := min (D / (8 * (w + 1))) ((1 - τ) / (2 * (w + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  set K_c : ℝ := V * (2 * w ^ 2 * τ ^ 2 / D ^ 2 + 8 * w ^ 2 * τ ^ 4 / D ^ 3 +
    4 * w ^ 3 * τ ^ 4 / D ^ 3)
  refine ⟨δ₀, K_c, hδ₀, by positivity, ?_⟩
  intro d hd
  have hd_D : |d| ≤ D / (8 * (w + 1)) := hd.trans (min_le_left _ _)
  have hd_tau : |d| ≤ (1 - τ) / (2 * (w + 1)) := hd.trans (min_le_right _ _)
  have hd_le1 : |d| ≤ 1 := by
    have hD1 : D ≤ 1 := by dsimp [D, D_param]; nlinarith
    have h1 : D / (8 * (w + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set k := 1 + w * d
  have hkt : |k| * τ < 1 := by
    have hk_le : |k| ≤ 1 + w * |d| := by
      calc |1 + w * d| ≤ |1| + |w * d| := abs_add_le _ _
        _ = 1 + w * |d| := by rw [abs_one, abs_mul, abs_of_pos hw0]
    have hwd : w * |d| ≤ (1 - τ) / 2 := by
      have h1 : w * |d| ≤ w * ((1 - τ) / (2 * (w + 1))) :=
        mul_le_mul_of_nonneg_left hd_tau hw0.le
      have h2 : w / (w + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h3 : w * ((1 - τ) / (2 * (w + 1))) = (w / (w + 1)) * ((1 - τ) / 2) := by
        field_simp [(by linarith : w + 1 ≠ 0)]
      nlinarith
    nlinarith
  have hsato := hSato d k hkt
  rw [sato_num_at_opt_k hS.ne'] at hsato
  -- Lower bound 1 - k² τ² ≥ D / 2
  set Dk := 1 - k ^ 2 * τ ^ 2
  have hDk_eq : Dk = D - (2 * w * τ ^ 2 * d + w ^ 2 * τ ^ 2 * d ^ 2) := by
    dsimp [Dk, k, D, D_param]; ring
  have hpert : |2 * w * τ ^ 2 * d + w ^ 2 * τ ^ 2 * d ^ 2| ≤ D / 2 := by
    have h1 : |2 * w * τ ^ 2 * d| ≤ D / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * w * τ ^ 2)]
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
      have hw_le : w / (w + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hmul : 2 * w * (D / (8 * (w + 1))) = (w / (w + 1)) * (D / 4) := by
        field_simp [(by linarith : w + 1 ≠ 0)]; ring
      have hstep1 : 2 * w * τ ^ 2 * |d| ≤ 2 * w * |d| := by
        have : 0 ≤ 2 * w * |d| := by positivity
        nlinarith
      have hstep2 : 2 * w * |d| ≤ 2 * w * (D / (8 * (w + 1))) :=
        mul_le_mul_of_nonneg_left hd_D (by positivity)
      nlinarith
    have h2 : |w ^ 2 * τ ^ 2 * d ^ 2| ≤ D / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have hd2 : d ^ 2 ≤ |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
      have hw2 : w ^ 2 ≤ w := by nlinarith
      have hw_le : w / (w + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hmul : w * (D / (8 * (w + 1))) = (w / (w + 1)) * (D / 8) := by
        field_simp [(by linarith : w + 1 ≠ 0)]
      have hstep1 : w ^ 2 * τ ^ 2 * d ^ 2 ≤ w * |d| := by
        have hwτ : w ^ 2 * τ ^ 2 ≤ w := by nlinarith [sq_nonneg w]
        exact mul_le_mul hwτ hd2 (sq_nonneg d) hw0.le
      have hstep2 : w * |d| ≤ w * (D / (8 * (w + 1))) :=
        mul_le_mul_of_nonneg_left hd_D hw0.le
      nlinarith
    calc |2 * w * τ ^ 2 * d + w ^ 2 * τ ^ 2 * d ^ 2|
        ≤ |2 * w * τ ^ 2 * d| + |w ^ 2 * τ ^ 2 * d ^ 2| := abs_add_le _ _
      _ ≤ D / 4 + D / 4 := by linarith
      _ = D / 2 := by ring
  have hDk_ge : D / 2 ≤ Dk := by linarith [(abs_le.mp hpert).2]
  have hDk_pos : 0 < Dk := by linarith
  -- Use C(x) ≤ x / 2 and exact identity for 1 / Dk - (1 / D + 2 w τ² d / D²)
  have hCle : C (V * d ^ 2 / Dk) ≤ (V * d ^ 2 / Dk) / 2 := by
    have hnn : 0 ≤ V * d ^ 2 / Dk := by positivity
    exact C_le_half_mul (by linarith only [hnn])
  have hinv_diff : 1 / Dk - (1 / D + 2 * w * τ ^ 2 * d / D ^ 2) =
      d ^ 2 * (w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4 * d) / (D ^ 2 * Dk) := by
    field_simp [hD.ne', hDk_pos.ne']
    rw [hDk_eq]
    ring
  have hinv_le : 1 / Dk - (1 / D + 2 * w * τ ^ 2 * d / D ^ 2) ≤
      (2 * w ^ 2 * τ ^ 2 / D ^ 2 + 8 * w ^ 2 * τ ^ 4 / D ^ 3 + 4 * w ^ 3 * τ ^ 4 / D ^ 3) * d ^ 2 := by
    rw [hinv_diff]
    have hnum_le : w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4 * d ≤
        w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4 := by
      have hd1 : d ≤ 1 := (abs_le.mp hd_le1).2
      have hmul1 : 2 * w ^ 3 * τ ^ 4 * d ≤ 2 * w ^ 3 * τ ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
      linarith only [hmul1]
    have hden_ge : D ^ 3 / 2 ≤ D ^ 2 * Dk := by nlinarith [sq_nonneg D]
    have hnum_nn : 0 ≤ w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4 := by positivity
    calc d ^ 2 * (w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4 * d) / (D ^ 2 * Dk)
        ≤ d ^ 2 * (w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4) / (D ^ 2 * Dk) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnum_le (sq_nonneg d)
      _ ≤ d ^ 2 * (w ^ 2 * τ ^ 2 * D + 4 * w ^ 2 * τ ^ 4 + 2 * w ^ 3 * τ ^ 4) / (D ^ 3 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (2 * w ^ 2 * τ ^ 2 / D ^ 2 + 8 * w ^ 2 * τ ^ 4 / D ^ 3 +
            4 * w ^ 3 * τ ^ 4 / D ^ 3) * d ^ 2 := by
          field_simp [hD.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ V * d ^ 2 / 2)
  have hV_half : (V * d ^ 2 / 2) * (1 / Dk - (1 / D + 2 * w * τ ^ 2 * d / D ^ 2)) =
      (V * d ^ 2 / Dk) / 2 - (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) := by ring
  rw [hV_half] at hmul
  have hKc_eq : (V * d ^ 2 / 2) *
      ((2 * w ^ 2 * τ ^ 2 / D ^ 2 + 8 * w ^ 2 * τ ^ 4 / D ^ 3 +
        4 * w ^ 3 * τ ^ 4 / D ^ 3) * d ^ 2) = (K_c / 2) * d ^ 4 := by
    dsimp [K_c]; ring
  rw [hKc_eq] at hmul
  have hKc_nn : 0 ≤ K_c := by dsimp [K_c]; positivity
  nlinarith [pow_nonneg (sq_nonneg d) 2, show (d ^ 2) ^ 2 = d ^ 4 by ring]

/-- The local upper expansion on the abstract cited-input model. -/
theorem theorem1_converse {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    ∃ (δ₀ K_c : ℝ), 0 < δ₀ ∧ 0 ≤ K_c ∧ ∀ d : ℝ, |d| ≤ δ₀ →
      M.C_s_weak P Q τ d ≤
        (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) + K_c * d ^ 4 :=
  theorem1_converse_of_sato hP hQ hτ0 hτ1 (M.C_s_weak P Q τ)
    (fun d k hkt => lemma1_sato_ktau hSato hP hQ hτ0 hkt (d := d) (k := k))

/-! ### Theorem 1 Achievability (for all `τ ∈ [0, 1)`) -/

/-- Exact mismatch algebraic identity: for `r = 1 + c d`, `t_Y = (1 + d) r - 1`, `t_E = τ d / D`,
`t_Y² - t_E² = d² / D + 2 c d³ / D + c² d⁴`. -/
lemma mismatch_tY_sq_sub_tE_sq {τ d : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let D := D_param τ
    let c := c_param τ
    let r := 1 + c * d
    let t_Y := (1 + d) * r - 1
    let t_E := τ * d / D
    t_Y ^ 2 - t_E ^ 2 = d ^ 2 / D + 2 * c * d ^ 3 / D + c ^ 2 * d ^ 4 := by
  intro D c r t_Y t_E
  have hD : D ≠ 0 := (D_pos hτ0 hτ1).ne'
  dsimp [t_Y, t_E, r, c, c_param, D, D_param] at hD ⊢
  field_simp [hD]
  ring

/-- Exact variance identity: `discVar m (truncPoisPMF m u) = truncPoisVar m u`. -/
lemma discVar_truncPoisPMF (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    discVar m (truncPoisPMF m u) = truncPoisVar m u := by
  unfold discVar discMean truncPoisVar truncPoisFall2 truncPoisMean
  set μ := ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncPoisPMF m u k
  have hsum1 := truncPoisPMF_sum_one m hu
  have hexp : ∀ k ∈ Finset.range (m + 1),
      ((k : ℝ) - μ) ^ 2 * truncPoisPMF m u k =
      (k : ℝ) * ((k : ℝ) - 1) * truncPoisPMF m u k +
      (1 - 2 * μ) * ((k : ℝ) * truncPoisPMF m u k) +
      μ ^ 2 * truncPoisPMF m u k := by
    intro k _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
  change (∑ k ∈ Finset.range (m + 1), (k : ℝ) * ((k : ℝ) - 1) * truncPoisPMF m u k) +
    (1 - 2 * μ) * μ + μ ^ 2 * 1 =
    (∑ k ∈ Finset.range (m + 1), (k : ℝ) * ((k : ℝ) - 1) * truncPoisPMF m u k) + μ - μ ^ 2
  ring

/-- Step D (marginal sum PMF on `s ≤ m`): by `pois_convolution_eq`,
`Pr(A + B = s) = poisWeight (λ + μ) s / (Z_λ Z_μ)`. -/
lemma truncPois_sumPMF_eq {m s : ℕ} (hs : s ≤ m) {lam mu : ℝ} :
    sumPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s =
      poisWeight (lam + mu) s / (truncPoisZ m lam * truncPoisZ m mu) := by
  unfold sumPMF truncPoisPMF
  have hsub : ∀ b ∈ Finset.range (m + 1),
      (if b ≤ s ∧ s - b ≤ m then
        poisWeight lam (s - b) / truncPoisZ m lam * (poisWeight mu b / truncPoisZ m mu) else 0) =
      (if b ≤ s then poisWeight lam (s - b) * poisWeight mu b else 0) /
        (truncPoisZ m lam * truncPoisZ m mu) := by
    intro b _
    have hsb : s - b ≤ m := Nat.le_trans (Nat.sub_le s b) hs
    simp only [hsb, and_true]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_div]
  congr 1
  have hfilt : (Finset.range (m + 1)).filter (fun b => b ≤ s) = Finset.range (s + 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hfilt, pois_convolution_eq]

/-- Step D (exact binomial conditional PMF on `s ≤ m`): by `truncPois_cond_binomial`,
`Pr(B = b | A + B = s) = C(s, b) p^b (1 - p)^{s - b}` for `b ≤ s ≤ m`. -/
lemma truncPois_condPMF_eq {m s b : ℕ} (hs : s ≤ m) (hbs : b ≤ s)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    let p := mu / (lam + mu)
    condPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s b =
      (Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b) := by
  intro p
  unfold condPMF
  have hsb : s - b ≤ m := Nat.le_trans (Nat.sub_le s b) hs
  simp only [hbs, hsb, and_self, ↓reduceIte]
  rw [truncPois_sumPMF_eq hs]
  unfold truncPoisPMF
  have hZ1 : truncPoisZ m lam ≠ 0 := (truncPoisZ_pos m hlam.le).ne'
  have hZ2 : truncPoisZ m mu ≠ 0 := (truncPoisZ_pos m hmu.le).ne'
  have hpw : poisWeight (lam + mu) s ≠ 0 := (poisWeight_pos (by linarith) s).ne'
  have hrew : poisWeight lam (s - b) / truncPoisZ m lam * (poisWeight mu b / truncPoisZ m mu) /
      (poisWeight (lam + mu) s / (truncPoisZ m lam * truncPoisZ m mu)) =
      poisWeight lam (s - b) * poisWeight mu b / poisWeight (lam + mu) s := by
    field_simp [hZ1, hZ2, hpw]
  rw [hrew]
  exact truncPois_cond_binomial hlam hmu s b hbs

/-- Step D (exact conditional mean on `s ≤ m`): `E[B | A + B = s] = s * p`. -/
lemma truncPois_condMean_eq {m s : ℕ} (hs : s ≤ m) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    condMean m (truncPoisPMF m lam) (truncPoisPMF m mu) s = (s : ℝ) * (mu / (lam + mu)) := by
  unfold condMean
  have hzero : ∀ b ∈ Finset.range (m + 1), ¬ b ≤ s →
      (b : ℝ) * condPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s b = 0 := by
    intro b _ hb
    unfold condPMF; simp [hb]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs))
    (fun b hb hnot => hzero b hb (by simp only [Finset.mem_range] at hnot; omega))]
  have hterm : ∀ b ∈ Finset.range (s + 1),
      (b : ℝ) * condPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s b =
      (b : ℝ) * ((Nat.choose s b : ℝ) * (mu / (lam + mu)) ^ b * (1 - mu / (lam + mu)) ^ (s - b)) := by
    intro b hb
    rw [truncPois_condPMF_eq hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hlam hmu]
  rw [Finset.sum_congr rfl hterm]
  exact binomial_cond_mean s (mu / (lam + mu))

/-- Step D (exact conditional variance on `s ≤ m`): by `binomial_cond_var`,
`Var(B | A + B = s) = s p (1 - p)`. -/
lemma truncPois_condVar_eq {m s : ℕ} (hs : s ≤ m) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    let p := mu / (lam + mu)
    condVar m (truncPoisPMF m lam) (truncPoisPMF m mu) s = (s : ℝ) * p * (1 - p) := by
  intro p
  unfold condVar
  rw [truncPois_condMean_eq hs hlam hmu]
  have hzero : ∀ b ∈ Finset.range (m + 1), ¬ b ≤ s →
      ((b : ℝ) - (s : ℝ) * p) ^ 2 * condPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s b = 0 := by
    intro b _ hb
    unfold condPMF; simp [hb]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs))
    (fun b hb hnot => hzero b hb (by simp only [Finset.mem_range] at hnot; omega))]
  have hterm : ∀ b ∈ Finset.range (s + 1),
      ((b : ℝ) - (s : ℝ) * p) ^ 2 * condPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s b =
      ((b : ℝ) - (s : ℝ) * p) ^ 2 * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) := by
    intro b hb
    rw [truncPois_condPMF_eq hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hlam hmu]
  rw [Finset.sum_congr rfl hterm]
  exact binomial_cond_var s p

/-- Step D (expected conditional variance lower bound):
dropping `s > m` and invoking `truncPois_sumPMF_eq` and `truncPois_condVar_eq`. -/
lemma truncPois_expected_condVar_ge {m : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    let ν := lam + mu
    let p := mu / ν
    ∑ s ∈ Finset.range (m + 1),
      (poisWeight ν s / (truncPoisZ m lam * truncPoisZ m mu)) * ((s : ℝ) * p * (1 - p)) ≤
    ∑ s ∈ Finset.range (2 * m + 1),
      sumPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s *
        condVar m (truncPoisPMF m lam) (truncPoisPMF m mu) s := by
  intro ν p
  have hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ truncPoisPMF m lam k :=
    fun k _ => truncPoisPMF_nonneg m hlam.le k
  have hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ truncPoisPMF m mu k :=
    fun k _ => truncPoisPMF_nonneg m hmu.le k
  have hsub : Finset.range (m + 1) ⊆ Finset.range (2 * m + 1) :=
    Finset.range_mono (by omega)
  have hdrop : ∑ s ∈ Finset.range (m + 1),
        sumPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s *
          condVar m (truncPoisPMF m lam) (truncPoisPMF m mu) s ≤
      ∑ s ∈ Finset.range (2 * m + 1),
        sumPMF m (truncPoisPMF m lam) (truncPoisPMF m mu) s *
          condVar m (truncPoisPMF m lam) (truncPoisPMF m mu) s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
      mul_nonneg (sumPMF_nonneg hpA hpB s) (condVar_nonneg hpA hpB s)
  refine le_trans ?_ hdrop
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s hs
  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [truncPois_sumPMF_eq hsm, truncPois_condVar_eq hsm hlam hmu]

/-- Step C (expected `χ²` remainder bound): wires `gauss_chisq_integral`, `chisq_exp_bound`,
conditional 4th-moment Jensen, and `truncPois_fourth_moment_le` directly into
`E_K[χ²(P_{t_Y U + N | K} || N(0, 1))] ≤ t_Y⁴ * (16 * L⁴ * (15 * μ))`. -/
lemma truncPois_expected_chisq_le {m : ℕ} {lam mu L t_Y : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hL : 0 < L)
    (htLm : |t_Y| * L * (m : ℝ) ≤ 1) :
    let pA := truncPoisPMF m lam
    let pB := truncPoisPMF m mu
    ∑ s ∈ Finset.range (2 * m + 1), sumPMF m pA pB s *
      gaussMixtureChiSq (Finset.range (m + 1)) (condPMF m pA pB s)
        (fun b => L * ((b : ℝ) - condMean m pA pB s)) t_Y ≤
    t_Y ^ 4 * (16 * L ^ 4 * (15 * mu)) := by
  intro pA pB
  have hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k := fun k _ => truncPoisPMF_nonneg m hlam.le k
  have hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k := fun k _ => truncPoisPMF_nonneg m hmu0.le k
  have hsumA : ∑ k ∈ Finset.range (m + 1), pA k = 1 := truncPoisPMF_sum_one m hlam.le
  -- Bound each s-term by t_Y^4 * 16 * L^4 * ∑ b, (sumPMF s * condPMF s b) * b^4
  have hstep1 : ∀ s ∈ Finset.range (2 * m + 1),
      sumPMF m pA pB s *
        gaussMixtureChiSq (Finset.range (m + 1)) (condPMF m pA pB s)
          (fun b => L * ((b : ℝ) - condMean m pA pB s)) t_Y ≤
      t_Y ^ 4 * (16 * L ^ 4) *
        ∑ b ∈ Finset.range (m + 1), (sumPMF m pA pB s * condPMF m pA pB s b) * (b : ℝ) ^ 4 := by
    intro s _
    by_cases hs : sumPMF m pA pB s = 0
    · rw [hs, zero_mul]
      simp only [zero_mul, Finset.sum_const_zero, mul_zero, le_refl]
    · set w := condPMF m pA pB s
      set μs := condMean m pA pB s
      set u : ℕ → ℝ := fun b => L * ((b : ℝ) - μs)
      have hw : ∀ b ∈ Finset.range (m + 1), 0 ≤ w b := fun b hb => condPMF_nonneg_of_mem hpA hpB hb
      have hw1 : ∑ b ∈ Finset.range (m + 1), w b = 1 := condPMF_sum_one hs
      have hmean : ∑ b ∈ Finset.range (m + 1), w b * u b = 0 := by
        have hrew : ∀ b ∈ Finset.range (m + 1),
            w b * u b = L * ((b : ℝ) * w b) - (L * μs) * w b := by intro b _; dsimp [u]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hw1]
        change L * μs - (L * μs) * 1 = 0; ring
      have hμs_lo : 0 ≤ μs :=
        Finset.sum_nonneg fun b hb => mul_nonneg (Nat.cast_nonneg b) (hw b hb)
      have hμs_hi : μs ≤ (m : ℝ) := by
        have h1 : μs ≤ ∑ b ∈ Finset.range (m + 1), (m : ℝ) * w b :=
          Finset.sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (hw b hb)
        rw [← Finset.mul_sum, hw1, mul_one] at h1
        exact h1
      have hbdd : ∀ b ∈ Finset.range (m + 1), |t_Y * u b| ≤ 1 := by
        intro b hb
        have hbm : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hdiff : |(b : ℝ) - μs| ≤ (m : ℝ) := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]
        dsimp [u]
        rw [show t_Y * (L * ((b : ℝ) - μs)) = (t_Y * L) * ((b : ℝ) - μs) by ring,
          abs_mul, abs_mul, abs_of_pos hL]
        calc |t_Y| * L * |(b : ℝ) - μs|
            ≤ |t_Y| * L * (m : ℝ) := mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ ≤ 1 := htLm
      -- Rewrite gaussMixtureChiSq using gauss_chisq_integral and apply chisq_exp_bound
      have hchi_eq : gaussMixtureChiSq (Finset.range (m + 1)) w u t_Y =
          (∑ b ∈ Finset.range (m + 1), ∑ b' ∈ Finset.range (m + 1),
            w b * w b' * Real.exp (t_Y ^ 2 * u b * u b')) - 1 := by
        unfold gaussMixtureChiSq
        simp_rw [gauss_chisq_integral]
      have hchi_le := chisq_exp_bound (Finset.range (m + 1)) w u t_Y hw hw1 hmean hbdd
      rw [← hchi_eq] at hchi_le
      -- Bound ∑ w b * (b - μs)^4 ≤ 16 * ∑ w b * b^4 via (x - y)^4 ≤ 8 x^4 + 8 y^4 and Cauchy-Schwarz
      have hcs1 : μs ^ 2 ≤ ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 2 := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
          (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * (b : ℝ))
        have hlhs : ∑ b ∈ Finset.range (m + 1), Real.sqrt (w b) * (Real.sqrt (w b) * (b : ℝ)) = μs := by
          dsimp [μs, condMean]; apply Finset.sum_congr rfl; intro b hb
          rw [← mul_assoc, Real.mul_self_sqrt (hw b hb), mul_comm]
        have hr1 : ∑ b ∈ Finset.range (m + 1), Real.sqrt (w b) ^ 2 = 1 := by
          rw [← hw1]; apply Finset.sum_congr rfl; intro b hb; exact Real.sq_sqrt (hw b hb)
        have hr2 : ∑ b ∈ Finset.range (m + 1), (Real.sqrt (w b) * (b : ℝ)) ^ 2 =
            ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl; intro b hb; rw [mul_pow, Real.sq_sqrt (hw b hb)]
        rw [hlhs, hr1, hr2, one_mul] at hsq; exact hsq
      have hcs2 : (∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 2) ^ 2 ≤
          ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4 := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
          (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * (b : ℝ) ^ 2)
        have hlhs : ∑ b ∈ Finset.range (m + 1), Real.sqrt (w b) * (Real.sqrt (w b) * (b : ℝ) ^ 2) =
            ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl; intro b hb
          rw [← mul_assoc, Real.mul_self_sqrt (hw b hb)]
        have hr1 : ∑ b ∈ Finset.range (m + 1), Real.sqrt (w b) ^ 2 = 1 := by
          rw [← hw1]; apply Finset.sum_congr rfl; intro b hb; exact Real.sq_sqrt (hw b hb)
        have hr2 : ∑ b ∈ Finset.range (m + 1), (Real.sqrt (w b) * (b : ℝ) ^ 2) ^ 2 =
            ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4 := by
          apply Finset.sum_congr rfl; intro b hb; rw [mul_pow, Real.sq_sqrt (hw b hb)]; ring
        rw [hlhs, hr1, hr2, one_mul] at hsq; exact hsq
      have hμs4 : μs ^ 4 ≤ ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4 := by
        have h1 : (μs ^ 2) ^ 2 ≤ (∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg μs) hcs1 2
        linarith [show (μs ^ 2) ^ 2 = μs ^ 4 by ring]
      have hu4_le : ∑ b ∈ Finset.range (m + 1), w b * (u b) ^ 4 ≤
          16 * L ^ 4 * ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4 := by
        have hpt : ∀ b ∈ Finset.range (m + 1),
            w b * (u b) ^ 4 ≤ L ^ 4 * (8 * (w b * (b : ℝ) ^ 4) + 8 * μs ^ 4 * w b) := by
          intro b hb
          dsimp [u]; rw [mul_pow]
          have h4 : ((b : ℝ) - μs) ^ 4 ≤ 8 * (b : ℝ) ^ 4 + 8 * μs ^ 4 := by
            have h2 : ((b : ℝ) - μs) ^ 2 ≤ 2 * ((b : ℝ) ^ 2 + μs ^ 2) := by
              nlinarith [sq_nonneg ((b : ℝ) + μs)]
            have h2sq : (((b : ℝ) - μs) ^ 2) ^ 2 ≤ (2 * ((b : ℝ) ^ 2 + μs ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h2 2
            nlinarith [sq_nonneg ((b : ℝ) ^ 2 - μs ^ 2)]
          have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hw b hb) (by positivity : 0 ≤ L ^ 4))
          linarith
        have hsum := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1,
          mul_one] at hsum
        nlinarith [show 0 ≤ L ^ 4 by positivity]
      have hcomb : gaussMixtureChiSq (Finset.range (m + 1)) w u t_Y ≤
          t_Y ^ 4 * (16 * L ^ 4) * ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hu4_le (by positivity : 0 ≤ t_Y ^ 4)
        linarith
      have hmul_s := mul_le_mul_of_nonneg_left hcomb (sumPMF_nonneg hpA hpB s)
      refine hmul_s.trans_eq ?_
      rw [show sumPMF m pA pB s * (t_Y ^ 4 * (16 * L ^ 4) * ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4) =
        t_Y ^ 4 * (16 * L ^ 4) * (sumPMF m pA pB s * ∑ b ∈ Finset.range (m + 1), w b * (b : ℝ) ^ 4) by ring,
        Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro b _; ring
  have hsum1 := Finset.sum_le_sum hstep1
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum1
  -- Evaluate inner sum over s: ∑_s (sumPMF s * condPMF s b) = pB b
  have hmarg : ∀ b ∈ Finset.range (m + 1),
      (∑ s ∈ Finset.range (2 * m + 1), (sumPMF m pA pB s * condPMF m pA pB s b) * (b : ℝ) ^ 4) =
      (b : ℝ) ^ 4 * pB b := by
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [← Finset.sum_mul]
    have hrew : ∀ s ∈ Finset.range (2 * m + 1),
        sumPMF m pA pB s * condPMF m pA pB s b =
        if b ≤ s ∧ s - b ≤ m then pA (s - b) * pB b else 0 :=
      fun s _ => sumPMF_mul_condPMF hpA hpB s hb
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    have hbij : ∑ s ∈ (Finset.range (2 * m + 1)).filter (fun s => b ≤ s ∧ s - b ≤ m),
        pA (s - b) * pB b = ∑ a ∈ Finset.range (m + 1), pA a * pB b := by
      apply Finset.sum_bij (fun s _ => s - b)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
      · intro s1 hs1 s2 hs2 heq; simp only [Finset.mem_filter] at hs1 hs2; omega
      · intro a ha
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        refine ⟨a + b, ?_, Nat.add_sub_cancel a b⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro s _; rfl
    rw [hbij, ← Finset.sum_mul, hsumA, one_mul, mul_comm]
  rw [Finset.sum_congr rfl hmarg] at hsum1
  -- Apply truncPois_fourth_moment_le!
  have h4th := truncPois_fourth_moment_le m hmu0.le hmu1
  have hmul4 := mul_le_mul_of_nonneg_left h4th (by positivity : 0 ≤ t_Y ^ 4 * (16 * L ^ 4))
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 1 Achievability** (covering both `τ ∈ (0, 1)` for Theorem 1 and `τ = 0` for Theorem 2(2)):
There exist `δ₀ ∈ (0, 1/2)` and `K_a ≥ 0` such that for all `0 < |d| ≤ δ₀`,
`(V / 2) (d² / D + 2 w τ² d³ / D²) - K_a d⁴ ln(1 / |d|) ≤ C_s_strong(d)`. -/
theorem theorem1_achievability {M : WiretapHelperModel} (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    ∃ (δ₀ K_a : ℝ), 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ 0 ≤ K_a ∧ ∀ d : ℝ, 0 < |d| → |d| ≤ δ₀ →
      (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) -
        K_a * d ^ 4 * Real.log (1 / |d|) ≤ M.C_s_strong P Q τ d := by
  intro V w D
  set c := c_param τ
  have hS : 0 < P + Q := by linarith
  have hV : 0 < V := V_pos hP hQ
  have hw0 : 0 < w := w_pos hP hQ
  have hw1 : w < 1 := w_lt_one hP hQ
  have hD : 0 < D := D_pos hτ0 hτ1
  have hc : 0 ≤ c := c_nonneg hτ0 hτ1
  -- Choose δ₀ small enough so that for 0 < |d| ≤ δ₀:
  -- (1) |d| < 1/4, so ln(1/|d|) ≥ ln 4 > 1, L² = 256 ln(1/|d|) ≥ 256, m = ⌈L²⌉ ≥ 256
  -- (2) r = 1 + c d ∈ [1/2, 3/2]
  -- (3) λ = P / L² < 1/4, μ = Q / (r L)² < 1/4 (so ν = λ + μ < 1/2)
  -- (4) |t_Y| * m ≤ 1/4 and max(t_Y^2, t_E^2) * L^2 * m^2 ≤ 1
  set M_t : ℝ := 1 / D + c
  have hMt_pos : 0 < M_t := by positivity
  set δ_reg : ℝ := min (1 / (8192 * M_t + 1) ^ 2) (1 / (4096 * M_t + 1) ^ 4)
  have hδ_reg_pos : 0 < δ_reg := lt_min (by positivity) (by positivity)
  set δ₀ : ℝ := min (1 / 4) (min (1 / (2 * (c + 1))) (min (Real.exp (-(P + 4 * Q) / 32))
    (min (D / (4 * (1 + c))) δ_reg)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (Real.exp_pos _) (lt_min (by positivity) hδ_reg_pos)))
  have hδ₀_lt : δ₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  -- Explicit constant K_a
  set K_a : ℝ :=
    (V / 2) * (30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) +
    (1 / D + c) ^ 4 * (16 * 15 * 4 * Q * 256) +
    (1 / D + c) ^ 2 * 256 * Real.exp (Real.exp 1 - 1) + 2000
  refine ⟨δ₀, K_a, hδ₀_pos, hδ₀_lt, by positivity, ?_⟩
  intro d hd_pos hd_le
  have hd_quarter : |d| ≤ 1 / 4 := hd_le.trans (min_le_left _ _)
  have hd_c : |d| ≤ 1 / (2 * (c + 1)) :=
    hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_exp : |d| ≤ Real.exp (-(P + 4 * Q) / 32) :=
    hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_D : |d| ≤ D / (4 * (1 + c)) :=
    hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hd_reg : |d| ≤ δ_reg :=
    hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hinv_ge4 : 4 ≤ 1 / |d| := by rw [le_div_iff₀ hd_pos]; linarith
  have hlog_ge1 : 1 ≤ Real.log (1 / |d|) := by
    have h4 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) (h4.trans hinv_ge4)
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (1 / |d|) := by linarith
  set L2 := 256 * Real.log (1 / |d|)
  have hL2_ge : 256 ≤ L2 := by dsimp [L2]; linarith
  have hL2_pos : 0 < L2 := by linarith
  set L := Real.sqrt L2
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hL_sq : L ^ 2 = L2 := Real.sq_sqrt hL2_pos.le
  set m : ℕ := Nat.ceil L2
  have hm_ge_L2 : L2 ≤ (m : ℝ) := Nat.le_ceil L2
  have hm_ge2 : 2 ≤ m := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h2
  set r := 1 + c * d
  have hcd_half : |c * d| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hc]
    have hle : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h1 := mul_le_mul_of_nonneg_left hd_c hc
    have hmul : c * (1 / (2 * (c + 1))) = (c / (c + 1)) * (1 / 2) := by
      field_simp [(by linarith : c + 1 ≠ 0)]
    nlinarith
  have hr_lo : 1 / 2 ≤ r := by linarith [(abs_le.mp hcd_half).1]
  have hr_hi : r ≤ 3 / 2 := by linarith [(abs_le.mp hcd_half).2]
  have hr_pos : 0 < r := by linarith
  set lam := P / L2
  set mu := Q / (r ^ 2 * L2)
  have hL2_large : 8 * (P + 4 * Q) ≤ L2 := by
    have hlog_ge : (P + 4 * Q) / 32 ≤ Real.log (1 / |d|) := by
      have h1 : Real.exp ((P + 4 * Q) / 32) ≤ 1 / |d| := by
        rw [le_div_iff₀ hd_pos]
        have := mul_le_mul_of_nonneg_left hd_exp (Real.exp_pos ((P + 4 * Q) / 32)).le
        rw [← Real.exp_add, show (P + 4 * Q) / 32 + -(P + 4 * Q) / 32 = 0 by ring,
          Real.exp_zero] at this
        linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    dsimp [L2]; linarith only [hlog_ge]
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one hL2_pos]; linarith only [hP, hQ, hL2_large]
  have hmu_lt1 : mu < 1 := by
    dsimp [mu]; rw [div_lt_one (by positivity)]
    have hr2 : 1 / 4 ≤ r ^ 2 := by nlinarith only [hr_lo]
    have hr2L : (1 / 4) * L2 ≤ r ^ 2 * L2 := mul_le_mul_of_nonneg_right hr2 hL2_pos.le
    linarith only [hP, hQ, hL2_large, hr2L]
  -- Step A: strict power slack
  have hslack := truncPois_strict_power_slack hm_ge2 hP hQ hL_pos hr_pos
    (by rwa [hL_sq]) (by rw [mul_pow, hL_sq]; exact hmu_lt1)
  -- Step D: conditional variance lower bound
  set ν := lam + mu
  set p := mu / ν
  have hlam_pos : 0 < lam := by positivity
  have hmu_pos : 0 < mu := by positivity
  have hν_pos : 0 < ν := by linarith
  have hν_lt_half : ν < 1 / 2 := by
    dsimp [ν, lam, mu]
    have h1 : P / L2 ≤ 1 / 8 := by rw [div_le_iff₀ hL2_pos]; linarith only [hP, hQ, hL2_large]
    have h2 : Q / (r ^ 2 * L2) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hr2 : 1 / 4 ≤ r ^ 2 := by nlinarith only [hr_lo]
      have hr2L : (1 / 4) * L2 ≤ r ^ 2 * L2 := mul_le_mul_of_nonneg_right hr2 hL2_pos.le
      linarith only [hP, hQ, hL2_large, hr2L]
    linarith only [h1, h2]
  have hν_le1 : ν ≤ 1 := by linarith
  have hcond_lo := truncPois_cond_var_lower (by omega : 1 ≤ m) hlam_pos hmu_pos
  dsimp only at hcond_lo
  -- Define EU2 := L2 * (∑_{s ≤ m} Pr(K=s) * Var(B | K=s))
  set EU2 : ℝ := L2 * ∑ s ∈ Finset.range (m + 1),
    (poisWeight ν s / (truncPoisZ m lam * truncPoisZ m mu)) * ((s : ℝ) * p * (1 - p))
  have htail_m : Real.exp (-(m : ℝ)) ≤ |d| ^ 256 := by
    have h1 : Real.exp (-(m : ℝ)) ≤ Real.exp (-L2) := Real.exp_le_exp.mpr (by linarith only [hm_ge_L2])
    have h2 : Real.exp (-L2) = |d| ^ 256 := by
      dsimp [L2]
      rw [show -(256 * Real.log (1 / |d|)) = (256 : ℕ) * Real.log |d| by
        rw [Real.log_div one_ne_zero hd_pos.ne', Real.log_one]; push_cast; ring]
      rw [Real.exp_nat_mul, Real.exp_log hd_pos]
    linarith only [h1, h2]
  have hlam_mu_eq : L2 * (lam * mu / ν) = P * Q / (P * r ^ 2 + Q) := by
    dsimp [ν, lam, mu]
    field_simp [hL2_pos.ne', hr_pos.ne', (by positivity : P * r ^ 2 + Q ≠ 0)]
  have hEU2_lo : P * Q / (P * r ^ 2 + Q) - L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256 ≤ EU2 := by
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hν_pos]; linarith only [hlam_pos, hmu_pos]
    have hp1p : p * (1 - p) ≤ 1 := by nlinarith only [hp0, hp1]
    have hνexp : ν * Real.exp (ν * (Real.exp 1 - 1)) ≤ Real.exp (Real.exp 1 - 1) := by
      have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
      have h1 : Real.exp (ν * (Real.exp 1 - 1)) ≤ Real.exp (Real.exp 1 - 1) :=
        Real.exp_le_exp.mpr (by nlinarith only [hν_le1, he1])
      have h2 := mul_le_mul hν_le1 h1 (Real.exp_pos _).le zero_le_one
      linarith only [h2]
    have htail_prod : p * (1 - p) * (ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ))) ≤
        Real.exp (Real.exp 1 - 1) * |d| ^ 256 := by
      have h1 : ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ)) ≤
          Real.exp (Real.exp 1 - 1) * |d| ^ 256 :=
        mul_le_mul hνexp htail_m (Real.exp_pos _).le (Real.exp_pos _).le
      have h2 : 0 ≤ ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ)) := by positivity
      have h3 := mul_le_mul hp1p h1 h2 zero_le_one
      linarith only [h3]
    have hmul := mul_le_mul_of_nonneg_left hcond_lo hL2_pos.le
    have hmul_tail := mul_le_mul_of_nonneg_left htail_prod hL2_pos.le
    change _ ≤ EU2 at hmul
    rw [mul_sub, hlam_mu_eq] at hmul
    linarith only [hmul, hmul_tail, show L2 * (Real.exp (Real.exp 1 - 1) * |d| ^ 256) =
      L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256 by ring]
  clear hcond_lo
  -- Set t_Y, t_E
  set t_Y := (1 + d) * r - 1
  set t_E := τ * d / D
  have hD_ne : 1 - τ ^ 2 ≠ 0 := hD.ne'
  have htY_abs : |t_Y| ≤ (1 / D + c) * |d| := by
    have htY_eq : t_Y = d / D + c * d ^ 2 := by
      dsimp [t_Y, r, c, c_param, D, D_param]; field_simp [hD_ne]; ring
    rw [htY_eq]
    have hd2_le : d ^ 2 ≤ |d| := by rw [← sq_abs]; nlinarith only [hd_quarter, abs_nonneg d]
    calc |d / D + c * d ^ 2| ≤ |d / D| + |c * d ^ 2| := abs_add_le _ _
      _ = |d| / D + c * d ^ 2 := by
          rw [abs_div, abs_of_pos hD, abs_mul, abs_of_nonneg hc, abs_of_nonneg (sq_nonneg d)]
      _ ≤ |d| / D + c * |d| := by
          have := mul_le_mul_of_nonneg_left hd2_le hc
          linarith only [this]
      _ = (1 / D + c) * |d| := by ring
  have htY_le1 : |t_Y| ≤ 1 := by
    have h1 : (1 / D + c) * (D / (4 * (1 + c))) ≤ 1 := by
      have hD1 : D ≤ 1 := by dsimp [D, D_param]; nlinarith only [sq_nonneg τ]
      have hrew : (1 / D + c) * (D / (4 * (1 + c))) = (1 + c * D) / (4 * (1 + c)) := by
        field_simp [hD.ne', (by positivity : (1 + c) ≠ 0)]
      rw [hrew, div_le_one (by positivity)]
      have hcD : c * D ≤ c := by nlinarith only [hc, hD1]
      linarith only [hc, hcD]
    calc |t_Y| ≤ (1 / D + c) * |d| := htY_abs
      _ ≤ (1 / D + c) * (D / (4 * (1 + c))) := mul_le_mul_of_nonneg_left hd_D (by positivity)
      _ ≤ 1 := h1
  -- Regularity conditions for Steps B-C:
  -- |t_Y| * m ≤ 1 / 4 and max(t_Y^2, t_E^2) * L^2 * m^2 ≤ 1
  have hm_le_2L2 : (m : ℝ) ≤ 2 * L2 := by
    have h1 : (m : ℝ) < L2 + 1 := Nat.ceil_lt_add_one hL2_pos.le
    linarith
  have hlog_sqrt : Real.log (1 / |d|) ≤ 2 * Real.sqrt (1 / |d|) := by
    have h1 : Real.log (Real.sqrt (1 / |d|)) ≤ Real.sqrt (1 / |d|) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))).trans (by linarith)
    rw [Real.log_sqrt (by positivity)] at h1
    linarith
  have hlog_qsqrt : Real.log (1 / |d|) ≤ 4 * Real.sqrt (Real.sqrt (1 / |d|)) := by
    have hs_pos : 0 < Real.sqrt (1 / |d|) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.log (Real.sqrt (Real.sqrt (1 / |d|))) ≤ Real.sqrt (Real.sqrt (1 / |d|)) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)).trans (by linarith)
    rw [Real.log_sqrt hs_pos.le, Real.log_sqrt (by positivity)] at h1
    linarith
  have htE_eq : (if τ = 0 then (0 : ℝ) else (r - 1) / τ) = t_E := by
    split_ifs with hτz
    · simp [t_E, hτz]
    · dsimp [r, t_E, c, c_param, D, D_param]
      field_simp [hτz, hD.ne']; ring
  have htE_abs : |t_E| ≤ M_t * |d| := by
    dsimp [t_E, M_t]
    rw [abs_div, abs_mul, abs_of_nonneg hτ0, abs_of_pos hD]
    have h1 : τ / D ≤ 1 / D + c := by
      have : τ / D ≤ 1 / D := div_le_div_of_nonneg_right hτ1.le hD.le
      linarith
    have := mul_le_mul_of_nonneg_right h1 hd_pos.le
    linarith [show τ * |d| / D = (τ / D) * |d| by ring]
  have htYm_le : |t_Y| * (m : ℝ) ≤ 1 / 4 := by
    have hd_sq : |d| ≤ 1 / (8192 * M_t + 1) ^ 2 := hd_reg.trans (min_le_left _ _)
    have hsqrt_d : Real.sqrt |d| ≤ 1 / (8192 * M_t + 1) := by
      have h1 := Real.sqrt_le_sqrt hd_sq
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hprod_d : |d| * Real.sqrt (1 / |d|) = Real.sqrt |d| := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
      have hs : 0 < Real.sqrt |d| := Real.sqrt_pos.mpr hd_pos
      rw [div_eq_iff hs.ne', Real.mul_self_sqrt hd_pos.le]
    have h1 : |t_Y| * (m : ℝ) ≤ M_t * |d| * (2 * (256 * (2 * Real.sqrt (1 / |d|)))) := by
      have hm_b : (m : ℝ) ≤ 2 * (256 * (2 * Real.sqrt (1 / |d|))) := by dsimp [L2] at hm_le_2L2; linarith
      exact mul_le_mul htY_abs hm_b (Nat.cast_nonneg m) (by positivity)
    have h2 : M_t * |d| * (2 * (256 * (2 * Real.sqrt (1 / |d|)))) = 1024 * M_t * Real.sqrt |d| := by
      rw [← hprod_d]; ring
    have h3 : 1024 * M_t * Real.sqrt |d| ≤ 1024 * M_t * (1 / (8192 * M_t + 1)) :=
      mul_le_mul_of_nonneg_left hsqrt_d (by positivity)
    have h4 : 1024 * M_t * (1 / (8192 * M_t + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hmax_le : max (t_Y ^ 2) (t_E ^ 2) * L ^ 2 * (m : ℝ) ^ 2 ≤ 1 := by
    have hd_q : |d| ≤ 1 / (4096 * M_t + 1) ^ 4 := hd_reg.trans (min_le_right _ _)
    have hmax_t2 : max (t_Y ^ 2) (t_E ^ 2) ≤ M_t ^ 2 * |d| ^ 2 := by
      apply max_le
      · have := pow_le_pow_left₀ (abs_nonneg t_Y) htY_abs 2
        rwa [mul_pow, sq_abs] at this
      · have := pow_le_pow_left₀ (abs_nonneg t_E) htE_abs 2
        rwa [mul_pow, sq_abs] at this
    -- L² * m² ≤ 4 * L2^3 ≤ 4 * 256^3 * (4 * (1/|d|)^(1/4))^3 = 4^4 * 256^3 * (1/|d|)^(3/4)
    set qrt := Real.sqrt (Real.sqrt (1 / |d|))
    have hqrt_pos : 0 < qrt := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hqrt4 : qrt ^ 4 = 1 / |d| := by
      dsimp [qrt]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hL2m2 : L ^ 2 * (m : ℝ) ^ 2 ≤ 4 * (1024 * qrt) ^ 3 := by
      rw [hL_sq]
      have hm2_le : (m : ℝ) ^ 2 ≤ (2 * L2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2L2 2
      have hL2_le : L2 ≤ 1024 * qrt := by dsimp [L2]; linarith
      have hL2_3 : L2 ^ 3 ≤ (1024 * qrt) ^ 3 := pow_le_pow_left₀ hL2_pos.le hL2_le 3
      calc L2 * (m : ℝ) ^ 2 ≤ L2 * (2 * L2) ^ 2 := mul_le_mul_of_nonneg_left hm2_le hL2_pos.le
        _ = 4 * L2 ^ 3 := by ring
        _ ≤ 4 * (1024 * qrt) ^ 3 := by linarith
    have hprod : |d| ^ 2 * qrt ^ 3 = |d| * (|d| * qrt ^ 3) := by ring
    have hdq3 : |d| * qrt ^ 3 = qrt⁻¹ := by
      have h1 : |d| * qrt ^ 4 = 1 := by rw [hqrt4]; field_simp [hd_pos.ne']
      rw [show qrt ^ 4 = qrt ^ 3 * qrt by ring, ← mul_assoc] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hqrt_inv : qrt⁻¹ ≤ 1 := by
      have h1 : 1 ≤ qrt := by
        have h1d : 1 ≤ 1 / |d| := by linarith only [hinv_ge4]
        have hs1 : 1 ≤ Real.sqrt (1 / |d|) := by
          have := Real.sqrt_le_sqrt h1d; rwa [Real.sqrt_one] at this
        have := Real.sqrt_le_sqrt hs1; rwa [Real.sqrt_one] at this
      exact inv_le_one_of_one_le₀ h1
    have hstep1 : max (t_Y ^ 2) (t_E ^ 2) * L ^ 2 * (m : ℝ) ^ 2 ≤
        (M_t ^ 2 * |d| ^ 2) * (4 * (1024 * qrt) ^ 3) := by
      rw [mul_assoc]
      exact mul_le_mul hmax_t2 hL2m2 (by positivity) (by positivity)
    have hstep2 : (M_t ^ 2 * |d| ^ 2) * (4 * (1024 * qrt) ^ 3) =
        4 * 1024 ^ 3 * M_t ^ 2 * |d| * qrt⁻¹ := by
      rw [mul_pow, ← hdq3]; ring
    have hstep3 : 4 * 1024 ^ 3 * M_t ^ 2 * |d| * qrt⁻¹ ≤ 1 := by
      have hMt_ge1 : 1 ≤ M_t := by
        dsimp [M_t]
        have hD1 : D ≤ 1 := by dsimp [D, D_param]; nlinarith only [sq_nonneg τ]
        have h1D : 1 ≤ 1 / D := by rw [one_le_div hD]; exact hD1
        linarith only [h1D, hc]
      have h4096 : 4 * 1024 ^ 3 * M_t ^ 2 ≤ (4096 * M_t + 1) ^ 4 := by
        have h1 : (4 * 1024 ^ 3 : ℝ) ≤ 4096 ^ 4 := by norm_num
        have hMt_sq : 1 ≤ M_t ^ 2 := by nlinarith only [hMt_ge1]
        have h2 : M_t ^ 2 ≤ M_t ^ 4 := by
          rw [show M_t ^ 4 = M_t ^ 2 * M_t ^ 2 by ring]
          exact le_mul_of_one_le_right (sq_nonneg M_t) hMt_sq
        have h3 : (4096 * M_t) ^ 4 ≤ (4096 * M_t + 1) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hMt_pos]) 4
        rw [mul_pow] at h3
        have h4 := mul_le_mul h1 h2 (sq_nonneg M_t) (by positivity)
        linarith only [h3, h4]
      have hq1 : 4 * 1024 ^ 3 * M_t ^ 2 * |d| * qrt⁻¹ ≤ 4 * 1024 ^ 3 * M_t ^ 2 * |d| :=
        mul_le_of_le_one_right (by positivity) hqrt_inv
      have hq2 : 4 * 1024 ^ 3 * M_t ^ 2 * |d| ≤ (4096 * M_t + 1) ^ 4 * |d| :=
        mul_le_mul_of_nonneg_right h4096 hd_pos.le
      have hq3 : (4096 * M_t + 1) ^ 4 * |d| ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hd_q (by positivity : 0 ≤ (4096 * M_t + 1) ^ 4)
        rwa [mul_one_div_cancel (by positivity : (4096 * M_t + 1) ^ 4 ≠ 0)] at this
      linarith only [hq1, hq2, hq3]
    linarith only [hstep1, hstep2, hstep3]
  have hpe_eq : 2 * Real.exp (-L ^ 2 / 32) = 2 * |d| ^ 8 := by
    rw [hL_sq]
    have hexp : -L2 / 32 = (8 : ℕ) * Real.log |d| := by
      dsimp [L2]
      rw [Real.log_div one_ne_zero hd_pos.ne', Real.log_one]; push_cast; ring
    rw [hexp, Real.exp_nat_mul, Real.exp_log hd_pos]
  set chi_rem := t_Y ^ 4 * (16 * L2 ^ 2 * (15 * mu))
  set pe := 2 * |d| ^ 8
  set H_fano := binaryEntropy pe + pe * Real.log (2 * (m : ℝ))
  have hach : ((t_Y ^ 2 - t_E ^ 2) / 2) * EU2 - chi_rem - H_fano ≤ M.C_s_strong P Q τ d := by
    set pA := truncPoisPMF m lam
    set pB := truncPoisPMF m mu
    have hpA : ∀ k ∈ Finset.range (m + 1), 0 ≤ pA k := fun k _ => truncPoisPMF_nonneg m hlam_pos.le k
    have hpB : ∀ k ∈ Finset.range (m + 1), 0 ≤ pB k := fun k _ => truncPoisPMF_nonneg m hmu_pos.le k
    have hsumA : ∑ k ∈ Finset.range (m + 1), pA k = 1 := truncPoisPMF_sum_one m hlam_pos.le
    have hsumB : ∑ k ∈ Finset.range (m + 1), pB k = 1 := truncPoisPMF_sum_one m hmu_pos.le
    -- Step B (Gaussian tail Chernoff bound for coarse-sum rounding error):
    have htail_pe : 2 * (∫ x in Set.Ici (L / 4), gaussPdf 1 x) ≤ pe := by
      have hch := gauss_tail_chernoff (a := L / 4) (by positivity)
      have hexp : -(L / 4) ^ 2 / 2 = -L ^ 2 / 32 := by ring
      rw [hexp] at hch
      linarith [hpe_eq]
    have hpe_half : pe ≤ 1 / 2 := by
      dsimp [pe]
      have h1 : |d| ^ 8 ≤ (1 / 4) ^ 8 := pow_le_pow_left₀ hd_pos.le hd_quarter 8
      norm_num at h1; linarith
    -- Textbook finite-lattice coarse-sum bound (chain rule + Fano + KL-χ² identity):
    have hr_noiseless : τ = 0 → r = 1 := by
      intro hτ
      simp [r, c, c_param, hτ]
    obtain ⟨I_AY, I_AE, hLaw, hFano⟩ :=
      hRes.finite_lattice_coarse_sum_bound hP hQ hτ0 (by omega : 1 ≤ m) hL_pos hr_pos
        hr_noiseless hpA hsumA hpB hsumB (d := d) htYm_le
    -- Step A + Lemma 2(1) memoryless strong-secrecy achievability:
    have hEX2 : L ^ 2 * discVar m pA < P := by
      rw [discVar_truncPoisPMF m hlam_pos.le]; dsimp [lam]; rw [← hL_sq]; exact hslack.1
    have hEJ2 : (r * L) ^ 2 * discVar m pB < Q := by
      rw [discVar_truncPoisPMF m hmu_pos.le]; dsimp [mu]; rw [← hL_sq, ← mul_pow]; exact hslack.2
    have hIA_le : I_AY - I_AE ≤ M.C_s_strong P Q τ d := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hR : I_AY - I_AE - ε < max (I_AY - I_AE) 0 :=
        lt_of_lt_of_le (by linarith only [hε]) (le_max_left _ _)
      have hle := lemma2_part1_memoryless hRes hP hQ hτ0 hLaw hEX2 hEJ2 hR
      linarith only [hle]
    -- Step C (expected χ² remainder via gauss_chisq_integral, chisq_exp_bound, truncPois_fourth_moment_le):
    have htLm : |t_Y| * L * (m : ℝ) ≤ 1 := by
      have htY2_le : t_Y ^ 2 * L ^ 2 * (m : ℝ) ^ 2 ≤ 1 := by
        have h1 : t_Y ^ 2 ≤ max (t_Y ^ 2) (t_E ^ 2) := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L ^ 2 * (m : ℝ) ^ 2)
        linarith only [hmax_le, h2, show max (t_Y ^ 2) (t_E ^ 2) * (L ^ 2 * (m : ℝ) ^ 2) =
          max (t_Y ^ 2) (t_E ^ 2) * L ^ 2 * (m : ℝ) ^ 2 by ring,
          show t_Y ^ 2 * (L ^ 2 * (m : ℝ) ^ 2) = t_Y ^ 2 * L ^ 2 * (m : ℝ) ^ 2 by ring]
      have hsq : (|t_Y| * L * (m : ℝ)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; linarith only [htY2_le]
      nlinarith only [hsq, show 0 ≤ |t_Y| * L * (m : ℝ) by positivity]
    have hchi_bd := truncPois_expected_chisq_le hlam_pos hmu_pos hmu_lt1.le hL_pos htLm
    have hL4 : L ^ 4 = L2 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hL_sq]
    rw [hL4] at hchi_bd
    -- Step D (expected conditional variance lower bound via pois_convolution_eq, truncPois_cond_binomial, binomial_cond_var):
    have hEU2_full : EU2 ≤ L ^ 2 * ∑ s ∈ Finset.range (2 * m + 1),
        sumPMF m pA pB s * condVar m pA pB s := by
      rw [hL_sq]
      exact mul_le_mul_of_nonneg_left (truncPois_expected_condVar_ge hlam_pos hmu_pos) hL2_pos.le
    have htdiff_nn0 : 0 ≤ t_Y ^ 2 - t_E ^ 2 := by
      have htd := mismatch_tY_sq_sub_tE_sq hτ0 hτ1 (d := d)
      dsimp only at htd
      rw [htd]
      have h1 : |2 * c * d ^ 3 / D| ≤ d ^ 2 / D := by
        have heq : |2 * c * d ^ 3 / D| = (2 * |c * d|) * (d ^ 2 / D) := by
          rw [abs_div, abs_of_pos hD, show 2 * c * d ^ 3 = 2 * (c * d) * d ^ 2 by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg d)]
          ring
        rw [heq]; nlinarith only [hcd_half, div_nonneg (sq_nonneg d) hD.le]
      linarith only [(abs_le.mp h1).1, mul_nonneg (sq_nonneg c) (show 0 ≤ d ^ 4 by positivity)]
    have hmain_ge := mul_le_mul_of_nonneg_left hEU2_full (by linarith only [htdiff_nn0] : 0 ≤ (t_Y ^ 2 - t_E ^ 2) / 2)
    have hFano_pe := hFano pe htail_pe hpe_half
    rw [htE_eq] at hFano_pe
    linarith only [hIA_le, hFano_pe, hchi_bd, hmain_ge]
  -- Abstract away EU2 (a big Finset.sum) so subsequent arithmetic tactics stay fast
  clear hslack htYm_le hmax_le hpe_eq htE_eq hL_sq hL_pos
  generalize hEU2_gen : EU2 = EU2_val at hEU2_lo hach
  clear hEU2_gen EU2 L hlam_lt1 hmu_lt1 hlam_pos hmu_pos hν_pos hν_lt_half hν_le1 htail_m hlam_mu_eq hL2_large
  -- Now bound F_Y - F_E - H_fano from below!
  -- 1) chi_rem ≤ (1/D + c)^4 * (16 * 15 * 4 * Q * 256) * d^4 * ln(1/|d|)
  have hchi_le : chi_rem ≤
      (1 / D + c) ^ 4 * (16 * 15 * 4 * Q * 256) * d ^ 4 * Real.log (1 / |d|) := by
    have htY4 : t_Y ^ 4 ≤ (1 / D + c) ^ 4 * d ^ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg t_Y) htY_abs 4
      rw [mul_pow, show |t_Y| ^ 4 = t_Y ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        show |d| ^ 4 = d ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
      exact h1
    have hmu_le : L2 ^ 2 * mu ≤ 4 * Q * 256 * Real.log (1 / |d|) := by
      dsimp [mu, L2]
      have hr2 : 1 / 4 ≤ r ^ 2 := by nlinarith only [hr_lo]
      have hrew : (256 * Real.log (1 / |d|)) ^ 2 * (Q / (r ^ 2 * (256 * Real.log (1 / |d|)))) =
          Q / r ^ 2 * (256 * Real.log (1 / |d|)) := by
        field_simp [hlog_pos.ne', hr_pos.ne']
      rw [hrew]
      have hQr : Q / r ^ 2 ≤ 4 * Q := by
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith only [hr2, hQ]
      have := mul_le_mul_of_nonneg_right hQr (by linarith only [hlog_pos] : 0 ≤ 256 * Real.log (1 / |d|))
      linarith only [this]
    dsimp [chi_rem]
    have h1 : t_Y ^ 4 * (16 * L2 ^ 2 * (15 * mu)) = t_Y ^ 4 * (16 * 15 * (L2 ^ 2 * mu)) := by ring
    rw [h1]
    have h2 : 0 ≤ 16 * 15 * (L2 ^ 2 * mu) := by positivity
    calc t_Y ^ 4 * (16 * 15 * (L2 ^ 2 * mu))
        ≤ ((1 / D + c) ^ 4 * d ^ 4) * (16 * 15 * (4 * Q * 256 * Real.log (1 / |d|))) :=
          mul_le_mul htY4 (by linarith only [hmu_le]) h2 (by positivity)
      _ = (1 / D + c) ^ 4 * (16 * 15 * 4 * Q * 256) * d ^ 4 * Real.log (1 / |d|) := by ring
  -- 2) H_fano ≤ 2000 * d^4 * ln(1/|d|)
  have hHfano_le : H_fano ≤ 2000 * d ^ 4 * Real.log (1 / |d|) := by
    have hd4 : |d| ^ 4 = d ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hd8 : |d| ^ 8 = d ^ 4 * d ^ 4 := by
      rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hd4]
    have hpe_pos : 0 < pe := by dsimp [pe]; positivity
    have hpe_half : pe ≤ 1 / 2 := by
      dsimp [pe]
      have h1 : |d| ^ 8 ≤ (1 / 4) ^ 8 := pow_le_pow_left₀ hd_pos.le hd_quarter 8
      norm_num at h1; linarith
    have hh2 := binaryEntropy_le hpe_pos hpe_half
    have hlog_pe : -Real.log pe ≤ 8 * Real.log (1 / |d|) := by
      dsimp [pe]
      rw [Real.log_mul (by norm_num) (pow_pos hd_pos 8).ne', Real.log_pow,
        Real.log_div one_ne_zero hd_pos.ne', Real.log_one]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      push_cast
      linarith only [hlog2]
    have hm_le : (m : ℝ) ≤ 2 * L2 := by
      have h1 : (m : ℝ) < L2 + 1 := Nat.ceil_lt_add_one hL2_pos.le
      linarith
    have hlog_2m : Real.log (2 * (m : ℝ)) ≤ 10 + Real.log (1 / |d|) := by
      have h1 : 2 * (m : ℝ) ≤ 4 * L2 := by linarith
      have h2 : 4 * L2 = 1024 * Real.log (1 / |d|) := by dsimp [L2]; ring
      have hlog_le : Real.log (2 * (m : ℝ)) ≤ Real.log (1024 * Real.log (1 / |d|)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hlog_pos.ne'] at hlog_le
      have h1024 : Real.log 1024 ≤ 10 := by
        have hlt : (1024 : ℝ) ≤ Real.exp 10 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
          rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; exact h2
        have := Real.log_le_log (by norm_num) hlt
        rwa [Real.log_exp] at this
      have hloglog : Real.log (Real.log (1 / |d|)) ≤ Real.log (1 / |d|) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      linarith
    have hpe_le : pe ≤ 2 * d ^ 4 := by
      dsimp [pe]; rw [hd8]
      have hle1 : d ^ 4 ≤ 1 := by
        rw [← hd4]; exact pow_le_one₀ hd_pos.le (by linarith only [hd_quarter])
      have hd4_nn : 0 ≤ d ^ 4 := by positivity
      have := mul_le_of_le_one_right hd4_nn hle1
      linarith only [this]
    dsimp [H_fano]
    have hA : binaryEntropy pe ≤ pe * (1 + 8 * Real.log (1 / |d|)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_pe hpe_pos.le
      linarith only [hh2, h1]
    have hB : pe * Real.log (2 * (m : ℝ)) ≤ pe * (10 + Real.log (1 / |d|)) :=
      mul_le_mul_of_nonneg_left hlog_2m hpe_pos.le
    have hsum : binaryEntropy pe + pe * Real.log (2 * (m : ℝ)) ≤
        pe * (11 + 9 * Real.log (1 / |d|)) := by linarith only [hA, hB]
    have h11 : 11 + 9 * Real.log (1 / |d|) ≤ 20 * Real.log (1 / |d|) := by linarith only [hlog_ge1]
    have h20 : pe * (11 + 9 * Real.log (1 / |d|)) ≤ (2 * d ^ 4) * (20 * Real.log (1 / |d|)) :=
      mul_le_mul hpe_le h11 (by positivity) (by positivity)
    have hnn_d4log : 0 ≤ d ^ 4 * Real.log (1 / |d|) := mul_nonneg (by positivity) hlog_pos.le
    linarith only [hsum, h20, hnn_d4log]
  -- 3) Main term: ((t_Y² - t_E²) / 2) * EU2_eff
  have htdiff := mismatch_tY_sq_sub_tE_sq hτ0 hτ1 (d := d)
  dsimp only at htdiff
  have htdiff_nn : 0 ≤ t_Y ^ 2 - t_E ^ 2 := by
    rw [htdiff]
    have h1 : |2 * c * d ^ 3 / D| ≤ d ^ 2 / D := by
      have heq : |2 * c * d ^ 3 / D| = (2 * |c * d|) * (d ^ 2 / D) := by
        rw [abs_div, abs_of_pos hD, show 2 * c * d ^ 3 = 2 * (c * d) * d ^ 2 by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg d)]
        ring
      rw [heq]; nlinarith only [hcd_half, div_nonneg (sq_nonneg d) hD.le]
    linarith only [(abs_le.mp h1).1, mul_nonneg (sq_nonneg c) (show 0 ≤ d ^ 4 by positivity)]
  -- Bound P Q / (P r² + Q) from below:
  -- P Q / (P r² + Q) = V * (1 - 2(1-w)c d) + V * (4(1-w)² c² d² + ... ) / (1 + (1-w)(2cd + c²d²))
  -- Specifically: P Q / (P r² + Q) ≥ V * (1 - 2 (1 - w) c d - 12 c² d²)
  have hPQ_lo : V * (1 - 2 * (1 - w) * c * d - 12 * c ^ 2 * d ^ 2) ≤ P * Q / (P * r ^ 2 + Q) := by
    have hden_eq : P * r ^ 2 + Q = (P + Q) * (1 + (1 - w) * (2 * c * d + c ^ 2 * d ^ 2)) := by
      dsimp [r, w, w_param]; field_simp [hS.ne']; ring
    have hden_pos : 0 < 1 + (1 - w) * (2 * c * d + c ^ 2 * d ^ 2) := by
      have : 0 < P * r ^ 2 + Q := by positivity
      rw [hden_eq] at this; exact pos_of_mul_pos_right this hS.le
    have hratio : P * Q / (P * r ^ 2 + Q) =
        V / (1 + (1 - w) * (2 * c * d + c ^ 2 * d ^ 2)) := by
      rw [hden_eq]; dsimp [V, V_param]; field_simp [hS.ne', hden_pos.ne']
    rw [hratio, le_div_iff₀ hden_pos]
    -- Show V * (1 - 2(1-w)cd - 12 c² d²) * (1 + (1-w)(2cd + c²d²)) ≤ V
    -- Multiply out: 1 - (1-w)(2cd + c²d²) * ...
    -- Let z = c * d, |z| ≤ 1/2, b = 1 - w ∈ (0, 1):
    -- (1 - 2bz - 12 z²)(1 + 2bz + b z²) = 1 - (4 b² - b + 12) z² - (2 b² + 24 b) z³ - 12 b z⁴
    -- Since |z| ≤ 1/2 and b ∈ (0, 1):
    -- 4b² - b + 12 ≥ 11, |2b² + 24b||z| ≤ 26 * (1/2) = 13? Wait 11 - 13 < 0!
    -- Even simpler: (1 - 2bz - 12 z²)(1 + 2bz + b z²) = 1 + (b - 4b² - 12) z² - 2 b (b + 12) z³ - 12 b z⁴
    -- Let's check with 12: if z = -1/2 and b = 1, 1 - 4 - 12 = -15, -2(13)(-1/2) = +13, -12(1/4) = -3 => -15+13-3 = -5 < 0!!
    -- YES! Let's check for ALL b ∈ (0, 1), |z| ≤ 1/2:
    -- (4b² - b + 12) + 2b(b + 12) z + 12 b z²
    -- ≥ 4b² - b + 12 - b(b + 12) + 0 = 3b² - 13b + 12!
    -- Wait at b = 1, 3 - 13 + 12 = 2 > 0! Minimum of 3b² - 13b + 12 on [0, 1] is at b = 1, value = 2 > 0!!
    have hz : |c * d| ≤ 1 / 2 := hcd_half
    have hb0 : 0 < 1 - w := by linarith only [hw1]
    have hb1 : 1 - w < 1 := by linarith only [hw0]
    have hpoly : 0 ≤ (4 * (1 - w) ^ 2 - (1 - w) + 12) +
        2 * (1 - w) * ((1 - w) + 12) * (c * d) + 12 * (1 - w) * (c * d) ^ 2 := by
      have hz1 : -(1 / 2 : ℝ) ≤ c * d := (abs_le.mp hz).1
      have h1 : 2 * (1 - w) * ((1 - w) + 12) * (c * d) ≥ -(1 - w) * ((1 - w) + 12) := by
        have hpos : 0 ≤ 2 * (1 - w) * ((1 - w) + 12) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hz1 hpos
        linarith only [hmul]
      have h2 : 3 * (1 - w) ^ 2 - 13 * (1 - w) + 12 = (3 * (1 - w) - 4) * ((1 - w) - 3) := by ring
      have h3 : 0 ≤ 3 * (1 - w) ^ 2 - 13 * (1 - w) + 12 := by nlinarith only [hb0, hb1, h2]
      nlinarith only [h1, h3, hb0, sq_nonneg (c * d)]
    have hid : V - V * (1 - 2 * (1 - w) * c * d - 12 * c ^ 2 * d ^ 2) *
        (1 + (1 - w) * (2 * c * d + c ^ 2 * d ^ 2)) =
        V * (c * d) ^ 2 * ((4 * (1 - w) ^ 2 - (1 - w) + 12) +
          2 * (1 - w) * ((1 - w) + 12) * (c * d) + 12 * (1 - w) * (c * d) ^ 2) := by ring
    nlinarith only [hid, mul_nonneg (mul_nonneg hV.le (sq_nonneg (c * d))) hpoly]
  -- Now combine (t_Y² - t_E²)/2 * EU2_eff
  have htail_main : ((t_Y ^ 2 - t_E ^ 2) / 2) * (L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256) ≤
      (1 / D + c) ^ 2 * 256 * Real.exp (Real.exp 1 - 1) * d ^ 4 * Real.log (1 / |d|) := by
    have h1 : t_Y ^ 2 - t_E ^ 2 ≤ t_Y ^ 2 := by linarith only [sq_nonneg t_E]
    have h2 : t_Y ^ 2 ≤ (1 / D + c) ^ 2 * d ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg t_Y) htY_abs 2
      rwa [mul_pow, sq_abs, sq_abs] at this
    have h3 : d ^ 2 * |d| ^ 256 ≤ d ^ 4 := by
      have hd256 : |d| ^ 256 = |d| ^ 2 * |d| ^ 254 := by ring
      rw [hd256, sq_abs]
      have hd254 : |d| ^ 254 ≤ 1 := pow_le_one₀ hd_pos.le (by linarith only [hd_quarter])
      have h4 := mul_le_of_le_one_right (mul_nonneg (sq_nonneg d) (sq_nonneg d)) hd254
      linarith only [h4, show d ^ 2 * (d ^ 2 * |d| ^ 254) = (d ^ 2 * d ^ 2) * |d| ^ 254 by ring,
        show d ^ 2 * d ^ 2 = d ^ 4 by ring]
    have hL2_eq : L2 = 256 * Real.log (1 / |d|) := rfl
    have h4 : ((t_Y ^ 2 - t_E ^ 2) / 2) * (L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256) ≤
        ((1 / D + c) ^ 2 * d ^ 2) * (256 * Real.log (1 / |d|) * Real.exp (Real.exp 1 - 1) * |d| ^ 256) := by
      have hnn : 0 ≤ L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256 := by positivity
      have hhalf : (t_Y ^ 2 - t_E ^ 2) / 2 ≤ (1 / D + c) ^ 2 * d ^ 2 := by
        have ht_nn : 0 ≤ t_Y ^ 2 := sq_nonneg t_Y
        linarith only [h1, h2, ht_nn]
      rw [← hL2_eq]
      exact mul_le_mul_of_nonneg_right hhalf hnn
    have h5 : ((1 / D + c) ^ 2 * d ^ 2) * (256 * Real.log (1 / |d|) * Real.exp (Real.exp 1 - 1) * |d| ^ 256) =
        (1 / D + c) ^ 2 * 256 * Real.exp (Real.exp 1 - 1) * Real.log (1 / |d|) * (d ^ 2 * |d| ^ 256) := by ring
    rw [h5] at h4
    have h6 : (1 / D + c) ^ 2 * 256 * Real.exp (Real.exp 1 - 1) * Real.log (1 / |d|) * (d ^ 2 * |d| ^ 256) ≤
        (1 / D + c) ^ 2 * 256 * Real.exp (Real.exp 1 - 1) * Real.log (1 / |d|) * d ^ 4 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith only [h4, h6]
  -- Expand ((t_Y² - t_E²) / 2) * V * (1 - 2(1-w)c d - 12 c² d²)
  have hmain_poly :
      ((t_Y ^ 2 - t_E ^ 2) / 2) * (V * (1 - 2 * (1 - w) * c * d - 12 * c ^ 2 * d ^ 2)) ≥
      (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) -
        (V / 2) * (30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) * d ^ 4 := by
    rw [htdiff]
    have hcubic : 2 * c / D - 2 * (1 - w) * c / D = 2 * w * τ ^ 2 / D ^ 2 := by
      dsimp [c, c_param, D, D_param]; field_simp [hD_ne]; ring
    have hrem_eq :
        ((d ^ 2 / D + 2 * c * d ^ 3 / D + c ^ 2 * d ^ 4) / 2) *
          (V * (1 - 2 * (1 - w) * c * d - 12 * c ^ 2 * d ^ 2)) -
        (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) =
        (V / 2) * d ^ 4 * (c ^ 2 - 4 * (1 - w) * c ^ 2 / D - 12 * c ^ 2 / D -
          2 * (1 - w) * c ^ 3 * d - 24 * c ^ 3 * d / D - 12 * c ^ 4 * d ^ 2) := by
      linear_combination (V / 2) * d ^ 3 * hcubic
    have hcd_le : |c * d| ≤ 1 / 2 := hcd_half
    have hD1 : D ≤ 1 := by change 1 - τ ^ 2 ≤ 1; linarith only [sq_nonneg τ]
    have h1D : 1 ≤ 1 / D := by rw [one_le_div hD]; exact hD1
    have hcd1 : -(1 / 2 : ℝ) ≤ c * d ∧ c * d ≤ 1 / 2 := abs_le.mp hcd_le
    have hcd2 : (c * d) ^ 2 ≤ 1 / 4 := by nlinarith only [hcd1.1, hcd1.2]
    have hc2_D : c ^ 2 ≤ c ^ 2 / D := by
      have := mul_le_mul_of_nonneg_left h1D (sq_nonneg c)
      rwa [mul_one, mul_one_div] at this
    have hneg_term1 : 2 * (1 - w) * c ^ 3 * d ≤ (1 - w) * c ^ 2 / D := by
      have h1 : 2 * (1 - w) * c ^ 3 * d = (2 * (1 - w) * c ^ 2) * (c * d) := by ring
      rw [h1]
      have h1w : 0 ≤ 1 - w := by linarith only [hw1]
      have h2 : (2 * (1 - w) * c ^ 2) * (c * d) ≤ (2 * (1 - w) * c ^ 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hcd1.2 (by positivity)
      have h3 : (1 - w) * c ^ 2 ≤ (1 - w) * (c ^ 2 / D) :=
        mul_le_mul_of_nonneg_left hc2_D h1w
      linarith only [h2, h3, show (1 - w) * (c ^ 2 / D) = (1 - w) * c ^ 2 / D by ring]
    have hneg_term2 : 24 * c ^ 3 * d / D ≤ 12 * c ^ 2 / D := by
      have h1 : 24 * c ^ 3 * d / D = (24 * c ^ 2 / D) * (c * d) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hcd1.2 (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (sq_nonneg c)) hD.le)
      linarith only [h2, show 24 * c ^ 2 / D * (1 / 2) = 12 * c ^ 2 / D by ring]
    have hneg_term3 : 12 * c ^ 4 * d ^ 2 ≤ 3 * c ^ 2 / D := by
      have h1 : 12 * c ^ 4 * d ^ 2 = (12 * c ^ 2) * (c * d) ^ 2 := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hcd2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg c))
      linarith only [h2, hc2_D, show 3 * (c ^ 2 / D) = 3 * c ^ 2 / D by ring]
    have hbrack : -(30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) ≤
        c ^ 2 - 4 * (1 - w) * c ^ 2 / D - 12 * c ^ 2 / D -
          2 * (1 - w) * c ^ 3 * d - 24 * c ^ 3 * d / D - 12 * c ^ 4 * d ^ 2 := by
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
      have hc2D_nn : 0 ≤ c ^ 2 / D := div_nonneg hc2_nn hD.le
      have h5w : 4 * (1 - w) * c ^ 2 / D + (1 - w) * c ^ 2 / D = 5 * (1 - w) * c ^ 2 / D := by ring
      have h27 : 12 * c ^ 2 / D + 12 * c ^ 2 / D + 3 * c ^ 2 / D = 27 * c ^ 2 / D := by ring
      have h30 : 30 * c ^ 2 / D - 27 * c ^ 2 / D = 3 * (c ^ 2 / D) := by ring
      linarith only [hc2_nn, hc2D_nn, hneg_term1, hneg_term2, hneg_term3, h5w, h27, h30]
    have hmul := mul_le_mul_of_nonneg_left hbrack (show 0 ≤ (V / 2) * d ^ 4 by positivity)
    linarith only [hrem_eq, hmul]
  -- Combine all bounds into ((t_Y² - t_E²) / 2) * EU2_val - chi_rem - H_fano
  have hEU2_step : ((t_Y ^ 2 - t_E ^ 2) / 2) *
      (V * (1 - 2 * (1 - w) * c * d - 12 * c ^ 2 * d ^ 2) -
        L2 * Real.exp (Real.exp 1 - 1) * |d| ^ 256) ≤
      ((t_Y ^ 2 - t_E ^ 2) / 2) * EU2_val :=
    mul_le_mul_of_nonneg_left (by linarith only [hPQ_lo, hEU2_lo]) (by linarith only [htdiff_nn])
  have hd4_log : d ^ 4 ≤ d ^ 4 * Real.log (1 / |d|) := by
    have hd4_nn : 0 ≤ d ^ 4 := by positivity
    nlinarith only [hd4_nn, hlog_ge1]
  have hpoly_log :
      (V / 2) * (30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) * d ^ 4 ≤
      (V / 2) * (30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) * d ^ 4 * Real.log (1 / |d|) := by
    have hcoeff_nn : 0 ≤ (V / 2) * (30 * c ^ 2 / D + 5 * (1 - w) * c ^ 2 / D) := by
      have : 0 < 1 - w := by linarith only [hw1]
      positivity
    nlinarith only [hcoeff_nn, hd4_log]
  dsimp [K_a]
  linarith only [hach, hEU2_step, hmain_poly, htail_main, hchi_le, hHfano_le, hpoly_log]

/-! ### Theorem 1 Combined: Exact Local Expansion Near Reverse Degradation -/

/-- **Theorem 1 (`thm:rev-deg`, eq. (8))**: For fixed `P, Q > 0` and `τ ∈ (0, 1)`, as `d → 0`
from either side, under both weak and strong secrecy,
`C_s(d) = (V / 2) (d² / D + 2 w τ² d³ / D²) + O(d⁴ ln(1 / |d|))`. -/
theorem theorem1_rev_deg {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    (fun d : ℝ => M.C_s_weak P Q τ d - (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2))
      =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) ∧
    (fun d : ℝ => M.C_s_strong P Q τ d - (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2))
      =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
  intro V w D
  obtain ⟨δ₁, K_c, hδ₁, hKc, hconv⟩ := theorem1_converse hSato hP hQ hτ0.le hτ1
  obtain ⟨δ₂, K_a, hδ₂, hδ₂_half, hKa, hach⟩ := theorem1_achievability hRes hP hQ hτ0.le hτ1
  set δ₀ := min (min δ₁ δ₂) (1 / 4)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hbound : ∀ f : ℝ → ℝ,
      (∀ d, 0 < |d| → |d| ≤ δ₀ → M.C_s_strong P Q τ d ≤ f d ∧ f d ≤ M.C_s_weak P Q τ d) →
      (fun d : ℝ => f d - (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
    intro f hf
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K_c K_a, ?_⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ₀, hδ₀, fun d ⟨hd_dist, hd_ne⟩ => ?_⟩
    have hd_pos : 0 < |d| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hd_ne)
    have hd_le : |d| ≤ δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd_dist; exact hd_dist.le
    have hlog_ge1 : 1 ≤ Real.log (1 / |d|) := by
      have hd_q : |d| ≤ 1 / 4 := hd_le.trans (min_le_right _ _)
      have hinv4 : 4 ≤ 1 / |d| := by rw [le_div_iff₀ hd_pos]; linarith
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) (h4.trans hinv4)
      rwa [Real.log_exp] at this
    obtain ⟨hflo, hfhi⟩ := hf d hd_pos hd_le
    have hhi := hfhi.trans (hconv d (hd_le.trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hlo := (hach d hd_pos (hd_le.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans hflo
    have hd4_nn : 0 ≤ d ^ 4 := by positivity
    simp only [Set.mem_ofPred_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd4_nn (by linarith)), abs_le]
    have h1 : K_c ≤ max K_c K_a := le_max_left _ _
    have h2 : K_a ≤ max K_c K_a := le_max_right _ _
    constructor
    · nlinarith [mul_nonneg hd4_nn (by linarith : 0 ≤ Real.log (1 / |d|))]
    · nlinarith [mul_nonneg hd4_nn (by linarith : 0 ≤ Real.log (1 / |d|) - 1)]
  constructor
  · exact hbound (fun d => M.C_s_weak P Q τ d)
      fun d _ _ => ⟨M.strong_le_weak P Q τ d hP hQ hτ0.le, le_rfl⟩
  · exact hbound (fun d => M.C_s_strong P Q τ d)
      fun d _ _ => ⟨le_rfl, M.strong_le_weak P Q τ d hP hQ hτ0.le⟩

/-! ### Theorem 2: Noiseless-Sum Eavesdropper Deficit -/

/-- **Theorem 2(1) (`thm:noiseless`, part 1)**: For every `d ∈ ℝ`, `C_0(d) ≤ C(V d²)`. -/
theorem theorem2_part1 {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q d : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    M.C_s_weak P Q 0 d ≤ C (V_param P Q * d ^ 2) := by
  have hS : P + Q ≠ 0 := by linarith
  have hsato := lemma1_sato_ktau hSato hP hQ le_rfl (d := d) (k := 1 + w_param P Q * d) (by simp)
  rw [sato_num_at_opt_k hS] at hsato
  simpa using hsato

/-- **Theorem 2(2) (`thm:noiseless`, part 2, asymptotic)**: As `d → 0`, under both weak and
strong secrecy, `C_0(d) = C(V d²) + O(d⁴ ln(1 / |d|))`. -/
theorem theorem2_part2_asymp {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    let V := V_param P Q
    (fun d : ℝ => M.C_s_weak P Q 0 d - C (V * d ^ 2))
      =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) ∧
    (fun d : ℝ => M.C_s_strong P Q 0 d - C (V * d ^ 2))
      =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
  intro V
  have hV : 0 < V := V_pos hP hQ
  obtain ⟨δ₂, K_a, hδ₂, _, hKa, hach⟩ := theorem1_achievability hRes hP hQ le_rfl zero_lt_one
  set δ₀ := min δ₂ (1 / 4)
  have hδ₀ : 0 < δ₀ := lt_min hδ₂ (by norm_num)
  have hbound : ∀ f : ℝ → ℝ,
      (∀ d, 0 < |d| → |d| ≤ δ₀ → M.C_s_strong P Q 0 d ≤ f d ∧ f d ≤ M.C_s_weak P Q 0 d) →
      (fun d : ℝ => f d - C (V * d ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
    intro f hf
    rw [Asymptotics.isBigO_iff]
    refine ⟨K_a, ?_⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ₀, hδ₀, fun d ⟨hd_dist, hd_ne⟩ => ?_⟩
    have hd_pos : 0 < |d| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hd_ne)
    have hd_le : |d| ≤ δ₀ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd_dist; exact hd_dist.le
    have hlog_ge1 : 1 ≤ Real.log (1 / |d|) := by
      have hd_q : |d| ≤ 1 / 4 := hd_le.trans (min_le_right _ _)
      have hinv4 : 4 ≤ 1 / |d| := by rw [le_div_iff₀ hd_pos]; linarith
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) (h4.trans hinv4)
      rwa [Real.log_exp] at this
    obtain ⟨hflo, hfhi⟩ := hf d hd_pos hd_le
    have hhi : f d ≤ C (V * d ^ 2) := hfhi.trans (theorem2_part1 hSato hP hQ)
    have hlo0 := (hach d hd_pos (hd_le.trans (min_le_left _ _))).trans hflo
    simp only [D_param, zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one, mul_zero, zero_mul,
      zero_div, add_zero] at hlo0
    have hC_le : C (V * d ^ 2) ≤ (V / 2) * d ^ 2 := by
      have hnn : 0 ≤ V * d ^ 2 := by positivity
      have := C_le_half_mul (by linarith : (-1 : ℝ) < V * d ^ 2)
      linarith
    have hd4_nn : 0 ≤ d ^ 4 := by positivity
    simp only [Set.mem_ofPred_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd4_nn (by linarith)), abs_le]
    constructor
    · linarith
    · have : 0 ≤ K_a * (d ^ 4 * Real.log (1 / |d|)) := by positivity
      linarith
  constructor
  · exact hbound (fun d => M.C_s_weak P Q 0 d)
      fun d _ _ => ⟨M.strong_le_weak P Q 0 d hP hQ le_rfl, le_rfl⟩
  · exact hbound (fun d => M.C_s_strong P Q 0 d)
      fun d _ _ => ⟨le_rfl, M.strong_le_weak P Q 0 d hP hQ le_rfl⟩

/-- **Theorem 2(2) (`thm:noiseless`, part 2, ratio limit)**:
For every `τ ∈ (0, 1)`, `lim_{d → 0} C_0(d) / C_s(d) = D = 1 - τ²`. -/
theorem theorem2_part2_ratio {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun d : ℝ => M.C_s_weak P Q 0 d / M.C_s_weak P Q τ d)
      (nhdsWithin 0 {0}ᶜ) (nhds (D_param τ)) ∧
    Tendsto (fun d : ℝ => M.C_s_strong P Q 0 d / M.C_s_strong P Q τ d)
      (nhdsWithin 0 {0}ᶜ) (nhds (D_param τ)) := by
  set V := V_param P Q
  set w := w_param P Q
  set D := D_param τ
  have hV : 0 < V := V_pos hP hQ
  have hD : 0 < D := D_pos hτ0.le hτ1
  -- Key helper: d² * ln(1 / |d|) → 0 as d → 0
  have hd2log : Tendsto (fun d : ℝ => d ^ 2 * Real.log (1 / |d|))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hbound : ∀ᶠ d in nhdsWithin (0 : ℝ) {0}ᶜ,
        ‖d ^ 2 * Real.log (1 / |d|)‖ ≤ |d| := by
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨1, zero_lt_one, fun d ⟨hd_dist, hd_ne⟩ => ?_⟩
      have hd_pos : 0 < |d| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hd_ne)
      have hd_lt1 : |d| < 1 := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hd_dist
      have h1d : 1 < 1 / |d| := (one_lt_div hd_pos).mpr hd_lt1
      have hlog_nn : 0 ≤ Real.log (1 / |d|) := Real.log_nonneg h1d.le
      have hlog_le : Real.log (1 / |d|) ≤ 1 / |d| :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      simp only [Set.mem_ofPred_eq]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_nonneg hlog_nn]
      calc d ^ 2 * Real.log (1 / |d|)
          ≤ d ^ 2 * (1 / |d|) := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg d)
        _ = |d| := by rw [← sq_abs d]; field_simp [hd_pos.ne']
    have hzero : Tendsto (fun d : ℝ => |d|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h : ContinuousAt (fun d : ℝ => |d|) 0 := continuous_abs.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hzero
  -- Helper: from f(d) = (V / 2) * (d² / D + 2 w τ² d³ / D²) + O(d⁴ ln(1/|d|)), get f(d) / d² → V / (2 * D)
  have hlim_tau : ∀ (τ' : ℝ) (f : ℝ → ℝ),
      0 ≤ τ' → τ' < 1 →
      (fun d : ℝ => f d - (V / 2) * (d ^ 2 / D_param τ' + 2 * w * τ' ^ 2 * d ^ 3 / (D_param τ') ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) →
      Tendsto (fun d : ℝ => f d / d ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (V / (2 * D_param τ'))) := by
    intro τ' f hτ'0 hτ'1 hf
    have hD'_ne : D_param τ' ≠ 0 := (D_pos hτ'0 hτ'1).ne'
    rw [Asymptotics.isBigO_iff] at hf
    obtain ⟨C0, hC0⟩ := hf
    have hdiff_zero : Tendsto (fun d : ℝ => f d / d ^ 2 - V / (2 * D_param τ'))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h1 : Tendsto (fun d : ℝ => (V * w * τ' ^ 2 / (D_param τ') ^ 2) * d)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h : ContinuousAt (fun d : ℝ => (V * w * τ' ^ 2 / (D_param τ') ^ 2) * d) 0 := by fun_prop
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun d : ℝ => |C0| * ‖d ^ 2 * Real.log (1 / |d|)‖)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using hd2log.norm.const_mul |C0|
      have hrem : Tendsto (fun d : ℝ =>
          (f d - (V / 2) * (d ^ 2 / D_param τ' + 2 * w * τ' ^ 2 * d ^ 3 / (D_param τ') ^ 2)) / d ^ 2)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        apply squeeze_zero_norm' _ h2
        filter_upwards [hC0, self_mem_nhdsWithin] with d hd hne
        have hd_ne : d ≠ 0 := Set.mem_compl_singleton_iff.mp hne
        have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hd2_pos, div_le_iff₀ hd2_pos]
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hd
        have hd4_eq : |d ^ 4 * Real.log (1 / |d|)| = ‖d ^ 2 * Real.log (1 / |d|)‖ * d ^ 2 := by
          rw [Real.norm_eq_abs, show d ^ 4 * Real.log (1 / |d|) = (d ^ 2 * Real.log (1 / |d|)) * d ^ 2 by ring,
            abs_mul, abs_of_pos hd2_pos]
        rw [hd4_eq] at hd
        have hleC : C0 ≤ |C0| := le_abs_self C0
        have hmul_le : C0 * (‖d ^ 2 * Real.log (1 / |d|)‖ * d ^ 2) ≤
            |C0| * (‖d ^ 2 * Real.log (1 / |d|)‖ * d ^ 2) :=
          mul_le_mul_of_nonneg_right hleC (mul_nonneg (norm_nonneg _) hd2_pos.le)
        linarith
      have hsum := hrem.add h1
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d hne
      have hd_ne : d ≠ 0 := Set.mem_compl_singleton_iff.mp hne
      field_simp [hd_ne, hD'_ne]
      ring
    have hadd := hdiff_zero.add (tendsto_const_nhds (x := V / (2 * D_param τ')))
    simpa using hadd
  -- Also C(V d²) / d² → V / 2, hence C_0(d) / d² → V / 2
  have hC0_lim : ∀ f : ℝ → ℝ,
      (fun d : ℝ => f d - C (V * d ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) →
      Tendsto (fun d : ℝ => f d / d ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (V / 2)) := by
    intro f hf
    have hCV : (fun d : ℝ => C (V * d ^ 2) - (V / 2) * (d ^ 2 / D_param 0 +
        2 * w * (0 : ℝ) ^ 2 * d ^ 3 / (D_param 0) ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨V ^ 2, ?_⟩
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨min (1 / 4) (1 / (2 * Real.sqrt V + 1)),
        lt_min (by norm_num) (by positivity), fun d ⟨hd_dist, hd_ne⟩ => ?_⟩
      have hd_pos : 0 < |d| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hd_ne)
      have hd_le : |d| ≤ min (1 / 4) (1 / (2 * Real.sqrt V + 1)) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd_dist; exact hd_dist.le
      have hlog_ge1 : 1 ≤ Real.log (1 / |d|) := by
        have hd_q : |d| ≤ 1 / 4 := hd_le.trans (min_le_left _ _)
        have hinv4 : 4 ≤ 1 / |d| := by rw [le_div_iff₀ hd_pos]; linarith
        have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) (h4.trans hinv4)
        rwa [Real.log_exp] at this
      have hVd2_le : |V * d ^ 2| ≤ 1 / 4 := by
        rw [abs_of_nonneg (by positivity)]
        have hd_v : |d| ≤ 1 / (2 * Real.sqrt V + 1) := hd_le.trans (min_le_right _ _)
        have h1 : 2 * Real.sqrt V * |d| ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hd_v (by positivity : 0 ≤ 2 * Real.sqrt V)
          have h2 : 2 * Real.sqrt V * (1 / (2 * Real.sqrt V + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          linarith
        have h2 : (2 * Real.sqrt V * |d|) ^ 2 ≤ 1 := by
          have hnn : 0 ≤ 2 * Real.sqrt V * |d| := by positivity
          nlinarith
        have h3 : (2 * Real.sqrt V * |d|) ^ 2 = 4 * V * d ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hV.le, sq_abs]; ring
        linarith
      have hcub := abs_log_one_add_sub_quad_le hVd2_le
      simp only [Set.mem_ofPred_eq, D_param, zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one,
        mul_zero, zero_mul, zero_div, add_zero, Real.norm_eq_abs]
      unfold C
      have hdiff : (1 / 2) * Real.log (1 + V * d ^ 2) - V / 2 * d ^ 2 =
          (1 / 2) * ((Real.log (1 + V * d ^ 2) - (V * d ^ 2 - (V * d ^ 2) ^ 2 / 2)) -
            (V * d ^ 2) ^ 2 / 2) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri := abs_sub (Real.log (1 + V * d ^ 2) - (V * d ^ 2 - (V * d ^ 2) ^ 2 / 2))
        ((V * d ^ 2) ^ 2 / 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ (V * d ^ 2) ^ 2 / 2)] at htri
      have h3 : |V * d ^ 2| ^ 3 ≤ (1 / 4) * (V * d ^ 2) ^ 2 := by
        have : |V * d ^ 2| ^ 3 = |V * d ^ 2| * |V * d ^ 2| ^ 2 := by ring
        rw [this, sq_abs]
        nlinarith [sq_nonneg (V * d ^ 2)]
      rw [abs_of_nonneg (mul_nonneg (show 0 ≤ d ^ 4 by positivity) (by linarith))]
      have hV2d4 : (V * d ^ 2) ^ 2 = V ^ 2 * d ^ 4 := by ring
      nlinarith [show 0 ≤ V ^ 2 * d ^ 4 by positivity]
    have hcomb := hf.add hCV
    have hcomb' : (fun d : ℝ => f d - (V / 2) * (d ^ 2 / D_param 0 +
        2 * w * (0 : ℝ) ^ 2 * d ^ 3 / (D_param 0) ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) := by
      refine hcomb.congr' (Eventually.of_forall fun d => by ring) (Eventually.of_forall fun _ => rfl)
    simpa [D_param] using hlim_tau 0 f le_rfl zero_lt_one hcomb'
  obtain ⟨hT1w, hT1s⟩ := theorem1_rev_deg hSato hRes hP hQ hτ0 hτ1
  obtain ⟨hT2w, hT2s⟩ := theorem2_part2_asymp hSato hRes hP hQ
  have hdiv_eq : (V / 2) / (V / (2 * D)) = D := by field_simp [hV.ne', hD.ne']
  constructor
  · have hnum := hC0_lim _ hT2w
    have hden := hlim_tau τ _ hτ0.le hτ1 hT1w
    have hq := hnum.div hden (by positivity : V / (2 * D) ≠ 0)
    rw [hdiv_eq] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hne
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp hne)
    exact div_div_div_cancel_right₀ hd2 _ _
  · have hnum := hC0_lim _ hT2s
    have hden := hlim_tau τ _ hτ0.le hτ1 hT1s
    have hq := hnum.div hden (by positivity : V / (2 * D) ≠ 0)
    rw [hdiv_eq] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hne
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp hne)
    exact div_div_div_cancel_right₀ hd2 _ _

/-- **Theorem 2(3) (`thm:noiseless`, part 3)**: For any `τ ∈ [0, 1)` and fixed `d`,
any operational weak-secrecy code sequence for `(P, Q, τ, d)` at rate `R` whose
discrete sum `U^n = X^n + J^n` satisfies `(1/n) H(U^n | E^n) → 0` is weakly secure
against the noiseless-sum eavesdropper `U^n` (`(1/n) I(M; U^n) → 0`) and therefore
achieves rate `R ≤ C_0(d) ≤ C(V d²)`. -/
theorem theorem2_part3 {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ)
    (seq : DiscreteSumCodeSeq P Q τ d R)
    (hvalid : M.ValidCodeSeq P Q τ d R seq.Pe seq.I_ME seq.I_MU) :
    Tendsto (fun n : ℕ => seq.I_MU n / (n : ℝ)) atTop (nhds 0) ∧
    R ≤ M.C_s_weak P Q 0 d ∧ M.C_s_weak P Q 0 d ≤ C (V_param P Q * d ^ 2) := by
  -- Chain rule + nonnegativity of H(U^n | M, E^n): I(M; U^n) ≤ I(M; E^n) + H(U^n | E^n)
  have hleak : ∀ n : ℕ, seq.I_MU n / (n : ℝ) ≤ seq.I_ME n / (n : ℝ) + seq.H_U_given_E n / (n : ℝ) := by
    intro n
    have h1 : seq.I_MU n ≤ seq.I_ME n + seq.H_U_given_E n := by
      have hc := seq.chain_rule n
      have hd := seq.cmi_def n
      have hnn := seq.H_U_given_ME_nonneg n
      linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
  have hnn : ∀ n : ℕ, 0 ≤ seq.I_MU n / (n : ℝ) :=
    fun n => div_nonneg (seq.I_MU_nonneg n) (Nat.cast_nonneg n)
  have hsum_zero : Tendsto (fun n : ℕ => seq.I_ME n / (n : ℝ) + seq.H_U_given_E n / (n : ℝ))
      atTop (nhds 0) := by
    simpa only [add_zero] using seq.weak_secrecy_E.add seq.sum_equivocation_zero
  have hweak_U : Tendsto (fun n : ℕ => seq.I_MU n / (n : ℝ)) atTop (nhds 0) :=
    squeeze_zero hnn hleak hsum_zero
  exact ⟨hweak_U,
    M.weak_secrecy_noiseless_rate_le hP hQ hτ hvalid seq.decoding_error_tendsto hweak_U,
    theorem2_part1 hSato hP hQ⟩

/-! ### Theorem 3(2) Cubic Deficit (eq. (8)) -/

/-- **Theorem 3(2) Cubic Deficit (`thm:gaussian-helper`, eq. (8))**:
As `u ↓ 0`, under both weak and strong secrecy,
`C_s(-u) - C_G(-u) = V (1 - w) (1 + τ²) / (4 D²) * u³ + O(u⁴ ln(1 / u))`. -/
theorem theorem3_part2_deficit {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    (fun u : ℝ => M.C_s_weak P Q τ (-u) - M.C_G_weak P Q τ (-u) -
      V * (1 - w) * (1 + τ ^ 2) / (4 * D ^ 2) * u ^ 3)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4 * Real.log (1 / u)) ∧
    (fun u : ℝ => M.C_s_strong P Q τ (-u) - M.C_G_strong P Q τ (-u) -
      V * (1 - w) * (1 + τ ^ 2) / (4 * D ^ 2) * u ^ 3)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4 * Real.log (1 / u)) := by
  intro V w D
  set c := c_param τ
  obtain ⟨hT1w, hT1s⟩ := theorem1_rev_deg hSato hRes hP hQ hτ0 hτ1
  obtain ⟨hT3w, hT3s⟩ := theorem3_part2_CG_asymp hSato hRes hP hQ hτ0 hτ1
  have hcoeff := theorem3_cubic_coeff_identity (P := P) (Q := Q) hτ0.le hτ1
  dsimp only at hcoeff
  -- u ↦ -u maps nhdsWithin 0 (Ioi 0) into nhdsWithin 0 {0}ᶜ
  have hneg_map : Tendsto (fun u : ℝ => -u) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (Set.mem_Ioi.mp hu).ne')
  -- u⁴ = O(u⁴ ln(1/u)) on nhdsWithin 0 (Ioi 0)
  have hu4_O : (fun u : ℝ => u ^ 4) =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4 * Real.log (1 / u)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨1 / 4, by norm_num, fun u ⟨hu_dist, hu_pos⟩ => ?_⟩
    have hu0 : 0 < u := Set.mem_Ioi.mp hu_pos
    have hu_q : u ≤ 1 / 4 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0] at hu_dist; exact hu_dist.le
    have hlog_ge1 : 1 ≤ Real.log (1 / u) := by
      have hinv4 : 4 ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) (h4.trans hinv4)
      rwa [Real.log_exp] at this
    simp only [Set.mem_ofPred_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hu0 4),
      abs_of_pos (mul_pos (pow_pos hu0 4) (by linarith)), one_mul]
    nlinarith [pow_pos hu0 4]
  have hcomb : ∀ (f1 f3 : ℝ → ℝ),
      (fun d : ℝ => f1 d - (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2))
        =O[nhdsWithin 0 {0}ᶜ] (fun d : ℝ => d ^ 4 * Real.log (1 / |d|)) →
      (fun u : ℝ => f3 u - (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4) →
      (fun u : ℝ => f1 (-u) - f3 u - V * (1 - w) * (1 + τ ^ 2) / (4 * D ^ 2) * u ^ 3)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4 * Real.log (1 / u)) := by
    intro f1 f3 hf1 hf3
    have h1 := hf1.comp_tendsto hneg_map
    have h1' : (fun u : ℝ => f1 (-u) - (V / 2) * ((-u) ^ 2 / D + 2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4 * Real.log (1 / u)) := by
      refine h1.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      simp only [Function.comp_apply, abs_neg, abs_of_pos hu0]
      ring
    have h3 := hf3.trans hu4_O
    have hsub := h1'.sub h3
    refine hsub.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards with u
    have hD : D ≠ 0 := (D_pos hτ0.le hτ1).ne'
    have hwc : w * τ ^ 2 / D ^ 2 = w * c / D := by
      dsimp [c, c_param, D, D_param] at hD ⊢; field_simp [hD]
    have hdiff : (V / 2) * ((-u) ^ 2 / D + 2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2) -
        (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u) =
        V * (1 - w) * (1 + τ ^ 2) / (4 * D ^ 2) * u ^ 3 := by
      rw [← hcoeff]
      have h1 : (V / 2) * (2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2) =
          (V / (2 * D)) * (-2 * w * c) * u ^ 3 := by
        have := congrArg (fun z => -V * u ^ 3 * z) hwc
        linarith [show (V / 2) * (2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2) = -V * u ^ 3 * (w * τ ^ 2 / D ^ 2) by ring,
          show (V / (2 * D)) * (-2 * w * c) * u ^ 3 = -V * u ^ 3 * (w * c / D) by ring]
      linarith [show (V / 2) * ((-u) ^ 2 / D + 2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2) =
          (V / (2 * D)) * u ^ 2 + (V / 2) * (2 * w * τ ^ 2 * (-u) ^ 3 / D ^ 2) by ring]
    linarith
  exact ⟨hcomb _ _ hT1w hT3w, hcomb _ _ hT1s hT3s⟩

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
