import InfoTheory.PaperProofs.PauliHashingGapSupport.Basic

/-!
# Lemmas 1 and 2: Penalized Telescoping Reduction and Additive-Error Spectral Enclosure

Formalizes:
- **Lemma 1** (`lemma1_telescoping`): penalized telescoping reduction `G + γ L_B ≤ n U`
  from single-site local bounds `D_E - D_B + γ D_B ≤ U` (`γ ≥ 0`) and partial-trace DPI.
- **Lemma 2** (`lemma2_spectral_enclosure`):
  1. Unconditional weighted Cauchy–Schwarz for orthogonal projections
     (`trace_proj_mul_le_sqrt_arithForm`), giving `|Tr(P J)| ≤ √(T_W(J) Tr(W P))`.
  2. Unconditional quadratic bound `F_±(t) ≤ T / (4 t)` (`sqrt_mul_sub_le_div_four`) and
     convexity interpolation `F_-(t) ≤ T (1 - t)` on `[1/2, 1]` (`convex_endpoint_bound`).
  3. Exact interval integral evaluations giving the constants `ln 4 / 4` and `(ln 2 + 3/2) / 4`.
  4. Full spectral enclosure `H/2 - (ln 4 / 4) T ≤ D ≤ H/2 + ((ln 2 + 3/2) / 4) T`
     from Frenkel's integral representation (`FrenkelIntegralRep`, cited to Frenkel 2023).
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Lemma 1: Penalized telescoping reduction -/

/-- **Lemma 1** (`lem:chain`): If at each telescoping step `i : Fin n` the local divergences
satisfy `D_E i - D_B i + γ * D_B i ≤ U` with `γ ≥ 0`, `∑ (D_E i - D_B i) = G`,
`∑ c i = L_B`, and `c i ≤ D_B i` (monotonicity of relative entropy under discarding `E_{<i}`),
then `G + γ * L_B ≤ n * U`. -/
theorem lemma1_telescoping {n : ℕ} {γ U G L_B : ℝ}
    (hγ : 0 ≤ γ)
    (D_E D_B c : Fin n → ℝ)
    (htelescope : ∑ i : Fin n, (D_E i - D_B i) = G)
    (hLB_sum : ∑ i : Fin n, c i = L_B)
    (hdpi : ∀ i : Fin n, c i ≤ D_B i)
    (hlocal : ∀ i : Fin n, D_E i - D_B i + γ * D_B i ≤ U) :
    G + γ * L_B ≤ (n : ℝ) * U := by
  have h1 : G + γ * L_B = ∑ i : Fin n, (D_E i - D_B i + γ * c i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htelescope, hLB_sum]
  rw [h1]
  calc ∑ i : Fin n, (D_E i - D_B i + γ * c i)
      ≤ ∑ i : Fin n, (D_E i - D_B i + γ * D_B i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_left (hdpi i) hγ
        linarith
    _ ≤ ∑ _i : Fin n, U := Finset.sum_le_sum fun i _ => hlocal i
    _ = (n : ℝ) * U := by simp

/-! ### Lemma 2: Weighted Cauchy–Schwarz for orthogonal projections -/

/-- For an orthogonal projection `P` (`Pᴴ = P`, `P * P = P`), the row squared-norm sum equals
the diagonal entry `(P i i).re`. -/
theorem proj_row_normSq_sum {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hH : P.IsHermitian) (hP : P * P = P) (i : Fin d) :
    ∑ j : Fin d, Complex.normSq (P i j) = (P i i).re := by
  have hii : (P * P) i i = P i i := by rw [hP]
  have hre := congrArg Complex.re hii
  rw [Matrix.mul_apply] at hre
  rw [← hre, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : P j i = star (P i j) := by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Weighted Cauchy–Schwarz for an orthogonal projection `P` and Hermitian `J` against diagonal
positive weights `w`: `|(Tr(P J)).re| ≤ √(T_W(J) · ∑_i w_i (P i i).re)`. -/
theorem trace_proj_mul_le_sqrt_arithForm {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (P J : Matrix (Fin d) (Fin d) ℂ)
    (hPH : P.IsHermitian) (hPP : P * P = P) (hJH : J.IsHermitian) :
    |((P * J).trace).re| ≤ Real.sqrt (arithForm w J * ∑ i : Fin d, w i * (P i i).re) := by
  have hT_nonneg : 0 ≤ arithForm w J := by
    unfold arithForm
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hw_pos : 0 < w i + w j := add_pos (hw i) (hw j)
    exact div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) hw_pos.le
  have hP_diag_nonneg : ∀ i, 0 ≤ (P i i).re := by
    intro i
    rw [← proj_row_normSq_sum P hPH hPP i]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hWP_nonneg : 0 ≤ ∑ i : Fin d, w i * (P i i).re :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hP_diag_nonneg i)
  -- Express |(Tr(P J)).re| ≤ ∑_{i,j} ‖P i j‖ * ‖J j i‖
  have hstep1 : |((P * J).trace).re| ≤ ∑ p : Fin d × Fin d, ‖P p.1 p.2‖ * ‖J p.2 p.1‖ := by
    have htr : ((P * J).trace).re = ∑ p : Fin d × Fin d, (P p.1 p.2 * J p.2 p.1).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type]
    rw [htr]
    calc |∑ p : Fin d × Fin d, (P p.1 p.2 * J p.2 p.1).re|
        ≤ ∑ p : Fin d × Fin d, |(P p.1 p.2 * J p.2 p.1).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin d × Fin d, ‖P p.1 p.2 * J p.2 p.1‖ :=
          Finset.sum_le_sum fun p _ => Complex.abs_re_le_norm _
      _ = ∑ p : Fin d × Fin d, ‖P p.1 p.2‖ * ‖J p.2 p.1‖ := by
          refine Finset.sum_congr rfl fun p _ => norm_mul _ _
  -- Apply Cauchy-Schwarz with weights √((w i + w j)/2) and 1/√((w i + w j)/2)
  have hcs :
      (∑ p : Fin d × Fin d, ‖P p.1 p.2‖ * ‖J p.2 p.1‖) ^ 2 ≤
      (∑ p : Fin d × Fin d, ‖P p.1 p.2‖ ^ 2 * ((w p.1 + w p.2) / 2)) *
      (∑ p : Fin d × Fin d, 2 * ‖J p.2 p.1‖ ^ 2 / (w p.1 + w p.2)) := by
    have hrew : ∀ p : Fin d × Fin d,
        ‖P p.1 p.2‖ * ‖J p.2 p.1‖ =
          (‖P p.1 p.2‖ * Real.sqrt ((w p.1 + w p.2) / 2)) *
          (‖J p.2 p.1‖ / Real.sqrt ((w p.1 + w p.2) / 2)) := by
      intro p
      have hpos : 0 < Real.sqrt ((w p.1 + w p.2) / 2) :=
        Real.sqrt_pos.mpr (by linarith [hw p.1, hw p.2])
      field_simp [hpos.ne']
    simp_rw [hrew]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖P p.1 p.2‖ * Real.sqrt ((w p.1 + w p.2) / 2))
      (fun p => ‖J p.2 p.1‖ / Real.sqrt ((w p.1 + w p.2) / 2))
    refine le_trans hsq (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hnn : 0 ≤ (w p.1 + w p.2) / 2 := by linarith [hw p.1, hw p.2]
      rw [mul_pow, Real.sq_sqrt hnn]
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hpos : 0 < (w p.1 + w p.2) / 2 := by linarith [hw p.1, hw p.2]
      rw [div_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
  -- Identify the first factor as ∑_i w_i (P i i).re
  have hfac1 :
      ∑ p : Fin d × Fin d, ‖P p.1 p.2‖ ^ 2 * ((w p.1 + w p.2) / 2) =
      ∑ i : Fin d, w i * (P i i).re := by
    have hsym : ∀ i j, ‖P i j‖ ^ 2 = ‖P j i‖ ^ 2 := by
      intro i j
      have hji : P j i = star (P i j) := by
        have := congrFun (congrFun hPH j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, norm_star]
    rw [Fintype.sum_prod_type]
    have hsplit :
        ∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * ((w i + w j) / 2) =
        (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w i / 2)) +
        (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w j / 2)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hswap :
        ∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w j / 2) =
        ∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w i / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [hswap]
    have hhalf :
        (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w i / 2)) +
        (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 * (w i / 2)) =
        ∑ i : Fin d, w i * ∑ j : Fin d, Complex.normSq (P i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_norm_sq]
      ring
    rw [hhalf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [proj_row_normSq_sum P hPH hPP i]
  -- Identify the second factor as arithForm w J
  have hfac2 :
      ∑ p : Fin d × Fin d, 2 * ‖J p.2 p.1‖ ^ 2 / (w p.1 + w p.2) = arithForm w J := by
    rw [Fintype.sum_prod_type]
    unfold arithForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : J j i = star (J i j) := by
      have := congrFun (congrFun hJH j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hji, norm_star, Complex.normSq_eq_norm_sq]
  -- Combine via square roots
  rw [hfac1, hfac2] at hcs
  have hsq_le : |((P * J).trace).re| ^ 2 ≤ arithForm w J * ∑ i : Fin d, w i * (P i i).re := by
    calc |((P * J).trace).re| ^ 2
        ≤ (∑ p : Fin d × Fin d, ‖P p.1 p.2‖ * ‖J p.2 p.1‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hstep1 2
      _ ≤ (∑ i : Fin d, w i * (P i i).re) * arithForm w J := hcs
      _ = arithForm w J * ∑ i : Fin d, w i * (P i i).re := mul_comm _ _
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Elementary quadratic maximization: `√(T x) - t x ≤ T / (4 t)` for `T ≥ 0`, `x ≥ 0`, `t > 0`. -/
theorem sqrt_mul_sub_le_div_four {T x t : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (ht : 0 < t) :
    Real.sqrt (T * x) - t * x ≤ T / (4 * t) := by
  have hsq : 0 ≤ (Real.sqrt T - 2 * t * Real.sqrt x) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (T * x) = Real.sqrt T * Real.sqrt x := Real.sqrt_mul hT x
  have h2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have h3 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h4 : 0 ≤ T - 4 * t * Real.sqrt (T * x) + 4 * t ^ 2 * x := by
    nlinarith [hsq, h1, h2, h3]
  have h4t : 0 < 4 * t := by linarith
  rw [le_div_iff₀ h4t]
  linarith

/-- Convexity endpoint interpolation for `F_-`: if `F_-` is convex on `[1/2, 1]` with
`F_-(1/2) ≤ T / 2` and `F_-(1) = 0`, then `F_-(t) ≤ T * (1 - t)` for all `t ∈ [1/2, 1]`. -/
theorem convex_endpoint_bound {F : ℝ → ℝ} {T : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 1) F)
    (hhalf : F (1 / 2) ≤ T / 2)
    (hone : F 1 = 0)
    {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    F t ≤ T * (1 - t) := by
  have ha : 0 ≤ 2 * (1 - t) := by linarith
  have hb : 0 ≤ 2 * t - 1 := by linarith
  have hab : 2 * (1 - t) + (2 * t - 1) = 1 := by ring
  have hcomb : (2 * (1 - t)) • (1 / 2 : ℝ) + (2 * t - 1) • (1 : ℝ) = t := by
    simp only [smul_eq_mul]; ring
  have hmem1 : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hmem2 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h := hconv.2 hmem1 hmem2 ha hb hab
  rw [hcomb, hone] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  calc F t ≤ 2 * (1 - t) * F (1 / 2) := h
    _ ≤ 2 * (1 - t) * (T / 2) := mul_le_mul_of_nonneg_left hhalf ha
    _ = T * (1 - t) := by ring

/-! ### Exact interval integrals for the two Lemma 2 constants -/

/-- `∫_0^3 1 / (4 (1 + t)) dt = ln 4 / 4`. -/
theorem integral_lemma2_lower_const :
    ∫ t in (0 : ℝ)..3, (1 : ℝ) / (4 * (1 + t)) = Real.log 4 / 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 3,
      HasDerivAt (fun x => Real.log (1 + x) / 4) (1 / (4 * (1 + t))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at ht
    have hpos : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using h1.log hpos
    have h3 : HasDerivAt (fun x => Real.log (1 + x) / 4) ((1 / (1 + t)) / 4) t := h2.div_const 4
    convert h3 using 1
    field_simp [hpos]
  have hint : IntervalIntegrable (fun t => (1 : ℝ) / (4 * (1 + t))) volume 0 3 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
    intro t ht; have : 0 < 4 * (1 + t) := by linarith [ht.1]
    exact this.ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- `∫_0^{1/2} 1 / (4 (1 - t)) dt = ln 2 / 4`. -/
theorem integral_lemma2_upper_part1 :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) / (4 * (1 - t)) = Real.log 2 / 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun x => -Real.log (1 - x) / 4) (1 / (4 * (1 - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hpos : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun x => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := h1.log hpos
    have h3 : HasDerivAt (fun x => -Real.log (1 - x) / 4) (-(-1 / (1 - t)) / 4) t :=
      h2.neg.div_const 4
    convert h3 using 1
    field_simp [hpos]
  have hint : IntervalIntegrable (fun t => (1 : ℝ) / (4 * (1 - t))) volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht; have : 0 < 4 * (1 - t) := by linarith [ht.2]
    exact this.ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  norm_num

/-- `∫_{1/2}^1 t dt = 3 / 8`. -/
theorem integral_lemma2_upper_part2 :
    ∫ t in (1 / 2 : ℝ)..1, t = 3 / 8 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun x => x ^ 2 / 2) t t := by
    intro t _
    have h1 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t) volume (1 / 2) 1 :=
    continuous_id.intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-! ### Full Lemma 2 from Frenkel's integral representation -/

/-- Cited Frenkel (2023, Thms. 6–7) integral representation for a pair of states `V = W + J`
with `W > 0` and `V ≤ 4 W`: expresses `D(V ‖ W)` and `H_W(J) / 2` in terms of `F_±(t) = Tr((±J - tW)_+)`. -/
structure FrenkelIntegralRep (D H T : ℝ) where
  Fpos : ℝ → ℝ
  Fneg : ℝ → ℝ
  Fpos_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 3, 0 ≤ Fpos t
  Fneg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Fneg t
  Fpos_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 3, Fpos t ≤ T / (4 * t)
  Fneg_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Fneg t ≤ T / (4 * t)
  Fneg_convex : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 1) Fneg
  Fneg_one : Fneg 1 = 0
  int_D_pos : IntervalIntegrable (fun t => Fpos t / (1 + t)) volume 0 3
  int_D_neg : IntervalIntegrable (fun t => Fneg t / (1 - t)) volume 0 1
  int_H_pos : IntervalIntegrable Fpos volume 0 3
  int_H_neg : IntervalIntegrable Fneg volume 0 1
  D_eq : D = (∫ t in (0 : ℝ)..3, Fpos t / (1 + t)) + (∫ t in (0 : ℝ)..1, Fneg t / (1 - t))
  H_eq : H / 2 = (∫ t in (0 : ℝ)..3, Fpos t) + (∫ t in (0 : ℝ)..1, Fneg t)

/-- **Lemma 2** (`lem:hess`, lower and upper spectral enclosure):
`H / 2 - (ln 4 / 4) T ≤ D ≤ H / 2 + ((ln 2 + 3/2) / 4) T`. -/
theorem lemma2_spectral_enclosure {D H T : ℝ} (hT : 0 ≤ T) (rep : FrenkelIntegralRep D H T) :
    H / 2 - (Real.log 4 / 4) * T ≤ D ∧ D ≤ H / 2 + ((Real.log 2 + 3 / 2) / 4) * T := by
  have hpos_eq_fn : ∀ t ∈ Set.uIcc (0 : ℝ) 3,
      rep.Fpos t * (t / (1 + t)) = rep.Fpos t - rep.Fpos t / (1 + t) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    field_simp [h1t]; ring
  have hneg_eq_fn : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      rep.Fneg t * (t / (1 - t)) = rep.Fneg t / (1 - t) - rep.Fneg t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    by_cases h1 : t = 1
    · subst h1; simp [rep.Fneg_one]
    · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      field_simp [h1t]; ring
  have hdiff_pos :
      (∫ t in (0 : ℝ)..3, rep.Fpos t * (t / (1 + t))) =
      (∫ t in (0 : ℝ)..3, rep.Fpos t) - (∫ t in (0 : ℝ)..3, rep.Fpos t / (1 + t)) := by
    rw [← intervalIntegral.integral_sub rep.int_H_pos rep.int_D_pos]
    exact intervalIntegral.integral_congr hpos_eq_fn
  have hdiff_neg :
      (∫ t in (0 : ℝ)..1, rep.Fneg t * (t / (1 - t))) =
      (∫ t in (0 : ℝ)..1, rep.Fneg t / (1 - t)) - (∫ t in (0 : ℝ)..1, rep.Fneg t) := by
    rw [← intervalIntegral.integral_sub rep.int_D_neg rep.int_H_neg]
    exact intervalIntegral.integral_congr hneg_eq_fn
  have hint_pos_diff : IntervalIntegrable (fun t => rep.Fpos t * (t / (1 + t))) volume 0 3 := by
    refine (rep.int_H_pos.sub rep.int_D_pos).congr ?_
    intro t ht
    exact (hpos_eq_fn t (Set.uIoc_subset_uIcc ht)).symm
  have hint_neg_all : IntervalIntegrable (fun t => rep.Fneg t * (t / (1 - t))) volume 0 1 := by
    refine (rep.int_D_neg.sub rep.int_H_neg).congr ?_
    intro t ht
    exact (hneg_eq_fn t (Set.uIoc_subset_uIcc ht)).symm
  have hpos_nonneg : 0 ≤ ∫ t in (0 : ℝ)..3, rep.Fpos t * (t / (1 + t)) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    exact mul_nonneg (rep.Fpos_nonneg t ht) (div_nonneg ht.1 (by linarith [ht.1]))
  have hneg_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, rep.Fneg t * (t / (1 - t)) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    by_cases h1 : t = 1
    · subst h1; simp [rep.Fneg_one]
    · exact mul_nonneg (rep.Fneg_nonneg t ht) (div_nonneg ht.1 (by linarith [ht.2]))
  -- Upper bound on ∫_0^3 Fpos(t) * (t / (1 + t)) dt ≤ (ln 4 / 4) * T
  have hpos_upper :
      (∫ t in (0 : ℝ)..3, rep.Fpos t * (t / (1 + t))) ≤ (Real.log 4 / 4) * T := by
    have hint_rhs : IntervalIntegrable (fun t => T * (1 / (4 * (1 + t)))) volume 0 3 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_)
      intro t ht; have : 0 < 4 * (1 + t) := by linarith [ht.1]
      exact this.ne'
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3)
      hint_pos_diff hint_rhs (fun t ht => by
        by_cases h0 : t = 0
        · subst h0; simp; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
          have h1t : 0 < 1 + t := by linarith
          have hb := rep.Fpos_bound t ⟨htpos, ht.2⟩
          calc rep.Fpos t * (t / (1 + t))
              ≤ (T / (4 * t)) * (t / (1 + t)) :=
                mul_le_mul_of_nonneg_right hb (div_nonneg htpos.le h1t.le)
            _ = T * (1 / (4 * (1 + t))) := by field_simp [htpos.ne', h1t.ne'])
    rw [intervalIntegral.integral_const_mul, integral_lemma2_lower_const] at hle
    linarith
  -- Upper bound on ∫_0^1 Fneg(t) * (t / (1 - t)) dt ≤ ((ln 2 + 3/2) / 4) * T
  have hneg_upper :
      (∫ t in (0 : ℝ)..1, rep.Fneg t * (t / (1 - t))) ≤ ((Real.log 2 + 3 / 2) / 4) * T := by
    have hmem : (1 / 2 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; constructor <;> norm_num
    have hint1 : IntervalIntegrable (fun t => rep.Fneg t * (t / (1 - t))) volume 0 (1 / 2) :=
      hint_neg_all.mono_set (Set.uIcc_subset_uIcc_left hmem)
    have hint2 : IntervalIntegrable (fun t => rep.Fneg t * (t / (1 - t))) volume (1 / 2) 1 :=
      hint_neg_all.mono_set (Set.uIcc_subset_uIcc_right hmem)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hp1 : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), rep.Fneg t * (t / (1 - t))) ≤
        (Real.log 2 / 4) * T := by
      have hint_rhs1 : IntervalIntegrable (fun t => T * (1 / (4 * (1 - t)))) volume 0 (1 / 2) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine continuousOn_const.mul (ContinuousOn.div continuousOn_const
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_)
        intro t ht; have : 0 < 4 * (1 - t) := by linarith [ht.2]
        exact this.ne'
      have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hint1 hint_rhs1 (fun t ht => by
          by_cases h0 : t = 0
          · subst h0; simp; linarith
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
            have h1t : 0 < 1 - t := by linarith [ht.2]
            have hb := rep.Fneg_bound t ⟨htpos, by linarith [ht.2]⟩
            calc rep.Fneg t * (t / (1 - t))
                ≤ (T / (4 * t)) * (t / (1 - t)) :=
                  mul_le_mul_of_nonneg_right hb (div_nonneg htpos.le h1t.le)
              _ = T * (1 / (4 * (1 - t))) := by field_simp [htpos.ne', h1t.ne'])
      rw [intervalIntegral.integral_const_mul, integral_lemma2_upper_part1] at hle
      linarith
    have hp2 : (∫ t in (1 / 2 : ℝ)..1, rep.Fneg t * (t / (1 - t))) ≤ (3 / 8) * T := by
      have hint_rhs2 : IntervalIntegrable (fun t : ℝ => T * t) volume (1 / 2) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hhalf : rep.Fneg (1 / 2) ≤ T / 2 := by
        have hb := rep.Fneg_bound (1 / 2) ⟨by norm_num, by norm_num⟩
        linarith
      have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        hint2 hint_rhs2 (fun t ht => by
          by_cases h1 : t = 1
          · subst h1; simp [rep.Fneg_one]; exact hT
          · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 h1)
            have htpos : 0 ≤ t := by linarith [ht.1]
            have hconv := convex_endpoint_bound rep.Fneg_convex hhalf rep.Fneg_one ht.1 ht.2
            calc rep.Fneg t * (t / (1 - t))
                ≤ (T * (1 - t)) * (t / (1 - t)) :=
                  mul_le_mul_of_nonneg_right hconv (div_nonneg htpos h1t.le)
              _ = T * t := by field_simp [h1t.ne'])
      rw [intervalIntegral.integral_const_mul, integral_lemma2_upper_part2] at hle
      linarith
    linarith
  have hD := rep.D_eq
  have hH := rep.H_eq
  constructor <;> linarith

end

end InfoTheory.PaperProofs.PauliHashingGap
