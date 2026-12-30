import InfoTheory.PaperProofs.PauliHashingGapSupport.PosPartTrace

/-!
# Lemma 2 for Actual Density Matrices

Proves **Lemma 2** (`lem:hess`) for actual finite-dimensional matrices `V, W : Matrix (Fin d) (Fin d) ℂ`
with `V ≥ 0`, `W > 0`, `Tr V = Tr W`, and `V ≤ 4 W`, conditional only on the cited
Frenkel (2023, Theorem 6) integral representation (`FrenkelDivIntegralAt V W`):

- Proves the quadratic counterpart `H_W(J) / 2 = ∫_0^3 F_+(t) dt + ∫_0^1 F_-(t) dt` unconditionally
  via the resolvent integral `∫_0^∞ Tr(Z_s^2) ds = H_W(J)`, Sylvester's law of inertia
  (`posEigCount_congr`), and Tonelli's theorem.
- Assembles `FrenkelIntegralRep` from `PosPartTrace.lean` and invokes `lemma2_spectral_enclosure`.
-/

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory intervalIntegral Filter Topology InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Scalar and eigenvalue helper lemmas for the quadratic integral identity -/

/-- Helper: finite sum of `lintegral` equals `lintegral` of finite sum. -/
theorem lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Exact improper integral `∫⁻ s in Ioi 0, 1 / ((a + s)(b + s)) = logDivDiff a b` for `a, b > 0`. -/
theorem lintegral_inv_mul_eq_logDivDiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / ((a + s) * (b + s))) =
      ENNReal.ofReal (logDivDiff a b) := by
  have hf_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / ((a + s) * (b + s)) := by
    intro s hs; have h1 : 0 < a + s := add_pos ha hs; have h2 : 0 < b + s := add_pos hb hs
    positivity
  have hcut : ∀ M : ℝ, 0 < M →
      ∫ s in (0 : ℝ)..M, 1 / ((a + s) * (b + s)) =
        if a = b then 1 / a - 1 / (a + M)
        else (Real.log ((a + M) / (b + M)) - Real.log (a / b)) / (b - a) := by
    intro M hM
    split_ifs with hab
    · subst hab
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
          HasDerivAt (fun x => -1 / (a + x)) (1 / ((a + s) * (a + s))) s := by
        intro s hs
        rw [Set.uIcc_of_le hM.le] at hs
        have hpos : a + s ≠ 0 := by linarith [hs.1]
        have h1 : HasDerivAt (fun x => a + x) 1 s := (hasDerivAt_id s).const_add a
        have h2 := (h1.inv hpos).neg
        convert h2 using 1
        · ext x; simp [div_eq_mul_inv]
        · field_simp [hpos]
      have hint : IntervalIntegrable (fun s => 1 / ((a + s) * (a + s))) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        refine ContinuousOn.div continuousOn_const
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) ?_
        intro s hs; exact (mul_pos (add_pos_of_pos_of_nonneg ha hs.1) (add_pos_of_pos_of_nonneg ha hs.1)).ne'
      rw [integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
          HasDerivAt (fun x => (Real.log (a + x) - Real.log (b + x)) / (b - a))
            (1 / ((a + s) * (b + s))) s := by
        intro s hs
        rw [Set.uIcc_of_le hM.le] at hs
        have ha' : a + s ≠ 0 := by linarith [hs.1]
        have hb' : b + s ≠ 0 := by linarith [hs.1]
        have h1 : HasDerivAt (fun x => Real.log (a + x)) (1 / (a + s)) s := by
          simpa using ((hasDerivAt_id s).const_add a).log ha'
        have h2 : HasDerivAt (fun x => Real.log (b + x)) (1 / (b + s)) s := by
          simpa using ((hasDerivAt_id s).const_add b).log hb'
        have h3 := (h1.sub h2).div_const (b - a)
        convert h3 using 1
        field_simp [ha', hb', hba]; ring
      have hint : IntervalIntegrable (fun s => 1 / ((a + s) * (b + s))) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        refine ContinuousOn.div continuousOn_const
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) ?_
        intro s hs; exact (mul_pos (add_pos_of_pos_of_nonneg ha hs.1) (add_pos_of_pos_of_nonneg hb hs.1)).ne'
      rw [integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [add_zero, add_zero, ← Real.log_div (by linarith) (by linarith),
        ← Real.log_div ha.ne' hb.ne']
      ring
  have htend : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..((n : ℝ) + 1), 1 / ((a + s) * (b + s)))
      atTop (nhds (logDivDiff a b)) := by
    have heq : (fun n : ℕ => ∫ s in (0 : ℝ)..((n : ℝ) + 1), 1 / ((a + s) * (b + s))) =
        fun n : ℕ => if a = b then 1 / a - 1 / (a + ((n : ℝ) + 1))
          else (Real.log ((a + ((n : ℝ) + 1)) / (b + ((n : ℝ) + 1))) - Real.log (a / b)) / (b - a) := by
      ext n; exact hcut ((n : ℝ) + 1) (by positivity)
    rw [heq]
    unfold logDivDiff
    split_ifs with hab
    · subst hab
      have h0 : Tendsto (fun n : ℕ => 1 / (a + ((n : ℝ) + 1))) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_left _ a
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hrat : Tendsto (fun n : ℕ => (a + ((n : ℝ) + 1)) / (b + ((n : ℝ) + 1))) atTop (nhds 1) := by
        have hrew : ∀ n : ℕ, (a + ((n : ℝ) + 1)) / (b + ((n : ℝ) + 1)) =
            1 + (a - b) / (b + ((n : ℝ) + 1)) := by
          intro n; have hden : b + ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
        simp_rw [hrew]
        have h0 : Tendsto (fun n : ℕ => (a - b) / (b + ((n : ℝ) + 1))) atTop (nhds 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_atTop_add_const_left _ b
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add h0
      have hlog : Tendsto (fun n : ℕ => Real.log ((a + ((n : ℝ) + 1)) / (b + ((n : ℝ) + 1))))
          atTop (nhds 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
        simpa [Function.comp_def, Real.log_one] using h
      have hlim := (hlog.sub (tendsto_const_nhds (x := Real.log (a / b)))).div_const (b - a)
      have htarget : (0 - Real.log (a / b)) / (b - a) = (Real.log a - Real.log b) / (a - b) := by
        rw [Real.log_div ha.ne' hb.ne']; field_simp [hba, sub_ne_zero.mpr hab]; ring
      rwa [htarget] at hlim
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx; rcases exists_nat_gt x with ⟨n, hn⟩; exact ⟨n, hx, by linarith⟩
    · rintro ⟨_, hx, _⟩; exact hx
  have hsup : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / ((a + s) * (b + s))) =
      ⨆ n : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (1 / ((a + s) * (b + s))) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
      Set.indicator (Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) (fun s => ENNReal.ofReal (1 / ((a + s) * (b + s))))
    have hg_meas : ∀ n, Measurable (g n) := fun n =>
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div ((measurable_const.add measurable_id).mul (measurable_const.add measurable_id)))).indicator
        measurableSet_Ioc
    have hg_mono : Monotone g := by
      intro m n hmn s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) ((m : ℝ) + 1)
      · have hs' : s ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) :=
          Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1) hs
        simp [g, hs, hs']
      · simp [g, hs]
    have hg_sup : (⨆ n, g n) = Set.indicator (Set.Ioi (0 : ℝ))
        (fun s => ENNReal.ofReal (1 / ((a + s) * (b + s)))) := by
      ext s
      rw [iSup_apply]
      by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          by_cases hsn : s ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1)
          · simp [g, hsn]
          · simp [g, hsn]
        · rcases exists_nat_gt s with ⟨n, hn⟩
          have hsn : s ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) := ⟨hs, by linarith⟩
          calc ENNReal.ofReal (1 / ((a + s) * (b + s))) = g n s := by simp [g, hsn]
            _ ≤ ⨆ k, g k s := le_iSup (fun k => g k s) n
      · rw [Set.indicator_of_notMem hs]
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have hsn : s ∉ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) := fun h => hs h.1
        simp [g, hsn]
    rw [← lintegral_indicator measurableSet_Ioi, ← hg_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hg_meas hg_mono]
    congr 1; ext n; exact lintegral_indicator measurableSet_Ioc _
  have hlint_eq : ∀ n : ℕ,
      ∫⁻ s in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (1 / ((a + s) * (b + s))) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..((n : ℝ) + 1), 1 / ((a + s) * (b + s))) := by
    intro n
    have hint : IntegrableOn (fun s => 1 / ((a + s) * (b + s))) (Set.Ioc 0 ((n : ℝ) + 1)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) ?_
      intro s hs; exact (mul_pos (add_pos_of_pos_of_nonneg ha hs.1) (add_pos_of_pos_of_nonneg hb hs.1)).ne'
    have hae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) ((n : ℝ) + 1)))]
        (fun s => 1 / ((a + s) * (b + s))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hf_nn s hs.1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae,
      intervalIntegral.integral_of_le (by positivity)]
  have hlint_tend : Tendsto (fun n : ℕ => ∫⁻ s in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (1 / ((a + s) * (b + s)))) atTop
      (nhds (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / ((a + s) * (b + s))))) := by
    rw [hsup]
    exact tendsto_atTop_iSup fun m n hmn =>
      lintegral_mono_set (Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
  simp_rw [hlint_eq] at hlint_tend
  exact tendsto_nhds_unique hlint_tend ((ENNReal.continuous_ofReal.tendsto _).comp htend)

/-- Scalar half-square integral identity for `μ ∈ [-1, 3]`:
`μ^2 / 2 = (∫_0^3 (if t < μ then t else 0) dt) + (∫_0^1 (if t < -μ then t else 0) dt)`. -/
theorem half_sq_eq_indicator_lintegral {μ : ℝ} (hlo : -1 ≤ μ) (hhi : μ ≤ 3) :
    ENNReal.ofReal (μ ^ 2 / 2) =
      (∫⁻ t in Set.Ioc (0 : ℝ) 3, if t < μ then ENNReal.ofReal t else 0) +
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, if t < -μ then ENNReal.ofReal t else 0) := by
  have hint_t : ∀ c : ℝ, 0 ≤ c →
      ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t = ENNReal.ofReal (c ^ 2 / 2) := by
    intro c hc
    have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t =
        ∫⁻ t in Set.Ioc (0 : ℝ) c, ENNReal.ofReal t :=
      MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc
    rw [hIoo]
    have hint : IntegrableOn (fun t : ℝ => t) (Set.Ioc 0 c) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) c))] (fun t : ℝ => t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact ht.1.le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae,
      ← intervalIntegral.integral_of_le hc]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) c, HasDerivAt (fun x => x ^ 2 / 2) t t := fun t _ => by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable _ _)]
    norm_num
  have hind : ∀ (b c : ℝ), 0 ≤ c → c ≤ b →
      (∫⁻ t in Set.Ioc (0 : ℝ) b, if t < c then ENNReal.ofReal t else 0) =
        ENNReal.ofReal (c ^ 2 / 2) := by
    intro b c hc hcb
    have hrew : (fun t : ℝ => if t < c then ENNReal.ofReal t else 0) =
        Set.indicator (Set.Iio c) (fun t => ENNReal.ofReal t) := by
      ext t; simp [Set.indicator]
    have hset : Set.Ioc (0 : ℝ) b ∩ Set.Iio c = Set.Ioo 0 c := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · intro ⟨⟨h0, _⟩, hlt⟩; exact ⟨h0, hlt⟩
      · intro ⟨h0, hlt⟩; exact ⟨⟨h0, hlt.le.trans hcb⟩, hlt⟩
    rw [hrew, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset, hint_t c hc]
  have hzero_int : ∀ (b c : ℝ), c ≤ 0 →
      (∫⁻ t in Set.Ioc (0 : ℝ) b, if t < c then ENNReal.ofReal t else 0) = 0 := by
    intro b c hc
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ≥0∞))]
    · simp
    · intro t ht; simp [not_lt.mpr (hc.trans ht.1.le)]
  by_cases hμ : 0 ≤ μ
  · rw [hind 3 μ hμ hhi, hzero_int 1 (-μ) (by linarith), add_zero]
  · push_neg at hμ
    rw [hzero_int 3 μ hμ.le, hind 1 (-μ) (by linarith) (by linarith), zero_add, neg_sq]

/-- Positive-part integral over `s ∈ (0, ∞)` for a single eigenvalue `lam` and `t > 0`:
`∫⁻ s in Ioi 0, (if t * s < lam then ENNReal.ofReal t else 0) = ENNReal.ofReal (max lam 0)`. -/
theorem lintegral_indicator_mul_eq_posPart {lam t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioi (0 : ℝ), (if t * s < lam then ENNReal.ofReal t else 0) =
      ENNReal.ofReal (max lam 0) := by
  by_cases hlam : lam ≤ 0
  · rw [max_eq_right hlam, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞))]
    · simp
    · intro s hs
      have hts : 0 < t * s := mul_pos ht hs
      simp [not_lt.mpr (hlam.trans hts.le)]
  · push_neg at hlam
    rw [max_eq_left hlam.le]
    have hset : Set.Ioi (0 : ℝ) ∩ {s : ℝ | t * s < lam} = Set.Ioo (0 : ℝ) (lam / t) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_Ioo]
      constructor
      · intro ⟨hs0, hts⟩; exact ⟨hs0, (lt_div_iff₀' ht).mpr hts⟩
      · intro ⟨hs0, hsl⟩; exact ⟨hs0, (lt_div_iff₀' ht).mp hsl⟩
    have hrew : (fun s : ℝ => if t * s < lam then ENNReal.ofReal t else 0) =
        Set.indicator {s : ℝ | t * s < lam} (fun _ => ENNReal.ofReal t) := by
      ext s; simp [Set.indicator]
    have hmeas_lt : MeasurableSet {s : ℝ | t * s < lam} :=
      measurableSet_lt (measurable_const.mul measurable_id) measurable_const
    rw [hrew, lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
      Set.inter_comm, hset, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']

/-- Shift of eigenvalues under `A - c • 1`: `posEigCount (A - c • 1)` counts eigenvalues `> c`. -/
theorem posEigCount_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : ℝ) :
    posEigCount (A - (c : ℂ) • 1) = (Finset.univ.filter fun k : Fin d => c < hA.eigenvalues k).card := by
  have hAc : (A - (c : ℂ) • 1).IsHermitian := by
    apply hA.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one]
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hAspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ))
  have hAc_eq : A - (c : ℂ) • 1 = U * D * Uᴴ := by
    conv_lhs => rw [hAspec]
    have h1 : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d => (c : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin d => (c : ℂ)) = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h]
  have hDH : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hchar : (A - (c : ℂ) • 1).charpoly = D.charpoly := by
    rw [hAc_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
  have hmult := hermitian_eigenvalues_multiset_eq_of_charpoly_eq hAc hDH hchar
  have hD_mult : Multiset.map hDH.eigenvalues Finset.univ.val =
      Multiset.map (fun i : Fin d => hA.eigenvalues i - c) Finset.univ.val := by
    have hDchar : D.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C ((hA.eigenvalues i - c : ℝ) : ℂ)) :=
      Matrix.charpoly_diagonal _
    have hDchar2 : D.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ)) := by
      let UD : Matrix (Fin d) (Fin d) ℂ := hDH.eigenvectorUnitary
      have hUD'UD : UDᴴ * UD = 1 := Matrix.mem_unitaryGroup_iff'.mp hDH.eigenvectorUnitary.2
      have hspecD : D = UD * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ)) * UDᴴ := by
        have h := hDH.spectral_theorem
        simpa [UD, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      calc D.charpoly = (UD * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ)) * UDᴴ).charpoly := by
            conv_lhs => rw [hspecD]
        _ = (Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ))).charpoly := by
            rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUD'UD, Matrix.one_mul]
        _ = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ)) := Matrix.charpoly_diagonal _
    have hroots : (∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ))).roots =
        (∏ i : Fin d, (Polynomial.X - Polynomial.C ((hA.eigenvalues i - c : ℝ) : ℂ))).roots := by
      rw [← hDchar2, hDchar]
    have hroots_eq : ∀ f : Fin d → ℝ,
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
          Multiset.map (fun i : Fin d => (f i : ℂ)) Finset.univ.val := by
      intro f
      rw [Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C]
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    rw [hroots_eq, hroots_eq] at hroots
    have hmap : Multiset.map Complex.ofReal (Multiset.map hDH.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal (Multiset.map (fun i : Fin d => hA.eigenvalues i - c) Finset.univ.val) := by
      rw [Multiset.map_map, Multiset.map_map]; exact hroots
    exact Multiset.map_injective Complex.ofReal_injective hmap
  rw [posEigCount_eq hAc]
  have h1 : (Finset.univ.filter fun k : Fin d => 0 < hAc.eigenvalues k).card =
      (Multiset.filter (fun x : ℝ => 0 < x) (Multiset.map hAc.eigenvalues Finset.univ.val)).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have h2 : (Finset.univ.filter fun k : Fin d => c < hA.eigenvalues k).card =
      (Multiset.filter (fun x : ℝ => 0 < x)
        (Multiset.map (fun i : Fin d => hA.eigenvalues i - c) Finset.univ.val)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    change (Multiset.filter (fun k : Fin d => c < hA.eigenvalues k) Finset.univ.val).card = _
    congr 1; exact Multiset.filter_congr fun k _ => by simp [sub_pos]
  rw [h1, hmult, hD_mult, ← h2]

/-- Lower semicontinuity / measurability of `(s, t) ↦ posEigCount (M(s, t))` for a continuous
family of Hermitian matrices `M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ`. -/
theorem measurable_posEigCount_of_continuous {d : ℕ} {M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hM_cont : Continuous M) (hM_H : ∀ x, (M x).IsHermitian) :
    Measurable (fun x : ℝ × ℝ => (posEigCount (M x) : ℝ≥0∞)) := by
  -- Suffices to show each superlevel set {x | k ≤ posEigCount (M x)} is open.
  have hopen : ∀ k : ℕ, IsOpen {x : ℝ × ℝ | k ≤ posEigCount (M x)} := by
    intro k
    rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    by_cases hk0 : k = 0
    · refine ⟨Set.univ, fun _ _ => by simp [hk0], isOpen_univ, Set.mem_univ _⟩
    have hA := hM_H x₀
    let S_pos := Finset.univ.filter fun i : Fin d => 0 < hA.eigenvalues i
    have hScard : k ≤ S_pos.card := by simpa [posEigCount_eq hA] using hx₀
    have hSne : S_pos.Nonempty := Finset.card_pos.mp (by omega)
    let lam_min := S_pos.inf' hSne hA.eigenvalues
    have hlam_pos : 0 < lam_min := by
      rw [Finset.lt_inf'_iff]; intro i hi; exact (Finset.mem_filter.mp hi).2
    let δ : ℝ := lam_min / (2 * ((d : ℝ) + 1) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    -- Open ball around x₀ where every entry of M x - M x₀ has norm < δ.
    let U : Set (ℝ × ℝ) := {x | ∀ i j : Fin d, ‖M x i j - M x₀ i j‖ < δ}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i : Fin d, ⋂ j : Fin d, {x | ‖M x i j - M x₀ i j‖ < δ} := by
        ext x; simp [U]
      rw [hU_eq]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      have hcont_ij : Continuous (fun x => ‖M x i j - M x₀ i j‖) :=
        (((continuous_apply j).comp ((continuous_apply i).comp hM_cont)).sub continuous_const).norm
      exact isOpen_lt hcont_ij continuous_const
    have hx₀U : x₀ ∈ U := fun i j => by simpa using hδ_pos
    refine ⟨U, ?_, hU_open, hx₀U⟩
    intro x hx
    have hB := hM_H x
    -- Show S_pos-eigenspace of M x₀ is strictly positive for M x, so posEigCount (M x) ≥ S_pos.card ≥ k.
    let UA : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
    let UB : Matrix (Fin d) (Fin d) ℂ := hB.eigenvectorUnitary
    have hUA'UA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    have hUB'UB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
    let colA : Fin d → (Fin d → ℂ) := fun i r => UA r i
    let colB : Fin d → (Fin d → ℂ) := fun j r => UB r j
    let T_nonpos := Finset.univ.filter fun j : Fin d => hB.eigenvalues j ≤ 0
    let V : Submodule ℂ (Fin d → ℂ) :=
      Submodule.span ℂ (colA '' (S_pos : Set (Fin d)))
    let W : Submodule ℂ (Fin d → ℂ) :=
      Submodule.span ℂ (colB '' (T_nonpos : Set (Fin d)))
    have hdisj : V ⊓ W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      by_contra hv0
      have hAspec : M x₀ = UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * UAᴴ := by
        have h := hA.spectral_theorem
        simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      let c : Fin d → ℂ := UAᴴ.mulVec v
      have hv_normSq : ∑ i : Fin d, Complex.normSq (v i) = ∑ i : Fin d, Complex.normSq (c i) := by
        have h1 : star v ⬝ᵥ v = star c ⬝ᵥ c := by
          have hUAUA' : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
          have : star c ⬝ᵥ c = star v ⬝ᵥ (UA * UAᴴ).mulVec v := by
            dsimp [c]
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
          rw [this, hUAUA', Matrix.one_mulVec]
        have hre := congrArg Complex.re h1
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hre
        exact hre
      have hvn_pos : 0 < ∑ i : Fin d, Complex.normSq (v i) := by
        have hex : ∃ i, v i ≠ 0 := by
          by_contra h; push_neg at h; exact hv0 (funext h)
        rcases hex with ⟨i, hi⟩
        exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
      have hc_zero : ∀ i ∉ S_pos, c i = 0 := by
        intro i hi
        refine Submodule.span_induction (p := fun w _ => (UAᴴ.mulVec w) i = 0) ?_ ?_ ?_ ?_ hvV
        · rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          have hcol : (UAᴴ.mulVec (colA j)) i = (UAᴴ * UA) i j := by
            simp [colA, Matrix.mulVec, Matrix.mul_apply, dotProduct]
          rw [hcol, hUA'UA, Matrix.one_apply_ne hij]
        · simp
        · intro a b _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
        · intro a w _ hw; rw [Matrix.mulVec_smul, Pi.smul_apply, hw, smul_zero]
      have hA_ge : lam_min * ∑ i : Fin d, Complex.normSq (v i) ≤ (star v ⬝ᵥ (M x₀).mulVec v).re := by
        have hc_eq : star v ⬝ᵥ (M x₀).mulVec v =
            ∑ i : Fin d, ((Complex.normSq (c i) : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by
          conv_lhs => rw [hAspec]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change star v ⬝ᵥ UA.mulVec ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c) = _
          have hdot : star v ⬝ᵥ UA.mulVec ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c) =
              star c ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c := by
            rw [Matrix.dotProduct_mulVec]
            congr 1; ext j
            simp [c, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hdot]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          calc (starRingEnd ℂ) (c i) * ((hA.eigenvalues i : ℂ) * c i)
              = ((starRingEnd ℂ) (c i) * c i) * (hA.eigenvalues i : ℂ) := by ring
            _ = ((Complex.normSq (c i) : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by
                rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        rw [hc_eq, Complex.re_sum, hv_normSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S_pos
        · simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          have hle : lam_min ≤ hA.eigenvalues i := Finset.inf'_le _ hi
          nlinarith [Complex.normSq_nonneg (c i)]
        · simp [hc_zero i hi]
      have hdiff_lt : |(star v ⬝ᵥ (M x - M x₀).mulVec v).re| <
          (lam_min / 2) * ∑ i : Fin d, Complex.normSq (v i) := by
        let N := ∑ i : Fin d, Complex.normSq (v i)
        have hvi_le : ∀ i : Fin d, ‖v i‖ ≤ Real.sqrt N := by
          intro i
          rw [Real.le_sqrt (norm_nonneg _) hvn_pos.le, ← Complex.normSq_eq_norm_sq]
          exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        have h1 : |(star v ⬝ᵥ (M x - M x₀).mulVec v).re| ≤
            ∑ i : Fin d, ∑ j : Fin d, ‖v i‖ * ‖M x i j - M x₀ i j‖ * ‖v j‖ := by
          have hexp : (star v ⬝ᵥ (M x - M x₀).mulVec v).re =
              ∑ i : Fin d, ∑ j : Fin d, (star (v i) * (M x i j - M x₀ i j) * v j).re := by
            simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply,
              Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
          rw [hexp]
          calc |∑ i : Fin d, ∑ j : Fin d, (star (v i) * (M x i j - M x₀ i j) * v j).re|
              ≤ ∑ i : Fin d, |∑ j : Fin d, (star (v i) * (M x i j - M x₀ i j) * v j).re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin d, ∑ j : Fin d, |(star (v i) * (M x i j - M x₀ i j) * v j).re| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖star (v i) * (M x i j - M x₀ i j) * v j‖ :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Complex.abs_re_le_norm _
            _ = ∑ i : Fin d, ∑ j : Fin d, ‖v i‖ * ‖M x i j - M x₀ i j‖ * ‖v j‖ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_mul, norm_star]
        have h2 : ∑ i : Fin d, ∑ j : Fin d, ‖v i‖ * ‖M x i j - M x₀ i j‖ * ‖v j‖ ≤
            (d : ℝ) ^ 2 * δ * N := by
          calc ∑ i : Fin d, ∑ j : Fin d, ‖v i‖ * ‖M x i j - M x₀ i j‖ * ‖v j‖
              ≤ ∑ _i : Fin d, ∑ _j : Fin d, Real.sqrt N * δ * Real.sqrt N := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have hlt := (hx i j).le
                have hi := hvi_le i
                have hj := hvi_le j
                have hsn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
                calc ‖v i‖ * ‖M x i j - M x₀ i j‖ * ‖v j‖
                    ≤ Real.sqrt N * δ * ‖v j‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul hi hlt (norm_nonneg _) hsn) (norm_nonneg _)
                  _ ≤ Real.sqrt N * δ * Real.sqrt N :=
                      mul_le_mul_of_nonneg_left hj (mul_nonneg hsn hδ_pos.le)
            _ = (d : ℝ) * ((d : ℝ) * (Real.sqrt N * δ * Real.sqrt N)) := by simp
            _ = (d : ℝ) ^ 2 * δ * N := by
                have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hvn_pos.le
                calc (d : ℝ) * ((d : ℝ) * (Real.sqrt N * δ * Real.sqrt N))
                    = (d : ℝ) ^ 2 * δ * (Real.sqrt N * Real.sqrt N) := by ring
                  _ = (d : ℝ) ^ 2 * δ * N := by rw [hsq]
        have h3 : (d : ℝ) ^ 2 * δ < lam_min / 2 := by
          unfold δ
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          have hd1 : (d : ℝ) ^ 2 < ((d : ℝ) + 1) ^ 2 := by nlinarith
          have hpos2 : 0 < 2 * ((d : ℝ) + 1) ^ 2 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos2]
          nlinarith
        have h4 : (d : ℝ) ^ 2 * δ * N < (lam_min / 2) * N :=
          mul_lt_mul_of_pos_right h3 hvn_pos
        linarith
      have hB_pos : 0 < (star v ⬝ᵥ (M x).mulVec v).re := by
        have hsplit : star v ⬝ᵥ (M x).mulVec v =
            star v ⬝ᵥ (M x₀).mulVec v + star v ⬝ᵥ (M x - M x₀).mulVec v := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
        rw [hsplit, Complex.add_re]
        have habs := neg_abs_le (star v ⬝ᵥ (M x - M x₀).mulVec v).re
        nlinarith
      have hB_nonpos : (star v ⬝ᵥ (M x).mulVec v).re ≤ 0 := by
        have hBspec : M x = UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * UBᴴ := by
          have h := hB.spectral_theorem
          simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using h
        let cB : Fin d → ℂ := UBᴴ.mulVec v
        have hcB_eq : star v ⬝ᵥ (M x).mulVec v =
            ∑ j : Fin d, ((Complex.normSq (cB j) : ℝ) : ℂ) * (hB.eigenvalues j : ℂ) := by
          conv_lhs => rw [hBspec]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change star v ⬝ᵥ UB.mulVec ((Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB) = _
          have hdot : star v ⬝ᵥ UB.mulVec ((Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB) =
              star cB ⬝ᵥ (Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB := by
            rw [Matrix.dotProduct_mulVec]
            congr 1; ext j
            simp [cB, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hdot]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc (starRingEnd ℂ) (cB j) * ((hB.eigenvalues j : ℂ) * cB j)
              = ((starRingEnd ℂ) (cB j) * cB j) * (hB.eigenvalues j : ℂ) := by ring
            _ = ((Complex.normSq (cB j) : ℝ) : ℂ) * (hB.eigenvalues j : ℂ) := by
                rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        have hcB_zero : ∀ j ∉ T_nonpos, cB j = 0 := by
          intro j hj
          refine Submodule.span_induction (p := fun w _ => (UBᴴ.mulVec w) j = 0) ?_ ?_ ?_ ?_ hvW
          · rintro _ ⟨k, hk, rfl⟩
            have hjk : j ≠ k := fun h => hj (h ▸ hk)
            have hcol : (UBᴴ.mulVec (colB k)) j = (UBᴴ * UB) j k := by
              simp [colB, Matrix.mulVec, Matrix.mul_apply, dotProduct]
            rw [hcol, hUB'UB, Matrix.one_apply_ne hjk]
          · simp
          · intro a b _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
          · intro a w _ hw; rw [Matrix.mulVec_smul, Pi.smul_apply, hw, smul_zero]
        rw [hcB_eq, Complex.re_sum]
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hj : j ∈ T_nonpos
        · simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (Finset.mem_filter.mp hj).2
        · simp [hcB_zero j hj]
      linarith
    have hfin_V : Module.finrank ℂ V = S_pos.card := by
      have hli : LinearIndependent ℂ (fun i : S_pos => colA i.1) :=
        unitary_cols_linearIndependent hUA'UA S_pos
      have hspan : V = Submodule.span ℂ (Set.range (fun i : S_pos => colA i.1)) := by
        dsimp [V]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hfin_W : Module.finrank ℂ W = T_nonpos.card := by
      have hli : LinearIndependent ℂ (fun j : T_nonpos => colB j.1) :=
        unitary_cols_linearIndependent hUB'UB T_nonpos
      have hspan : W = Submodule.span ℂ (Set.range (fun j : T_nonpos => colB j.1)) := by
        dsimp [W]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hsum_le : Module.finrank ℂ V + Module.finrank ℂ W ≤ d := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hdisj, finrank_bot, add_zero] at hmod
      have hle : Module.finrank ℂ ↥(V ⊔ W) ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
      rw [Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hle
      omega
    have hpart : (Finset.univ.filter fun j : Fin d => 0 < hB.eigenvalues j).card + T_nonpos.card = d := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun j : Fin d => 0 < hB.eigenvalues j)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    change k ≤ posEigCount (M x)
    rw [posEigCount_eq hB]
    omega
  -- Measurability of a ℕ-valued function whose superlevel sets {x | k ≤ f x} are open.
  have hmeas_nat : Measurable (fun x : ℝ × ℝ => posEigCount (M x)) := by
    intro s _
    have hpre : (fun x : ℝ × ℝ => posEigCount (M x)) ⁻¹' s =
        ⋃ k ∈ s, ({x | k ≤ posEigCount (M x)} \ {x | k + 1 ≤ posEigCount (M x)}) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · intro hx; exact ⟨posEigCount (M x), hx, le_rfl, by omega⟩
      · rintro ⟨k, hk, h1, h2⟩; have : posEigCount (M x) = k := by omega
        rwa [this]
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable s) fun k _ =>
      (hopen k).measurableSet.diff (hopen (k + 1)).measurableSet
  exact (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp hmeas_nat

/-! ### Quadratic counterpart of Frenkel's integral representation -/

/-- **Quadratic integral identity** (Lemma 2, proved unconditionally):
for diagonal `W = diag(w)` with `w_i > 0` and Hermitian `J` satisfying `-W ≤ J ≤ 3 W`,
`bkmForm w J / 2 = (∫ t in 0..3, F_+(t)) + (∫ t in 0..1, F_-(t))`. -/
theorem bkmForm_half_eq_integral_posPartTrace {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J.IsHermitian)
    (hlo : (Matrix.diagonal (fun i => (w i : ℂ)) + J).PosSemidef)
    (hhi : ((3 : ℂ) • Matrix.diagonal (fun i => (w i : ℂ)) - J).PosSemidef) :
    let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
    bkmForm w J / 2 =
      (∫ t in (0 : ℝ)..3, posPartTrace (J - (t : ℂ) • W)) +
      (∫ t in (0 : ℝ)..1, posPartTrace (-J - (t : ℂ) • W)) := by
  intro W
  have hW_psd : W.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i
    rw [Complex.le_def]; exact ⟨(hw i).le, rfl⟩
  -- Define Z_s = (W + s I)^{-1/2} J (W + s I)^{-1/2} for s > 0.
  let Ds (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (w i + s))⁻¹ : ℝ) : ℂ))
  let DsInv (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (w i + s) : ℝ) : ℂ))
  let Zs (s : ℝ) : Matrix (Fin d) (Fin d) ℂ := Ds s * J * Ds s
  have hDs_H : ∀ s, (Ds s).IsHermitian := fun s => by
    ext i j; by_cases h : i = j
    · subst h; simp [Ds]
    · simp [Ds, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDsInv_H : ∀ s, (DsInv s).IsHermitian := fun s => by
    ext i j; by_cases h : i = j
    · subst h; simp [DsInv]
    · simp [DsInv, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hZs_H : ∀ s, (Zs s).IsHermitian := fun s => by
    change (Ds s * J * Ds s).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (hDs_H s).eq, hJ.eq, Matrix.mul_assoc]
  have hDs_inv : ∀ s, 0 < s → DsInv s * Ds s = 1 ∧ Ds s * DsInv s = 1 := by
    intro s hs
    have h1 : DsInv s * Ds s = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h
        have hpos : 0 < Real.sqrt (w i + s) := Real.sqrt_pos.mpr (add_pos (hw i) hs)
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
      · simp [h]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hDsInv_sq : ∀ s, 0 < s → DsInv s * DsInv s = W + (s : ℂ) • 1 := by
    intro s hs
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h
      have hnn : 0 ≤ w i + s := (add_pos (hw i) hs).le
      simp only [W, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hsq : Real.sqrt (w i + s) * Real.sqrt (w i + s) = w i + s := Real.mul_self_sqrt hnn
      exact_mod_cast hsq
    · simp [W, h]
  -- Pointwise identity for each s > 0:
  -- ENNReal.ofReal (((Zs s * Zs s).trace).re / 2) =
  --   (∫⁻ t in Ioc 0 3, ENNReal.ofReal t * posEigCount ((J - t • W) - (t * s) • 1)) +
  --   (∫⁻ t in Ioc 0 1, ENNReal.ofReal t * posEigCount ((-J - t • W) - (t * s) • 1))
  have hpoint : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) / ((w i + s) * (w j + s))) / 2) =
      (∫⁻ t in Set.Ioc (0 : ℝ) 3, ENNReal.ofReal t * (posEigCount ((J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞)) +
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t * (posEigCount ((-J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞)) := by
    intro s hs
    have htr_eq : ((Zs s * Zs s).trace).re =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) / ((w i + s) * (w j + s)) := by
      have hZs_ent : ∀ a b : Fin d,
          Zs s a b = (((Real.sqrt (w a + s))⁻¹ : ℝ) : ℂ) * J a b * (((Real.sqrt (w b + s))⁻¹ : ℝ) : ℂ) := by
        intro a b; simp [Zs, Ds, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, hZs_ent]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : J j i = star (J i j) := by
        have := congrFun (congrFun hJ.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, Complex.star_def]
      have hwi : 0 < w i + s := add_pos (hw i) hs
      have hwj : 0 < w j + s := add_pos (hw j) hs
      have hre : ((((Real.sqrt (w i + s))⁻¹ : ℝ) : ℂ) * J i j * (((Real.sqrt (w j + s))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (w j + s))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (J i j) * (((Real.sqrt (w i + s))⁻¹ : ℝ) : ℂ))).re =
          Complex.normSq (J i j) * ((Real.sqrt (w i + s))⁻¹ ^ 2 * (Real.sqrt (w j + s))⁻¹ ^ 2) := by
        have h1 : (((Real.sqrt (w i + s))⁻¹ : ℝ) : ℂ) * J i j * (((Real.sqrt (w j + s))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (w j + s))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (J i j) * (((Real.sqrt (w i + s))⁻¹ : ℝ) : ℂ)) =
            (J i j * (starRingEnd ℂ) (J i j)) *
            ((((Real.sqrt (w i + s))⁻¹ ^ 2 * (Real.sqrt (w j + s))⁻¹ ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h1, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, inv_pow, inv_pow, Real.sq_sqrt hwi.le, Real.sq_sqrt hwj.le]
      field_simp [hwi.ne', hwj.ne']
    have htr_eig : ((Zs s * Zs s).trace).re = ∑ k : Fin d, ((hZs_H s).eigenvalues k) ^ 2 := by
      let U : Matrix (Fin d) (Fin d) ℂ := (hZs_H s).eigenvectorUnitary
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (hZs_H s).eigenvectorUnitary.2
      have hspec : Zs s = U * Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * Uᴴ := by
        have h := (hZs_H s).spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      have hsq : Zs s * Zs s = U * Matrix.diagonal (fun k => (((hZs_H s).eigenvalues k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hspec]
        calc (U * Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) *
              Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ))) * Uᴴ := by
              rw [hU'U]; simp [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => (((hZs_H s).eigenvalues k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]; congr 2; ext k; simp [sq]
      rw [hsq, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
    -- Eigenvalue bounds -1 ≤ λ_k(Z_s) ≤ 3
    have heig_bounds : ∀ k : Fin d, -1 ≤ (hZs_H s).eigenvalues k ∧ (hZs_H s).eigenvalues k ≤ 3 := by
      have hsI : ((s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.conjTranspose_one], fun x => ?_⟩
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hsC : (0 : ℂ) ≤ (s : ℂ) := by rw [Complex.le_def]; exact ⟨hs.le, rfl⟩
        exact mul_nonneg hsC (Finset.sum_nonneg fun i _ => by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
          exact ⟨sq_nonneg _, rfl⟩)
      have h1Z : (1 + Zs s).PosSemidef := by
        have heq : 1 + Zs s = Ds s * ((W + J) + (s : ℂ) • 1) * (Ds s)ᴴ := by
          rw [(hDs_H s).eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
          have hDW : Ds s * (W + (s : ℂ) • 1) * Ds s = 1 := by
            rw [← hDsInv_sq s hs, ← Matrix.mul_assoc, (hDs_inv s hs).2, Matrix.one_mul, (hDs_inv s hs).1]
          rw [Matrix.mul_add, Matrix.add_mul] at hDW
          have : Ds s * W * Ds s + Ds s * J * Ds s + Ds s * ((s : ℂ) • 1) * Ds s =
              (Ds s * W * Ds s + Ds s * ((s : ℂ) • 1) * Ds s) + Ds s * J * Ds s := by abel
          rw [this, hDW]
        rw [heq]
        exact (hlo.add hsI).mul_mul_conjTranspose_same (Ds s)
      have h3Z : ((3 : ℂ) • 1 - Zs s).PosSemidef := by
        have h3sI_psd : ((3 : ℂ) • ((s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
            Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]; simp [map_ofNat],
            fun x => ?_⟩
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (by rw [Complex.le_def]; norm_num)
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hsI).2 x)
        have heq : (3 : ℂ) • 1 - Zs s = Ds s * (((3 : ℂ) • W - J) + (3 : ℂ) • ((s : ℂ) • 1)) * (Ds s)ᴴ := by
          rw [(hDs_H s).eq]
          have hDW : Ds s * ((3 : ℂ) • W + (3 : ℂ) • ((s : ℂ) • 1)) * Ds s = (3 : ℂ) • 1 := by
            rw [← smul_add, Matrix.mul_smul, Matrix.smul_mul, ← hDsInv_sq s hs,
              ← Matrix.mul_assoc, (hDs_inv s hs).2, Matrix.one_mul, (hDs_inv s hs).1]
          have hrew : ((3 : ℂ) • W - J) + (3 : ℂ) • ((s : ℂ) • 1) =
              ((3 : ℂ) • W + (3 : ℂ) • ((s : ℂ) • 1)) - J := by abel
          rw [hrew, Matrix.mul_sub, Matrix.sub_mul, hDW]
        rw [heq]
        exact (hhi.add h3sI_psd).mul_mul_conjTranspose_same (Ds s)
      intro k
      let v : Fin d → ℂ := fun j => ((hZs_H s).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) j k
      have hU'U : ((hZs_H s).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
          ((hZs_H s).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (hZs_H s).eigenvectorUnitary.2
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have := congrFun (congrFun hU'U k) k
        simpa [v, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using this
      have hZv : (Zs s).mulVec v = ((hZs_H s).eigenvalues k : ℂ) • v := by
        simpa [v, Matrix.IsHermitian.eigenvectorUnitary_apply] using (hZs_H s).mulVec_eigenvectorBasis k
      have hp1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1Z).2 v
      have hp3 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h3Z).2 v
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hZv, dotProduct_smul, hv_norm] at hp1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, hZv, dotProduct_smul, hv_norm] at hp3
      have h1re := (Complex.le_def.mp hp1).1
      have h3re := (Complex.le_def.mp hp3).1
      simp at h1re h3re
      exact ⟨by linarith, by linarith⟩
    -- Congruence identities:
    have hcongr_pos : ∀ t : ℝ,
        posEigCount (Zs s - (t : ℂ) • 1) = posEigCount ((J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) := by
      intro t
      have hsub_H : (Zs s - (t : ℂ) • 1).IsHermitian := by
        apply (hZs_H s).sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      have heq : DsInv s * (Zs s - (t : ℂ) • 1) * (DsInv s)ᴴ =
          (J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1 := by
        rw [(hDsInv_H s).eq, Matrix.mul_sub, Matrix.sub_mul]
        have h1 : DsInv s * Zs s * DsInv s = J := by
          dsimp [Zs]
          calc DsInv s * (Ds s * J * Ds s) * DsInv s
              = (DsInv s * Ds s) * J * (Ds s * DsInv s) := by simp [Matrix.mul_assoc]
            _ = J := by rw [(hDs_inv s hs).1, (hDs_inv s hs).2]; simp
        have h2 : DsInv s * ((t : ℂ) • 1) * DsInv s = (t : ℂ) • W + ((t * s : ℝ) : ℂ) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hDsInv_sq s hs, smul_add, smul_smul]
          push_cast; rfl
        rw [h1, h2]; abel
      rw [← heq, posEigCount_congr hsub_H (hDs_inv s hs).1 (hDs_inv s hs).2]
    have hcongr_neg : ∀ t : ℝ,
        posEigCount (-Zs s - (t : ℂ) • 1) = posEigCount ((-J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) := by
      intro t
      have hsub_H : (-Zs s - (t : ℂ) • 1).IsHermitian := by
        apply (hZs_H s).neg.sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      have heq : DsInv s * (-Zs s - (t : ℂ) • 1) * (DsInv s)ᴴ =
          (-J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1 := by
        rw [(hDsInv_H s).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
        have h1 : DsInv s * Zs s * DsInv s = J := by
          dsimp [Zs]
          calc DsInv s * (Ds s * J * Ds s) * DsInv s
              = (DsInv s * Ds s) * J * (Ds s * DsInv s) := by simp [Matrix.mul_assoc]
            _ = J := by rw [(hDs_inv s hs).1, (hDs_inv s hs).2]; simp
        have h2 : DsInv s * ((t : ℂ) • 1) * DsInv s = (t : ℂ) • W + ((t * s : ℝ) : ℂ) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hDsInv_sq s hs, smul_add, smul_smul]
          push_cast; rfl
        rw [h1, h2]; abel
      rw [← heq, posEigCount_congr hsub_H (hDs_inv s hs).1 (hDs_inv s hs).2]
    -- Sum half_sq_eq_indicator_lintegral over k : Fin d
    rw [← htr_eq, htr_eig, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    have hsum_eq : ∑ k : Fin d, ENNReal.ofReal ((hZs_H s).eigenvalues k ^ 2 / 2) =
        (∑ k : Fin d, ∫⁻ t in Set.Ioc (0 : ℝ) 3, if t < (hZs_H s).eigenvalues k then ENNReal.ofReal t else 0) +
        (∑ k : Fin d, ∫⁻ t in Set.Ioc (0 : ℝ) 1, if t < -(hZs_H s).eigenvalues k then ENNReal.ofReal t else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ =>
        half_sq_eq_indicator_lintegral (heig_bounds k).1 (heig_bounds k).2
    rw [hsum_eq]
    congr 1
    · rw [← lintegral_finset_sum_aux]
      · refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [← hcongr_pos t, posEigCount_sub_smul_one (hZs_H s) t]
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      · intro k _
        exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
          ENNReal.continuous_ofReal.measurable measurable_const
    · rw [← lintegral_finset_sum_aux]
      · refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [← hcongr_neg t, posEigCount_sub_smul_one (hZs_H s).neg t]
        have hneg_card : (Finset.univ.filter fun k : Fin d => t < (hZs_H s).neg.eigenvalues k).card =
            (Finset.univ.filter fun k : Fin d => t < -(hZs_H s).eigenvalues k).card := by
          have hneg_mult : Multiset.map (hZs_H s).neg.eigenvalues Finset.univ.val =
              Multiset.map (fun k : Fin d => -(hZs_H s).eigenvalues k) Finset.univ.val := by
            let U : Matrix (Fin d) (Fin d) ℂ := (hZs_H s).eigenvectorUnitary
            have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (hZs_H s).eigenvectorUnitary.2
            have hspec : -Zs s = U * Matrix.diagonal (fun k => ((-(hZs_H s).eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
              have h := (hZs_H s).spectral_theorem
              have h' : Zs s = U * Matrix.diagonal (fun k => ((hZs_H s).eigenvalues k : ℂ)) * Uᴴ := by
                simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
                  RCLike.ofReal_eq_complex_ofReal] using h
              conv_lhs => rw [h']
              rw [← Matrix.neg_mul, ← Matrix.mul_neg]
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
            let D := Matrix.diagonal (fun k => ((-(hZs_H s).eigenvalues k : ℝ) : ℂ))
            have hDH : D.IsHermitian := by
              ext i j; by_cases hij : i = j
              · subst hij; simp [D]
              · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
            have hchar : (-Zs s).charpoly = D.charpoly := by
              rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
            have hmult := hermitian_eigenvalues_multiset_eq_of_charpoly_eq (hZs_H s).neg hDH hchar
            have hDchar : D.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C ((-(hZs_H s).eigenvalues i : ℝ) : ℂ)) :=
              Matrix.charpoly_diagonal _
            have hDchar2 : D.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ)) := by
              let UD : Matrix (Fin d) (Fin d) ℂ := hDH.eigenvectorUnitary
              have hUD'UD : UDᴴ * UD = 1 := Matrix.mem_unitaryGroup_iff'.mp hDH.eigenvectorUnitary.2
              have hspecD : D = UD * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ)) * UDᴴ := by
                have h := hDH.spectral_theorem
                simpa [UD, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
                  RCLike.ofReal_eq_complex_ofReal] using h
              calc D.charpoly = (UD * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ)) * UDᴴ).charpoly := by
                    conv_lhs => rw [hspecD]
                _ = (Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ))).charpoly := by
                    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUD'UD, Matrix.one_mul]
                _ = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ)) := Matrix.charpoly_diagonal _
            have hroots : (∏ i : Fin d, (Polynomial.X - Polynomial.C (hDH.eigenvalues i : ℂ))).roots =
                (∏ i : Fin d, (Polynomial.X - Polynomial.C ((-(hZs_H s).eigenvalues i : ℝ) : ℂ))).roots := by
              rw [← hDchar2, hDchar]
            have hroots_eq : ∀ f : Fin d → ℝ,
                (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
                  Multiset.map (fun i : Fin d => (f i : ℂ)) Finset.univ.val := by
              intro f
              rw [Polynomial.roots_prod]
              · simp [Polynomial.roots_X_sub_C]
              · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
            rw [hroots_eq, hroots_eq] at hroots
            have hmap : Multiset.map Complex.ofReal (Multiset.map hDH.eigenvalues Finset.univ.val) =
                Multiset.map Complex.ofReal (Multiset.map (fun i : Fin d => -(hZs_H s).eigenvalues i) Finset.univ.val) := by
              rw [Multiset.map_map, Multiset.map_map]; exact hroots
            rw [hmult]
            exact Multiset.map_injective Complex.ofReal_injective hmap
          have h1 : (Finset.univ.filter fun k : Fin d => t < (hZs_H s).neg.eigenvalues k).card =
              (Multiset.filter (fun x : ℝ => t < x) (Multiset.map (hZs_H s).neg.eigenvalues Finset.univ.val)).card := by
            rw [Multiset.filter_map, Multiset.card_map]; rfl
          have h2 : (Finset.univ.filter fun k : Fin d => t < -(hZs_H s).eigenvalues k).card =
              (Multiset.filter (fun x : ℝ => t < x)
                (Multiset.map (fun k : Fin d => -(hZs_H s).eigenvalues k) Finset.univ.val)).card := by
            rw [Multiset.filter_map, Multiset.card_map]; rfl
          rw [h1, hneg_mult, ← h2]
        rw [hneg_card, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      · intro k _
        exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
          ENNReal.continuous_ofReal.measurable measurable_const
  -- Integrate hpoint over s ∈ (0, ∞) and apply Tonelli on the RHS.
  have hLHS : ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) / ((w i + s) * (w j + s))) / 2) =
      ENNReal.ofReal (bkmForm w J / 2) := by
    have hrew : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) / ((w i + s) * (w j + s))) / 2) =
        ∑ i : Fin d, ∑ j : Fin d,
          ENNReal.ofReal (Complex.normSq (J i j) / 2) * ENNReal.ofReal (1 / ((w i + s) * (w j + s))) := by
      intro s hs
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ENNReal.ofReal_mul (div_nonneg (Complex.normSq_nonneg _) (by norm_num))]
          congr 1; ring
        · intro j _; exact div_nonneg (div_nonneg (Complex.normSq_nonneg _) (mul_pos (add_pos (hw i) hs) (add_pos (hw j) hs)).le) (by norm_num)
      · intro i _; exact div_nonneg (Finset.sum_nonneg fun j _ =>
          div_nonneg (Complex.normSq_nonneg _) (mul_pos (add_pos (hw i) hs) (add_pos (hw j) hs)).le) (by norm_num)
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
    have hmeas_term : ∀ i j : Fin d,
        Measurable (fun s : ℝ => ENNReal.ofReal (Complex.normSq (J i j) / 2) *
          ENNReal.ofReal (1 / ((w i + s) * (w j + s)))) := fun i j =>
      measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div ((measurable_const.add measurable_id).mul (measurable_const.add measurable_id))))
    rw [lintegral_finset_sum_aux _ _ fun i _ => Finset.measurable_sum _ fun j _ => hmeas_term i j]
    have hsum : ∑ i : Fin d, ∫⁻ s in Set.Ioi (0 : ℝ), ∑ j : Fin d,
        ENNReal.ofReal (Complex.normSq (J i j) / 2) * ENNReal.ofReal (1 / ((w i + s) * (w j + s))) =
        ∑ i : Fin d, ∑ j : Fin d,
          ENNReal.ofReal (Complex.normSq (J i j) * logDivDiff (w i) (w j) / 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finset_sum_aux _ _ fun j _ => hmeas_term i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmeas_j : Measurable (fun s : ℝ => ENNReal.ofReal (1 / ((w i + s) * (w j + s)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.div ((measurable_const.add measurable_id).mul (measurable_const.add measurable_id)))
      rw [lintegral_const_mul (ENNReal.ofReal (Complex.normSq (J i j) / 2)) hmeas_j,
        lintegral_inv_mul_eq_logDivDiff (hw i) (hw j),
        ← ENNReal.ofReal_mul (div_nonneg (Complex.normSq_nonneg _) (by norm_num))]
      congr 1; ring
    rw [hsum]
    have hld_nn : ∀ i j : Fin d, 0 ≤ Complex.normSq (J i j) * logDivDiff (w i) (w j) / 2 := by
      intro i j
      have hld : 0 ≤ logDivDiff (w i) (w j) := by
        unfold logDivDiff
        split_ifs with h
        · exact div_nonneg zero_le_one (hw i).le
        · rcases lt_or_gt_of_ne h with hlt | hgt
          · have hlog : Real.log (w i) ≤ Real.log (w j) := Real.log_le_log (hw i) hlt.le
            exact div_nonneg_of_nonpos (by linarith) (by linarith)
          · have hlog : Real.log (w j) ≤ Real.log (w i) := Real.log_le_log (hw j) hgt.le
            exact div_nonneg (by linarith) (by linarith)
      exact div_nonneg (mul_nonneg (Complex.normSq_nonneg _) hld) (by norm_num)
    have hinner : ∀ i : Fin d,
        ∑ j : Fin d, ENNReal.ofReal (Complex.normSq (J i j) * logDivDiff (w i) (w j) / 2) =
        ENNReal.ofReal ((∑ j : Fin d, Complex.normSq (J i j) * logDivDiff (w i) (w j)) / 2) := by
      intro i
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hld_nn i j, Finset.sum_div]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      div_nonneg (Finset.sum_nonneg fun j _ => by have := hld_nn i j; linarith) (by norm_num)]
    congr 1
    unfold bkmForm
    rw [Finset.sum_div]
  -- Tonelli swap on the two RHS integrals:
  have htonelli : ∀ (K : Matrix (Fin d) (Fin d) ℂ) (hK : K.IsHermitian) (b : ℝ) (hb : 0 ≤ b),
      (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioc (0 : ℝ) b,
        ENNReal.ofReal t * (posEigCount ((K - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..b, posPartTrace (K - (t : ℂ) • W)) := by
    intro K hK b hb
    let M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ :=
      fun p => (K - (p.2 : ℂ) • W) - ((p.2 * p.1 : ℝ) : ℂ) • 1
    have hM_cont : Continuous M := by
      apply Continuous.sub
      · exact continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)
      · exact (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)).smul continuous_const
    have hM_H : ∀ p, (M p).IsHermitian := fun p => by
      have h1 : (K - (p.2 : ℂ) • W).IsHermitian := by
        apply hK.sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hW_psd.isHermitian.eq]
      apply h1.sub
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.2 * (posEigCount (M p) : ℝ≥0∞)) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_snd).mul
        (measurable_posEigCount_of_continuous hM_cont hM_H)
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume.restrict (Set.Ioc (0 : ℝ) b))
      (f := fun s t => ENNReal.ofReal t * (posEigCount (M (s, t)) : ℝ≥0∞))
      hmeas.aemeasurable
    change ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioc (0 : ℝ) b,
      ENNReal.ofReal t * (posEigCount (M (s, t)) : ℝ≥0∞) = _
    rw [hswap]
    have hinner_t : ∀ t ∈ Set.Ioc (0 : ℝ) b,
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal t * (posEigCount (M (s, t)) : ℝ≥0∞) =
        ENNReal.ofReal (posPartTrace (K - (t : ℂ) • W)) := by
      intro t ht
      have hKt : (K - (t : ℂ) • W).IsHermitian := by
        apply hK.sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hW_psd.isHermitian.eq]
      have hrew : ∀ s : ℝ,
          ENNReal.ofReal t * (posEigCount (M (s, t)) : ℝ≥0∞) =
          ∑ k : Fin d, if t * s < hKt.eigenvalues k then ENNReal.ofReal t else 0 := by
        intro s
        change ENNReal.ofReal t * (posEigCount ((K - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞) = _
        rw [posEigCount_sub_smul_one hKt (t * s), Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      simp_rw [hrew]
      rw [lintegral_finset_sum_aux Finset.univ
        (fun k s => if t * s < hKt.eigenvalues k then ENNReal.ofReal t else 0)
        (fun k _ => Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
          measurable_const measurable_const)]
      simp_rw [lintegral_indicator_mul_eq_posPart ht.1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => le_max_right _ _), posPartTrace_eq_sum hKt]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner_t]
    have hint : IntegrableOn (fun t : ℝ => posPartTrace (K - (t : ℂ) • W)) (Set.Ioc 0 b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
        ((posPartTrace_antitone hK hW_psd).intervalIntegrable)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t => posPartTrace_nonneg _), intervalIntegral.integral_of_le hb]
  -- Combine LHS and RHS via ENNReal.ofReal injectivity!
  have hRHS_eq :
      ENNReal.ofReal (bkmForm w J / 2) =
      ENNReal.ofReal ((∫ t in (0 : ℝ)..3, posPartTrace (J - (t : ℂ) • W)) +
        (∫ t in (0 : ℝ)..1, posPartTrace (-J - (t : ℂ) • W))) := by
    rw [← hLHS, setLIntegral_congr_fun measurableSet_Ioi fun s hs => hpoint s (Set.mem_Ioi.mp hs)]
    have hmeas1 : Measurable (fun s : ℝ => ∫⁻ t in Set.Ioc (0 : ℝ) 3,
        ENNReal.ofReal t * (posEigCount ((J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞)) := by
      let M1 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ :=
        fun p => (J - (p.2 : ℂ) • W) - ((p.2 * p.1 : ℝ) : ℂ) • 1
      have hM1_cont : Continuous M1 :=
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)).sub
          ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)).smul continuous_const)
      have hM1_H : ∀ p, (M1 p).IsHermitian := fun p => by
        apply (hJ.sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hW_psd.isHermitian.eq])).sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      exact Measurable.lintegral_prod_right'
        ((ENNReal.continuous_ofReal.measurable.comp measurable_snd).mul
          (measurable_posEigCount_of_continuous hM1_cont hM1_H))
    have hmeas2 : Measurable (fun s : ℝ => ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal t * (posEigCount ((-J - (t : ℂ) • W) - ((t * s : ℝ) : ℂ) • 1) : ℝ≥0∞)) := by
      let M2 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ :=
        fun p => (-J - (p.2 : ℂ) • W) - ((p.2 * p.1 : ℝ) : ℂ) • 1
      have hM2_cont : Continuous M2 :=
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)).sub
          ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)).smul continuous_const)
      have hM2_H : ∀ p, (M2 p).IsHermitian := fun p => by
        apply (hJ.neg.sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hW_psd.isHermitian.eq])).sub
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      exact Measurable.lintegral_prod_right'
        ((ENNReal.continuous_ofReal.measurable.comp measurable_snd).mul
          (measurable_posEigCount_of_continuous hM2_cont hM2_H))
    rw [lintegral_add_left hmeas1, htonelli J hJ 3 (by norm_num), htonelli (-J) hJ.neg 1 (by norm_num)]
    rw [ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => posPartTrace_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => posPartTrace_nonneg _)]
  have hbkm_nn : 0 ≤ bkmForm w J / 2 := by
    unfold bkmForm
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by norm_num)
    have hld : 0 ≤ logDivDiff (w i) (w j) := by
      unfold logDivDiff
      split_ifs with h
      · exact div_nonneg zero_le_one (hw i).le
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · exact div_nonneg_of_nonpos (by linarith [Real.log_le_log (hw i) hlt.le]) (by linarith)
        · exact div_nonneg (by linarith [Real.log_le_log (hw j) hgt.le]) (by linarith)
    exact mul_nonneg (Complex.normSq_nonneg _) hld
  have hrhs_nn : 0 ≤ (∫ t in (0 : ℝ)..3, posPartTrace (J - (t : ℂ) • W)) +
      (∫ t in (0 : ℝ)..1, posPartTrace (-J - (t : ℂ) • W)) :=
    add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ => posPartTrace_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => posPartTrace_nonneg _)
  exact (ENNReal.ofReal_eq_ofReal_iff hbkm_nn hrhs_nn).mp hRHS_eq

/-! ### Full Lemma 2 for actual density matrices -/

/-- **Lemma 2** (`lem:hess`) for actual finite-dimensional matrices `V, W` with `V ≥ 0`, `W > 0`,
`Tr V = Tr W`, and `V ≤ 4 W`, conditional only on the cited Frenkel (2023, Theorem 6) integral
formula `FrenkelDivIntegralAt V W`:
`H_W(V - W) / 2 - (ln 4 / 4) T_W(V - W) ≤ D(V ‖ W) ≤ H_W(V - W) / 2 + ((ln 2 + 3/2) / 4) T_W(V - W)`. -/
theorem lemma2_matrices {d : ℕ} {V W : Matrix (Fin d) (Fin d) ℂ}
    (hV : V.PosSemidef) (hW : W.PosDef) (_hTr : V.trace = W.trace)
    (h4W : ((4 : ℂ) • W - V).PosSemidef)
    (hFrenkel : FrenkelDivIntegralAt V W) :
    bkmFormMat W (V - W) / 2 - (Real.log 4 / 4) * arithFormMat W (V - W) ≤ relEntropyNat V W ∧
    relEntropyNat V W ≤
      bkmFormMat W (V - W) / 2 + ((Real.log 2 + 3 / 2) / 4) * arithFormMat W (V - W) := by
  have hWH : W.IsHermitian := hW.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hWH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hWH.eigenvectorUnitary.2
  let w : Fin d → ℝ := hWH.eigenvalues
  have hw : ∀ i, 0 < w i := hW.eigenvalues_pos
  let W' : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  let V' : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V * U
  let J' : Matrix (Fin d) (Fin d) ℂ := Uᴴ * (V - W) * U
  have hW_conj : Uᴴ * W * U = W' := by
    have hspec : W = U * W' * Uᴴ := by
      have h := hWH.spectral_theorem
      simpa [U, W', w, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    calc Uᴴ * W * U = Uᴴ * (U * W' * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * W' * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = W' := by rw [hU'U]; simp
  have hJ'_eq : J' = V' - W' := by
    dsimp [J', V']
    rw [Matrix.mul_sub, Matrix.sub_mul, hW_conj]
  have hJ'_H : J'.IsHermitian := by
    have hVW : (V - W).IsHermitian := hV.isHermitian.sub hWH
    change (Uᴴ * (V - W) * U).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hVW.eq, Matrix.mul_assoc]
  have hV'_psd : V'.PosSemidef := by
    simpa [V', Matrix.conjTranspose_conjTranspose] using hV.conjTranspose_mul_mul_same U
  have hW'_psd : W'.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i
    rw [Complex.le_def]; exact ⟨(hw i).le, rfl⟩
  have hlo : (W' + J').PosSemidef := by
    rwa [hJ'_eq, add_sub_cancel]
  have hhi : ((3 : ℂ) • W' - J').PosSemidef := by
    have heq : (3 : ℂ) • W' - J' = Uᴴ * ((4 : ℂ) • W - V) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hW_conj, hJ'_eq]
      have h4 : (4 : ℂ) • W' = (3 : ℂ) • W' + W' := by
        rw [show (4 : ℂ) = 3 + 1 by norm_num, add_smul, one_smul]
      rw [h4]; abel
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using h4W.conjTranspose_mul_mul_same U
  have hFpos_eq : ∀ t : ℝ,
      posPartTrace ((V - W) - (t : ℂ) • W) = posPartTrace (J' - (t : ℂ) • W') := by
    intro t
    have hA : ((V - W) - (t : ℂ) • W).IsHermitian :=
      (hV.isHermitian.sub hWH).sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hWH.eq])
    have heq : Uᴴ * ((V - W) - (t : ℂ) • W) * U = J' - (t : ℂ) • W' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hW_conj]
    rw [← heq]
    simpa [Matrix.conjTranspose_conjTranspose] using
      (posPartTrace_unitary_conj Uᴴ ((V - W) - (t : ℂ) • W) (by simpa using hUU) hA).symm
  have hFneg_eq : ∀ t : ℝ,
      posPartTrace ((W - V) - (t : ℂ) • W) = posPartTrace (-J' - (t : ℂ) • W') := by
    intro t
    have hA : ((W - V) - (t : ℂ) • W).IsHermitian :=
      (hWH.sub hV.isHermitian).sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hWH.eq])
    have heq : Uᴴ * ((W - V) - (t : ℂ) • W) * U = -J' - (t : ℂ) • W' := by
      rw [show W - V = -(V - W) by abel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hW_conj]
    rw [← heq]
    simpa [Matrix.conjTranspose_conjTranspose] using
      (posPartTrace_unitary_conj Uᴴ ((W - V) - (t : ℂ) • W) (by simpa using hUU) hA).symm
  have hT_nn : 0 ≤ arithForm w J' := by
    unfold arithForm
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (add_pos (hw i) (hw j)).le
  have hT_neg : arithForm w (-J') = arithForm w J' := by
    unfold arithForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.neg_apply]
  let rep : FrenkelIntegralRep (relEntropyNat V W) (bkmForm w J') (arithForm w J') := {
    Fpos := fun t => posPartTrace ((V - W) - (t : ℂ) • W)
    Fneg := fun t => posPartTrace ((W - V) - (t : ℂ) • W)
    Fpos_nonneg := fun t _ => posPartTrace_nonneg _
    Fneg_nonneg := fun t _ => posPartTrace_nonneg _
    Fpos_bound := fun t ht => by
      rw [hFpos_eq t]
      exact posPartTrace_le_arithForm_div w hw J' hJ'_H ht.1
    Fneg_bound := fun t ht => by
      rw [hFneg_eq t, ← hT_neg]
      exact posPartTrace_le_arithForm_div w hw (-J') hJ'_H.neg ht.1
    Fneg_convex := by
      have hc := posPartTrace_convexOn hJ'_H.neg hW'_psd.isHermitian
        (Set.Icc (1 / 2 : ℝ) 1) (convex_Icc _ _)
      have heq : (fun t : ℝ => posPartTrace ((W - V) - (t : ℂ) • W)) =
          (fun t : ℝ => posPartTrace (-J' - (t : ℂ) • W')) := funext hFneg_eq
      rwa [heq]
    Fneg_one := by
      rw [hFneg_eq 1, Complex.ofReal_one, one_smul]
      apply posPartTrace_eq_zero_of_neg_posSemidef
      have heq : -(-J' - W') = V' := by rw [hJ'_eq]; abel
      rwa [heq]
    int_D_pos := hFrenkel.int_D_pos
    int_D_neg := hFrenkel.int_D_neg
    int_H_pos := by
      have heq : (fun t : ℝ => posPartTrace ((V - W) - (t : ℂ) • W)) =
          (fun t : ℝ => posPartTrace (J' - (t : ℂ) • W')) := funext hFpos_eq
      rw [heq]
      exact (posPartTrace_antitone hJ'_H hW'_psd).intervalIntegrable
    int_H_neg := by
      have heq : (fun t : ℝ => posPartTrace ((W - V) - (t : ℂ) • W)) =
          (fun t : ℝ => posPartTrace (-J' - (t : ℂ) • W')) := funext hFneg_eq
      rw [heq]
      exact (posPartTrace_antitone hJ'_H.neg hW'_psd).intervalIntegrable
    D_eq := hFrenkel.D_eq
    H_eq := by
      simp_rw [hFpos_eq, hFneg_eq]
      exact bkmForm_half_eq_integral_posPartTrace w hw J' hJ'_H hlo hhi
  }
  have hmain := lemma2_spectral_enclosure hT_nn rep
  have hbkm_eq : bkmFormMat W (V - W) = bkmForm w J' := by
    unfold bkmFormMat; exact dite_eq_left hWH
  have harith_eq : arithFormMat W (V - W) = arithForm w J' := by
    unfold arithFormMat; exact dite_eq_left hWH
  rwa [hbkm_eq, harith_eq]

end

end InfoTheory.PaperProofs.PauliHashingGap

