import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Identity
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Vague

/-! # Lemma 1(b): the harmonic reference is the output of a nonnegative input measure

The weights `e^{h_s}` are limits of moment sequences of explicit laws on `[0,∞)`: finite products of
constants and of two-point mixtures of `1` and `U^{1/k}` with `U` uniform on `[0,1]`. Each moment
sequence gives an input measure on `[0,1]`, and these measures have vague limits. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Moment sequences of laws on `[0,∞)` -/

/-- `m` is the moment sequence of a probability law on `[0,∞)`. -/
def IsMom (m : ℕ → ℝ) : Prop :=
  ∃ ξ : Measure ℝ, IsProbabilityMeasure ξ ∧ (∀ᵐ x ∂ξ, 0 ≤ x) ∧
    ∀ s : ℕ, Integrable (fun x : ℝ => x ^ s) ξ ∧ ∫ x, x ^ s ∂ξ = m s

lemma IsMom.congr {m m' : ℕ → ℝ} (h : IsMom m) (e : ∀ s, m s = m' s) : IsMom m' := funext e ▸ h

lemma isMom_pow {c : ℝ} (hc : 0 ≤ c) : IsMom fun s => c ^ s :=
  ⟨Measure.dirac c, inferInstance, (ae_dirac_iff measurableSet_Ici).2 hc, fun s =>
    ⟨integrable_dirac (by simp), integral_dirac _ _⟩⟩

lemma IsMom.mul {m m' : ℕ → ℝ} (h : IsMom m) (h' : IsMom m') : IsMom fun s => m s * m' s := by
  obtain ⟨ξ, hξ, hp, hm⟩ := h
  obtain ⟨ξ', hξ', hp', hm'⟩ := h'
  have hf : Measurable fun z : ℝ × ℝ => z.1 * z.2 := by fun_prop
  refine ⟨(ξ.prod ξ').map fun z => z.1 * z.2,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [ae_map_iff hf.aemeasurable measurableSet_Ici]
    have h1 : ∀ᵐ z ∂(ξ.prod ξ'), 0 ≤ z.1 := Measure.quasiMeasurePreserving_fst.ae hp
    have h2 : ∀ᵐ z ∂(ξ.prod ξ'), 0 ≤ z.2 := Measure.quasiMeasurePreserving_snd.ae hp'
    filter_upwards [h1, h2] with z a b using mul_nonneg a b
  · rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
    exact ((hm s).1.mul_prod (hm' s).1).congr
      (Eventually.of_forall fun z => (mul_pow z.1 z.2 s).symm)
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    beta_reduce
    rw [← (hm s).2, ← (hm' s).2]
    refine Eq.trans ?_ (integral_prod_mul (fun x : ℝ => x ^ s) (fun x : ℝ => x ^ s))
    exact integral_congr_ae (Eventually.of_forall fun z => mul_pow z.1 z.2 s)

lemma IsMom.pow {m : ℕ → ℝ} (h : IsMom m) (M : ℕ) : IsMom fun s => m s ^ M := by
  induction M with
  | zero => exact (isMom_pow zero_le_one).congr fun s => by simp
  | succ M ih => exact (ih.mul h).congr fun s => (pow_succ _ _).symm

lemma IsMom.prod {m : ℕ → ℕ → ℝ} (h : ∀ k, IsMom (m k)) (K : ℕ) :
    IsMom fun s => ∏ k ∈ Finset.range K, m k s := by
  induction K with
  | zero => exact (isMom_pow zero_le_one).congr fun s => by simp
  | succ K ih => exact (ih.mul (h K)).congr fun s => (Finset.prod_range_succ _ _).symm

lemma IsMom.mix {m m' : ℕ → ℝ} (h : IsMom m) (h' : IsMom m') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsMom fun s => t * m s + (1 - t) * m' s := by
  obtain ⟨ξ, hξ, hp, hm⟩ := h
  obtain ⟨ξ', hξ', hp', hm'⟩ := h'
  refine ⟨ENNReal.ofReal t • ξ + ENNReal.ofReal (1 - t) • ξ', ?_, ?_, fun s => ?_⟩
  · constructor
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hp _, Measure.ae_smul_measure hp' _⟩
  · have a := (hm s).1.smul_measure (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
    have b := (hm' s).1.smul_measure (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top
    refine ⟨a.add_measure b, ?_⟩
    rw [integral_add_measure a b, integral_smul_measure, integral_smul_measure, (hm s).2,
      (hm' s).2, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]

/-- The moments of `U^{1/k}`, `U` uniform on `[0,1]`. -/
lemma isMom_ratio {k : ℝ} (hk : 0 < k) : IsMom fun s => k / (k + s) := by
  set U := volume.restrict (Ioc (0 : ℝ) 1) with hUdef
  have hU : IsProbabilityMeasure U := ⟨by simp [hUdef]⟩
  have hpos : ∀ᵐ x ∂U, 0 < x := (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hx.1
  have hf : Measurable fun x : ℝ => x ^ (1 / k) := by fun_prop
  have e : ∀ s : ℕ, ∀ᵐ x ∂U, (x ^ (1 / k)) ^ s = x ^ ((s : ℝ) / k) := fun s =>
    hpos.mono fun x hx => by
      rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  have h1 : ∀ s : ℕ, (-1 : ℝ) < (s : ℝ) / k := fun s =>
    lt_of_lt_of_le (by norm_num) (by positivity : (0 : ℝ) ≤ (s : ℝ) / k)
  refine ⟨U.map fun x => x ^ (1 / k),
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hU, ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [ae_map_iff hf.aemeasurable measurableSet_Ici]
    exact hpos.mono fun x hx => (Real.rpow_pos_of_pos hx _).le
  · rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
    have h2 : Integrable (fun x : ℝ => x ^ ((s : ℝ) / k)) U :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (h1 s)).1
    exact h2.congr ((e s).mono fun x hx => hx.symm)
  · rw [integral_map hf.aemeasurable (by fun_prop), integral_congr_ae (e s), hUdef,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (h1 s))]
    have h2 : 0 < (s : ℝ) / k + 1 := by linarith [h1 s]
    have h3 : 0 < k + s := by positivity
    rw [Real.one_rpow, Real.zero_rpow h2.ne', sub_zero]
    rw [div_eq_div_iff h2.ne' h3.ne']; field_simp; ring

/-! ### From moment sequences to input measures -/

/-- Some input measure has the outputs `C(n,s) m_s m_{n-s}`. -/
def HasRef (n : ℕ) (m : ℕ → ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsInput ν ∧ ∀ s ≤ n, out n ν s = (n.choose s : ℝ) * (m s * m (n - s))

lemma tilt_pointwise {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ n * binW n (x / (x + y)) s = (n.choose s : ℝ) * (x ^ s * y ^ (n - s)) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    rw [add_zero, zero_pow (by omega), zero_mul, ← pow_add, show s + (n - s) = n by omega,
      zero_pow (by omega), mul_zero]
  · unfold binW
    have h1 : 1 - x / (x + y) = y / (x + y) := by field_simp; ring
    have h2 : (x + y) ^ n = (x + y) ^ s * (x + y) ^ (n - s) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, div_pow, div_pow]; field_simp

/-- If `X₁, X₂` are independent with moments `m`, the law of `X₁/(X₁+X₂)` under the density
`(X₁+X₂)^n` has the outputs `C(n,s) m_s m_{n-s}`. -/
lemma IsMom.hasRef {m : ℕ → ℝ} (h : IsMom m) {n : ℕ} (hn : 1 ≤ n) : HasRef n m := by
  obtain ⟨ξ, hξ, hpos, hmom⟩ := h
  set ρ := ξ.prod ξ
  have hpos2 : ∀ᵐ z ∂ρ, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    have h1 : ∀ᵐ z ∂ρ, 0 ≤ z.1 := Measure.quasiMeasurePreserving_fst.ae hpos
    have h2 : ∀ᵐ z ∂ρ, 0 ≤ z.2 := Measure.quasiMeasurePreserving_snd.ae hpos
    exact h1.and h2
  have hmono : ∀ i j : ℕ, Integrable (fun z : ℝ × ℝ => z.1 ^ i * z.2 ^ j) ρ := fun i j =>
    (hmom i).1.mul_prod (hmom j).1
  have hmonoI : ∀ i j : ℕ, ∫ z : ℝ × ℝ, z.1 ^ i * z.2 ^ j ∂ρ = m i * m j :=
    fun i j => by
      rw [← (hmom i).2, ← (hmom j).2]
      exact integral_prod_mul (fun x : ℝ => x ^ i) (fun x : ℝ => x ^ j)
  have hint : Integrable (fun z : ℝ × ℝ => (z.1 + z.2) ^ n) ρ := by
    have : (fun z : ℝ × ℝ => (z.1 + z.2) ^ n) = fun z =>
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (z.1 ^ i * z.2 ^ (n - i)) := by
      ext z; rw [add_pow]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun m _ => (hmono _ _).const_mul _
  set T : ℝ × ℝ → ℝ := fun z => z.1 / (z.1 + z.2) with hT
  have hTm : Measurable T := measurable_fst.div (measurable_fst.add measurable_snd)
  have hden : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 + z.2) ^ n) := by fun_prop
  set τ := ρ.withDensity fun z => ENNReal.ofReal ((z.1 + z.2) ^ n) with hτ
  have hτfin : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hint.2
  have hTmem : ∀ᵐ z ∂τ, T z ∈ Icc (0 : ℝ) 1 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hpos2] with z hz
    have h0 : 0 ≤ z.1 + z.2 := add_nonneg hz.1 hz.2
    exact ⟨div_nonneg hz.1 h0, div_le_one_of_le₀ (by linarith [hz.2]) h0⟩
  refine ⟨τ.map T, ⟨Measure.isFiniteMeasure_map τ T, ?_⟩, fun s hs => ?_⟩
  · rw [Measure.map_apply hTm measurableSet_Icc.compl]
    rw [ae_iff] at hTmem; exact hTmem
  · unfold out
    rw [integral_map hTm.aemeasurable (continuous_binW n s).aestronglyMeasurable, hτ,
      integral_withDensity_eq_integral_toReal_smul hden
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    have h1 : ∫ z, (ENNReal.ofReal ((z.1 + z.2) ^ n)).toReal • binW n (T z) s ∂ρ =
        ∫ z, (n.choose s : ℝ) * (z.1 ^ s * z.2 ^ (n - s)) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hpos2] with z hz
      have h0 : 0 ≤ (z.1 + z.2) ^ n := pow_nonneg (add_nonneg hz.1 hz.2) n
      rw [ENNReal.toReal_ofReal h0, smul_eq_mul]
      exact tilt_pointwise hn hs hz.1 hz.2
    rw [h1, integral_const_mul, hmonoI]

lemma out_cut {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) (s : ℕ) :
    ∫ p, binW n p s * cut 1 p ∂ν = out n ν s := by
  refine integral_congr_ae ?_
  filter_upwards [h.ae_mem] with p hp
  rw [cut_eq_one (abs_le.2 ⟨by linarith [hp.1], hp.2⟩), mul_one]

/-- The property `HasRef n` passes to pointwise limits. -/
lemma HasRef.limit {n : ℕ} {mj : ℕ → ℕ → ℝ} {m : ℕ → ℝ} (hj : ∀ᶠ j in atTop, HasRef n (mj j))
    (hl : ∀ s, Tendsto (fun j => mj j s) atTop (𝓝 (m s))) : HasRef n m := by
  classical
  have hsel : ∀ j, ∃ ν : Measure ℝ, HasRef n (mj j) → IsInput ν ∧
      ∀ s ≤ n, out n ν s = (n.choose s : ℝ) * (mj j s * mj j (n - s)) := by
    intro j
    by_cases h : HasRef n (mj j)
    · obtain ⟨ν, h1⟩ := h; exact ⟨ν, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ν hν using hsel
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlt : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hgood : ∀ᶠ j in (l : Filter ℕ), IsInput (ν j) ∧
      ∀ s ≤ n, out n (ν j) s = (n.choose s : ℝ) * (mj j s * mj j (n - s)) :=
    (hj.filter_mono hlt).mono fun j h => hν j h
  have hterm : ∀ s, Tendsto (fun j => (n.choose s : ℝ) * (mj j s * mj j (n - s))) (l : Filter ℕ)
      (𝓝 ((n.choose s : ℝ) * (m s * m (n - s)))) := fun s =>
    (((hl s).mul (hl (n - s))).const_mul _).mono_left hlt
  set M := ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (m s * m (n - s)) with hM
  have hsum : Tendsto (fun j => ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℝ) * (mj j s * mj j (n - s))) (l : Filter ℕ) (𝓝 M) :=
    tendsto_finsetSum _ fun s _ => hterm s
  have hWB : ∀ᶠ j in (l : Filter ℕ), WB (ENNReal.ofReal (M + 1)) (ν j) := by
    filter_upwards [hgood, hsum.eventually (gt_mem_nhds (by linarith : M < M + 1))] with j h1 h2
    obtain ⟨hi, ho⟩ := h1
    have hfin := hi.finite
    have hmass : (ν j).real univ ≤ M + 1 := by
      rw [← out_sum hi n]
      refine le_trans (le_of_eq ?_) h2.le
      exact Finset.sum_congr rfl fun s hs => ho s (mem_range_succ'.1 hs)
    refine ⟨measure_mono_null (show Iio (0 : ℝ) ⊆ (Icc 0 1)ᶜ from fun x hx h =>
      absurd h.1 (not_le.2 hx)) hi.supp, ?_⟩
    · calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂(ν j) ≤ ∫⁻ _, 1 ∂(ν j) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hi.ae_mem] with x hx
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith [hx.1]))
        _ = ENNReal.ofReal ((ν j).real univ) := by
            rw [lintegral_one, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hmass
  obtain ⟨σ, hσf, hσW, hv⟩ := exists_vague_limit l ENNReal.ofReal_ne_top hWB
  have hfin : ∀ᶠ j in (l : Filter ℕ), IsFiniteMeasureOnCompacts (ν j) :=
    hWB.mono fun j h => h.finite ENNReal.ofReal_ne_top
  have hσ1 : ∀ᵐ x ∂σ, x ≤ 1 := by
    have h1 := vague_lintegral_le hσf hfin hv (f := fun x => max (x - 1) 0) (by fun_prop)
      (fun x => le_max_right _ _) (D := 0) (by
        filter_upwards [hgood] with j h
        refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
        filter_upwards [h.1.ae_mem] with x hx
        rw [max_eq_right (by linarith [hx.2])]; simp)
    have h2 := (lintegral_eq_zero_iff (by fun_prop)).1 (le_antisymm h1 zero_le)
    filter_upwards [h2] with x hx
    have h3 : max (x - 1) 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
    linarith [le_max_left (x - 1) 0]
  have hσs : σ (Icc 0 1)ᶜ = 0 := by
    have h1 : ∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [hσW.ae_nonneg, hσ1] with x a b using ⟨a, b⟩
    rw [ae_iff] at h1; exact h1
  have hσI : IsInput σ := by
    refine ⟨⟨?_⟩, hσs⟩
    refine (measure_univ_le_add_compl (Icc (0 : ℝ) 1)).trans_lt ?_
    rw [hσs, add_zero]; exact isCompact_Icc.measure_lt_top
  refine ⟨σ, hσI, fun s hs => ?_⟩
  have h1 := hv (fun p => binW n p s * cut 1 p) ((continuous_binW n s).mul (continuous_cut 1))
    (hasCompactSupport_cut 1).mul_left
  rw [out_cut hσI] at h1
  refine tendsto_nhds_unique h1 ((hterm s).congr' ?_)
  filter_upwards [hgood] with j h
  rw [out_cut h.1, h.2 s hs]

/-! ### The harmonic weights -/

lemma tendsto_harm (s : ℕ) : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K,
    (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + s))) atTop (𝓝 (Hn s)) := by
  induction s with
  | zero => simp [Hn]
  | succ s ih =>
    have e : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + (s + 1 : ℕ))) =
        ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + s)) +
          (1 / ((s : ℝ) + 1) - 1 / ((K : ℝ) + (s + 1))) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ihK]
        push_cast
        rw [show (K : ℝ) + 1 + ((s : ℝ) + 1) = K + 1 + (s + 1) by ring,
          show (K : ℝ) + 1 + (s : ℝ) = K + (s + 1) by ring]
        ring
    simp_rw [e]
    rw [Hn_succ]
    refine ih.add ?_
    have h1 : Tendsto (fun K : ℕ => 1 / ((K : ℝ) + ((s : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.const_sub (1 / ((s : ℝ) + 1))

/-- `HasRef n` for the weights `e^{h_s}`. -/
theorem hasRef_harmonic {n : ℕ} (hn : 1 ≤ n) : HasRef n fun s => Real.exp (hh s) := by
  set b := Real.exp (-1) with hb
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  -- the `k`-th factor at level `M`
  have hfac : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ, IsMom fun s =>
      Real.exp (1 / ((k : ℝ) + 1)) ^ s * (1 + -((s : ℝ) / ((k : ℝ) + 1 + s)) / M) ^ M := by
    intro M hM k
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := (isMom_ratio hk).mix (isMom_pow zero_le_one) (t := 1 / (M : ℝ)) (by positivity)
      (by rw [div_le_one hM0]; exact hM1)
    refine (isMom_pow (Real.exp_pos _).le).mul ((h1.pow M).congr fun s => ?_)
    have h3 : (0 : ℝ) < (k : ℝ) + 1 + s := by positivity
    rw [one_pow]; congr 1; field_simp; ring
  have hK : ∀ K : ℕ, HasRef n fun s => b * ∏ k ∈ Finset.range K,
      (Real.exp (1 / ((k : ℝ) + 1)) ^ s * Real.exp (-((s : ℝ) / ((k : ℝ) + 1 + s)))) +
        (1 - b) * (0 : ℝ) ^ s := by
    intro K
    refine HasRef.limit (mj := fun M s => b * ∏ k ∈ Finset.range K,
      (Real.exp (1 / ((k : ℝ) + 1)) ^ s * (1 + -((s : ℝ) / ((k : ℝ) + 1 + s)) / M) ^ M) +
        (1 - b) * (0 : ℝ) ^ s) ?_ fun s => ?_
    · filter_upwards [eventually_ge_atTop 1] with M hM
      exact ((IsMom.prod (hfac M hM) K).mix (isMom_pow le_rfl) hb0 hb1).hasRef hn
    · refine ((tendsto_finsetProd _ fun k _ => ?_).const_mul b).add_const _
      exact (Real.tendsto_one_add_div_pow_exp _).const_mul _
  refine HasRef.limit (Eventually.of_forall hK) fun s => ?_
  have e : ∀ K : ℕ, ∏ k ∈ Finset.range K,
      (Real.exp (1 / ((k : ℝ) + 1)) ^ s * Real.exp (-((s : ℝ) / ((k : ℝ) + 1 + s)))) =
      Real.exp (s * ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + s))) := by
    intro K
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [e]
  have h1 := (((Real.continuous_exp.tendsto _).comp ((tendsto_harm s).const_mul (s : ℝ))).const_mul
    b).add_const ((1 - b) * (0 : ℝ) ^ s)
  have h2 : b * Real.exp (s * Hn s) + (1 - b) * (0 : ℝ) ^ s = Real.exp (hh s) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hh_zero]
    · rw [hh_eq s hs, zero_pow (by omega), mul_zero, add_zero, hb, ← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  exact h1

/-- **Lemma 1(b)**: there is a finite nonnegative measure `ν_n` on `[0,1]` with `W_n ν_n = v_n`;
its total mass is `Z_n`. -/
theorem reference_measure {n : ℕ} (hn : 1 ≤ n) :
    ∃ ν : Measure ℝ, IsInput ν ∧ (∀ s ≤ n, out n ν s = vv n s) ∧ ν.real univ = ZZ n := by
  obtain ⟨ν, hν, ho⟩ := hasRef_harmonic hn
  have hf := hν.finite
  have hinp : IsInput (ENNReal.ofReal (Real.exp (-hh n)) • ν) := by
    refine ⟨⟨?_⟩, by simp [hν.supp]⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hout : ∀ s ≤ n, out n (ENNReal.ofReal (Real.exp (-hh n)) • ν) s = vv n s := by
    intro s hs
    rw [out_smul _ _ (Real.exp_pos _).le, ho s hs]
    unfold vv
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
  refine ⟨_, hinp, hout, ?_⟩
  rw [← out_sum hinp n]
  exact Finset.sum_congr rfl fun s hs => hout s (mem_range_succ'.1 hs)

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
