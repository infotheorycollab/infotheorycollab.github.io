import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.VectorHerglotz
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.DyadicWeights
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.CitedInputs

/-! Lemma 1: dyadic simultaneous control of all higher derivative tensors of a Gaussian vector
polynomial by one heavy-tailed random scale `K`. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-! ### Higher derivative tensors -/

/-- Iterated partial derivative `∂_{v(i-1)} ⋯ ∂_{v(0)} f`. -/
def iterPd : (i : ℕ) → (Fin i → Fin d) → MvPolynomial (Fin d) ℝ → MvPolynomial (Fin d) ℝ
  | 0, _, f => f
  | i + 1, v, f => MvPolynomial.pderiv (v (Fin.last i)) (iterPd i (Fin.init v) f)

theorem iterPd_succ (i : ℕ) (v : Fin (i + 1) → Fin d) (f : MvPolynomial (Fin d) ℝ) :
    iterPd (i + 1) v f = MvPolynomial.pderiv (v (Fin.last i)) (iterPd i (Fin.init v) f) := rfl

theorem iterPd_snoc (i : ℕ) (v : Fin i → Fin d) (b : Fin d) (f : MvPolynomial (Fin d) ℝ) :
    iterPd (i + 1) (Fin.snoc v b : Fin (i + 1) → Fin d) f =
      MvPolynomial.pderiv b (iterPd i v f) := by
  rw [iterPd_succ, Fin.init_snoc, Fin.snoc_last]

/-- `(Fin i → Fin d) × Fin d ≃ (Fin (i+1) → Fin d)` by appending the last index. -/
def snocEq (i : ℕ) : (Fin i → Fin d) × Fin d ≃ (Fin (i + 1) → Fin d) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last i))
  left_inv p := by simp
  right_inv v := by simp

/-- The `i`-th derivative tensor of `U`, indexed by `ι × [d]^i`. -/
def tens (U : ι → MvPolynomial (Fin d) ℝ) (i : ℕ) :
    ι × (Fin i → Fin d) → MvPolynomial (Fin d) ℝ :=
  fun p => iterPd i p.2 (U p.1)

/-- Frobenius norm `‖∇^i U(z)‖_F`. -/
def tnorm (U : ι → MvPolynomial (Fin d) ℝ) (i : ℕ) (z : Fin d → ℝ) : ℝ := vecNorm (tens U i) z

theorem tnorm_nonneg (U : ι → MvPolynomial (Fin d) ℝ) (i : ℕ) (z : Fin d → ℝ) :
    0 ≤ tnorm U i z := Real.sqrt_nonneg _

theorem continuous_tnorm (U : ι → MvPolynomial (Fin d) ℝ) (i : ℕ) : Continuous (tnorm U i) :=
  continuous_vecNorm _

theorem tnorm_zero (U : ι → MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) :
    tnorm U 0 z = vecNorm U z := by
  unfold tnorm vecNorm valVec tens
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [iterPd]

theorem jacNorm_tens (U : ι → MvPolynomial (Fin d) ℝ) (i : ℕ) (z : Fin d → ℝ) :
    jacNorm (tens U i) z = tnorm U (i + 1) z := by
  unfold jacNorm tnorm vecNorm frobSq jacMat valVec tens
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (snocEq i) _ _ (fun p => by
    simp only [snocEq, Equiv.coe_fn_mk]
    rw [iterPd_snoc])

/-! ### Degrees -/

theorem finsupp_sum_sub_single {σ : Type*} (s : σ →₀ ℕ) (b : σ) (hb : s b ≠ 0) :
    ((s - Finsupp.single b 1).sum fun _ e => e) + 1 = s.sum fun _ e => e := by
  have hle : Finsupp.single b 1 ≤ s := by
    rw [Finsupp.single_le_iff]; omega
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem totalDegree_pderiv_le (b : Fin d) (f : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.pderiv b f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsb : s b = 0
  · simp [hsb]
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 := MvPolynomial.le_totalDegree hs
    have h2 := finsupp_sum_sub_single s b hsb
    show ((s - Finsupp.single b 1).sum fun _ e => e) ≤ _
    omega

theorem totalDegree_iterPd_le (f : MvPolynomial (Fin d) ℝ) :
    ∀ (i : ℕ) (v : Fin i → Fin d), (iterPd i v f).totalDegree ≤ f.totalDegree - i
  | 0, _ => by show f.totalDegree ≤ f.totalDegree - 0; omega
  | i + 1, v => by
      rw [iterPd_succ]
      refine (totalDegree_pderiv_le _ _).trans ?_
      have := totalDegree_iterPd_le f i (Fin.init v)
      omega

theorem iterPd_eq_zero (f : MvPolynomial (Fin d) ℝ) {D : ℕ} (hf : f.totalDegree ≤ D) :
    ∀ (i : ℕ), D < i → ∀ v : Fin i → Fin d, iterPd i v f = 0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, h, v => by
      rw [iterPd_succ]
      rcases Nat.lt_or_ge D i with hi | hi
      · rw [iterPd_eq_zero f hf i hi, map_zero]
      · have hdeg : (iterPd i (Fin.init v) f).totalDegree = 0 := by
          have := totalDegree_iterPd_le f i (Fin.init v); omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg, MvPolynomial.pderiv_C]

theorem tens_totalDegree (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ}
    (hdeg : ∀ α, (U α).totalDegree ≤ D) (i : ℕ) (p : ι × (Fin i → Fin d)) :
    (tens U i p).totalDegree ≤ D :=
  (totalDegree_iterPd_le (U p.1) i p.2).trans (by have := hdeg p.1; omega)

theorem tnorm_eq_zero_of_lt (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ}
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {i : ℕ} (hi : D < i) (z : Fin d → ℝ) :
    tnorm U i z = 0 := by
  have h0 : ∀ p : ι × (Fin i → Fin d), MvPolynomial.eval z (tens U i p) = 0 := fun p => by
    show MvPolynomial.eval z (iterPd i p.2 (U p.1)) = 0
    rw [iterPd_eq_zero (U p.1) (hdeg p.1) i hi p.2, map_zero]
  simp [tnorm, vecNorm, valVec, h0]

/-! ### One-step ratios and their tails -/

/-- `R_i = ‖∇^{i+1} U(z)‖_F / (D ‖∇^i U(z)‖_F)` (zero when the denominator vanishes). -/
def ratioR (U : ι → MvPolynomial (Fin d) ℝ) (D i : ℕ) (z : Fin d → ℝ) : ℝ :=
  tnorm U (i + 1) z / (D * tnorm U i z)

theorem ratioR_nonneg (U : ι → MvPolynomial (Fin d) ℝ) (D i : ℕ) (z : Fin d → ℝ) :
    0 ≤ ratioR U D i z :=
  div_nonneg (tnorm_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg D) (tnorm_nonneg _ _ _))

theorem measurable_ratioR (U : ι → MvPolynomial (Fin d) ℝ) (D i : ℕ) :
    Measurable (ratioR U D i) :=
  (continuous_tnorm U (i + 1)).measurable.div
    (measurable_const.mul (continuous_tnorm U i).measurable)

theorem ratioR_eq_zero (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ}
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {i : ℕ} (hi : D ≤ i) (z : Fin d → ℝ) :
    ratioR U D i z = 0 := by
  unfold ratioR
  rw [tnorm_eq_zero_of_lt U hdeg (by omega : D < i + 1), zero_div]

/-- `P(R_i > t) ≤ 191 / t`, from Theorem 1(2) applied to `∇^i U`. -/
theorem ratioR_tail (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    (gaussVec d).real {z | t < ratioR U D i z} ≤ 191 / t := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hsub : {z | t < ratioR U D i z} ⊆
      {z | (t * D) * vecNorm (tens U i) z < jacNorm (tens U i) z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [jacNorm_tens]
    change t * D * tnorm U i z < tnorm U (i + 1) z
    unfold ratioR at hz
    rcases (tnorm_nonneg U i z).eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, mul_zero, div_zero] at hz
      linarith
    · rw [lt_div_iff₀ (mul_pos hD0 hpos)] at hz
      rw [mul_assoc]
      exact hz
  calc (gaussVec d).real {z | t < ratioR U D i z}
      ≤ (gaussVec d).real {z | (t * D) * vecNorm (tens U i) z < jacNorm (tens U i) z} :=
        measureReal_mono hsub
    _ ≤ 191 * D / (t * D) :=
        herglotz_vector_gaussian (tens U i) hD (tens_totalDegree U hdeg i) (mul_pos ht hD0)
    _ = 191 / t := by field_simp

/-! ### Layer-cake and Markov steps -/

theorem lintegral_excess_le {X : (Fin d → ℝ) → ℝ} (hX : Measurable X) {C a : ℝ} (hC : 0 ≤ C)
    (ha : 0 < a) (htail : ∀ t, 0 < t → (gaussVec d).real {z | t < X z} ≤ C / t ^ 2) :
    ∫⁻ z, ENNReal.ofReal (max (X z - a) 0) ∂(gaussVec d) ≤ ENNReal.ofReal (C / a) := by
  set μ := gaussVec d
  have hf : Measurable fun z => max (X z - a) 0 := (hX.sub_const a).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt (f := fun z => max (X z - a) 0) μ
    (Filter.Eventually.of_forall fun z => le_max_right (X z - a) 0) hf.aemeasurable]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {z | t < max (X z - a) 0} ≤ ENNReal.ofReal (C / (a + t) ^ 2) := by
    intro t ht
    have ht : 0 < t := ht
    have hset : {z | t < max (X z - a) 0} = {z | a + t < X z} := by
      ext z
      simp only [Set.mem_ofPred_eq, lt_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; left; linarith
    rw [hset, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail (a + t) (by linarith))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t => -C * (a + t)⁻¹) (C / (a + x) ^ 2) x := by
    intro x hx
    have hx : (0 : ℝ) ≤ x := hx
    have hne : a + x ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id' x).const_add a).inv hne).const_mul (-C)
    convert h1 using 1
    field_simp
  have hlim : Tendsto (fun t => -C * (a + t)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (a + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop a tendsto_id)
    have h2 := h1.const_mul (-C)
    rwa [mul_zero] at h2
  have hint : IntegrableOn (fun t => C / (a + t) ^ 2) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t ht => div_nonneg hC (sq_nonneg _)) hlim
  have hval : ∫ t in Set.Ioi (0 : ℝ), C / (a + t) ^ 2 = C / a := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    simp only [add_zero]
    ring
  calc ∫⁻ t in Set.Ioi 0, μ {z | t < max (X z - a) 0}
      ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (C / (a + t) ^ 2) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Set.Ioi 0, C / (a + t) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun t => div_nonneg hC (sq_nonneg _))).symm
    _ = ENNReal.ofReal (C / a) := by rw [hval]

/-- `L^{-1} ∑_{i<L} √R_i`. -/
def avgRoot (U : ι → MvPolynomial (Fin d) ℝ) (D L : ℕ) (z : Fin d → ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ Finset.range L, √(ratioR U D i z)

/-- `S_L = (L^{-1} ∑_{i<L} √R_i)^2`. -/
def sL (U : ι → MvPolynomial (Fin d) ℝ) (D L : ℕ) (z : Fin d → ℝ) : ℝ := avgRoot U D L z ^ 2

theorem measurable_sL (U : ι → MvPolynomial (Fin d) ℝ) (D L : ℕ) : Measurable (sL U D L) := by
  unfold sL avgRoot
  exact (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => (measurable_ratioR U D i).sqrt)).pow_const 2

theorem sqrt_ratioR_tail (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) (i : ℕ) (t : ℝ) (ht : 0 < t) :
    (gaussVec d).real {z | t < √(ratioR U D i z)} ≤ 191 / t ^ 2 := by
  have hset : {z | t < √(ratioR U D i z)} = {z | t ^ 2 < ratioR U D i z} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    exact Real.lt_sqrt ht.le
  rw [hset]
  exact ratioR_tail U hD hdeg i (by positivity)

/-- **Dyadic Markov bound** `P(S_L > y) ≤ 4 · 191 / y`. -/
theorem sL_tail (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {L : ℕ} (hL : 1 ≤ L) {y : ℝ} (hy : 0 < y) :
    (gaussVec d).real {z | y < sL U D L z} ≤ 764 / y := by
  set μ := gaussVec d
  set a := √y / 2 with ha_def
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  have ha : 0 < a := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun z =>
    ∑ i ∈ Finset.range L, ENNReal.ofReal (max (√(ratioR U D i z) - a) 0) with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ =>
    ENNReal.measurable_ofReal.comp (((measurable_ratioR U D i).sqrt.sub_const a).max
      measurable_const)
  have hsub : {z | y < sL U D L z} ⊆ {z | ENNReal.ofReal (L * a) ≤ G z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hm0 : 0 ≤ avgRoot U D L z := mul_nonneg (inv_nonneg.2 hL0.le)
      (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
    have h1 : √y < avgRoot U D L z := by
      have := Real.sqrt_lt_sqrt hy.le hz
      rwa [sL, Real.sqrt_sq hm0] at this
    have hsum : ∑ i ∈ Finset.range L, √(ratioR U D i z) = L * avgRoot U D L z := by
      unfold avgRoot; field_simp
    have h2 : 2 * (L * a) < ∑ i ∈ Finset.range L, √(ratioR U D i z) := by
      rw [hsum]
      have : √y = 2 * a := by rw [ha_def]; ring
      rw [this] at h1
      nlinarith
    have h3 : ∑ i ∈ Finset.range L, (√(ratioR U D i z) - a) ≤
        ∑ i ∈ Finset.range L, max (√(ratioR U D i z) - a) 0 :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    rw [hG]
    simp only
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ∫⁻ z, G z ∂μ ≤ ENNReal.ofReal (L * (191 / a)) := by
    have hmeas : ∀ i ∈ Finset.range L,
        Measurable fun z => ENNReal.ofReal (max (√(ratioR U D i z) - a) 0) := fun i _ =>
      (((measurable_ratioR U D i).sqrt.sub_const a).max measurable_const).ennreal_ofReal
    show ∫⁻ z, ∑ i ∈ Finset.range L, ENNReal.ofReal (max (√(ratioR U D i z) - a) 0) ∂μ ≤ _
    rw [lintegral_finsetSum (Finset.range L)
      (f := fun i z => ENNReal.ofReal (max (√(ratioR U D i z) - a) 0)) hmeas]
    calc ∑ i ∈ Finset.range L, ∫⁻ z, ENNReal.ofReal (max (√(ratioR U D i z) - a) 0) ∂μ
        ≤ ∑ i ∈ Finset.range L, ENNReal.ofReal (191 / a) := Finset.sum_le_sum fun i _ =>
          lintegral_excess_le (measurable_ratioR U D i).sqrt (by norm_num) ha
            (sqrt_ratioR_tail U hD hdeg i)
      _ = ENNReal.ofReal (L * (191 / a)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul hL0.le, ENNReal.ofReal_natCast]
  have hLa : 0 < (L : ℝ) * a := mul_pos hL0 ha
  have hmk : μ {z | ENNReal.ofReal (L * a) ≤ G z} ≤ ENNReal.ofReal (764 / y) := by
    refine (meas_ge_le_lintegral_div hGm.aemeasurable
      (ENNReal.ofReal_pos.2 hLa).ne' ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ z, G z ∂μ) / ENNReal.ofReal (L * a)
        ≤ ENNReal.ofReal (L * (191 / a)) / ENNReal.ofReal (L * a) :=
          ENNReal.div_le_div_right hint _
      _ = ENNReal.ofReal (L * (191 / a) / (L * a)) := (ENNReal.ofReal_div_of_pos hLa).symm
      _ = ENNReal.ofReal (764 / y) := by
          congr 1
          have hy' : y = (2 * a) ^ 2 := by
            rw [ha_def]; ring_nf; rw [Real.sq_sqrt hy.le]
          rw [hy']
          field_simp
          ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hmk)

/-! ### The random scale `K` -/

/-- `K = max(1, sup_s w_{2^s} S_{2^s})`. -/
def Kenv (U : ι → MvPolynomial (Fin d) ℝ) (D : ℕ) (A : ℝ) (z : Fin d → ℝ) : ℝ :=
  max 1 (⨆ s : ℕ, dyadW A (2 ^ s) * sL U D (2 ^ s) z)

theorem measurable_Kenv (U : ι → MvPolynomial (Fin d) ℝ) (D : ℕ) (A : ℝ) :
    Measurable (Kenv U D A) :=
  measurable_const.max (Measurable.iSup fun s => measurable_const.mul (measurable_sL U D _))

theorem one_le_Kenv (U : ι → MvPolynomial (Fin d) ℝ) (D : ℕ) (A : ℝ) (z : Fin d → ℝ) :
    1 ≤ Kenv U D A z := le_max_left _ _

/-- Tail of `K`: `P(K > x) ≤ 764 W / x`, `W = 2/(1 - 2^{-1/4})`. -/
theorem Kenv_tail (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {A : ℝ} (hA : 0 < A) {x : ℝ} (hx : 1 ≤ x) :
    (gaussVec d).real {z | x < Kenv U D A z} ≤ 764 * (2 / (1 - rq)) / x := by
  set μ := gaussVec d
  have hx0 : 0 < x := by linarith
  have hw : ∀ s : ℕ, 0 < dyadW A (2 ^ s) := fun s => dyadW_pos hA (by positivity)
  have hsub : {z | x < Kenv U D A z} ⊆
      ⋃ s : ℕ, {z | x / dyadW A (2 ^ s) < sL U D (2 ^ s) z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Kenv, lt_max_iff] at hz
    rcases hz with h | h
    · exact absurd h (not_lt.2 hx)
    · obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup h
      refine Set.mem_iUnion.2 ⟨s, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [div_lt_iff₀ (hw s)]
      calc x < _ := hs
        _ = _ := mul_comm _ _
  have hW : ∑' s : ℕ, ENNReal.ofReal (dyadW A (2 ^ s)) ≤ ENNReal.ofReal (2 / (1 - rq)) := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => (hw s).le)]
    exact ENNReal.ofReal_le_ofReal (dyadW_sum_le hA n)
  have hterm : ∀ s : ℕ, μ {z | x / dyadW A (2 ^ s) < sL U D (2 ^ s) z} ≤
      ENNReal.ofReal (764 / x) * ENNReal.ofReal (dyadW A (2 ^ s)) := by
    intro s
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hx0.le)]
    refine ENNReal.ofReal_le_ofReal ((sL_tail U hD hdeg Nat.one_le_two_pow
      (div_pos hx0 (hw s))).trans (le_of_eq ?_))
    field_simp
  have hμ : μ {z | x < Kenv U D A z} ≤ ENNReal.ofReal (764 * (2 / (1 - rq)) / x) := by
    calc μ {z | x < Kenv U D A z}
        ≤ μ (⋃ s : ℕ, {z | x / dyadW A (2 ^ s) < sL U D (2 ^ s) z}) := measure_mono hsub
      _ ≤ ∑' s : ℕ, μ {z | x / dyadW A (2 ^ s) < sL U D (2 ^ s) z} := measure_iUnion_le _
      _ ≤ ∑' s : ℕ, ENNReal.ofReal (764 / x) * ENNReal.ofReal (dyadW A (2 ^ s)) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (764 / x) * ∑' s : ℕ, ENNReal.ofReal (dyadW A (2 ^ s)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (764 / x) * ENNReal.ofReal (2 / (1 - rq)) := by gcongr
      _ = ENNReal.ofReal (764 * (2 / (1 - rq)) / x) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hx0.le)]
          congr 1
          ring
  have hpos : 0 ≤ 764 * (2 / (1 - rq)) / x :=
    div_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num)
      (by linarith [rq_lt_one]))) hx0.le
  exact ENNReal.toReal_le_of_le_ofReal hpos hμ

/-! ### Pathwise higher-derivative control -/

theorem sum_sqrt_ratio_le (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ}
    (hdeg : ∀ α, (U α).totalDegree ≤ D) (L : ℕ) (z : Fin d → ℝ) :
    ∑ i ∈ Finset.range L, √(ratioR U D i z) ≤ ∑ i ∈ Finset.range D, √(ratioR U D i z) := by
  rcases le_or_gt L D with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun i _ _ => Real.sqrt_nonneg _)
  · rw [← Finset.sum_range_add_sum_Ico _ h.le, Finset.sum_eq_zero (s := Finset.Ico D L)
      (fun i hi => by rw [ratioR_eq_zero U hdeg (Finset.mem_Ico.1 hi).1, Real.sqrt_zero]),
      add_zero]

theorem sL_le (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hdeg : ∀ α, (U α).totalDegree ≤ D)
    {L : ℕ} (hL : 1 ≤ L) (z : Fin d → ℝ) :
    sL U D L z ≤ (∑ i ∈ Finset.range D, √(ratioR U D i z)) ^ 2 := by
  unfold sL avgRoot
  have hs0 : 0 ≤ ∑ i ∈ Finset.range L, √(ratioR U D i z) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL)
  have h1 : (L : ℝ)⁻¹ * ∑ i ∈ Finset.range L, √(ratioR U D i z) ≤
      ∑ i ∈ Finset.range D, √(ratioR U D i z) :=
    (mul_le_of_le_one_left hs0 hinv).trans (sum_sqrt_ratio_le U hdeg L z)
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hs0) h1 2

theorem bddAbove_Kenv (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ}
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {A : ℝ} (hA : 0 < A) (z : Fin d → ℝ) :
    BddAbove (Set.range fun s : ℕ => dyadW A (2 ^ s) * sL U D (2 ^ s) z) := by
  refine ⟨(∑ i ∈ Finset.range D, √(ratioR U D i z)) ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hw1 := dyadW_le_one hA (by positivity : (0 : ℝ) < 2 ^ s)
  have hS0 : 0 ≤ sL U D (2 ^ s) z := sq_nonneg _
  calc dyadW A (2 ^ s) * sL U D (2 ^ s) z ≤ 1 * sL U D (2 ^ s) z :=
        mul_le_mul_of_nonneg_right hw1 hS0
    _ = sL U D (2 ^ s) z := one_mul _
    _ ≤ _ := sL_le U hdeg Nat.one_le_two_pow z

/-- AM--GM in the form `∏_{i<j} x_i ≤ ((∑_{i<j} x_i)/j)^j`. -/
theorem prod_le_avg_pow (j : ℕ) (hj : 1 ≤ j) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i ∈ Finset.range j, x i ≤ ((∑ i ∈ Finset.range j, x i) / j) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hw : ∑ _i ∈ Finset.range j, (j : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range j) (fun _ => (j : ℝ)⁻¹) x
    (fun _ _ => inv_nonneg.2 hj0.le) hw (fun i _ => hx i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hx i)] at h
  have hP : 0 ≤ ∏ i ∈ Finset.range j, x i := Finset.prod_nonneg fun i _ => hx i
  have h2 : ∑ i ∈ Finset.range j, (j : ℝ)⁻¹ * x i = (∑ i ∈ Finset.range j, x i) / j := by
    rw [← Finset.mul_sum]; ring
  rw [h2] at h
  calc ∏ i ∈ Finset.range j, x i
      = ((∏ i ∈ Finset.range j, x i) ^ ((j : ℝ)⁻¹)) ^ j :=
        (Real.rpow_inv_natCast_pow hP (by omega)).symm
    _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg hP _) h j

theorem exists_dyadic (j : ℕ) (hj : 1 ≤ j) : ∃ s : ℕ, j ≤ 2 ^ s ∧ 2 ^ s < 2 * j := by
  have h1 := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  have h2 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  rcases h1.eq_or_lt with h | h
  · refine ⟨Nat.log 2 j, h.ge, ?_⟩
    rw [h]; omega
  · refine ⟨Nat.log 2 j + 1, h2.le, ?_⟩
    rw [pow_succ]
    generalize 2 ^ Nat.log 2 j = P at h ⊢
    omega

/-- Points where a vanishing derivative tensor forces the next one to vanish. -/
def goodSet (U : ι → MvPolynomial (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ i, tnorm U i z = 0 → tnorm U (i + 1) z = 0}

theorem goodSet_zero_prop {U : ι → MvPolynomial (Fin d) ℝ} {z : Fin d → ℝ}
    (hz : z ∈ goodSet U) {i : ℕ} (hi : tnorm U i z = 0) : ∀ k, tnorm U (i + k) z = 0
  | 0 => hi
  | k + 1 => hz _ (goodSet_zero_prop hz hi k)

theorem ae_goodSet (hnull : PolynomialZeroSetNull) (U : ι → MvPolynomial (Fin d) ℝ) :
    ∀ᵐ z ∂(gaussVec d), z ∈ goodSet U := by
  rw [ae_iff]
  have hc : {z | ¬ z ∈ goodSet U} =
      ⋃ i, {z | tnorm U i z = 0 ∧ tnorm U (i + 1) z ≠ 0} := by
    ext z
    simp [goodSet]
  rw [hc]
  refine measure_iUnion_null fun i => ?_
  by_cases hall : ∀ p, tens U i p = 0
  · have hempty : {z | tnorm U i z = 0 ∧ tnorm U (i + 1) z ≠ 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      have hz0 : ∀ p : ι × (Fin (i + 1) → Fin d), MvPolynomial.eval z (tens U (i + 1) p) = 0 :=
        fun p => by
          show MvPolynomial.eval z (iterPd (i + 1) p.2 (U p.1)) = 0
          rw [iterPd_succ, show iterPd i (Fin.init p.2) (U p.1) = 0 from hall (p.1, Fin.init p.2),
            map_zero, map_zero]
      simp [tnorm, vecNorm, valVec, hz0]
    rw [hempty, measure_empty]
  · push_neg at hall
    obtain ⟨p, hp⟩ := hall
    refine measure_mono_null (fun z hz => ?_) (hnull d _ hp)
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have h0 := hz.1
    unfold tnorm vecNorm valVec at h0
    rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ _)
    exact (pow_eq_zero_iff two_ne_zero).1 this

theorem tnorm_telescope (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (z : Fin d → ℝ) : ∀ j : ℕ, (∀ i < j, tnorm U i z ≠ 0) →
      tnorm U j z = tnorm U 0 z * ∏ i ∈ Finset.range j, ((D : ℝ) * ratioR U D i z)
  | 0, _ => by simp
  | j + 1, h => by
      rw [Finset.prod_range_succ, ← mul_assoc,
        ← tnorm_telescope U hD z j (fun i hi => h i (by omega))]
      have hj := h j (by omega)
      have hD0 : (D : ℝ) ≠ 0 := by
        have : (0 : ℝ) < D := by exact_mod_cast hD
        exact this.ne'
      unfold ratioR
      field_simp

/-- **Lemma 1(2)**, pathwise form on `goodSet`. -/
theorem higher_deriv_on_good (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {A : ℝ} (hA : 0 < A) {z : Fin d → ℝ}
    (hz : z ∈ goodSet U) (j : ℕ) (hj : 1 ≤ j) :
    tnorm U j z ≤
      (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Kenv U D A z / dyadW A j) ^ j * vecNorm U z := by
  have hK1 := one_le_Kenv U D A z
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hwj := dyadW_pos hA hj0
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hvec : 0 ≤ vecNorm U z := Real.sqrt_nonneg _
  by_cases hzero : tnorm U j z = 0
  · rw [hzero]
    exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) hwj.le) _) hvec
  have hall : ∀ i < j, tnorm U i z ≠ 0 := by
    intro i hi h0
    have := goodSet_zero_prop hz h0 (j - i)
    rw [show i + (j - i) = j by omega] at this
    exact hzero this
  -- choose the dyadic scale
  obtain ⟨s, hs1, hs2⟩ := exists_dyadic j hj
  set L : ℕ := 2 ^ s with hLdef
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hjL : (j : ℝ) ≤ L := by exact_mod_cast hs1
  have hLj : (L : ℝ) < 2 * j := by exact_mod_cast hs2
  have hLcast : (L : ℝ) = (2 : ℝ) ^ s := by rw [hLdef]; push_cast; ring
  set m := avgRoot U D L z with hm
  have hm0 : 0 ≤ m := mul_nonneg (inv_nonneg.2 hL0.le)
    (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  -- (a) average over the first `j` ratios is at most `2 m`
  have hsumj : 0 ≤ ∑ i ∈ Finset.range j, √(ratioR U D i z) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hsumL : 0 ≤ ∑ i ∈ Finset.range L, √(ratioR U D i z) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have havg : (∑ i ∈ Finset.range j, √(ratioR U D i z)) / j ≤ 2 * m := by
    have hsub : ∑ i ∈ Finset.range j, √(ratioR U D i z) ≤
        ∑ i ∈ Finset.range L, √(ratioR U D i z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs1)
        (fun i _ _ => Real.sqrt_nonneg _)
    rw [div_le_iff₀ hj0, hm, avgRoot]
    have e : 2 * ((L : ℝ)⁻¹ * ∑ i ∈ Finset.range L, √(ratioR U D i z)) * j =
        (∑ i ∈ Finset.range L, √(ratioR U D i z)) * (2 * j / L) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ 2 * (j : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
    calc ∑ i ∈ Finset.range j, √(ratioR U D i z)
        ≤ ∑ i ∈ Finset.range L, √(ratioR U D i z) := hsub
      _ ≤ _ := le_mul_of_one_le_right hsumL h1
  -- (b) product of ratios via AM--GM
  have hprod : ∏ i ∈ Finset.range j, ratioR U D i z ≤ (4 * sL U D L z) ^ j := by
    have hsq : ∏ i ∈ Finset.range j, ratioR U D i z =
        (∏ i ∈ Finset.range j, √(ratioR U D i z)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (ratioR_nonneg U D i z)).symm
    have hamgm := prod_le_avg_pow j hj (fun i => √(ratioR U D i z))
      (fun i => Real.sqrt_nonneg _)
    have hp0 : 0 ≤ ∏ i ∈ Finset.range j, √(ratioR U D i z) :=
      Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    have havg0 : 0 ≤ (∑ i ∈ Finset.range j, √(ratioR U D i z)) / j := div_nonneg hsumj hj0.le
    rw [hsq]
    calc (∏ i ∈ Finset.range j, √(ratioR U D i z)) ^ 2
        ≤ (((∑ i ∈ Finset.range j, √(ratioR U D i z)) / j) ^ j) ^ 2 :=
          pow_le_pow_left₀ hp0 hamgm 2
      _ ≤ ((2 * m) ^ j) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg havg0 _) (pow_le_pow_left₀ havg0 havg j) 2
      _ = (4 * sL U D L z) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul, show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
          rfl
  -- (c) `S_L ≤ K / w_L ≤ 2^{1/4} K / w_j`
  have hwL := dyadW_pos hA hL0
  have hSK : dyadW A L * sL U D L z ≤ Kenv U D A z := by
    refine le_trans ?_ (le_max_right _ _)
    have := le_ciSup (bddAbove_Kenv U hdeg hA z) s
    simpa [hLcast] using this
  have hdbl : rq * dyadW A j ≤ dyadW A L := dyadW_doubling hA hj0 hjL hLj
  have hc : 4 * sL U D L z ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Kenv U D A z / dyadW A j := by
    have h1 : sL U D L z ≤ Kenv U D A z / dyadW A L := by
      rw [le_div_iff₀ hwL]; linarith
    have h2 : Kenv U D A z / dyadW A L ≤ Kenv U D A z / (rq * dyadW A j) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos rq_pos hwj) hdbl
    have h3 : 4 * (Kenv U D A z / (rq * dyadW A j)) =
        4 * rq⁻¹ * Kenv U D A z / dyadW A j := by
      field_simp
    rw [rq_inv] at h3
    linarith
  have hSL0 : 0 ≤ 4 * sL U D L z := mul_nonneg (by norm_num) (sq_nonneg _)
  have hprod' : ∏ i ∈ Finset.range j, ratioR U D i z ≤
      (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Kenv U D A z / dyadW A j) ^ j :=
    hprod.trans (pow_le_pow_left₀ hSL0 hc j)
  -- (d) telescoping
  rw [tnorm_telescope U hD z j hall, tnorm_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  have hc0 : 0 ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Kenv U D A z / dyadW A j :=
    div_nonneg (by positivity) hwj.le
  calc vecNorm U z * ((D : ℝ) ^ j * ∏ i ∈ Finset.range j, ratioR U D i z)
      ≤ vecNorm U z * ((D : ℝ) ^ j *
          (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Kenv U D A z / dyadW A j) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod' (by positivity)) hvec
    _ = (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Kenv U D A z / dyadW A j) ^ j * vecNorm U z := by
        rw [← mul_pow]
        ring

/-- **Lemma 1 (dyadic simultaneous higher-derivative control).** Let `U : ℝ^d → ℝ^ι` be a vector
polynomial whose coordinates have total degree at most `D ≥ 1`, `Z` standard Gaussian, and
`A > 0`. With `w_j = min(j/A, A/j)^{1/4}`, the random variable `K = Kenv U D A` is measurable,
`K ≥ 1`, `P(K > x) ≤ 764 W / x ≤ 9604 / x` for `x ≥ 1` where `W = 2/(1 - 2^{-1/4})`, and —
given that zero sets of nonzero polynomials are Gaussian-null — almost surely, for every
`j ≥ 1`, `‖∇^j U(Z)‖_F ≤ (4 · 2^{1/4} D K / w_j)^j ‖U(Z)‖`. -/
theorem dyadic_envelope (U : ι → MvPolynomial (Fin d) ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {A : ℝ} (hA : 0 < A) :
    Measurable (Kenv U D A) ∧ (∀ z, 1 ≤ Kenv U D A z) ∧
    (∀ x : ℝ, 1 ≤ x →
      (gaussVec d).real {z | x < Kenv U D A z} ≤ 764 * (2 / (1 - rq)) / x ∧
      764 * (2 / (1 - rq)) / x ≤ 9604 / x) ∧
    (PolynomialZeroSetNull → ∀ᵐ z ∂(gaussVec d), ∀ j : ℕ, 1 ≤ j →
      tnorm U j z ≤
        (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Kenv U D A z / dyadW A j) ^ j * vecNorm U z) := by
  refine ⟨measurable_Kenv U D A, one_le_Kenv U D A, fun x hx => ⟨Kenv_tail U hD hdeg hA hx,
    div_le_div_of_nonneg_right dyad_const_le (by linarith)⟩, fun hnull => ?_⟩
  filter_upwards [ae_goodSet hnull U] with z hz j hj
  exact higher_deriv_on_good U hD hdeg hA hz j hj

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
