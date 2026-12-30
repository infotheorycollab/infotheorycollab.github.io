import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.GramForm
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.GramScale
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Energy

/-! Lemma 1: uniform Gram concentration and noise bounds. -/

open MeasureTheory ProbabilityTheory Real Filter Finset Matrix
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

/-- `‖X_Jᵀ z / n‖₂`. -/
def noiseCorrelation (ω : Sample n p) (J : Finset (Fin p)) : ℝ :=
  √(∑ j ∈ J, (columnScore ω.1 ω.2 j / n)^2)

/-- The joint event of Lemma 1, clauses (a), (b) and (c). -/
def GramEvent (k : ℕ) (σ : ℝ) (S : Finset (Fin p)) : Set (Sample n p) :=
  {ω | (∀ s, 1 ≤ s → s ≤ k → ∀ J ⊆ S, J.card ≤ s → ‖gramBlock ω.1 J J - 1‖ ≤ gramDelta n s k) ∧
    (∀ s, 1 ≤ s → s ≤ k → ∀ J : Finset (Fin p), J.card ≤ s →
      ‖gramBlock ω.1 J J - 1‖ ≤ gramDelta n s p) ∧
    ‖ω.2‖ / √n ≤ 2*σ ∧
    ∀ J : Finset (Fin p), J.card ≤ k → noiseCorrelation ω J ≤ 2*σ*√(1 + gramDelta n J.card p)}

/-- One block fails with the net bound. -/
theorem block_tail (hn : 0 < n) (J : Finset (Fin p)) {δ : ℝ} (hδ : 0 < δ) :
    (designMeasure n p).real {X | δ < ‖gramBlock X J J - 1‖} ≤
      9^J.card * (2 * exp (-((n:ℝ)/8 * min ((δ/2)^2) (δ/2)))) := by
  classical
  obtain ⟨N, hcard, hN, hcov⟩ := exists_quarter_net J
  let bad (v : EuclideanSpace ℝ J) : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {X | δ/2 ≤ |‖designApply X (extendZero J (WithLp.ofLp v))‖^2 / n - 1|}
  have hsub : {X : Matrix (Fin n) (Fin p) ℝ | δ < ‖gramBlock X J J - 1‖} ⊆ ⋃ v ∈ N, bad v := by
    intro X hX
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    have h := opNorm_le_of_net (gramBlock X J J - 1) (gramBlock_symm X J) hN hcov
      (τ := δ/2) (by positivity) (fun v hv => by
        have h1 := hno v hv
        simp only [bad, Set.mem_setOf_eq, not_le] at h1
        rw [sub_mulVec, one_mulVec, dotProduct_sub, gramBlock_form, real_inner_self_eq_norm_sq]
        have h2 : (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = 1 := by
          have := hN v hv
          have h3 := EuclideanSpace.real_norm_sq_eq v
          rw [this] at h3
          simpa [dotProduct, sq] using h3.symm
        rw [h2]
        exact h1.le)
    have : δ < ‖gramBlock X J J - 1‖ := hX
    linarith
  have hb (v) (hv : v ∈ N) : (designMeasure n p).real (bad v) ≤
      2 * exp (-((n:ℝ)/8 * min ((δ/2)^2) (δ/2))) := by
    refine design_energy_tail hn ?_ (half_pos hδ)
    rw [← vecNorm_sq, vecNorm_extendZero]
    have := hN v hv
    change ‖v‖^2 = 1
    rw [this]; norm_num
  calc _ ≤ (designMeasure n p).real (⋃ v ∈ N, bad v) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ N, (designMeasure n p).real (bad v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, 2 * exp (-((n:ℝ)/8 * min ((δ/2)^2) (δ/2))) := sum_le_sum hb
    _ = N.card * (2 * exp (-((n:ℝ)/8 * min ((δ/2)^2) (δ/2)))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        rw [Fintype.card_coe] at hcard
        exact_mod_cast hcard

/-- The exponent at `u_s = δ_s(D)/2 = 50 √x_s` for `0 < x_s ≤ 1`. -/
theorem delta_exponent (hn : 0 < n) {s D : ℕ} (hs : 0 < s) (hsD : s ≤ D)
    (hx : entropyScale D s ≤ n) :
    50/8 * entropyScale D s ≤ (n:ℝ)/8 * min ((gramDelta n s D/2)^2) (gramDelta n s D/2) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hsc : 0 < entropyScale D s :=
    (by exact_mod_cast hs : (0:ℝ) < s).trans_le (entropyScale_ge_self hs hsD)
  let x := entropyScale D s / n
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hnR).mpr hx
  have hsq : x ≤ √x := by
    rw [le_sqrt hx0 hx0]
    nlinarith
  have hmin : 50*x ≤ min ((gramDelta n s D/2)^2) (gramDelta n s D/2) := by
    refine le_min ?_ ?_
    · rw [div_pow, gramDelta_sq hsD]; change 50*x ≤ 10000*x/2^2; linarith
    · unfold gramDelta; change 50*x ≤ 100*√x/2; linarith
  calc _ = (n:ℝ)/8 * (50*x) := by simp only [x]; field_simp
    _ ≤ _ := by gcongr

/-- All blocks inside a set of `D` columns, over all sizes up to `k`. -/
theorem blocks_tail (hn : 0 < n) {k : ℕ} (T : Finset (Fin p)) (hk : 0 < k) (hkT : k ≤ T.card)
    (hx : entropyScale T.card k ≤ n) :
    (designMeasure n p).real {X | ∃ s, 1 ≤ s ∧ s ≤ k ∧ ∃ J ⊆ T, J.card ≤ s ∧
      gramDelta n s T.card < ‖gramBlock X J J - 1‖} ≤ 2 / (k:ℝ)^2 := by
  classical
  set d := T.card with hd
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  let bad (s : ℕ) (J : Finset (Fin p)) : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {X | gramDelta n s d < ‖gramBlock X J J - 1‖}
  have hsub : {X : Matrix (Fin n) (Fin p) ℝ | ∃ s, 1 ≤ s ∧ s ≤ k ∧ ∃ J ⊆ T, J.card ≤ s ∧
      gramDelta n s d < ‖gramBlock X J J - 1‖} ⊆
      ⋃ s ∈ Icc 1 k, ⋃ J ∈ T.powersetCard s, bad s J := by
    rintro X ⟨s, hs1, hsk, J, hJ, hJs, hX⟩
    rcases Nat.eq_zero_or_pos J.card with h0 | h0
    · exfalso
      have hJ0 : J = ∅ := card_eq_zero.mp h0
      subst hJ0
      have hz : gramBlock X (∅ : Finset (Fin p)) ∅ - 1 = 0 := by
        ext i; exact (notMem_empty _ i.2).elim
      rw [hz, norm_zero] at hX
      exact absurd (gramDelta_nonneg n s d) (not_le.mpr hX)
    · simp only [Set.mem_iUnion]
      refine ⟨J.card, mem_Icc.mpr ⟨h0, hJs.trans hsk⟩, J, mem_powersetCard.mpr ⟨hJ, rfl⟩, ?_⟩
      exact (gramDelta_mono hJs (hsk.trans hkT)).trans_lt hX
  have hone (s : ℕ) (hs : s ∈ Icc 1 k) :
      (designMeasure n p).real (⋃ J ∈ T.powersetCard s, bad s J) ≤ 2 / (d:ℝ)^3 := by
    obtain ⟨hs1, hsk⟩ := mem_Icc.mp hs
    have hsd : s ≤ d := hsk.trans hkT
    have hxs : entropyScale d s ≤ n := (entropyScale_mono hs1 hsk hkT).trans hx
    have hδ : 0 < gramDelta n s d := by
      unfold gramDelta
      have : 0 < entropyScale d s :=
        (by exact_mod_cast hs1 : (0:ℝ) < s).trans_le (entropyScale_ge_self hs1 hsd)
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    have hJ (J) (hJ : J ∈ T.powersetCard s) : (designMeasure n p).real (bad s J) ≤
        9^s * (2 * exp (-(50/8 * entropyScale d s))) := by
      obtain ⟨_, hc⟩ := mem_powersetCard.mp hJ
      refine (block_tail hn J hδ).trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (delta_exponent hn hs1 hsd hxs))) two_pos.le) (by positivity)
    calc _ ≤ ∑ J ∈ T.powersetCard s, (designMeasure n p).real (bad s J) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _J ∈ T.powersetCard s, 9^s * (2 * exp (-(50/8 * entropyScale d s))) := sum_le_sum hJ
      _ = (d.choose s : ℝ) * (9^s * (2 * exp (-(50/8 * entropyScale d s)))) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ _ := union_exponent hs1 hsd
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ Icc 1 k, (designMeasure n p).real (⋃ J ∈ T.powersetCard s, bad s J) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Icc 1 k, 2 / (d:ℝ)^3 := sum_le_sum hone
    _ = (k:ℝ) * (2 / (d:ℝ)^3) := by simp
    _ ≤ (k:ℝ) * (2 / (k:ℝ)^3) := by gcongr
    _ = _ := by field_simp

/-- Noise norm tail at twice the standard deviation. -/
theorem noise_tail (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) :
    (noiseMeasure n σ).real {z | ¬ ‖z‖ / √n ≤ 2*σ} ≤ 2 * exp (-(3*(n:ℝ)/8)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hscale : noiseMeasure n σ = (gaussianRows n).map (fun g => WithLp.toLp 2 (fun i => σ * g i)) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun _ (x : ℝ) => σ * x) (fun _ => by fun_prop)
    have h1 : (gaussianReal 0 1).map (fun x => σ * x) = gaussianReal 0 (σ^2).toNNReal := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    simp_rw [h1] at h
    unfold noiseMeasure gaussianRows
    have hm1 : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
    have hm2 : Measurable (fun (x : Fin n → ℝ) (i : Fin n) => σ * x i) := by fun_prop
    rw [← h, Measure.map_map hm1 hm2]
    rfl
  have hm : MeasurableSet {z : Obs n | ¬ ‖z‖ / √n ≤ 2*σ} :=
    (measurableSet_le (f := fun z : Obs n => ‖z‖ / √n) (measurable_norm.div_const _)
      measurable_const).compl
  have hmap : Measurable (fun g : Fin n → ℝ => (WithLp.toLp 2 (fun i => σ * g i) : Obs n)) := by
    fun_prop
  rw [hscale, map_measureReal_apply hmap hm]
  have h := chiSquare_two_sided hn (u := 3) (by norm_num)
  have he : -((n:ℝ)/8 * min ((3:ℝ)^2) 3) = -(3*(n:ℝ)/8) := by norm_num; ring
  rw [he] at h
  refine (measureReal_mono ?_).trans h
  intro g hg
  simp only [Set.mem_preimage, Set.mem_setOf_eq, not_le] at hg ⊢
  have hE : 0 ≤ rowEnergy g := sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖(WithLp.toLp 2 (fun i => σ * g i) : Obs n)‖ = σ * √(rowEnergy g) := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖(WithLp.toLp 2 (fun i => σ * g i) : Obs n) i‖^2 = σ^2 * rowEnergy g := by
      simp [rowEnergy, mul_sum, mul_pow]
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq hσ]
  rw [hnorm, lt_div_iff₀ (sqrt_pos.mpr hnR), mul_comm 2 σ, mul_assoc] at hg
  have h2 : 2 * √(n:ℝ) < √(rowEnergy g) := lt_of_mul_lt_mul_left hg hσ
  have h3 : 4 * (n:ℝ) < rowEnergy g := by
    have := (lt_sqrt (by positivity)).mp h2
    rw [mul_pow, sq_sqrt hnR.le] at this
    linarith
  have h4 : 4 < rowEnergy g / n := (lt_div_iff₀ hnR).mpr h3
  exact le_abs.mpr (Or.inl (by linarith))

/-- `‖X_J v‖² ≤ (1+δ) n ‖v‖²` on a controlled block. -/
theorem norm_designApply_le {X : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n) {J : Finset (Fin p)} {δ : ℝ}
    (h : ‖gramBlock X J J - 1‖ ≤ δ) {v : Fin p → ℝ} (hv : ∀ j ∉ J, v j = 0) :
    ‖designApply X v‖^2 ≤ (1+δ) * n * vecNorm v^2 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (abs_le.mp (gram_form_le h hv hv)).2
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : v ⬝ᵥ v = vecNorm v^2 := by rw [vecNorm_sq]; simp [dotProduct, sq]
  rw [h2] at h1
  have h3 : ‖designApply X v‖^2 / n ≤ (1+δ) * vecNorm v^2 := by nlinarith
  rw [div_le_iff₀ hnR] at h3
  linarith

theorem norm_designApply_ge {X : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n) {J : Finset (Fin p)} {δ : ℝ}
    (h : ‖gramBlock X J J - 1‖ ≤ δ) {v : Fin p → ℝ} (hv : ∀ j ∉ J, v j = 0) :
    (1-δ) * n * vecNorm v^2 ≤ ‖designApply X v‖^2 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (abs_le.mp (gram_form_le h hv hv)).1
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : v ⬝ᵥ v = vecNorm v^2 := by rw [vecNorm_sq]; simp [dotProduct, sq]
  rw [h2] at h1
  have h3 : (1-δ) * vecNorm v^2 ≤ ‖designApply X v‖^2 / n := by nlinarith
  rw [le_div_iff₀ hnR] at h3
  linarith

/-- The column scores against `r` are the design adjoint applied to `r`. -/
theorem sum_mul_columnScore (X : Matrix (Fin n) (Fin p) ℝ) (r : Obs n) (v : Fin p → ℝ) :
    ∑ j, v j * columnScore X r j = ⟪designApply X v, r⟫ := by
  unfold columnScore designApply
  simp only [PiLp.inner_apply, mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show (⟪∑ j, X i j * v j, r i⟫ : ℝ) = (∑ j, X i j * v j) * r i by simp [mul_comm], sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- Clause (c) follows from the block bound and the noise norm bound. -/
theorem noiseCorrelation_le (hn : 0 < n) {ω : Sample n p} {J : Finset (Fin p)} {δ σ : ℝ}
    (h : ‖gramBlock ω.1 J J - 1‖ ≤ δ) (hz : ‖ω.2‖ / √n ≤ 2*σ) :
    noiseCorrelation ω J ≤ 2*σ*√(1+δ) := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  let v : Fin p → ℝ := fun j => if j ∈ J then columnScore ω.1 ω.2 j / n else 0
  have hv : ∀ j ∉ J, v j = 0 := fun j hj => by simp [v, hj]
  have hvn : vecNorm v = noiseCorrelation ω J := by
    rw [← sqrt_sq (vecNorm_nonneg v), vecNorm_sq]
    unfold noiseCorrelation
    congr 1
    rw [← sum_subset (subset_univ J) (fun j _ hj => by rw [hv j hj]; norm_num)]
    exact sum_congr rfl fun j hj => by simp [v, hj]
  rw [← hvn]
  rcases (vecNorm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    have : 0 ≤ 2*σ := (by positivity : 0 ≤ ‖ω.2‖ / √n).trans hz
    positivity
  have h1 : vecNorm v^2 * n = ⟪designApply ω.1 v, ω.2⟫ := by
    rw [← sum_mul_columnScore, vecNorm_sq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · simp only [v, hj, if_true]; field_simp
    · rw [hv j hj]; ring
  have h2 : ‖designApply ω.1 v‖ ≤ √(1+δ) * √n * vecNorm v := by
    rw [← sqrt_mul (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    exact norm_designApply_le hn h hv
  have h3 : ‖ω.2‖ ≤ 2*σ*√n := (div_le_iff₀ (sqrt_pos.mpr hnR)).mp hz
  have h4 := real_inner_le_norm (designApply ω.1 v) ω.2
  rw [← h1] at h4
  have h5 : vecNorm v^2 * n ≤ (√(1+δ) * √n * vecNorm v) * (2*σ*√n) :=
    h4.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
  have h6 : (√(1+δ) * √n * vecNorm v) * (2*σ*√n) = (2*σ*√(1+δ)) * vecNorm v * n := by
    calc _ = (2*σ*√(1+δ)) * vecNorm v * (√n*√n) := by ring
      _ = _ := by rw [mul_self_sqrt hnR.le]
  rw [h6] at h5
  have h7 := le_of_mul_le_mul_right h5 hnR
  rw [sq] at h7
  exact le_of_mul_le_mul_right h7 h0

/-- Finite-sample form of Lemma 1. -/
theorem gramEvent_compl_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (S : Finset (Fin p))
    (hS : S.card = k) (hn : (k:ℝ) * (parL p k + 1) ≤ n) :
    (regressionMeasure n p σ).real (GramEvent k σ S)ᶜ ≤ 4/(k:ℝ)^2 + 2 * exp (-(3*(k:ℝ)/8)) := by
  have hkp : k ≤ p := by simpa [hS] using card_le_univ S
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hpR : (0:ℝ) < p := by exact_mod_cast hk.trans_le hkp
  have hL : 0 ≤ parL p k := log_nonneg ((one_le_div hkR).mpr (by exact_mod_cast hkp))
  have hkn : (k:ℝ) ≤ n := by nlinarith
  have hn0 : 0 < n := hk.trans_le (by exact_mod_cast hkn)
  have hsk : entropyScale k k ≤ n := by
    unfold entropyScale
    rw [log_e_div hk hk]; linarith
  have hsp : entropyScale p k ≤ n := by
    unfold entropyScale
    rw [log_e_div hk (hk.trans_le hkp)]
    unfold parL at hn
    rw [log_div hpR.ne' hkR.ne'] at hn
    linarith
  let E₁ : Set (Matrix (Fin n) (Fin p) ℝ) := {X | ∃ s, 1 ≤ s ∧ s ≤ k ∧ ∃ J ⊆ S, J.card ≤ s ∧
      gramDelta n s S.card < ‖gramBlock X J J - 1‖}
  let E₂ : Set (Matrix (Fin n) (Fin p) ℝ) := {X | ∃ s, 1 ≤ s ∧ s ≤ k ∧
    ∃ J ⊆ (univ : Finset (Fin p)), J.card ≤ s ∧
      gramDelta n s (univ : Finset (Fin p)).card < ‖gramBlock X J J - 1‖}
  let E₃ : Set (Obs n) := {z | ¬ ‖z‖ / √n ≤ 2*σ}
  have hsub : (GramEvent k σ S)ᶜ ⊆ (Prod.fst ⁻¹' E₁ ∪ Prod.fst ⁻¹' E₂) ∪
      (Prod.snd ⁻¹' E₃ : Set (Sample n p)) := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, not_or] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    apply hω
    have ha : ∀ s, 1 ≤ s → s ≤ k → ∀ J ⊆ S, J.card ≤ s →
        ‖gramBlock ω.1 J J - 1‖ ≤ gramDelta n s k := by
      intro s hs1 hs2 J hJ hJs
      by_contra! h
      exact h1 ⟨s, hs1, hs2, J, hJ, hJs, by rw [hS]; exact h⟩
    have hb : ∀ s, 1 ≤ s → s ≤ k → ∀ J : Finset (Fin p), J.card ≤ s →
        ‖gramBlock ω.1 J J - 1‖ ≤ gramDelta n s p := by
      intro s hs1 hs2 J hJs
      by_contra! h
      exact h2 ⟨s, hs1, hs2, J, subset_univ J, hJs, by rw [card_univ, Fintype.card_fin]; exact h⟩
    have hc : ‖ω.2‖ / √n ≤ 2*σ := not_not.mp h3
    refine ⟨ha, hb, hc, fun J hJ => ?_⟩
    rcases Nat.eq_zero_or_pos J.card with h0 | h0
    · refine noiseCorrelation_le hn0 (δ := gramDelta n J.card p) ?_ hc
      have hJ0 : J = ∅ := card_eq_zero.mp h0
      subst hJ0
      have hz : gramBlock ω.1 (∅ : Finset (Fin p)) ∅ - 1 = 0 := by
        ext i; exact (notMem_empty _ i.2).elim
      rw [hz, norm_zero]; exact gramDelta_nonneg _ _ _
    · exact noiseCorrelation_le hn0 (hb J.card h0 hJ J le_rfl) hc
  have hfst (E : Set (Matrix (Fin n) (Fin p) ℝ)) :
      (regressionMeasure n p σ).real (Prod.fst ⁻¹' E) ≤ (designMeasure n p).real E := by
    have h := (measurePreserving_fst (μ := designMeasure n p) (ν := noiseMeasure n σ)).measure_preimage_le E
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hsnd (E : Set (Obs n)) :
      (regressionMeasure n p σ).real (Prod.snd ⁻¹' E) ≤ (noiseMeasure n σ).real E := by
    have h := (measurePreserving_snd (μ := designMeasure n p) (ν := noiseMeasure n σ)).measure_preimage_le E
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have b1 := (hfst E₁).trans (blocks_tail hn0 S hk hS.ge (by rw [hS]; exact hsk))
  have b2 := (hfst E₂).trans (blocks_tail hn0 univ hk (by simpa using hkp)
    (by rw [card_univ, Fintype.card_fin]; exact hsp))
  have b3 := (hsnd E₃).trans (noise_tail hn0 hσ)
  have b4 : exp (-(3*(n:ℝ)/8)) ≤ exp (-(3*(k:ℝ)/8)) := exp_le_exp.mpr (by linarith)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ 2/(k:ℝ)^2 + 2/(k:ℝ)^2 + 2 * exp (-(3*(k:ℝ)/8)) := by linarith
    _ = _ := by ring

/-- Lemma 1: if `k → ∞`, `k = o(p)` and `n ≥ k (L + 1)` for all large `p`, then clauses
(a), (b) and (c) hold simultaneously with probability `1 - o(1)`. -/
theorem gram_concentration {k n : ℕ → ℕ} {σ : ℕ → ℝ} (hσ : ∀ p, 0 ≤ σ p)
    (hk : Tendsto k atTop atTop)
    (_hkp : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0))
    (hn : ∀ᶠ p in atTop, (k p : ℝ) * (parL p (k p) + 1) ≤ n p) :
    Whp k n σ (fun p S => GramEvent (k p) (σ p) S) := by
  have hkR : Tendsto (fun p => (k p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h1 : Tendsto (fun p => 4/(k p:ℝ)^2 + 2 * exp (-(3*(k p:ℝ)/8))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun x : ℝ => 4/x^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have e2 : Tendsto (fun x : ℝ => 2 * exp (-(3*x/8))) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => 3*x/8) atTop atTop :=
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by norm_num)
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2
    have h := (e1.add e2).comp hkR
    rw [add_zero] at h
    exact h
  refine Whp.of_bound h1 ?_
  filter_upwards [hn, hk.eventually_ge_atTop 1] with p hp hk1 S hS
  exact gramEvent_compl_le (hσ p) hk1 S hS hp

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
