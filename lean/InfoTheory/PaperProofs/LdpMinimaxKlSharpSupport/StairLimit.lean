import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperMain

/-!
# Theorem 1, part 2: semicontinuity on the staircase polytope and limits over design families
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {E : ℝ}

/-- The staircase polytope `𝒰` as a type. -/
abbrev StairDesign (k : ℕ) (E : ℝ) := {μ : Finset (Fin k) → ℝ // InStaircasePolytope k E μ}

/-- The staircase channel `Q_μ`. -/
def stairCh (hE : 1 < E) (μ : StairDesign k E) : DMC (Fin k) (Finset (Fin k)) :=
  staircaseChannel hE μ.1 μ.2

/-- `C(μ) := C(Q_μ)`. -/
noncomputable def CU (hE : 1 < E) (μ : StairDesign k E) : ℝ≥0∞ := Cgauss (stairCh hE μ)

lemma stair_pat (hE : 1 < E) (μ : StairDesign k E) :
    PatChan (fun S i => staircasePattern E S i) μ.1 (stairCh hE μ) :=
  ⟨μ.2.1, fun _ _ => rfl⟩

lemma stair_pos (hE : 1 < E) (S : Finset (Fin k)) (i : Fin k) : 0 < staircasePattern E S i :=
  staircasePattern_pos hE S i

lemma stair_usedPositive (hE : 1 < E) (μ : StairDesign k E) : UsedPositive (stairCh hE μ) := by
  intro S
  rcases (μ.2.1 S).eq_or_lt with h | h
  · left; intro x; show μ.1 S * staircasePattern E S x = 0; rw [← h, zero_mul]
  · right; intro x; exact mul_pos h (stair_pos hE S x)

theorem stair_limit (hk : 0 < k) (hE : 1 < E) (μ : StairDesign k E) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk (stairCh hE μ) n) atTop
      (𝓝 (CU hE μ)) :=
  tendsto_Cgauss_pat hk (stair_pos hE) (stair_pat hE μ)

/-- Convergence of designs is convergence of every weight. -/
lemma design_tendsto_apply {μs : ℕ → StairDesign k E} {μ : StairDesign k E}
    (h : Tendsto μs atTop (𝓝 μ)) (S : Finset (Fin k)) :
    Tendsto (fun j => (μs j).1 S) atTop (𝓝 (μ.1 S)) :=
  (tendsto_pi_nhds.mp ((continuous_subtype_val.tendsto μ).comp h)) S

/-- Varying-design converse for staircase designs. -/
theorem CU_le_of_risk (hE : 1 < E) {μs : ℕ → StairDesign k E} {μ : StairDesign k E}
    (h : Tendsto μs atTop (𝓝 μ)) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℝ≥0∞}
    (hc : ∀ j, ENNReal.ofReal (Real.sqrt (N j)) * minimaxRisk (stairCh hE (μs j)) (N j) ≤ c) :
    CU hE μ ≤ c :=
  (Cgauss_le_liminf (stair_pos hE) hN (fun j => stair_pat hE (μs j)) (stair_pat hE μ)
    (design_tendsto_apply h)).trans
    ((liminf_le_liminf (Eventually.of_forall hc)).trans (liminf_const c).le)

/-- Sequential lower semicontinuity, by a diagonal argument. -/
theorem CU_le_of_seq (hk : 0 < k) (hE : 1 < E) {μs : ℕ → StairDesign k E} {μ : StairDesign k E}
    (h : Tendsto μs atTop (𝓝 μ)) {y : ℝ≥0∞} (hy : ∀ j, CU hE (μs j) ≤ y) : CU hE μ ≤ y := by
  refine le_of_forall_gt fun c' hc' => ?_
  obtain ⟨c, hc1, hc2⟩ := exists_between hc'
  have hN : ∀ j : ℕ, ∃ N : ℕ, j ≤ N ∧
      ENNReal.ofReal (Real.sqrt N) * minimaxRisk (stairCh hE (μs j)) N ≤ c := fun j =>
    ((eventually_ge_atTop j).and
      ((stair_limit hk hE (μs j)).eventually_le_const ((hy j).trans_lt hc1))).exists
  choose N hN1 hN2 using hN
  exact (CU_le_of_risk hE h (tendsto_atTop_mono hN1 tendsto_id) hN2).trans_lt hc2

/-- **Theorem 1(2): `C(μ)` is lower semicontinuous on `𝒰`.** -/
theorem CU_lsc (hk : 0 < k) (hE : 1 < E) : LowerSemicontinuous (CU hE : StairDesign k E → ℝ≥0∞) := by
  intro μ y hy
  by_contra hcon
  have hf : ∃ᶠ μ' in 𝓝 μ, CU hE μ' ≤ y := by
    refine Filter.Frequently.mono (Filter.not_eventually.mp hcon) fun x hx => not_lt.mp hx
  obtain ⟨μs, h1, h2⟩ := exists_seq_forall_of_frequently hf
  exact absurd (CU_le_of_seq hk hE h1 h2) (not_le.mpr hy)

/-- Identifiability is an open condition on designs. -/
theorem identifying_eventually (hk : 0 < k) (hE : 1 < E) {μs : ℕ → StairDesign k E}
    {μ : StairDesign k E} (h : Tendsto μs atTop (𝓝 μ)) (hid : Identifying (stairCh hE μ)) :
    ∀ᶠ j in atTop, Identifying (stairCh hE (μs j)) := by
  have hpos := infoM_posDef (stair_pos hE) (stair_pat hE μ) hid (vertex ⟨0, hk⟩)
  have h1 := tendsto_infoM (stair_pos hE) (fun j => stair_pat hE (μs j)) (stair_pat hE μ)
    (design_tendsto_apply h) (p := fun _ => vertex ⟨0, hk⟩) (p₀ := vertex ⟨0, hk⟩) tendsto_const_nhds
  have h2 : Tendsto (fun j => (infoM (stairCh hE (μs j)) (vertex ⟨0, hk⟩).pmf).det) atTop
      (𝓝 (infoM (stairCh hE μ) (vertex ⟨0, hk⟩).pmf).det) :=
    ((Continuous.matrix_det continuous_id).tendsto _).comp h1
  filter_upwards [h2.eventually_ne hpos.det_pos.ne'] with j hj
  rw [identifying_iff]
  intro v hv
  have h3 : infoM (stairCh hE (μs j)) (vertex ⟨0, hk⟩).pmf *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, infoM, Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h4 : ∑ x, v x * (stairCh hE (μs j)).trans x y = 0 := hv y
    calc _ = (stairCh hE (μs j)).trans i y / outputMarginal (stairCh hE (μs j)) (vertex ⟨0, hk⟩).pmf y *
          ∑ x, v x * (stairCh hE (μs j)).trans x y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [h4, mul_zero]
  exact Matrix.eq_zero_of_mulVec_eq_zero hj h3

/-- Sequential upper semicontinuity at identifying designs. -/
theorem le_CU_of_seq (hk : 0 < k) (hE : 1 < E) {μs : ℕ → StairDesign k E} {μ : StairDesign k E}
    (h : Tendsto μs atTop (𝓝 μ)) (hid : Identifying (stairCh hE μ)) {y : ℝ≥0∞}
    (hy : ∀ j, y < CU hE (μs j)) : y ≤ CU hE μ := by
  classical
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (identifying_eventually hk hE h hid)
  have hex : ∀ j, ∃ p : ProbDist (Fin k), (zeroSet p.pmf).Nonempty ∧
      y < gaussV (covZ (stairCh hE (μs (J + j))) p.pmf (zeroSet p.pmf)) := by
    intro j
    have h1 := hy (J + j)
    unfold CU Cgauss at h1
    rw [if_pos (hJ _ (Nat.le_add_right _ _))] at h1
    obtain ⟨p, h2⟩ := lt_iSup_iff.mp h1
    obtain ⟨h3, h4⟩ := lt_iSup_iff.mp h2
    exact ⟨p, h3, h4⟩
  choose p hpne hpy using hex
  have hK : IsCompact {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := isCompact_stdSimplex ℝ (Fin k)
  -- a constant zero set along a subsequence
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin k), ∃ᶠ j in atTop, zeroSet (p j).pmf = Z := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᶠ j in atTop, ∀ Z : Finset (Fin k), zeroSet (p j).pmf ≠ Z := by
      rw [eventually_all]; exact fun Z => hcon Z
    obtain ⟨j, hj⟩ := h1.exists
    exact hj _ rfl
  obtain ⟨φ, hφ, hφZ⟩ := extraction_of_frequently_atTop hZ
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun j => (p (φ j)).pmf)
    fun j => ⟨(p (φ j)).nonneg, (p (φ j)).sum_one⟩
  let p₀ : ProbDist (Fin k) := ⟨x, hx.1, hx.2⟩
  have hlim' : Tendsto (fun j => (p (φ (ψ j))).pmf) atTop (𝓝 p₀.pmf) := hlim
  have hsub : Tendsto (fun j => J + φ (ψ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left _ _) (hφ.comp hψ).tendsto_atTop
  have hZ0 : Z ⊆ zeroSet p₀.pmf := by
    intro i hi
    rw [mem_zeroSet]
    refine tendsto_nhds_unique (tendsto_pi_nhds.mp hlim' i) ?_
    have : ∀ j, (p (φ (ψ j))).pmf i = 0 := fun j => by
      rw [← mem_zeroSet, hφZ (ψ j)]; exact hi
    simp only [this]; exact tendsto_const_nhds
  have hZne : Z.Nonempty := hφZ 0 ▸ hpne (φ 0)
  have hT := tendsto_gaussV_covZ (stair_pos hE) (fun j => stair_pat hE (μs (J + φ (ψ j))))
    (stair_pat hE μ) (fun j => hJ _ (Nat.le_add_right _ _)) hid
    (fun S => (design_tendsto_apply h S).comp hsub) hlim' Z
  refine (ge_of_tendsto' hT fun j => ?_).trans
    (gaussV_covZ_le (stair_pos hE) (stair_pat hE μ) hid p₀ hZ0 hZne)
  have := hpy (φ (ψ j))
  rw [hφZ (ψ j)] at this
  exact this.le

/-- **Theorem 1(2): `C(μ)` is continuous at every identifying design.** -/
theorem CU_continuousAt (hk : 0 < k) (hE : 1 < E) {μ : StairDesign k E}
    (hid : Identifying (stairCh hE μ)) : ContinuousAt (CU hE) μ := by
  refine tendsto_order.mpr ⟨fun y hy => CU_lsc hk hE μ y hy, fun y hy => ?_⟩
  by_contra hcon
  obtain ⟨y', h1, h2⟩ := exists_between hy
  have hf : ∃ᶠ μ' in 𝓝 μ, y' < CU hE μ' :=
    (Filter.not_eventually.mp hcon).mono fun x hx => h2.trans_le (not_lt.mp hx)
  obtain ⟨μs, h3, h4⟩ := exists_seq_forall_of_frequently hf
  exact absurd (le_CU_of_seq hk hE h3 hid h4) (not_le.mpr h1)

theorem stairDesign_compact (hk : 0 < k) (hE : 1 < E) : CompactSpace (StairDesign k E) :=
  isCompact_iff_compactSpace.mp (staircasePolytope_isCompact hk hE)

/-- Asymptotic minimax constant of a risk sequence squeezed between a closed design family. -/
theorem family_limit (hk : 0 < k) (hE : 1 < E) {F : Set (StairDesign k E)} (hF : IsClosed F)
    (r : ℕ → ℝ≥0∞) (hlow : ∀ n, ⨅ μ ∈ F, minimaxRisk (stairCh hE μ) n ≤ r n)
    (hup : ∀ μ ∈ F, limsup (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * r n) atTop ≤ CU hE μ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * r n) atTop (𝓝 (⨅ μ ∈ F, CU hE μ)) := by
  haveI := stairDesign_compact hk hE
  refine tendsto_of_le_liminf_of_limsup_le ?_ (le_iInf₂ hup)
  by_contra hcon
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.mp hcon)
  have hf : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.sqrt n) * r n < c ∧ 0 < n :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc1).and_eventually (eventually_gt_atTop 0)
  obtain ⟨φ, hφ, hφ2⟩ := extraction_of_frequently_atTop hf
  have hex : ∀ j, ∃ μ ∈ F, ENNReal.ofReal (Real.sqrt (φ j)) * minimaxRisk (stairCh hE μ) (φ j) < c := by
    intro j
    obtain ⟨h1, h2⟩ := hφ2 j
    have hs0 : ENNReal.ofReal (Real.sqrt (φ j)) ≠ 0 := by
      have : 0 < Real.sqrt (φ j) := Real.sqrt_pos.mpr (by exact_mod_cast h2)
      simpa using this
    have h3 : r (φ j) < c / ENNReal.ofReal (Real.sqrt (φ j)) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact h1
    obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp ((hlow (φ j)).trans_lt h3)
    obtain ⟨hμF, hμ⟩ := iInf_lt_iff.mp hμ
    refine ⟨μ, hμF, ?_⟩
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top)).mp hμ
  choose μs hμF hμs using hex
  obtain ⟨μ, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq μs
  have hμ : μ ∈ F := hF.mem_of_tendsto hlim (Eventually.of_forall fun j => hμF (ψ j))
  have h1 : CU hE μ ≤ c := CU_le_of_risk hE hlim (N := fun j => φ (ψ j)) (hφ.comp hψ).tendsto_atTop
    fun j => (hμs (ψ j)).le
  exact absurd ((iInf₂_le μ hμ).trans h1) (not_le.mpr hc2)

/-- The minimum of `C` over a nonempty closed design family is attained. -/
theorem family_attained (hk : 0 < k) (hE : 1 < E) {F : Set (StairDesign k E)} (hF : IsClosed F)
    (hne : F.Nonempty) : ∃ μ ∈ F, CU hE μ = ⨅ μ ∈ F, CU hE μ := by
  haveI := stairDesign_compact hk hE
  obtain ⟨μ, hμ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hF.isCompact
    ((CU_lsc hk hE).lowerSemicontinuousOn F)
  exact ⟨μ, hμ, le_antisymm (le_iInf₂ fun ν hν => hmin hν) (iInf₂_le μ hμ)⟩

/-! ### Data processing for the minimax risk -/

/-- **Data processing.** If `Q₂` is a garbling of `Q₁`, then `R_n(Q₁) ≤ R_n(Q₂)`. -/
theorem minimaxRisk_le_of_garbling {α β : Type*} [Fintype α] [Fintype β]
    (Q₁ : DMC (Fin k) α) (Q₂ : DMC (Fin k) β) (K : α → β → ℝ)
    (hK_nn : ∀ a b, 0 ≤ K a b) (hK_sum : ∀ a, ∑ b : β, K a b = 1)
    (hgarb : ∀ i b, ∑ a : α, K a b * Q₁.trans i a = Q₂.trans i b) (n : ℕ) :
    minimaxRisk Q₁ n ≤ minimaxRisk Q₂ n := by
  classical
  refine le_iInf fun est => ?_
  obtain ⟨est', h1, h2⟩ := klNat_risk_dpi_of_garbling Q₁ Q₂ K hK_nn hK_sum hgarb
    (fun y => (est y).1) fun y a => (est y).2 a
  exact iInf_le_of_le (fun s => ⟨est' s, h1 s⟩)
    (iSup_mono fun p => ENNReal.ofReal_le_ofReal (h2 p))

/-- Risk domination for every sample size passes to the limiting constants. -/
theorem Cgauss_le_of_risk_le {α β : Type*} [Fintype α] [Fintype β] (hk : 0 < k)
    {Q₁ : DMC (Fin k) α} {Q₂ : DMC (Fin k) β} (h₁ : UsedPositive Q₁) (h₂ : UsedPositive Q₂)
    (h : ∀ n, minimaxRisk Q₁ n ≤ minimaxRisk Q₂ n) : Cgauss Q₁ ≤ Cgauss Q₂ :=
  le_of_tendsto_of_tendsto' (fixed_channel_limit hk Q₁ h₁) (fixed_channel_limit hk Q₂ h₂)
    fun n => mul_le_mul_right (h n) _

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
