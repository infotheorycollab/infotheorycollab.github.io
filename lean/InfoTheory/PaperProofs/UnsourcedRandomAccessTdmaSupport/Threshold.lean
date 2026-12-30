import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Converse
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Achieve

/-! The exact density up to which all users keep the single-user energy. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K M : ℕ} [NeZero M]

lemma success_le_PcStar (hn : M - 1 ≤ n) {c : Codebooks n K M} {A : ℝ} (hc : PeakEnergy c A)
    (dec : Decoder n K M) (i : Fin K) : success c dec i ≤ PcStar M A := by
  obtain ⟨ι, u, C, hu, hcC, hnorm⟩ := exists_reduction hn (c i)
  have hPc : Pc (c i) = Pc C := by
    rw [show c i = fun m => u + ι (C m) from funext hcC]; exact Pc_isometry ι u hu C
  have := regret_nonneg c dec i
  have := Pc_le_PcStar (M := M) (A := A) (C := C) fun m => (hnorm m).trans (hc i m)
  linarith [success_eq_Pc_sub c dec i]

lemma sum_success_ge {c : Codebooks n K M} {dec : Decoder n K M} {ε : ℝ} (hK : 0 < K) (h : pupe c dec ≤ ε) :
    K * (1 - ε) ≤ ∑ i, success c dec i := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  rw [pupe, div_le_iff₀ hK', Finset.sum_sub_distrib] at h
  simp at h; linarith

lemma energy_nonneg (hK : 0 < K) {c : Codebooks n K M} {A : ℝ} (hc : PeakEnergy c A) : 0 ≤ A :=
  (sq_nonneg _).trans (hc ⟨0, hK⟩ 0)

/-- No user density allows less than the single-user energy. -/
theorem achievable_ge (hM : 2 ≤ M) (hn : M - 1 ≤ n) (hK : 0 < K) {A₀ A ε : ℝ} (hA₀ : PcStar M A₀ = 1 - ε)
    (h : Achievable n K M ε A) : A₀ ≤ A := by
  obtain ⟨c, dec, hc, hp⟩ := h
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 := sum_success_ge hK hp
  have h2 : ∑ i, success c dec i ≤ K * PcStar M A := by
    calc _ ≤ ∑ _i : Fin K, PcStar M A := Finset.sum_le_sum fun i _ => success_le_PcStar hn hc dec i
      _ = _ := by simp
  have h3 : PcStar M A₀ ≤ PcStar M A := by rw [hA₀]; exact le_of_mul_le_mul_left (h1.trans h2) hK'
  exact not_lt.1 fun hlt => absurd h3 (not_le.2 (PcStar_strictMono hM (energy_nonneg hK hc) hlt))

lemma floor_tendsto {μ : ℝ} (hμ : 0 < μ) : ∀ᶠ n : ℕ in atTop, 0 < ⌊μ * n⌋₊ := by
  filter_upwards [eventually_ge_atTop ⌈1 / μ⌉₊] with n hn
  refine Nat.floor_pos.2 ?_
  have : 1 / μ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rwa [div_le_iff₀ hμ, mul_comm] at this

lemma le_limitEnergy {μ ε B : ℝ} (h : ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → Achievable n ⌊μ * n⌋₊ M ε A → B ≤ A) :
    ENNReal.ofReal B ≤ limitEnergy M μ ε := by
  refine le_trans (le_liminf_of_le (by isBoundedDefault) ?_) (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  filter_upwards [h] with n hn
  refine le_iInf₂ fun A hA => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hn A A.2 hA)

lemma limitEnergy_le {μ ε B : ℝ} (hB : 0 ≤ B) (h : ∀ᶠ n : ℕ in atTop, Achievable n ⌊μ * n⌋₊ M ε B) :
    limitEnergy M μ ε ≤ ENNReal.ofReal B := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with n hn
  have hn' : Achievable n ⌊μ * n⌋₊ M ε (B.toNNReal : ℝ) := by rwa [Real.coe_toNNReal B hB]
  exact iInf₂_le B.toNNReal hn'

/-- Averaging: if the mean success is at least `p` and nobody exceeds `p + κτ`, few users fall
below `p - κ`. -/
lemma good_count {c : Codebooks n K M} {dec : Decoder n K M} {p κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (h1 : K * p ≤ ∑ i, success c dec i) (h2 : ∀ i, success c dec i ≤ p + κ * τ) :
    (K:ℝ) * (1 - τ) ≤ (Finset.univ.filter fun i => p - κ ≤ success c dec i).card := by
  classical
  set g := Finset.univ.filter fun i => p - κ ≤ success c dec i with hg
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun i => p - κ ≤ success c dec i)
  rw [Finset.card_univ, Fintype.card_fin, ← hg] at hcard
  have hcard' : (g.card : ℝ) + ((Finset.univ.filter fun i => ¬ p - κ ≤ success c dec i).card : ℝ) = K := by
    exact_mod_cast hcard
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p - κ ≤ success c dec i) (success c dec)
  have h4 : ∑ i ∈ g, success c dec i ≤ g.card * (p + κ * τ) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans_eq (nsmul_eq_mul _ _)
  have h5 := (Finset.sum_le_card_nsmul (Finset.univ.filter fun i => ¬ p - κ ≤ success c dec i) (success c dec) (p - κ)
    fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le).trans_eq (nsmul_eq_mul _ _)
  rw [← hg] at h3
  have hB : ((Finset.univ.filter fun i => ¬ p - κ ≤ success c dec i).card : ℝ) = K - g.card := by linarith
  rw [hB] at h5
  have hgK : (g.card : ℝ) ≤ K := by
    have := Finset.card_le_univ g; rw [Fintype.card_fin] at this; exact_mod_cast this
  have h6 : κ * ((K:ℝ) * (1 - τ)) ≤ κ * g.card := by
    nlinarith [mul_le_mul_of_nonneg_left hgK (mul_nonneg hκ.le hτ)]
  exact le_of_mul_le_mul_left h6 hκ

/-- One blocklength of the strict converse. -/
lemma no_scheme {μ ε A₀ A κ κ' θ τ x : ℝ} (hM : 2 ≤ M) (hP : PcStar M A₀ = 1 - ε) (hκ : 0 < κ)
    (hxd : x = μ * R1 M A₀) (hθ : x = 1 + 4 * θ) (hθ0 : 0 < θ) (hτ : x * τ = θ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hPκ : PcStar M (A₀ + κ') < PcStar M A₀ + κ * τ)
    (hfew : ∀ (n K : ℕ), M - 1 ≤ n → ∀ (c : Codebooks n K M) (dec : Decoder n K M),
      PeakEnergy c (A₀ + κ) → ((Finset.univ.filter fun i => PcStar M A₀ - κ ≤ success c dec i).card * R1 M A₀ : ℕ)
        ≤ (1 + θ) * n) (hK : 0 < K) (hKμ : μ * n - 1 ≤ K) (hn : M - 1 ≤ n) (hbig : R1 M A₀ / (2 * θ) < n) (hA0 : 0 ≤ A)
    (hA1 : A ≤ A₀ + κ) (hA2 : A ≤ A₀ + κ') : ¬ Achievable n K M ε A := by
  rintro ⟨c, dec, hc, hp⟩
  have h1 := sum_success_ge hK hp
  rw [← hP] at h1
  have h2 := hfew n K hn c dec fun i m => (hc i m).trans hA1
  have h5 := good_count hκ hτ0.le h1 fun i =>
    (success_le_PcStar hn hc dec i).trans ((PcStar_mono hA0 hA2).trans hPκ.le)
  have hR : (0:ℝ) ≤ R1 M A₀ := Nat.cast_nonneg _
  push_cast at h2
  have h7 : (μ * n - 1) * (1 - τ) * R1 M A₀ ≤ (1 + θ) * n := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hR) h2
    exact (mul_le_mul_of_nonneg_right hKμ (by linarith)).trans h5
  have h8 : (μ * n - 1) * (1 - τ) * R1 M A₀ = (x - θ) * n - (1 - τ) * R1 M A₀ := by
    calc _ = (x - x * τ) * n - (1 - τ) * R1 M A₀ := by rw [hxd]; ring
      _ = _ := by rw [hτ]
  have h9 : (1 - τ) * R1 M A₀ ≤ R1 M A₀ := by nlinarith
  rw [div_lt_iff₀ (by positivity)] at hbig
  rw [h8, hθ] at h7
  nlinarith

lemma threshold_achieve {μ ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀) (hP : PcStar M A₀ = 1 - ε) (hμ : 0 < μ)
    (h : μ * R1 M A₀ ≤ 1) (n : ℕ) : Achievable n ⌊μ * n⌋₊ M ε A₀ := by
  have hne : (Optimal M A₀).Nonempty := exists_optimal hA₀.le
  obtain ⟨C, hC, hdim⟩ : R1 M A₀ ∈ affDim '' Optimal M A₀ := Nat.sInf_mem (hne.image _)
  refine achievable_mixture le_rfl C ?_ hA₀.le hC.1 ?_
  · rw [hdim]
    have h1 : ((⌊μ * n⌋₊ : ℕ) : ℝ) ≤ μ * n := Nat.floor_le (by positivity)
    have h2 : ((⌊μ * n⌋₊ : ℕ) : ℝ) * R1 M A₀ ≤ n := by
      calc _ ≤ μ * n * R1 M A₀ := by gcongr
        _ = (μ * R1 M A₀) * n := by ring
        _ ≤ 1 * n := by gcongr
        _ = n := one_mul _
    exact_mod_cast h2
  · rw [hC.2, hP, sub_self, zero_mul, add_zero, sub_sub_cancel]
    rcases Nat.eq_zero_or_pos ⌊μ * n⌋₊ with h0 | h0
    · rw [h0]; simpa using hε.le
    · have : ((⌊μ * n⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [mul_div_cancel_left₀ _ this]

/-- **Threshold theorem.** -/
theorem threshold (hM : 2 ≤ M) {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀) (hP : PcStar M A₀ = 1 - ε) :
    (∀ μ > 0, ENNReal.ofReal A₀ ≤ limitEnergy M μ ε) ∧
      ∀ μ > 0, limitEnergy M μ ε = ENNReal.ofReal A₀ ↔ μ * R1 M A₀ ≤ 1 := by
  classical
  have hlow : ∀ μ > 0, ENNReal.ofReal A₀ ≤ limitEnergy M μ ε := fun μ hμ => by
    refine le_limitEnergy ?_
    filter_upwards [floor_tendsto hμ, eventually_ge_atTop (M - 1)] with n h1 h2 A _ hA
    exact achievable_ge hM h2 h1 hP hA
  refine ⟨hlow, fun μ hμ => ⟨fun heq => ?_, fun h => ?_⟩⟩
  · by_contra hx
    push Not at hx
    set x := μ * R1 M A₀ with hxd
    set θ := (x - 1) / 4 with hθ
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    obtain ⟨κ, hκ, hfew⟩ := few_good_users hM hA₀ hθ0
    set τ := θ / x with hτ
    have hx0 : 0 < x := by linarith
    have hτ0 : 0 < τ := by positivity
    obtain ⟨κ', hκ', hPκ⟩ := PcStar_right_cont (M := M) hA₀.le (mul_pos hκ hτ0)
    have hmin : 0 < min κ κ' := lt_min hκ hκ'
    have hge : ENNReal.ofReal (A₀ + min κ κ') ≤ limitEnergy M μ ε := by
      refine le_limitEnergy ?_
      filter_upwards [floor_tendsto hμ, eventually_ge_atTop (M - 1), eventually_gt_atTop ⌈R1 M A₀ / (2 * θ)⌉₊] with n hK hn hbig A hA0 hA
      by_contra hlt
      push Not at hlt
      refine no_scheme (κ' := κ') hM hP hκ hxd (by rw [hθ]; ring) hθ0 (by rw [hτ]; field_simp) hτ0 ?_ hPκ hfew hK
        (Nat.sub_one_lt_floor _).le hn ((Nat.le_ceil _).trans_lt (by exact_mod_cast hbig)) hA0
        (by linarith [min_le_left κ κ']) (by linarith [min_le_right κ κ']) hA
      rw [hτ, div_le_one hx0, hθ]; linarith
    rw [heq] at hge
    have := (ENNReal.ofReal_le_ofReal_iff hA₀.le).1 hge
    linarith
  · refine le_antisymm (limitEnergy_le hA₀.le (.of_forall fun n => ?_)) (hlow μ hμ)
    exact threshold_achieve hε hA₀ hP hμ h n
lemma one_le_R1 (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) : 1 ≤ R1 M A := by
  obtain ⟨C, hC, hdim⟩ : R1 M A ∈ affDim '' Optimal M A := Nat.sInf_mem ((exists_optimal hA.le).image _)
  rw [← hdim, Nat.one_le_iff_ne_zero]
  intro h0
  have h1 : vectorSpan ℝ (Set.range C) = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : C (⟨0, by omega⟩ : Fin M) - C (⟨1, by omega⟩ : Fin M) ∈ vectorSpan ℝ (Set.range C) :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
  rw [h1, Submodule.mem_bot, sub_eq_zero] at h2
  have := optimal_injective hM hA hC h2
  simp at this

lemma R1_le {A : ℝ} (hA : 0 ≤ A) : R1 M A ≤ M - 1 := by
  obtain ⟨C, hC⟩ := exists_optimal (M := M) hA
  exact (Nat.sInf_le (Set.mem_image_of_mem affDim hC)).trans (affDim_le C)

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
