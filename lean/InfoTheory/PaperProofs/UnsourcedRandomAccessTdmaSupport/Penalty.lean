import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Linear

/-! Binary payloads above the critical density: the energy penalty is linear in the excess density. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K : ℕ}

/-- An explicit cost per excess user. -/
noncomputable def excessC (A₀ H : ℝ) : ℝ := min (Phi (√A₀) - Phi (√(A₀ / 2)))
  (varC (A₀ / 2) H / (128 * (ampC (A₀ / 2) H ^ 2 * (4 + freqC (A₀ / 2) H ^ 2)) * weightC (A₀ / 2) H))

/-- **Excess-user bound.** At any energy in `[A₀, H]` every user beyond the dimension costs at least
`c` in total success probability, for every blocklength, codebook and decoder. -/
theorem excess_users_explicit {A₀ H : ℝ} (hA₀ : 0 < A₀) (hH : A₀ ≤ H) : ∃ c > 0, c = excessC A₀ H ∧ ∀ (n K : ℕ) (cb : Codebooks n K 2)
    (dec : Decoder n K 2) (A : ℝ), A₀ ≤ A → A ≤ H → PeakEnergy cb A →
      ∑ i, success cb dec i ≤ K * Phi (√A) - c * ((K : ℝ) - n) := by
  classical
  have hlo : 0 < A₀ / 2 := by positivity
  have hle : A₀ / 2 ≤ H := by linarith
  obtain ⟨ω, hω, g₀, hg₀, v, hv, ⟨eω, eg, ev⟩, hvar⟩ := variance_lower hlo hle
  obtain ⟨C, hC, eC, hwb⟩ := weight_bound hlo hle
  set D := g₀ ^ 2 * (4 + ω ^ 2) with hD
  have hD0 : 0 < D := by positivity
  set l := Phi (√A₀) - Phi (√(A₀ / 2)) with hl
  have hl0 : 0 < l := by
    have h1 : √(A₀ / 2) < √A₀ := sqrt_lt_sqrt hlo.le (by linarith)
    have := Phi_lower (sqrt_nonneg _) h1.le le_rfl
    have h2 := mul_pos (pdf_pos (√A₀)) (sub_pos.2 h1)
    linarith
  refine ⟨min l (v / (128 * D * C)), by positivity, by rw [excessC, hD, eω, eg, ev, eC], fun n K cb dec A h1 h2 hc => ?_⟩
  set c₀ := min l (v / (128 * D * C)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  -- centre the codebooks
  let u : Fin K → Euc n := fun i => (2:ℝ)⁻¹ • (cb i 0 + cb i 1)
  let x : Fin K → Euc n := fun i => (2:ℝ)⁻¹ • (cb i 1 - cb i 0)
  let cb' : Codebooks n K 2 := fun i m => cb i m - u i
  let dec' := dec.translate (∑ j, u j)
  have hs : ∀ i, success cb' dec' i = success cb dec i := success_translate cb dec u
  have hcb : ∀ i, cb' i = anti (x i) := fun i => by
    funext m
    fin_cases m
    · show cb i 0 - (2:ℝ)⁻¹ • (cb i 0 + cb i 1) = -((2:ℝ)⁻¹ • (cb i 1 - cb i 0)); module
    · show cb i 1 - (2:ℝ)⁻¹ • (cb i 0 + cb i 1) = (2:ℝ)⁻¹ • (cb i 1 - cb i 0); module
  have hxA : ∀ i, ‖x i‖ ≤ √A := fun i => by
    have a0 := le_sqrt_of_sq_le (hc i 0)
    have a1 := le_sqrt_of_sq_le (hc i 1)
    have := norm_sub_le (cb i 1) (cb i 0)
    show ‖(2:ℝ)⁻¹ • (cb i 1 - cb i 0)‖ ≤ _
    rw [norm_smul]; norm_num; linarith
  have hA0 : 0 ≤ A := hA₀.le.trans h1
  have hsucc : ∀ i, success cb dec i = Phi ‖x i‖ - regret cb' dec' i := fun i => by
    rw [← hs, success_eq_Pc_sub, hcb, Pc_anti']
  let J : Finset (Fin K) := Finset.univ.filter fun i => A₀ / 2 ≤ ‖x i‖ ^ 2
  have hJ : ∀ i ∈ J, A₀ / 2 ≤ ‖x i‖ ^ 2 ∧ ‖x i‖ ^ 2 ≤ H := fun i hi => by
    refine ⟨(Finset.mem_filter.1 hi).2, ?_⟩
    calc ‖x i‖ ^ 2 ≤ √A ^ 2 := by gcongr; exact hxA i
      _ = A := sq_sqrt hA0
      _ ≤ H := h2
  obtain ⟨g, hg, hV⟩ := hvar n K cb' x hcb J hJ
  -- heavy users
  have hheavy : ∑ i ∈ J, condVar cb' (stat cb' i (x i) fun s => g i * sin (ω * s)) ≤
      128 * D * C * ∑ i ∈ J, regret cb' dec' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨b1, b2⟩ := hJ i hi
    have hx0 : x i ≠ 0 := fun h => by rw [h, norm_zero] at b1; norm_num at b1; linarith
    refine condVar_le_regret hx0 dec' i (hcb i) hC.le (fun z => hwb _ b1 b2 z) hD0.le (fun w => ?_) fun s s' => ?_
    · exact Tame.of_bdd (by unfold stat; fun_prop) (B := |g i|) fun y => by
        show |g i * sin _| ≤ _
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · refine (sin_dist ω (g i) s s').trans ?_
      have : g i ^ 2 ≤ g₀ ^ 2 := by rw [← sq_abs]; gcongr; exact hg i hi
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (sq_nonneg _)
  have hreg : v / (128 * D * C) * ((J.card : ℝ) - n) ≤ ∑ i ∈ J, regret cb' dec' i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hreg0 : 0 ≤ ∑ i ∈ J, regret cb' dec' i := Finset.sum_nonneg fun i _ => regret_nonneg ..
  have hreg' : c₀ * ((J.card : ℝ) - n) ≤ ∑ i ∈ J, regret cb' dec' i := by
    rcases le_total 0 ((J.card : ℝ) - n) with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans hreg
    · exact (mul_nonpos_of_nonneg_of_nonpos hc₀0.le h).trans hreg0
  have hJs : ∑ i ∈ J, success cb dec i ≤ J.card * Phi (√A) - ∑ i ∈ J, regret cb' dec' i := by
    simp_rw [hsucc, Finset.sum_sub_distrib]
    have := Finset.sum_le_card_nsmul J (fun i => Phi ‖x i‖) (Phi (√A)) fun i _ => Phi_mono (hxA i)
    rw [nsmul_eq_mul] at this
    linarith
  -- light users
  have hls : ∀ i ∈ Finset.univ.filter (fun i => ¬ A₀ / 2 ≤ ‖x i‖ ^ 2), success cb dec i ≤ Phi (√A) - c₀ := fun i hi => by
    have b := not_le.1 (Finset.mem_filter.1 hi).2
    have b1 : Phi ‖x i‖ ≤ Phi (√(A₀ / 2)) := Phi_mono (le_sqrt_of_sq_le b.le)
    have b2 : Phi (√A₀) ≤ Phi (√A) := Phi_mono (sqrt_le_sqrt h1)
    have b3 : c₀ ≤ l := min_le_left _ _
    have := regret_nonneg cb' dec' i
    rw [hsucc]; linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => A₀ / 2 ≤ ‖x i‖ ^ 2) (success cb dec)
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun i => A₀ / 2 ≤ ‖x i‖ ^ 2)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hcard' : (J.card : ℝ) + (Finset.univ.filter fun i => ¬ A₀ / 2 ≤ ‖x i‖ ^ 2).card = K := by exact_mod_cast hcard
  have hlight := (Finset.sum_le_card_nsmul _ _ _ hls).trans_eq (nsmul_eq_mul _ _)
  have : ∑ i ∈ J, success cb dec i + ∑ i ∈ Finset.univ.filter (fun i => ¬ A₀ / 2 ≤ ‖x i‖ ^ 2), success cb dec i = ∑ i, success cb dec i := hsplit
  set N' := ((Finset.univ.filter fun i => ¬ A₀ / 2 ≤ ‖x i‖ ^ 2).card : ℝ)
  have hK : (K:ℝ) = J.card + N' := hcard'.symm
  rw [← this, hK]; nlinarith

/-- **Excess-user bound**, with an unspecified constant. -/
theorem excess_users {A₀ H : ℝ} (hA₀ : 0 < A₀) (hH : A₀ ≤ H) : ∃ c > 0, ∀ (n K : ℕ) (cb : Codebooks n K 2)
    (dec : Decoder n K 2) (A : ℝ), A₀ ≤ A → A ≤ H → PeakEnergy cb A →
      ∑ i, success cb dec i ≤ K * Phi (√A) - c * ((K : ℝ) - n) := by
  obtain ⟨c, hc, -, h⟩ := excess_users_explicit hA₀ hH
  exact ⟨c, hc, h⟩

lemma sqrt_diff {A B : ℝ} (hA : 0 < A) (h : A ≤ B) : √B - √A ≤ (B - A) / √A := by
  have hs : 0 < √A := sqrt_pos.2 hA
  have h1 : √A ≤ √B := sqrt_le_sqrt h
  rw [le_div_iff₀ hs]
  have e1 := sq_sqrt hA.le
  have e2 := sq_sqrt (hA.le.trans h)
  nlinarith

/-- **Linear penalty, lower half.** -/
theorem penalty_lower_explicit {ε A₀ : ℝ} (hA₀ : 0 < A₀) (hP : Phi (√A₀) = 1 - ε) :
    ∃ c > 0, c = min 1 (excessC A₀ (A₀ + 1) * √A₀) ∧ ∀ μ > 1, ENNReal.ofReal (A₀ + c * (1 - 1 / μ)) ≤ limitEnergy 2 μ ε := by
  obtain ⟨c, hc, ec, hex⟩ := excess_users_explicit hA₀ (show A₀ ≤ A₀ + 1 by linarith)
  have hP' : PcStar 2 A₀ = 1 - ε := by rw [PcStar_two hA₀.le]; exact hP
  have hs : 0 < √A₀ := sqrt_pos.2 hA₀
  refine ⟨min 1 (c * √A₀), by positivity, by rw [ec], fun μ hμ => ?_⟩
  set δ := 1 - 1 / μ with hδ
  have hμ0 : 0 < μ := by linarith
  have hδ0 : 0 < δ := by rw [hδ, sub_pos, div_lt_one hμ0]; exact hμ
  have hδ1 : δ ≤ 1 := by rw [hδ]; have : 0 < 1 / μ := by positivity
                         linarith
  refine le_limitEnergy ?_
  -- eventually `1 - n/K ≥ δ/2`
  filter_upwards [floor_tendsto hμ0, eventually_ge_atTop 1, eventually_ge_atTop ⌈2 / (μ - 1)⌉₊] with n hK hn hbig A hA0 hA
  have hge := achievable_ge le_rfl hn hK hP' hA
  by_contra hlt
  push Not at hlt
  have hm1 : min 1 (c * √A₀) * δ ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hδ1 hδ0.le zero_le_one
      _ = 1 := one_mul 1
  have hKμ : μ * n - 1 ≤ (⌊μ * n⌋₊ : ℕ) := (Nat.sub_one_lt_floor _).le
  generalize ⌊μ * n⌋₊ = K at hK hA hKμ
  obtain ⟨cb, dec, hcb, hp⟩ := hA
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 := sum_success_ge hK hp
  have h2 := hex n K cb dec A hge (by linarith) hcb
  have hb : 2 / (μ - 1) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hbig)
  rw [div_le_iff₀ (by linarith)] at hb
  have hexc : δ / 2 * K ≤ (K:ℝ) - n := by
    -- `n ≤ (1 - δ/2) K`
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have e1 : 1 - δ / 2 = (μ + 1) / (2 * μ) := by rw [hδ]; field_simp; ring
    have e2 : (n:ℝ) ≤ (1 - δ / 2) * (μ * n - 1) := by
      rw [e1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb hμ0.le]
    have e3 : (1 - δ / 2) * (μ * n - 1) ≤ (1 - δ / 2) * K := mul_le_mul_of_nonneg_left hKμ (by linarith)
    linarith
  have h3 : (K:ℝ) * (1 - ε) ≤ K * (Phi (√A) - c * (δ / 2)) := by
    have := mul_le_mul_of_nonneg_left hexc hc.le
    linarith
  have h4 := le_of_mul_le_mul_left h3 hK'
  have h5 := Phi_lip (sqrt_le_sqrt hge)
  have h6 := sqrt_diff hA₀ hge
  have h7 : c * δ ≤ (A - A₀) / √A₀ := by linarith
  rw [le_div_iff₀ hs] at h7
  have h8 : min 1 (c * √A₀) * δ ≤ c * √A₀ * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ0.le
  linarith

/-- **Linear penalty, lower half**, with an unspecified constant. -/
theorem penalty_lower {ε A₀ : ℝ} (hA₀ : 0 < A₀) (hP : Phi (√A₀) = 1 - ε) :
    ∃ c > 0, ∀ μ > 1, ENNReal.ofReal (A₀ + c * (1 - 1 / μ)) ≤ limitEnergy 2 μ ε := by
  obtain ⟨c, hc, -, h⟩ := penalty_lower_explicit hA₀ hP
  exact ⟨c, hc, h⟩

/-- **Silencing the excess users** gives an explicit upper bound. -/
theorem penalty_upper {ε μ A : ℝ} (hε : ε < 1 / 2) (hμ : 1 ≤ μ) (hA : 0 ≤ A)
    (hP : 1 - ε + (μ - 1) * (1 / 2 - ε) ≤ Phi (√A)) : limitEnergy 2 μ ε ≤ ENNReal.ofReal A := by
  refine limitEnergy_le hA ?_
  filter_upwards [floor_tendsto (by linarith : 0 < μ)] with n hK
  set K := ⌊μ * n⌋₊
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hnK : n ≤ K := Nat.le_floor (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  obtain ⟨C, hC, hopt⟩ := exists_optimal (M := 2) hA
  refine achievable_mixture hnK C ?_ hA hC ?_
  · have := affDim_le C; calc _ ≤ n * 1 := Nat.mul_le_mul_left n this
      _ = n := mul_one n
  · rw [hopt, PcStar_two hA, div_le_iff₀ hK']
    have h1 : (K:ℝ) ≤ μ * n := Nat.floor_le (by positivity)
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hP hn0
    have h3 : ((K:ℝ) - n) * (1 / 2 - ε) ≤ (μ * n - n) * (1 / 2 - ε) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    push_cast; nlinarith

/-- **Theorem 2.** For one-bit payloads the energy penalty just above the critical density is of
exact order `μ - 1`. -/
theorem linear_penalty {ε A₀ : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) (hA₀ : 0 < A₀) (hP : Phi (√A₀) = 1 - ε) :
    (∃ c > 0, ∀ μ > 1, ENNReal.ofReal (A₀ + c * (1 - 1 / μ)) ≤ limitEnergy 2 μ ε) ∧
      ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ μ, 1 < μ → μ ≤ 1 + δ →
        ENNReal.ofReal (A₀ + c * (μ - 1)) ≤ limitEnergy 2 μ ε ∧
          limitEnergy 2 μ ε ≤ ENNReal.ofReal (A₀ + C * (μ - 1)) := by
  have hlow := penalty_lower hA₀ hP
  refine ⟨hlow, ?_⟩
  obtain ⟨c, hc, h⟩ := hlow
  set H := √(A₀ + 1) with hH
  set d := gaussianPDFReal 0 1 H with hd
  have hd0 : 0 < d := pdf_pos H
  have hH0 : 0 < H := sqrt_pos.2 (by linarith)
  set C := 2 * H * (1 / 2 - ε) / d with hC
  have hC0 : 0 < C := by have : 0 < 1 / 2 - ε := by linarith
                         positivity
  refine ⟨c / 2, by positivity, C, hC0, min 1 (1 / C), by positivity, fun μ h1 h2 => ⟨?_, ?_⟩⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h μ h1)
    have h3 : μ ≤ 2 := by linarith [min_le_left 1 (1 / C)]
    have h4 : (μ - 1) / 2 ≤ 1 - 1 / μ := by
      have : 1 - 1 / μ = (μ - 1) / μ := by field_simp
      rw [this]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) h3
    nlinarith
  · have ht : 0 ≤ C * (μ - 1) := mul_nonneg hC0.le (by linarith)
    have ht1 : C * (μ - 1) ≤ 1 := by
      have : μ - 1 ≤ 1 / C := by linarith [min_le_right 1 (1 / C)]
      rwa [le_div_iff₀ hC0, mul_comm] at this
    refine penalty_upper hε h1.le (by linarith) ?_
    have h5 := Phi_lower (H := H) (sqrt_nonneg A₀) (sqrt_le_sqrt (by linarith : A₀ ≤ A₀ + C * (μ - 1))) (sqrt_le_sqrt (by linarith))
    have h6 : C * (μ - 1) / (2 * H) ≤ √(A₀ + C * (μ - 1)) - √A₀ := by
      rw [div_le_iff₀ (by positivity)]
      have e1 := sq_sqrt hA₀.le
      have e2 := sq_sqrt (by linarith : 0 ≤ A₀ + C * (μ - 1))
      have e3 : √A₀ ≤ H := sqrt_le_sqrt (by linarith)
      have e4 : √(A₀ + C * (μ - 1)) ≤ H := sqrt_le_sqrt (by linarith)
      have e5 : √A₀ ≤ √(A₀ + C * (μ - 1)) := sqrt_le_sqrt (by linarith)
      nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hd0.le
    have h8 : d * (C * (μ - 1) / (2 * H)) = (μ - 1) * (1 / 2 - ε) := by rw [hC]; field_simp
    rw [h8] at h7
    linarith

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
