import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1a

/-!
# Theorem 3: local El Gamal–Cover versus Zhang–Berger at `d = 0`

* `zb_converse`, `egc_converse`: for every `η ∈ (0,1]` there is `C` such that every point of the
  closed region with `D₀ = 0` satisfies `Δ_pt ≤ (1+η) √(σ_pt/K) + C σ_pt` (ZB), respectively
  `Δ_pt ≤ (1+η) √(σ_pt/(2K)) + C σ_pt` (EGC), with `σ_pt = R₁ + R₂ - 1`; the passage from the
  unclosed sets to their closures uses the continuity of the bound in `(σ_pt, D₀)`.
* `zb_upper`, `egc_upper`: the constructions of Proposition 1(a),(b) at equal rates and equal
  side distortions.
* `theorem3`: `σ_EGC(Δ)/Δ² → 2K`, `σ_ZB(Δ)/Δ² → K`, and the ratio tends to `2`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Filter Topology

/-- The binary entropy clamped to `[0, 1/2]` (continuous on `ℝ`). -/
noncomputable def hcl (D : ℝ) : ℝ := Real.binEntropy (max 0 (min D (1 / 2))) / Real.log 2

lemma hcl_cont : Continuous hcl := by
  unfold hcl
  exact (Real.binEntropy_continuous.comp (continuous_const.max (continuous_id.min continuous_const))).div_const _

lemma hcl_eq {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1 / 2) : hcl D = InfoTheory.binaryEntropy D := by
  unfold hcl
  rw [min_eq_left h1, max_eq_right h0, InfoTheory.Known.binaryEntropy_eq_binEntropy h0 (by linarith)]

lemma hcl_zero : hcl 0 = 0 := by unfold hcl; simp

set_option maxHeartbeats 1600000 in
/-- The closed-set form of the slice converse. -/
lemma closed_bound (η C : ℝ) (a : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hP : ∀ R1 R2 D0 D1 D2, P R1 R2 D0 D1 D2 → 0 ≤ D0 ∧ (D0 ≤ 1 / 2 →
      Dstar 0 - (D1 + D2) / 2 ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (R1 + R2 - 1 + hcl D0) * a)
        + sC / Real.sqrt 2 * D0 + C * (R1 + R2 - 1 + hcl D0 + 2 * D0) + D0)) :
    ∀ R1 R2 D1 D2, (R1, R2, 0, D1, D2) ∈ closure {x : ℝ × ℝ × ℝ × ℝ × ℝ |
        P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} →
      Dstar 0 - (D1 + D2) / 2 ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (R1 + R2 - 1) * a)
        + C * (R1 + R2 - 1) := by
  set F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun x =>
    (1 + η) * qC * Real.sqrt (Real.log 2 * (x.1 + x.2.1 - 1 + hcl x.2.2.1) * a)
      + sC / Real.sqrt 2 * x.2.2.1 + C * (x.1 + x.2.1 - 1 + hcl x.2.2.1 + 2 * x.2.2.1) + x.2.2.1
    with hF
  set G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun x => Dstar 0 - (x.2.2.2.1 + x.2.2.2.2) / 2 with hG
  have hFc : Continuous F := by
    have h := hcl_cont
    simp only [hF]
    fun_prop
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hclosed : IsClosed ({x : ℝ × ℝ × ℝ × ℝ × ℝ | 1 / 2 ≤ x.2.2.1} ∪ {x | G x ≤ F x}) :=
    (isClosed_le continuous_const (by fun_prop)).union (isClosed_le hGc hFc)
  have hsub : {x : ℝ × ℝ × ℝ × ℝ × ℝ | P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
      ⊆ {x : ℝ × ℝ × ℝ × ℝ × ℝ | 1 / 2 ≤ x.2.2.1} ∪ {x | G x ≤ F x} := by
    rintro ⟨R1, R2, D0, D1, D2⟩ hx
    obtain ⟨h0, hb⟩ := hP R1 R2 D0 D1 D2 hx
    rcases le_or_gt (1 / 2) D0 with h | h
    · exact Or.inl h
    · exact Or.inr (hb h.le)
  intro R1 R2 D1 D2 hmem
  have := closure_minimal hsub hclosed hmem
  rcases this with h | h
  · simp at h; norm_num at h
  · simp only [Set.mem_setOf_eq, hF, hG, hcl_zero] at h
    simpa using h

/-- **ZB converse at `D₀ = 0`.** -/
theorem zb_converse (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R1 R2 D1 D2, (R1, R2, 0, D1, D2) ∈ RZB →
      Dstar 0 - (D1 + D2) / 2 ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (R1 + R2 - 1))
        + C * (R1 + R2 - 1) := by
  obtain ⟨C, hC0, hcore⟩ := slice_core η hη0 hη1
  refine ⟨C, hC0, fun R1 R2 D1 D2 hmem => ?_⟩
  have := closed_bound η C 1 ZBPoint (fun R1 R2 D0 D1 D2 h => by
    obtain ⟨Ω, _, V, _, _, p, X, Y0, Y1, Y2, W, hp, hX, -, -, hS, h4, h5, h6⟩ := h
    have hD0 : 0 ≤ D0 := le_trans (Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hp.1 ω) (ind_nn _ _)) h4
    refine ⟨hD0, fun hD0h => ?_⟩
    rw [mul_one, hcl_eq hD0 hD0h]
    exact (hcore Ω V p X Y0 Y1 Y2 W (R1 + R2) D0 D1 D2 hp hX hS h4 hD0h h5 h6).1)
    R1 R2 D1 D2 hmem
  simpa using this

/-- **EGC converse at `D₀ = 0`.** -/
theorem egc_converse (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R1 R2 D1 D2, (R1, R2, 0, D1, D2) ∈ REGC →
      Dstar 0 - (D1 + D2) / 2 ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (R1 + R2 - 1) / 2)
        + C * (R1 + R2 - 1) := by
  obtain ⟨C, hC0, hcore⟩ := slice_core η hη0 hη1
  refine ⟨C, hC0, fun R1 R2 D1 D2 hmem => ?_⟩
  have := closed_bound η C (1 / 2) EGCPoint (fun R1 R2 D0 D1 D2 h => by
    obtain ⟨Ω, _, V, _, _, p, X, Y0, Y1, Y2, Q, hp, hX, hind, -, -, hS, h4, h5, h6⟩ := h
    obtain ⟨hsl, h0⟩ := indep_slices p hp X Q hX hind
    have hD0 : 0 ≤ D0 := le_trans (Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hp.1 ω) (ind_nn _ _)) h4
    refine ⟨hD0, fun hD0h => ?_⟩
    rw [hcl_eq hD0 hD0h, ← mul_div_assoc, mul_one]
    have hS' : (2 * MIf p X Q + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) Q + CMIf p Y1 Y2 Q)
        / Real.log 2 ≤ R1 + R2 := by rw [h0]; simpa using hS
    exact (hcore Ω V p X Y0 Y1 Y2 Q (R1 + R2) D0 D1 D2 hp hX hS' h4 hD0h h5 h6).2
      (fun v hv => hsl v hv true))
    R1 R2 D1 D2 hmem
  have e : Real.log 2 * (R1 + R2 - 1) * (1 / 2) = Real.log 2 * (R1 + R2 - 1) / 2 := by ring
  rw [e] at this; exact this

/-- Inverting `Δ ≤ a √σ + C σ`. -/
lemma invert_bound (a C Δ σ ρ : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (h : Δ ≤ a * Real.sqrt σ + C * σ) : 0 < σ ∧ min (ρ ^ 2) ((Δ / (a + C * ρ)) ^ 2) ≤ σ := by
  have hσ : 0 < σ := by
    by_contra hn
    push_neg at hn
    rw [Real.sqrt_eq_zero'.mpr hn] at h
    nlinarith
  refine ⟨hσ, ?_⟩
  set x := Real.sqrt σ with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg σ
  have hxx : x ^ 2 = σ := Real.sq_sqrt hσ.le
  rcases le_or_gt ρ x with hr | hr
  · exact (min_le_left _ _).trans (by rw [← hxx]; exact pow_le_pow_left₀ hρ.le hr 2)
  · refine (min_le_right _ _).trans ?_
    have h1 : Δ ≤ x * (a + C * ρ) := by
      rw [← hxx] at h; nlinarith [mul_le_mul_of_nonneg_left hr.le (mul_nonneg hC hx0)]
    have h2 : Δ / (a + C * ρ) ≤ x := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [← hxx]
    exact pow_le_pow_left₀ (by positivity) h2 2

/-- Lower bounds `σ ≥ (K₀ - ε)Δ²` from a converse `Δ ≤ (1+η)/√K₀ · √σ + C σ`. -/
lemma lower_of_converse (K0 : ℝ) (hK0 : 0 < K0) (S : ℝ → Set ℝ)
    (hconv : ∀ η, 0 < η → η ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ Δ, 0 < Δ → ∀ σ ∈ S Δ,
      Δ ≤ (1 + η) / Real.sqrt K0 * Real.sqrt σ + C * σ) :
    ∀ ε > 0, ∃ Δ0 > 0, ∀ Δ, 0 < Δ → Δ < Δ0 → ∀ σ ∈ S Δ, 0 < σ ∧ (K0 - ε) * Δ ^ 2 ≤ σ := by
  intro ε hε
  set ε' := min ε (K0 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'1 : ε' ≤ K0 / 2 := min_le_right _ _
  have hε'2 : ε' ≤ ε := min_le_left _ _
  have hKe : 0 < K0 - ε' := by linarith
  set β := 1 / Real.sqrt (K0 - ε') with hβ
  have hβ0 : 0 < β := by positivity
  have hβ2 : β ^ 2 = 1 / (K0 - ε') := by rw [hβ, div_pow, Real.sq_sqrt hKe.le]; ring
  have hsK : 0 < Real.sqrt K0 := Real.sqrt_pos.mpr hK0
  have hβK : 1 < β * Real.sqrt K0 := by
    rw [hβ, one_div_mul_eq_div, one_lt_div (Real.sqrt_pos.mpr hKe)]
    exact Real.sqrt_lt_sqrt hKe.le (by linarith)
  set η := min 1 ((β * Real.sqrt K0 - 1) / 2) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηb : η ≤ (β * Real.sqrt K0 - 1) / 2 := min_le_right _ _
  set a := (1 + η) / Real.sqrt K0 with ha
  have ha0 : 0 < a := by positivity
  have hab : a < β := by
    rw [ha, div_lt_iff₀ hsK]; linarith
  obtain ⟨C, hC0, hc⟩ := hconv η hη0 hη1
  set ρ := (β - a) / (C + 1) with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have haCρ : a + C * ρ ≤ β := by
    have : C * ρ ≤ β - a := by
      rw [hρ, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨ρ * β, by positivity, fun Δ hΔ hΔ0 σ hσ => ?_⟩
  obtain ⟨hpos, hmin⟩ := invert_bound a C Δ σ ρ ha0 hC0 hρ0 hΔ (hc Δ hΔ σ hσ)
  refine ⟨hpos, le_trans ?_ hmin⟩
  have hDb : (K0 - ε') * Δ ^ 2 = (Δ / β) ^ 2 := by
    rw [div_pow, hβ2]; field_simp
  have h1 : (K0 - ε) * Δ ^ 2 ≤ (Δ / β) ^ 2 := by
    rw [← hDb]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine le_min (h1.trans ?_) (h1.trans ?_)
  · exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hβ0]; linarith) 2
  · apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hΔ.le (by positivity) haCρ

lemma sqrt_K : 1 / Real.sqrt KC = qC * Real.sqrt (Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := qC_pos
  unfold KC
  rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one, Real.sqrt_mul hl.le, Real.sqrt_sq hq.le]
  field_simp

lemma sqrt_2K : 1 / Real.sqrt (2 * KC) = qC * Real.sqrt (Real.log 2 / 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := qC_pos
  unfold KC
  have e : 2 * (1 / (Real.log 2 * qC ^ 2)) = 1 / (Real.log 2 / 2 * qC ^ 2) := by field_simp
  rw [e, Real.sqrt_div' 1 (by positivity), Real.sqrt_one, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hq.le]
  field_simp

/-- The feasible excess rates of `σ_ZB(Δ)`. -/
def SZB (Δ : ℝ) : Set ℝ :=
  {σ | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, 0, D1, D2) ∈ RZB ∧ (D1 + D2) / 2 ≤ Dstar 0 - Δ ∧
    σ = R1 + R2 - 1}

/-- The feasible excess rates of `σ_EGC(Δ)`. -/
def SEGC (Δ : ℝ) : Set ℝ :=
  {σ | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, 0, D1, D2) ∈ REGC ∧ (D1 + D2) / 2 ≤ Dstar 0 - Δ ∧
    σ = R1 + R2 - 1}

lemma zb_lower : ∀ ε > 0, ∃ Δ0 > 0, ∀ Δ, 0 < Δ → Δ < Δ0 → ∀ σ ∈ SZB Δ,
    0 < σ ∧ (KC - ε) * Δ ^ 2 ≤ σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine lower_of_converse KC (by unfold KC; have := qC_pos; positivity) SZB ?_
  intro η hη0 hη1
  obtain ⟨C, hC0, hc⟩ := zb_converse η hη0 hη1
  refine ⟨C, hC0, fun Δ hΔ σ ⟨R1, R2, D1, D2, hmem, hD, hσ⟩ => ?_⟩
  have h := hc R1 R2 D1 D2 hmem
  rw [← hσ] at h
  have e : (1 + η) * qC * Real.sqrt (Real.log 2 * σ) = (1 + η) / Real.sqrt KC * Real.sqrt σ := by
    rw [div_eq_mul_one_div, sqrt_K, Real.sqrt_mul hl.le]; ring
  rw [e] at h; linarith

lemma egc_lower : ∀ ε > 0, ∃ Δ0 > 0, ∀ Δ, 0 < Δ → Δ < Δ0 → ∀ σ ∈ SEGC Δ,
    0 < σ ∧ (2 * KC - ε) * Δ ^ 2 ≤ σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine lower_of_converse (2 * KC) (by unfold KC; have := qC_pos; positivity) SEGC ?_
  intro η hη0 hη1
  obtain ⟨C, hC0, hc⟩ := egc_converse η hη0 hη1
  refine ⟨C, hC0, fun Δ hΔ σ ⟨R1, R2, D1, D2, hmem, hD, hσ⟩ => ?_⟩
  have h := hc R1 R2 D1 D2 hmem
  rw [← hσ] at h
  have e : (1 + η) * qC * Real.sqrt (Real.log 2 * σ / 2)
      = (1 + η) / Real.sqrt (2 * KC) * Real.sqrt σ := by
    have e2 : Real.sqrt (Real.log 2 * σ / 2) = Real.sqrt (Real.log 2 / 2) * Real.sqrt σ := by
      rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hl.le (by norm_num))]
    rw [e2, div_eq_mul_one_div (1 + η), sqrt_2K]; ring
  rw [e] at h; linarith

set_option maxHeartbeats 1600000 in
/-- ZB construction at deficit `Δ` (Proposition 1(b) with `u = Δ/(2q)`), in `R_ZB`. -/
lemma zb_upper_point (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ qC / 8) :
    ((1 + sigmaZB (Δ / (2 * qC))) / 2, (1 + sigmaZB (Δ / (2 * qC))) / 2, 0, Dstar 0 - Δ,
      Dstar 0 - Δ) ∈ RZB ∧
    sigmaZB (Δ / (2 * qC)) ≤ KC * Δ ^ 2 * (1 + 5 * Δ / qC) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := qC_pos
  set u := Δ / (2 * qC) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  refine ⟨subset_closure ?_, ?_⟩
  · -- the law of Proposition 1 at `d = 0` satisfies the ZB constraints
    have hp := pLaw_isLaw u 0 hu0 hu1 le_rfl (by norm_num)
    have hXW := MIf_XW u 0 hu0 hu1 le_rfl (by norm_num)
    have hcmi := CMIf_Y12 u 0 hu0 hu1 le_rfl (by norm_num)
    have hsum := sum_ZB u 0 hu0 hu1 le_rfl (by norm_num)
    have hh0 : InfoTheory.binaryEntropy 0 = 0 := by
      simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
    set S := 1 + sigmaZB u with hS
    set Z := 2 * MIf (pLaw u 0) Xv Wv + CMIf (pLaw u 0) Xv (fun ω => (Y0v ω, Y1v ω, Y2v ω)) Wv
      + CMIf (pLaw u 0) Y1v Y2v Wv with hZ
    have hZS : Z / Real.log 2 ≤ S := by
      rw [hsum, hXW, hcmi, hh0, div_le_iff₀ hl, hS]
      unfold sigmaZB
      have hA : InfoTheory.binaryEntropy (1 / 2 - u * Ad 0) = InfoTheory.binaryEntropy (1 / 2 - u) := by
        unfold Ad; ring_nf
      rw [hA]
      have : MI (slice u) / Real.log 2 * Real.log 2 = MI (slice u) := by field_simp
      nlinarith
    have hsh := shannon_equal_rates (pLaw u 0) hp Xv Y0v Y1v Y2v Wv
    rw [symm_rates u 0 hu0 hu1 le_rfl (by norm_num)] at hsh
    have hR : MIf (pLaw u 0) Xv (fun ω => (Wv ω, Y1v ω)) / Real.log 2 ≤ S / 2 := by
      rw [div_le_iff₀ hl]
      have : Z ≤ S * Real.log 2 := (div_le_iff₀ hl).mp hZS
      linarith
    have hD : DZB 0 u = Dstar 0 - Δ := by
      unfold DZB Ad; rw [hu]; field_simp; ring
    refine ⟨_, inferInstance, Bool, inferInstance, inferInstance, pLaw u 0, Xv, Y0v, Y1v, Y2v, Wv,
      hp, push_X u 0, hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [symm_rates u 0 hu0 hu1 le_rfl (by norm_num)]; exact hR
    · simp only; linarith
    · exact le_of_eq (dist0_ZB u 0)
    · rw [← hD]; exact le_of_eq (dist1_ZB u 0)
    · rw [← hD]; exact le_of_eq (dist2_ZB u 0)
  · have h := sigmaZB_le u hu0 hu1
    rw [mul_comm, ← le_div_iff₀ hl] at h
    refine h.trans (le_of_eq ?_)
    rw [hu]; unfold KC; field_simp; ring

set_option maxHeartbeats 1600000 in
/-- **Theorem 3**, in `ε`-form. -/
theorem theorem3_eps : ∀ ε > 0, ∃ Δ0 > 0, ∀ Δ, 0 < Δ → Δ < Δ0 →
    ((2 * KC - ε) * Δ ^ 2 ≤ sigEGC Δ ∧ sigEGC Δ ≤ (2 * KC + ε) * Δ ^ 2 ∧
      ∃ R D, (R, R, 0, D, D) ∈ REGC ∧ D ≤ Dstar 0 - Δ ∧ 2 * R - 1 ≤ (2 * KC + ε) * Δ ^ 2) ∧
    ((KC - ε) * Δ ^ 2 ≤ sigZB Δ ∧ sigZB Δ ≤ (KC + ε) * Δ ^ 2 ∧
      ∃ R D, (R, R, 0, D, D) ∈ RZB ∧ D ≤ Dstar 0 - Δ ∧ 2 * R - 1 ≤ (KC + ε) * Δ ^ 2) := by
  intro ε hε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := qC_pos
  have hK : 0 < KC := by unfold KC; positivity
  obtain ⟨Δ1, hΔ1, hE⟩ := egc_lower ε hε
  obtain ⟨Δ2, hΔ2, hZ⟩ := zb_lower ε hε
  set Δ3 := min (1 / 100) (ε * Real.log 2 / 1000) with hΔ3
  set Δ4 := min (qC / 8) (ε * qC / (5 * KC)) with hΔ4
  refine ⟨min (min Δ1 Δ2) (min Δ3 Δ4), by positivity, fun Δ hΔ hΔ0 => ?_⟩
  have hd1 : Δ < Δ1 := lt_of_lt_of_le hΔ0 ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : Δ < Δ2 := lt_of_lt_of_le hΔ0 ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : Δ < Δ3 := lt_of_lt_of_le hΔ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : Δ < Δ4 := lt_of_lt_of_le hΔ0 ((min_le_right _ _).trans (min_le_right _ _))
  -- EGC construction
  obtain ⟨hmemE, hσE⟩ := prop1a Δ hΔ (le_of_lt (lt_of_lt_of_le hd3 (min_le_left _ _)))
  have hσE' : sigOR Δ ≤ (2 * KC + ε) * Δ ^ 2 := by
    have h := (abs_le.mp hσE).2
    have : 1000 / Real.log 2 * Δ ^ 3 ≤ ε * Δ ^ 2 := by
      have h3 : Δ ≤ ε * Real.log 2 / 1000 := le_of_lt (lt_of_lt_of_le hd3 (min_le_right _ _))
      have : 1000 / Real.log 2 * Δ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hl]; linarith
      have hD2 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
      nlinarith [mul_le_mul_of_nonneg_left this hD2]
    linarith
  have hmemE' : sigOR Δ ∈ SEGC Δ := ⟨_, _, _, _, hmemE, by linarith, by ring⟩
  -- ZB construction
  obtain ⟨hmemZ, hσZ⟩ := zb_upper_point Δ hΔ.le (le_of_lt (lt_of_lt_of_le hd4 (min_le_left _ _)))
  have hσZ' : sigmaZB (Δ / (2 * qC)) ≤ (KC + ε) * Δ ^ 2 := by
    have h4 : Δ ≤ ε * qC / (5 * KC) := le_of_lt (lt_of_lt_of_le hd4 (min_le_right _ _))
    have : KC * (5 * Δ / qC) ≤ ε := by
      have h4' : 5 * KC * Δ ≤ ε * qC := by rw [le_div_iff₀ (by positivity)] at h4; linarith
      rw [mul_div_assoc', div_le_iff₀ hq]; linarith
    have hD2 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
    nlinarith [mul_le_mul_of_nonneg_left this hD2]
  have hmemZ' : sigmaZB (Δ / (2 * qC)) ∈ SZB Δ := ⟨_, _, _, _, hmemZ, by linarith, by ring⟩
  have hbddE : BddBelow (SEGC Δ) := ⟨0, fun σ hσ => (hE Δ hΔ hd1 σ hσ).1.le⟩
  have hbddZ : BddBelow (SZB Δ) := ⟨0, fun σ hσ => (hZ Δ hΔ hd2 σ hσ).1.le⟩
  refine ⟨⟨le_csInf ⟨_, hmemE'⟩ fun σ hσ => (hE Δ hΔ hd1 σ hσ).2,
      (csInf_le hbddE hmemE').trans hσE', _, _, hmemE, le_rfl, by linarith⟩,
    ⟨le_csInf ⟨_, hmemZ'⟩ fun σ hσ => (hZ Δ hΔ hd2 σ hσ).2,
      (csInf_le hbddZ hmemZ').trans hσZ', _, _, hmemZ, le_rfl, by linarith⟩⟩

/-- **Theorem 3.** `σ_EGC(Δ)/Δ² → 2K`, `σ_ZB(Δ)/Δ² → K` and `σ_EGC(Δ)/σ_ZB(Δ) → 2` as
`Δ ↓ 0`. -/
theorem theorem3 :
    Tendsto (fun Δ => sigEGC Δ / Δ ^ 2) (𝓝[>] 0) (𝓝 (2 * KC)) ∧
    Tendsto (fun Δ => sigZB Δ / Δ ^ 2) (𝓝[>] 0) (𝓝 KC) ∧
    Tendsto (fun Δ => sigEGC Δ / sigZB Δ) (𝓝[>] 0) (𝓝 2) := by
  have hK : 0 < KC := by unfold KC; have := qC_pos; positivity
  have key : ∀ (f : ℝ → ℝ) (L : ℝ), (∀ ε > 0, ∃ Δ0 > 0, ∀ Δ, 0 < Δ → Δ < Δ0 →
      (L - ε) * Δ ^ 2 ≤ f Δ ∧ f Δ ≤ (L + ε) * Δ ^ 2) →
      Tendsto (fun Δ => f Δ / Δ ^ 2) (𝓝[>] 0) (𝓝 L) := by
    intro f L hf
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨Δ0, hΔ0, h⟩ := hf (ε / 2) (by positivity)
    refine ⟨Δ0, hΔ0, fun Δ hΔ hd => ?_⟩
    have hΔp : 0 < Δ := hΔ
    rw [Real.dist_eq, sub_zero, abs_of_pos hΔp] at hd
    obtain ⟨h1, h2⟩ := h Δ hΔp hd
    have hD2 : 0 < Δ ^ 2 := by positivity
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hD2]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD2]; nlinarith
  have hE := key sigEGC (2 * KC) fun ε hε => by
    obtain ⟨Δ0, h0, h⟩ := theorem3_eps ε hε
    exact ⟨Δ0, h0, fun Δ a b => ⟨(h Δ a b).1.1, (h Δ a b).1.2.1⟩⟩
  have hZ := key sigZB KC fun ε hε => by
    obtain ⟨Δ0, h0, h⟩ := theorem3_eps ε hε
    exact ⟨Δ0, h0, fun Δ a b => ⟨(h Δ a b).2.1, (h Δ a b).2.2.1⟩⟩
  refine ⟨hE, hZ, ?_⟩
  have hdiv := hE.div hZ hK.ne'
  have e : 2 * KC / KC = 2 := by field_simp
  rw [e] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have : (Δ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΔ)
  rw [Pi.div_apply, div_div_div_cancel_right₀ this]

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
