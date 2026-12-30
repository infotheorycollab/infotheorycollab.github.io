import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StabilityMain

/-!
# Theorem 3(2): the exact asymptotic stability slope `1/(2d)`
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `inf_{μ ∈ 𝒰, t(μ) > 0} (C(μ)/C(Q₁) - 1)/t(μ)`, with `k = d + 1`. By `stability` the ratio is at
least `1` once `E ≥ 8000 k^{5/2}`, so the subtraction is exact in the limit `E → ∞`. -/
noncomputable def slopeInf (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  if h : 1 < E ∧ 1 ≤ d then
    ⨅ (μ : StairDesign (d + 1) E) (_ : 0 < nonSingletonWeight (d + 1) E μ.1),
      (CU h.1 μ / CU h.1 (kRR (Nat.succ_le_succ h.2) h.1) - 1) /
        ENNReal.ofReal (nonSingletonWeight (d + 1) E μ.1)
  else 0

lemma inv_sqrt_ge {x ρ : ℝ} (hx0 : 0 ≤ x) (hx1 : 0 < 1 - x) (hρ : 0 ≤ ρ) :
    1 + (x - ρ) / (2 + ρ) ≤ 1 / Real.sqrt ((1 - x) * (1 + ρ)) := by
  have hpos : 0 < (1 - x) * (1 + ρ) := by positivity
  have h1 : Real.sqrt ((1 - x) * (1 + ρ)) ≤ (2 + ρ) / (2 + x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2 : (1 - x) * (2 + x) ^ 2 ≤ 4 := by nlinarith [sq_nonneg x, pow_nonneg hx0 3]
    have h3 : 4 * (1 + ρ) ≤ (2 + ρ) ^ 2 := by nlinarith [sq_nonneg ρ]
    calc (1 - x) * (1 + ρ) * (2 + x) ^ 2 = ((1 - x) * (2 + x) ^ 2) * (1 + ρ) := by ring
      _ ≤ 4 * (1 + ρ) := by gcongr
      _ ≤ _ := h3
  have h4 : 1 + (x - ρ) / (2 + ρ) = 1 / ((2 + ρ) / (2 + x)) := by field_simp; ring
  rw [h4]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) h1

/-- `η` as a function of `z = 1/E`. -/
noncomputable def gapZ (d : ℕ) (z : ℝ) : ℝ := (2 - d * (d - 1) * z) / (d * (2 + (d - 1) * z))

lemma layerGap_eq_gapZ (hd : 2 ≤ d) (hE : 1 < E) : layerGap (d + 1) E = gapZ d E⁻¹ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [layerGap_eq (by omega) hE, gapZ]
  push_cast
  have h1 : 0 < 2 * E + ((d:ℝ) + 1) - 2 := by linarith
  have hE0 : 0 < E := by linarith
  have h2 : 0 < 2 + ((d:ℝ) - 1) * E⁻¹ := by
    have : 0 ≤ ((d:ℝ) - 1) * E⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr hE0.le)
    linarith
  have h3 : (d:ℝ) + 1 - 1 = d := by ring
  rw [h3, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

lemma continuousAt_gapZ (hd : 2 ≤ d) : ContinuousAt (gapZ d) 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ContinuousAt (fun z : ℝ => 2 - (d:ℝ) * (d - 1) * z) 0 := by fun_prop
  have h2 : ContinuousAt (fun z : ℝ => (d:ℝ) * (2 + (d - 1) * z)) 0 := by fun_prop
  refine h1.div h2 ?_
  have : (d:ℝ) * (2 + (d - 1) * 0) = d * 2 := by ring
  rw [this]; positivity

lemma gapZ_zero (hd : 2 ≤ d) : gapZ d 0 = 1 / d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold gapZ; field_simp; ring

/-- Transfer of strict inequalities at `z = 0` to all large `E`. -/
lemma eventually_of_zero {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h : f 0 < g 0) :
    ∀ᶠ E : ℝ in atTop, f E⁻¹ < g E⁻¹ :=
  tendsto_inv_atTop_zero.eventually ((hf.tendsto.eventually_lt hg.tendsto h))

/-- Lower half: for every `c < 1/(2d)` and all large `E`, `⟨g_d(A_j(μ))⟩ ≥ (1 + c t) g_d(A₀)`. -/
theorem slope_lower (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (2 * d)) :
    ∀ᶠ E : ℝ in atTop, ∀ hE : 1 < E, ∀ μ : StairDesign (d + 1) E, Identifying (stairCh hE μ) →
      (1 + c * nonSingletonWeight (d + 1) E μ.1) * gR (A0 d E) ≤
        (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hgc := continuousAt_gapZ hd
  have hcd : c * d < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hc hdpos
    rwa [show 1 / (2 * (d:ℝ)) * d = 1 / 2 by field_simp] at this
  set k : ℝ := ((d + 1 : ℕ) : ℝ) with hk
  -- small `t`
  have e1 : ∀ᶠ E : ℝ in atTop, c * d < (1 / 2 : ℝ) * d * (1 + E⁻¹) * gapZ d E⁻¹ -
      420 * k ^ ((5 : ℝ) / 2) * E⁻¹ - 39200 * d * k ^ 2 * E⁻¹ := by
    refine eventually_of_zero (f := fun _ => c * d) (g := fun z => (1 / 2 : ℝ) * d * (1 + z) * gapZ d z -
      420 * k ^ ((5 : ℝ) / 2) * z - 39200 * d * k ^ 2 * z) continuousAt_const ?_ ?_
    · exact (((by fun_prop : ContinuousAt (fun z : ℝ => (1 / 2 : ℝ) * d * (1 + z)) 0).mul hgc).sub
        (by fun_prop)).sub (by fun_prop)
    · simp only [gapZ_zero hd, mul_zero, sub_zero, add_zero]
      rw [show (1 / 2 : ℝ) * d * 1 * (1 / d) = 1 / 2 by field_simp]; exact hcd
  -- large `t`
  have e2 : ∀ᶠ E : ℝ in atTop, c * (2 + (d - 1) * E⁻¹) + (d - 1) * E⁻¹ < gapZ d E⁻¹ := by
    refine eventually_of_zero (f := fun z => c * (2 + (d - 1) * z) + (d - 1) * z) (g := gapZ d)
      (by fun_prop) hgc ?_
    simp only [gapZ_zero hd, mul_zero, add_zero]
    rw [lt_div_iff₀ hdpos]; linarith
  have e3 : ∀ᶠ E : ℝ in atTop, 7 * k * E⁻¹ < 1 / 2 :=
    eventually_of_zero (f := fun z => 7 * k * z) (g := fun _ => 1 / 2) (by fun_prop) continuousAt_const
      (by norm_num)
  filter_upwards [e1, e2, e3, eventually_ge_atTop (8000 * k ^ ((5 : ℝ) / 2))] with E h1 h2 h3 hE hE1 μ hid
  obtain ⟨hEk, -, hE2, hE0⟩ := large_E_facts hd hE
  have hEpos : 0 < E := by linarith
  have hpd := vertexPrecision_posDef (by omega) hE1 μ hid
  set t := nonSingletonWeight (d + 1) E μ.1
  have ht0 : 0 ≤ t := nonSingletonWeight_nonneg (by omega) hE1 μ.2
  have hg0 : 0 ≤ gR (A0 d E) := VR_nonneg _
  have hV := V1_pos
  rw [← layerGap_eq_gapZ hd hE1] at h1 h2
  rcases le_or_gt E⁻¹ t with hcase | hcase
  · have h1ηt := one_sub_gap_pos hd hE0 μ.2 hpd
    have h4 := large_t_ratio_lower_bound gaussModel hd hE0 μ.2 hpd
    simp only [gaussModel_g] at h4
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hg0) h4
    have hη0 : 0 ≤ layerGap (d + 1) E := by
      have h5 : 0 ≤ c * (2 + (d - 1) * E⁻¹) + (d - 1) * E⁻¹ := by
        have : 0 ≤ ((d:ℝ) - 1) * E⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr hEpos.le)
        positivity
      linarith
    set ρ := ((d : ℝ) - 1) / (E * (E + (d : ℝ)))
    have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by positivity)
    have hρ1 : ρ ≤ (d - 1) * E⁻¹ * E⁻¹ := by
      rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    have hEinv1 : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1.le
    have hEinv0 : 0 < E⁻¹ := inv_pos.mpr hEpos
    have hρ2 : ρ ≤ (d - 1) * E⁻¹ * t := hρ1.trans (mul_le_mul_of_nonneg_left hcase (mul_nonneg (by linarith) hEinv0.le))
    have hρ3 : ρ ≤ (d - 1) * E⁻¹ := hρ1.trans (mul_le_of_le_one_right (mul_nonneg (by linarith) hEinv0.le) hEinv1)
    refine le_trans ?_ (inv_sqrt_ge (mul_nonneg hη0 ht0) h1ηt hρ0)
    have h6 : c * t ≤ (layerGap (d + 1) E * t - ρ) / (2 + ρ) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : c * (2 + ρ) ≤ layerGap (d + 1) E - (d - 1) * E⁻¹ := by
        have := mul_le_mul_of_nonneg_left hρ3 hc0
        linarith
      have h8 := mul_le_mul_of_nonneg_right h7 ht0
      nlinarith
    linarith
  · have hsmall : 7 * ((d + 1 : ℕ) : ℝ) * t ≤ 1 / 2 := by
      have : 7 * k * t ≤ 7 * k * E⁻¹ := mul_le_mul_of_nonneg_left hcase.le (by positivity)
      exact this.trans h3.le
    have havg := small_t_avg hd hE μ.2 hsmall
    simp only at havg
    have h5 : t * (c * d) ≤ ((1 / k) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j) - gR (A0 d E)) / V1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ht0) havg
      have h6 : 39200 * (d:ℝ) * k ^ 2 * t ≤ 39200 * d * k ^ 2 * E⁻¹ := mul_le_mul_of_nonneg_left hcase.le (by positivity)
      have h7 : 420 * k ^ ((5 : ℝ) / 2) / E = 420 * k ^ ((5 : ℝ) / 2) * E⁻¹ := div_eq_mul_inv _ _
      rw [one_div E, h7]; linarith
    rw [le_div_iff₀ hV] at h5
    have h8 : gR (A0 d E) ≤ d * V1 := by
      have h9 := gR_upper (A0_posDef d hEpos)
      simp only [A0_inv_diag d hEpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h9
      have h10 : Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) ≤ 1 := by
        refine Real.sqrt_le_one.mpr ?_
        rw [div_le_one (by positivity)]; linarith
      refine h9.trans ?_
      rw [mul_comm (d:ℝ) V1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hdpos.le h10) hV.le
    have h11 : c * t * gR (A0 d E) ≤ c * t * (d * V1) := mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith

/-- The witness mixture `(1 - t) Q₁ ⊕ t Q₂` at `t = 1/E`. -/
noncomputable def slopeMix (hd : 2 ≤ d) (hE : 1 < E) : StairDesign (d + 1) E :=
  mixD (kRR (by omega : 2 ≤ d + 1) hE) (layerD (s := 2) (by omega) (by omega) hE) E⁻¹
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hE.le⟩

lemma slopeMix_weight (hd : 2 ≤ d) (hE : 1 < E) (s : ℕ) :
    layerWeight (d + 1) s E (slopeMix hd hE).1 =
      (1 - E⁻¹) * (if s = 1 then 1 else 0) + E⁻¹ * (if s = 2 then 1 else 0) := by
  have h1 : layerWeight (d + 1) s E (kRR (by omega : 2 ≤ d + 1) hE).1 = if s = 1 then 1 else 0 := by
    split_ifs with h
    · rw [h]
      exact layerWeight_face_self (by omega) (by omega) (kRR _ hE).2 (kRR_face _ hE).2
    · exact layerWeight_of_face (kRR_face _ hE).2 h
  have h2 : layerWeight (d + 1) s E (layerW (d + 1) 2 E) = if s = 2 then 1 else 0 := by
    split_ifs with h
    · rw [h]
      exact layerWeight_face_self (by omega) (by omega) (layerW_mem (by omega) (by omega) hE) (layerW_off 2)
    · exact layerWeight_of_face (layerW_off 2) h
  rw [← h1, ← h2]
  exact layerWeight_mix _ _ _ _

lemma slopeMix_t (hd : 2 ≤ d) (hE : 1 < E) : nonSingletonWeight (d + 1) E (slopeMix hd hE).1 = E⁻¹ := by
  rw [nonSingletonWeight, slopeMix_weight]; norm_num

lemma slopeMix_sym (hd : 2 ≤ d) (hE : 1 < E) : SymWeights (slopeMix hd hE).1 := by
  intro π S
  have h1 : (kRR (by omega : 2 ≤ d + 1) hE).1 (S.map π.toEmbedding) = (kRR (by omega : 2 ≤ d + 1) hE).1 S := by
    simp [kRR, kRRStaircase]
  have h2 := layerW_sym (k := d + 1) (E := E) 2 π S
  show (1 - E⁻¹) * _ + E⁻¹ * _ = (1 - E⁻¹) * _ + E⁻¹ * _
  rw [h1]
  show _ + E⁻¹ * layerW (d + 1) 2 E _ = _ + E⁻¹ * layerW (d + 1) 2 E _
  rw [h2]

/-- Every vertex trace of the witness mixture is `d (1 + 1/E)(1 - η/E)`. -/
lemma slopeMix_trace (hd : 2 ≤ d) (hE : 1 < E) (j : Fin (d + 1)) :
    (vertexPrecision d E (slopeMix hd hE).1 j).trace =
      d * ((1 + 1 / E) * (1 - layerGap (d + 1) E * E⁻¹)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [trace_vertex_eq_avg (slopeMix_sym hd hE) j, avg_vertex_trace_eq (by omega) hE]
  have hF1_pos : 0 < layerScore (d + 1) 1 E := by
    unfold layerScore; push_cast
    have : (0 : ℝ) < (d : ℝ) + 1 - 1 := by linarith
    have : 0 < E - 1 := by linarith
    positivity
  have hF1_eq : (E + (d : ℝ)) * layerScore (d + 1) 1 E = (d : ℝ) := by
    unfold layerScore
    have hk : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hk]
    have hden : (d : ℝ) + 1 + (E - 1) * 1 = E + (d : ℝ) := by ring
    have : 0 < E + (d:ℝ) := by linarith
    push_cast; rw [hden]; field_simp; ring
  have h1 : ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E (slopeMix hd hE).1 * layerScore (d + 1) s E =
      (1 - E⁻¹) * layerScore (d + 1) 1 E + E⁻¹ * layerScore (d + 1) 2 E := by
    have hsplit : Finset.Ico 1 (d + 1) = insert 1 (insert 2 (Finset.Ico 3 (d + 1))) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), slopeMix_weight, slopeMix_weight,
      Finset.sum_eq_zero]
    · norm_num
    · intro s hs
      rw [Finset.mem_Ico] at hs
      rw [slopeMix_weight, if_neg (by omega), if_neg (by omega)]; ring
  rw [h1]
  calc _ = ((E + (d : ℝ)) * layerScore (d + 1) 1 E) * ((1 + 1 / E) *
        (1 - (1 - layerScore (d + 1) 2 E / layerScore (d + 1) 1 E) * E⁻¹)) := by field_simp; ring
    _ = _ := by rw [hF1_eq]; rfl

/-- Upper half: for every `c > 1/(2d)` and all large `E`, the witness mixture has
`C(Q^{(E)}) ≤ (1 + c t_E) C(Q₁)`. -/
theorem slope_upper (hd : 2 ≤ d) {c : ℝ} (hc : 1 / (2 * d) < c) :
    ∀ᶠ E : ℝ in atTop, ∀ hE : 1 < E,
      CU hE (slopeMix hd hE) ≤ ENNReal.ofReal (1 + c * E⁻¹) * CU hE (kRR (by omega : 2 ≤ d + 1) hE) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hgc := continuousAt_gapZ hd
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have hcd : 1 / 2 < c * d := by
    have := mul_lt_mul_of_pos_right hc hdpos
    rwa [show 1 / (2 * (d:ℝ)) * d = 1 / 2 by field_simp] at this
  have e1 : ∀ᶠ E : ℝ in atTop, (1 / 2 : ℝ) * d * (1 + E⁻¹) * gapZ d E⁻¹ + 64 * ((d:ℝ) + 1) ^ 2 * E⁻¹ <
      c * (d - d / 2 * E⁻¹) := by
    refine eventually_of_zero (f := fun z => (1 / 2 : ℝ) * d * (1 + z) * gapZ d z + 64 * ((d:ℝ) + 1) ^ 2 * z)
      (g := fun z => c * (d - d / 2 * z)) ?_ (by fun_prop) ?_
    · exact ((by fun_prop : ContinuousAt (fun z : ℝ => (1 / 2 : ℝ) * d * (1 + z)) 0).mul hgc).add (by fun_prop)
    · simp only [gapZ_zero hd, mul_zero, sub_zero, add_zero]
      rw [show (1 / 2 : ℝ) * d * 1 * (1 / d) = 1 / 2 by field_simp]; exact hcd
  have e2 : ∀ᶠ E : ℝ in atTop, (d - 1 : ℝ) < (d - d / 2 * E⁻¹) * (1 - E⁻¹) :=
    eventually_of_zero (f := fun _ => (d - 1 : ℝ)) (g := fun z => (d - d / 2 * z) * (1 - z)) continuousAt_const
      (by fun_prop) (by simp)
  have e3 : ∀ᶠ E : ℝ in atTop, 8 * ((d:ℝ) + 1) * E⁻¹ < 1 / 2 :=
    eventually_of_zero (f := fun z => 8 * ((d:ℝ) + 1) * z) (g := fun _ => 1 / 2) (by fun_prop) continuousAt_const
      (by norm_num)
  filter_upwards [e1, e2, e3, eventually_ge_atTop (8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2))]
    with E h1 h2 h3 hE hE1
  obtain ⟨hEk, -, hE2, hE0⟩ := large_E_facts hd hE
  have hEpos : 0 < E := by linarith
  have hz0 : 0 < E⁻¹ := inv_pos.mpr hEpos
  have hz1 : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE1
  have hV := V1_pos
  have hEd2 : (d : ℝ) + 2 ≤ E := by nlinarith
  rw [← layerGap_eq_gapZ hd hE1] at h1
  have hid : Identifying (stairCh hE1 (slopeMix hd hE1)) :=
    mix_identifying (by omega) hE1 _ _ _ _ hz1 (kRR_identifying _ hE1)
  set X := (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * ((1 + c * E⁻¹) * gR (A0 d E))
  have hsa : 0 ≤ (Real.sqrt (scaleFactor (d + 1) E))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  -- expansions around `I_d`
  have hJ : frobNorm (A0 d E - 1) ≤ d * E⁻¹ := by
    have : A0 d E - 1 = (1 / E) • allOnesMatrix d := by simp [A0]
    rw [this, frobNorm_smul, frobNorm_allOnes, abs_of_pos (by positivity), one_div, mul_comm]
  have hg0 : V1 * (d - d / 2 * E⁻¹) ≤ gR (A0 d E) := by
    have h4 := (quad_expansion_I_plus_K gaussModel (K := A0 d E - 1)
      ((A0_isSymm d E).sub Matrix.isSymm_one) (hJ.trans (by nlinarith))).1
    rw [add_sub_cancel, gaussModel_g, gaussModel_V₁, Matrix.trace_sub, trace_A0, Matrix.trace_one,
      Fintype.card_fin] at h4
    have h5 : d - d / 2 * E⁻¹ ≤ gR (A0 d E) / V1 := by rw [one_div E] at h4; linarith
    rw [le_div_iff₀ hV] at h5; linarith
  have hvert : ∀ j, (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (vertexPrecision d E (slopeMix hd hE1).1 j) ≤ X := by
    intro j
    refine mul_le_mul_of_nonneg_left ?_ hsa
    set K := vertexPrecision d E (slopeMix hd hE1).1 j - 1
    have hD := frobNorm_Dj_le (by omega : 1 ≤ d) hEd2 (slopeMix hd hE1).2 j
    rw [slopeMix_t] at hD
    have hK : frobNorm K ≤ 8 * (d + 1) * E⁻¹ := by
      have : K = (vertexPrecision d E (slopeMix hd hE1).1 j - A0 d E) + (A0 d E - 1) := by simp only [K]; abel
      rw [this]
      refine (frobNorm_add_le _ _).trans ?_
      nlinarith
    have h4 := (quad_expansion_I_plus_K gaussModel (K := K)
      ((vertexPrecision_isSymm d E _ j).sub Matrix.isSymm_one) (hK.trans h3.le)).2
    have h5 : frobSq K ≤ (8 * (d + 1) * E⁻¹) ^ 2 := by
      rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) hK 2
    have h6 : K.trace = d * ((1 + 1 / E) * (1 - layerGap (d + 1) E * E⁻¹)) - d := by
      simp only [K]; rw [Matrix.trace_sub, slopeMix_trace, Matrix.trace_one, Fintype.card_fin]
    have h7 : (1 : Matrix (Fin d) (Fin d) ℝ) + K = vertexPrecision d E (slopeMix hd hE1).1 j := by
      simp only [K]; abel
    rw [h7, gaussModel_g, gaussModel_V₁, h6, one_div E] at h4
    have h8 : gR (vertexPrecision d E (slopeMix hd hE1).1 j) / V1 ≤ (1 + c * E⁻¹) * (d - d / 2 * E⁻¹) := by
      have h9 := mul_le_mul_of_nonneg_right h1.le hz0.le
      nlinarith
    rw [div_le_iff₀ hV] at h8
    calc _ ≤ (1 + c * E⁻¹) * (d - d / 2 * E⁻¹) * V1 := h8
      _ = (1 + c * E⁻¹) * (V1 * (d - d / 2 * E⁻¹)) := by ring
      _ ≤ _ := by gcongr
  have hrare : ((d : ℝ) - 1) * (Real.sqrt ((1 - E⁻¹)⁻¹ * ((E + d - 1) / (E - 1) ^ 2)) * V1) ≤ X := by
    have h1z : 0 < 1 - E⁻¹ := by linarith
    have ha := scaleFactor_pos (by omega : 2 ≤ d + 1) hE1
    have h4 : Real.sqrt ((1 - E⁻¹)⁻¹ * ((E + d - 1) / (E - 1) ^ 2)) ≤
        (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (1 - E⁻¹)⁻¹ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
      have h5 : (E + d - 1) / (E - 1) ^ 2 ≤ (scaleFactor (d + 1) E)⁻¹ := by
        unfold scaleFactor
        push_cast
        rw [add_sub_cancel_right, inv_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h6 : (1 - E⁻¹)⁻¹ ≤ ((1 - E⁻¹)⁻¹) ^ 2 := by
        have : 1 ≤ (1 - E⁻¹)⁻¹ := (one_le_inv₀ h1z).mpr (by linarith)
        nlinarith
      have h7 : 0 ≤ (E + d - 1) / (E - 1) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      rw [mul_comm]
      exact mul_le_mul h5 h6 (inv_nonneg.mpr h1z.le) (inv_nonneg.mpr ha.le)
    have h8 : ((d:ℝ) - 1) * (1 - E⁻¹)⁻¹ ≤ d - d / 2 * E⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1z]; exact h2.le
    calc _ ≤ ((d : ℝ) - 1) * (((Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (1 - E⁻¹)⁻¹) * V1) := by
          have : 0 ≤ (d:ℝ) - 1 := by linarith
          gcongr
      _ = (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (V1 * (((d:ℝ) - 1) * (1 - E⁻¹)⁻¹)) := by ring
      _ ≤ (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (V1 * (d - d / 2 * E⁻¹)) := by gcongr
      _ ≤ (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (1 * gR (A0 d E)) := by rw [one_mul]; gcongr
      _ ≤ X := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (VR_nonneg _)) hsa
          have : 0 ≤ c * E⁻¹ := by positivity
          linarith
  have hfin := CU_le_max (by omega : 1 ≤ d) hE1 (slopeMix hd hE1) hid hvert
    (v := (1 - E⁻¹)⁻¹ * ((E + d - 1) / (E - 1) ^ 2)) (fun p i hi => by
      refine (mix_diag_le (by omega) hE1 _ _ _ _ hz1 (kRR_identifying _ hE1) p i).trans ?_
      refine mul_le_mul_of_nonneg_left (kRR_diag_le (by omega) hE1 p i hi) (inv_nonneg.mpr (by linarith))) hrare
  refine hfin.trans (le_of_eq ?_)
  rw [CU_kRR (by omega) hE1 hE2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; simp only [X]; ring

/-- **Theorem 3(2), exact asymptotic stability slope.** For each fixed `k = d + 1 ≥ 3`,
`lim_{E → ∞} inf_{t(μ) > 0} (C(μ)/C(Q₁) - 1)/t(μ) = 1/(2d)`. -/
theorem exact_slope (hd : 2 ≤ d) : Tendsto (slopeInf d) atTop (𝓝 (ENNReal.ofReal (1 / (2 * d)))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hc0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    have hcL : c < 1 / (2 * d) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hc2
    filter_upwards [slope_lower hd hc0 hcL, eventually_gt_atTop 1,
      eventually_ge_atTop (8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2))] with E h1 hE1 hE
    obtain ⟨-, -, hE2, -⟩ := large_E_facts hd hE
    refine hc1.trans_le ?_
    rw [slopeInf, dif_pos ⟨hE1, by omega⟩]
    refine le_iInf₂ fun μ ht => ?_
    have h2 := ratio_of_avg (by omega) hE1 hE2 μ (c := 1 + c * nonSingletonWeight (d + 1) E μ.1)
      (by positivity) (h1 hE1 μ)
    have ht' : ENNReal.ofReal (nonSingletonWeight (d + 1) E μ.1) ≠ 0 := by simpa using ht
    rw [ENNReal.le_div_iff_mul_le (Or.inl ht') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc0]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_right h2 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, add_sub_cancel_left]
  · obtain ⟨c, hc0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    have hcL : 1 / (2 * d) < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hc1
    filter_upwards [slope_upper hd hcL, eventually_gt_atTop 1] with E h1 hE1
    refine lt_of_le_of_lt ?_ hc2
    have hz : 0 < E⁻¹ := inv_pos.mpr (by linarith)
    rw [slopeInf, dif_pos ⟨hE1, by omega⟩]
    refine (iInf₂_le (slopeMix hd hE1) (by rw [slopeMix_t]; exact hz)).trans ?_
    rw [slopeMix_t]
    have h0 := CU_pos (by omega : 1 ≤ d) hE1 (kRR (by omega : 2 ≤ d + 1) hE1)
    have h2 : CU hE1 (slopeMix hd hE1) / CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) ≤ ENNReal.ofReal (1 + c * E⁻¹) :=
      ENNReal.div_le_of_le_mul (h1 hE1)
    refine ENNReal.div_le_of_le_mul ?_
    refine (tsub_le_tsub_right h2 1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, add_sub_cancel_left, ENNReal.ofReal_mul hc0]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
