import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StabilityMain

/-!
# Proposition 1: global two-sided bounds and restricted Subset Selection exclusion
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `max_{1 ≤ s < k} F_s` for `k = d + 1`. -/
noncomputable def maxScore (d : ℕ) (hd : 1 ≤ d) (E : ℝ) : ℝ :=
  (Finset.Ico 1 (d + 1)).sup' ⟨1, by simp; omega⟩ fun s => layerScore (d + 1) s E

/-- `A_* = δ² (1 + 1/E)/(k - 1) · max_{1 ≤ s < k} F_s`. -/
noncomputable def Astar (d : ℕ) (hd : 1 ≤ d) (E : ℝ) : ℝ :=
  (E - 1) ^ 2 * (1 + 1 / E) / d * maxScore d hd E

lemma layerScore_one (hd : 1 ≤ d) (hE : 1 < E) : layerScore (d + 1) 1 E = d / (E + d) := by
  unfold layerScore
  push_cast
  have : 0 < E + (d:ℝ) := by positivity
  rw [show (d:ℝ) + 1 + (E - 1) * 1 = E + d by ring]; ring

lemma maxScore_pos (hd : 1 ≤ d) (hE : 1 < E) : 0 < maxScore d hd E := by
  have h : layerScore (d + 1) 1 E ≤ maxScore d hd E :=
    Finset.le_sup' (fun s => layerScore (d + 1) s E) (by simp; omega)
  refine lt_of_lt_of_le ?_ h
  rw [layerScore_one hd hE]
  have : (0:ℝ) < d := by exact_mod_cast hd
  positivity

/-- Lower bound at a design: `(k-1) V₁/√A_* ≤ C(μ)`. -/
theorem global_lower (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) :
    ENNReal.ofReal (d * V1 / Real.sqrt (Astar d hd E)) ≤ CU hE μ := by
  by_cases hid : Identifying (stairCh hE μ)
  swap
  · rw [CU_of_not_identifying hE hid]; exact le_top
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (CU_ge_avg hd hE μ hid)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hEpos : 0 < E := by linarith
  have hpd := vertexPrecision_posDef hd hE μ hid
  have hj := avg_g_ge_jensen_trace gaussModel hd (vertexPrecision d E μ.1) hpd
  simp only [gaussModel_g, gaussModel_V₁] at hj
  set avgTr := (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ.1 j).trace with havg
  have hpos : 0 < avgTr := by
    refine mul_pos (by positivity) (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_pos (fun i _ => (hpd j).diag_pos) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hws_nn : ∀ s, 0 ≤ layerWeight (d + 1) s E μ.1 := fun s =>
    Finset.sum_nonneg fun S _ => mul_nonneg (μ.2.1 S) (add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hm := maxScore_pos hd hE
  have hle : avgTr ≤ (E + d) * (1 + 1 / E) * maxScore d hd E := by
    rw [havg, avg_vertex_trace_eq hd hE]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ.1 * layerScore (d + 1) s E
        ≤ ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ.1 * maxScore d hd E :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun s => layerScore (d + 1) s E) hs) (hws_nn s)
      _ = (∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ.1) * maxScore d hd E := by rw [Finset.sum_mul]
      _ ≤ 1 * maxScore d hd E := by
          refine mul_le_mul_of_nonneg_right ?_ hm.le
          rw [← sum_layerWeight_eq_one (by omega : 1 ≤ d + 1) μ.2]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => hws_nn s
          simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      _ = _ := one_mul _
  have ha := scaleFactor_pos (by omega : 2 ≤ d + 1) hE
  have hA : Astar d hd E = scaleFactor (d + 1) E * ((E + d) * (1 + 1 / E) * maxScore d hd E / d) := by
    unfold Astar scaleFactor
    push_cast; rw [add_sub_cancel_right]; field_simp
  have hV := V1_pos
  calc d * V1 / Real.sqrt (Astar d hd E)
      = (Real.sqrt (scaleFactor (d + 1) E))⁻¹ *
        (d * V1 / Real.sqrt ((E + d) * (1 + 1 / E) * maxScore d hd E / d)) := by
        rw [hA, Real.sqrt_mul ha.le]; field_simp
    _ ≤ (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * (d * V1 / Real.sqrt (avgTr / d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hdpos.le))
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Upper bound `C(Q₁) ≤ (k-1) V₁ √(E+k-2)/(E-1)`, valid for every `E > 1`. -/
theorem global_upper (hd : 1 ≤ d) (hE : 1 < E) :
    CU hE (kRR (by omega : 2 ≤ d + 1) hE) ≤ ENNReal.ofReal (d * V1 * Real.sqrt (E + d - 1) / (E - 1)) := by
  classical
  have hid := kRR_identifying (by omega : 2 ≤ d + 1) hE
  set μ := kRR (by omega : 2 ≤ d + 1) hE
  unfold CU Cgauss
  rw [if_pos hid]
  refine iSup_le fun p => iSup_le fun hne => ?_
  have hS := covZ_posDef (stair_pos hE) (stair_pat hE μ) hid p (zeroSet p.pmf)
  obtain ⟨j, hj⟩ := exists_not_mem_zeroSet p
  have hcard : (zeroSet p.pmf).card ≤ d := by
    have h1 : zeroSet p.pmf ⊆ Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hi), Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at h2
  set c := Real.sqrt ((E + d - 1) / (E - 1) ^ 2)
  have hci : ∀ i : zeroSet p.pmf, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) ≤
      ENNReal.ofReal (c * V1) := by
    intro i
    rw [scalarV_eq hS.diag_pos, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_V1]
    gcongr
    exact (kRR_diag_le hd hE p i (mem_zeroSet.mp i.2))
  have hcV : 0 ≤ c * V1 := mul_nonneg (Real.sqrt_nonneg _) V1_pos.le
  calc gaussV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf))
      ≤ ∑ i, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) := gaussV_le_sum hS.posSemidef
    _ ≤ ∑ _i : zeroSet p.pmf, ENNReal.ofReal (c * V1) := Finset.sum_le_sum fun i _ => hci i
    _ = ENNReal.ofReal ((zeroSet p.pmf).card * (c * V1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((d : ℝ) * (c * V1)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hcV)
    _ = _ := by
        congr 1
        simp only [c]
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring

/-- **Proposition 1(1).** For all `k = d + 1 ≥ 2` and `E = e^ε > 1`,
`(k-1)V₁/√A_* ≤ C^* ≤ C_SS^* ≤ C(Q₁) ≤ (k-1)V₁√(E+k-2)/(E-1)`. -/
theorem prop1_sandwich (hd : 1 ≤ d) (hE : 1 < E) :
    ENNReal.ofReal (d * V1 / Real.sqrt (Astar d hd E)) ≤ Cstar (d + 1) hE ∧
    Cstar (d + 1) hE ≤ CstarSS (d + 1) hE ∧
    CstarSS (d + 1) hE ≤ CU hE (kRR (by omega : 2 ≤ d + 1) hE) ∧
    CU hE (kRR (by omega : 2 ≤ d + 1) hE) ≤ ENNReal.ofReal (d * V1 * Real.sqrt (E + d - 1) / (E - 1)) := by
  refine ⟨le_iInf fun μ => global_lower hd hE μ, Cstar_le_SS _ hE, ?_, global_upper hd hE⟩
  rw [CstarSS_eq]
  exact iInf₂_le _ ⟨1, ⟨le_rfl, by omega⟩, kRR_face _ hE⟩

/-- **Proposition 1(2), first claim:** `A_*` is attained at `s = 1` when `E > E₀ = (k-1)(k-2)/2`. -/
theorem maxScore_eq (hd : 2 ≤ d) (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E) :
    maxScore d (by omega) E = layerScore (d + 1) 1 E := by
  have hE1 : ((((d + 1 : ℕ) : ℝ) - 1) * (((d + 1 : ℕ) : ℝ) - 2) / 2) < E := by push_cast; linarith
  refine le_antisymm (Finset.sup'_le _ _ fun s hs => ?_) (Finset.le_sup' (fun s => layerScore (d + 1) s E) (by simp; omega))
  rw [Finset.mem_Ico] at hs
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
  · exact (layerScore_le_F2 (by omega) h hs.2 hE1.le).trans (layerScore_F2_lt_F1 (by omega) hE1).le

/-- The gap `η = 2(E - E₀)/((k-1)(2E+k-2))`. -/
lemma layerGap_eq' (hd : 2 ≤ d) (hE : 1 < E) :
    layerGap (d + 1) E = 2 * (E - d * (d - 1) / 2) / (d * (2 * E + d - 1)) := by
  rw [layerGap_eq (by omega) hE]; push_cast; congr 1 <;> ring

lemma layerGap_pos (hd : 2 ≤ d) (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E) : 0 < layerGap (d + 1) E := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 1 < E := by nlinarith
  rw [layerGap_eq' hd hE1]
  have : 0 < 2 * E + (d:ℝ) - 1 := by linarith
  have h2 : 0 < E - d * (d - 1) / 2 := by linarith
  positivity

/-- **Proposition 1(2).** For `k = d + 1 ≥ 3` and `E > E₀`, with `ρ = (k-2)/(E(E+k-1))`:
`C(Q₁)/C^* ≤ √(1+ρ)`, and every minimizing design has `t(μ^*) ≤ ρ/((1+ρ)η)`. -/
theorem prop1_ratio (hd : 2 ≤ d) (hE1 : 1 < E) (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E) :
    let ρ : ℝ := ((d : ℝ) - 1) / (E * (E + (d : ℝ)))
    Astar d (by omega) E = (E - 1) ^ 2 * (1 + 1 / E) / (E + d) ∧
    CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) / Cstar (d + 1) hE1 ≤ ENNReal.ofReal (Real.sqrt (1 + ρ)) ∧
    ∀ μ : StairDesign (d + 1) E, CU hE1 μ = Cstar (d + 1) hE1 →
      nonSingletonWeight (d + 1) E μ.1 ≤ ρ / ((1 + ρ) * layerGap (d + 1) E) := by
  intro ρ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hEpos : 0 < E := by linarith
  have hEd : 0 < E + (d:ℝ) := by linarith
  have hEd1 : 0 < E + (d:ℝ) - 1 := by linarith
  have hδ : 0 < E - 1 := by linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by positivity)
  have hV := V1_pos
  have hA : Astar d (by omega) E = (E - 1) ^ 2 * (1 + 1 / E) / (E + d) := by
    rw [Astar, maxScore_eq hd hE0, layerScore_one (by omega) hE1]; field_simp
  refine ⟨hA, ?_, fun μ hμ => ?_⟩
  · refine ENNReal.div_le_of_le_mul ?_
    obtain ⟨h1, -, -, h4⟩ := prop1_sandwich (by omega : 1 ≤ d) hE1
    refine h4.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h1 _))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hA]
    congr 1
    have h5 : (1 + ρ) * ((E - 1) ^ 2 * (1 + 1 / E) / (E + d))⁻¹ = (E + d - 1) / (E - 1) ^ 2 := by
      simp only [ρ]; field_simp; ring
    calc d * V1 * Real.sqrt (E + d - 1) / (E - 1) = d * V1 * Real.sqrt ((E + d - 1) / (E - 1) ^ 2) := by
          rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hδ.le]; ring
      _ = d * V1 * (Real.sqrt (1 + ρ) * (Real.sqrt ((E - 1) ^ 2 * (1 + 1 / E) / (E + d)))⁻¹) := by
          rw [← h5, Real.sqrt_mul (by positivity), Real.sqrt_inv]
      _ = _ := by ring
  · have hE2 : ((d : ℝ) - 1) / 2 < E := by nlinarith
    have hk := CU_kRR_ne_top (by omega : 2 ≤ d + 1) hE1
    have hle : CU hE1 μ ≤ CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) := by
      rw [hμ]; exact iInf_le _ _
    have hid : Identifying (stairCh hE1 μ) := by
      by_contra h
      rw [CU_of_not_identifying hE1 h, top_le_iff] at hle
      exact hk hle
    have hpd := vertexPrecision_posDef (by omega) hE1 μ hid
    have h1ηt := one_sub_gap_pos hd hE0 μ.2 hpd
    have h2 := large_t_ratio_lower_bound gaussModel hd hE0 μ.2 hpd
    simp only [gaussModel_g] at h2
    have h3 := (CU_ge_avg (by omega) hE1 μ hid).trans hle
    rw [CU_kRR (by omega) hE1 hE2] at h3
    have hsa : 0 < (Real.sqrt (scaleFactor (d + 1) E))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (scaleFactor_pos (by omega) hE1))
    have hg0 : 0 < gR (A0 d E) := gaussModel.g_pos (by omega) (A0_posDef d hEpos)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hsa.le hg0.le)).mp h3
    have h5 := le_of_mul_le_mul_left h4 hsa
    have h6 := h2.trans h5
    set t := nonSingletonWeight (d + 1) E μ.1
    set η := layerGap (d + 1) E
    have hη : 0 < η := layerGap_pos hd hE0
    have hprod : 0 < (1 - η * t) * (1 + ρ) := by positivity
    have h7 : 1 / Real.sqrt ((1 - η * t) * (1 + ρ)) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [div_le_one (Real.sqrt_pos.mpr hprod), Real.one_le_sqrt] at h7
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- The unique design of the singleton face is `Q₁`. -/
lemma face_one_eq {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) (μ : StairDesign k E) (hμ : InSingleLayerFace k 1 E μ.1) :
    μ = kRR hk hE := by
  classical
  have h1 : ∀ x, ∑ i, μ.1 {i} * staircasePattern E {i} x = 1 := by
    intro x
    refine Eq.trans ?_ (μ.2.2 x)
    have h2 : ∑ S ∈ Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k))), μ.1 S * staircasePattern E S x =
        ∑ i, μ.1 {i} * staircasePattern E {i} x := Finset.sum_image fun a _ b _ h => Finset.singleton_injective h
    rw [← h2]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS' => ?_
    rw [hμ.2 S, zero_mul]
    intro h
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    exact hS' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h3 := singleton_weights_unique (by omega) hE (fun i => μ.1 {i}) h1
  refine Subtype.ext (funext fun S => ?_)
  simp only [kRR, kRRStaircase]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    exact h3 i
  · exact hμ.2 S h

/-- For `E ≥ E₀ + 2`, every regular design with `s ≥ 2` has strictly larger constant than `Q₁`. -/
theorem face_ge_two_lt (hd : 2 ≤ d) (hE1 : 1 < E) (hE : (d : ℝ) * ((d : ℝ) - 1) / 2 + 2 ≤ E) {s : ℕ}
    (hs : 2 ≤ s ∧ s < d + 1) (μ : StairDesign (d + 1) E) (hμ : InSingleLayerFace (d + 1) s E μ.1) :
    CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) < CU hE1 μ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E := by linarith
  have hE2 : ((d : ℝ) - 1) / 2 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have ht : nonSingletonWeight (d + 1) E μ.1 = 1 := by
    rw [nonSingletonWeight, layerWeight_of_face hμ.2 (by omega), sub_zero]
  have hη := prop1_eta_gt_rho_div (k := d + 1) (by omega) (E := E) (by push_cast; linarith)
  simp only at hη
  set ρ : ℝ := (((d + 1 : ℕ) : ℝ) - 2) / (E * (E + ((d + 1 : ℕ) : ℝ) - 1)) with hρ
  have hρe : ρ = ((d : ℝ) - 1) / (E * (E + (d : ℝ))) := by rw [hρ]; push_cast; congr 1 <;> ring
  have hρ0 : 0 ≤ ρ := by rw [hρe]; exact div_nonneg (by linarith) (by positivity)
  set η := layerGap (d + 1) E
  have hη1 : η < 1 := by
    show layerGap (d + 1) E < 1
    rw [layerGap_eq' hd hE1, div_lt_one (by nlinarith)]
    nlinarith
  have hprod : 0 < (1 - η) * (1 + ρ) := mul_pos (by linarith) (by linarith)
  have hlt : (1 - η) * (1 + ρ) < 1 := by
    rw [div_lt_iff₀ (by linarith)] at hη
    nlinarith
  have hc : 1 < 1 / Real.sqrt ((1 - η) * (1 + ρ)) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hprod), one_mul]
    rw [Real.sqrt_lt' one_pos, one_pow]; exact hlt
  have h1 := ratio_of_avg (by omega) hE1 hE2 μ (c := 1 / Real.sqrt ((1 - η) * (1 + ρ))) (by positivity)
    fun hid => by
      have h2 := large_t_ratio_lower_bound gaussModel hd hE0 μ.2 (vertexPrecision_posDef (by omega) hE1 μ hid)
      simp only [gaussModel_g] at h2
      rw [ht, mul_one, ← hρe] at h2
      exact h2
  have h3 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / Real.sqrt ((1 - η) * (1 + ρ))) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hc
  have h0 := CU_pos (by omega : 1 ≤ d) hE1 (kRR (by omega : 2 ≤ d + 1) hE1)
  have h4 := (ENNReal.lt_div_iff_mul_lt (Or.inl h0.ne') (Or.inl (CU_kRR_ne_top _ hE1))).mp (h3.trans_le h1)
  rwa [one_mul] at h4

/-- **Proposition 1(3).** For `k = d + 1 ≥ 3` and `E = e^ε ≥ E₀ + 2`, `η > ρ/(1+ρ)`; every regular
non-singleton Subset Selection channel has strictly larger asymptotic risk than `Q₁`, and
`C_SS^* = C(Q₁)`. -/
theorem prop1_exclusion (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hE : (d : ℝ) * ((d : ℝ) - 1) / 2 + 2 ≤ Real.exp ε) :
    let hE1 := Real.one_lt_exp_iff.mpr hε
    let ρ : ℝ := ((d : ℝ) - 1) / (Real.exp ε * (Real.exp ε + (d : ℝ)))
    ρ / (1 + ρ) < layerGap (d + 1) (Real.exp ε) ∧
    (∀ (s : ℕ), 2 ≤ s ∧ s < d + 1 → ∀ (m : ℕ) (Q : DMC (Fin (d + 1)) (Fin m)),
      IsSubsetSelection (Real.exp ε) s Q → CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) < Cgauss Q) ∧
    CstarSS (d + 1) hE1 = CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) := by
  intro hE1 ρ
  refine ⟨?_, fun s hs m Q hQ => ?_, le_antisymm (prop1_sandwich (by omega : 1 ≤ d) hE1).2.2.1 ?_⟩
  · have hη := prop1_eta_gt_rho_div (k := d + 1) (by omega) (E := Real.exp ε) (by push_cast; linarith)
    simp only at hη
    have hρe : (((d + 1 : ℕ) : ℝ) - 2) / (Real.exp ε * (Real.exp ε + ((d + 1 : ℕ) : ℝ) - 1)) = ρ := by
      simp only [ρ]; push_cast; congr 1 <;> ring
    rwa [hρe] at hη
  · obtain ⟨hL, hface⟩ := ss_refine_face (by omega : 0 < d + 1) hε hs.2 Q hQ
    exact (face_ge_two_lt hd hE1 hE hs _ hface).trans_le (refine2_Cgauss (by omega) hε Q hL)
  · rw [CstarSS_eq]
    refine le_iInf₂ fun μ ⟨s, hs, hμ⟩ => ?_
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; rw [face_one_eq (by omega : 2 ≤ d + 1) hE1 μ hμ]
    · exact (face_ge_two_lt hd hE1 hE ⟨h, hs.2⟩ μ hμ).le

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
