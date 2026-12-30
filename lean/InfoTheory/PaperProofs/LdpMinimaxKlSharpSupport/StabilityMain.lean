import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Layers

/-!
# Theorem 3(1): stability, optimality and uniqueness for `E ≥ 8000 k^{5/2}`
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `C(μ)` dominates the average vertex risk. -/
theorem CU_ge_avg (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hid : Identifying (stairCh hE μ)) :
    ENNReal.ofReal ((Real.sqrt (scaleFactor (d + 1) E))⁻¹ *
      ((1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j))) ≤ CU hE μ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => gR (vertexPrecision d E μ.1 j))
    ⟨(0 : Fin (d + 1)), Finset.mem_univ _⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (CU_ge_vertex hd hE μ j hid)
  have h1 : ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j) ≤
      ((d + 1 : ℕ) : ℝ) * gR (vertexPrecision d E μ.1 j) := by
    refine (Finset.sum_le_sum fun j' _ => hj j' (Finset.mem_univ j')).trans (le_of_eq ?_)
    simp
  calc _ ≤ (1 / ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) * gR (vertexPrecision d E μ.1 j)) := by gcongr
    _ = _ := by field_simp

/-- A ratio bound for average vertex risks transfers to `C(μ)/C(Q₁)`. -/
theorem ratio_of_avg (hd : 1 ≤ d) (hE : 1 < E) (hE2 : ((d : ℝ) - 1) / 2 < E) (μ : StairDesign (d + 1) E)
    {c : ℝ} (hc : 0 ≤ c) (h : Identifying (stairCh hE μ) → c * gR (A0 d E) ≤
      (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j)) :
    ENNReal.ofReal c ≤ CU hE μ / CU hE (kRR (by omega : 2 ≤ d + 1) hE) := by
  have h0 := CU_pos hd hE (kRR (by omega : 2 ≤ d + 1) hE)
  have ht := CU_kRR_ne_top (by omega : 2 ≤ d + 1) hE
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0.ne') (Or.inl ht)]
  by_cases hid : Identifying (stairCh hE μ)
  · refine le_trans ?_ (CU_ge_avg hd hE μ hid)
    rw [CU_kRR hd hE hE2, ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h hid) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [CU_of_not_identifying hE hid]; exact le_top

/-- Elementary consequences of `E ≥ 8000 k^{5/2}`. -/
lemma large_E_facts (hd : 2 ≤ d) (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E) :
    8000 * ((d : ℝ) + 1) ^ 2 ≤ E ∧ 1 < E ∧ ((d : ℝ) - 1) / 2 < E ∧ (d : ℝ) * ((d : ℝ) - 1) / 2 < E := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hkeq : ((d + 1 : ℕ) : ℝ) = d + 1 := by push_cast; ring
  rw [hkeq] at hE
  have hk2 : ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1 : 8000 * ((d : ℝ) + 1) ^ 2 ≤ E := by linarith
  exact ⟨h1, by nlinarith, by nlinarith, by nlinarith⟩

lemma one_sub_gap_pos (hd : 2 ≤ d) (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E)
    {μ : Finset (Fin (d + 1)) → ℝ} (hμ : InStaircasePolytope (d + 1) E μ)
    (hpd : ∀ j, (vertexPrecision d E μ j).PosDef) :
    0 < 1 - layerGap (d + 1) E * nonSingletonWeight (d + 1) E μ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 1 < E := by nlinarith
  have h1 := avg_trace_le hd hE0 hμ
  have h2 : 0 < (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ j).trace := by
    refine mul_pos (by positivity) (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_pos (fun i _ => (hpd j).diag_pos) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h3 := h2.trans_le h1
  have h4 : 0 < 1 + 1 / E := by positivity
  exact pos_of_mul_pos_of_pos_left (pos_of_mul_pos_of_pos_left h3 (by positivity)) h4.le
where
  pos_of_mul_pos_of_pos_left {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
    by_contra hb
    push Not at hb
    exact absurd h (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha hb))

/-- **Theorem 3(1), quantitative stability.** For `k = d + 1 ≥ 3`, `E ≥ 8000 k^{5/2}` and every
`μ ∈ 𝒰`, `C(μ)/C(Q₁) ≥ 1 + t(μ)/(12 d)`. -/
theorem stability (hd : 2 ≤ d) (hE1 : 1 < E) (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    (μ : StairDesign (d + 1) E) :
    ENNReal.ofReal (1 + nonSingletonWeight (d + 1) E μ.1 / (12 * d)) ≤
      CU hE1 μ / CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) := by
  obtain ⟨hEk, -, hE2, hE0⟩ := large_E_facts hd hE
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hkeq : ((d + 1 : ℕ) : ℝ) = d + 1 := by push_cast; ring
  set t := nonSingletonWeight (d + 1) E μ.1
  have ht0 : 0 ≤ t := nonSingletonWeight_nonneg (by omega) hE1 μ.2
  refine ratio_of_avg (by omega) hE1 hE2 μ (by positivity) fun hid => ?_
  have hpd := vertexPrecision_posDef (by omega) hE1 μ hid
  have hg0 : 0 ≤ gR (A0 d E) := VR_nonneg _
  rcases le_or_gt t (12 * ((d + 1 : ℕ) : ℝ) ^ 2 / E ^ 2) with hcase | hcase
  · have hbr := large_E_case1_bracket hd hE hcase
    have hsmall : 7 * ((d + 1 : ℕ) : ℝ) * t ≤ 1 / 2 := by
      have h1 : 7 * ((d + 1 : ℕ) : ℝ) * t ≤ 7 * ((d + 1 : ℕ) : ℝ) * (12 * ((d + 1 : ℕ) : ℝ) ^ 2 / E ^ 2) := by gcongr
      refine h1.trans ?_
      rw [hkeq]
      have hk3 : (3:ℝ) ≤ (d:ℝ) + 1 := by linarith
      rw [show 7 * ((d : ℝ) + 1) * (12 * ((d : ℝ) + 1) ^ 2 / E ^ 2) = 84 * ((d : ℝ) + 1) ^ 3 / E ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      have h2 : (8000 * ((d : ℝ) + 1) ^ 2) ^ 2 ≤ E ^ 2 := by gcongr
      have h3 : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : (8000 * ((d : ℝ) + 1) ^ 2) ^ 2 = 64000000 * ((d : ℝ) + 1) ^ 4 := by ring
      have h5 : 0 ≤ ((d : ℝ) + 1) ^ 4 := by positivity
      linarith
    have havg := small_t_avg hd hE μ.2 hsmall
    simp only at hbr havg
    have hV := V1_pos
    have h1 : t * (1 / 12) ≤ ((1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ.1 j) -
        gR (A0 d E)) / V1 := le_trans (mul_le_mul_of_nonneg_left hbr.le ht0) havg
    rw [le_div_iff₀ hV] at h1
    have h2 : gR (A0 d E) ≤ d * V1 := by
      have h3 := gR_antitone (A₁ := (1 : Matrix (Fin d) (Fin d) ℝ)) (A₂ := A0 d E) Matrix.PosDef.one
        (A0_posDef d (by linarith)) ?_
      · rwa [gR_one, Fintype.card_fin] at h3
      · have : A0 d E - 1 = (1 / E) • allOnesMatrix d := by simp [A0]
        rw [this]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [allOnesMatrix]) fun x => ?_
        have hq' : star x ⬝ᵥ ((1 / E) • allOnesMatrix d).mulVec x = (1 / E) * (∑ i : Fin d, x i) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, allOnesMatrix,
            Matrix.of_apply, smul_eq_mul, mul_one]
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]; ring
        rw [hq']; positivity
    have h4 : t / (12 * d) * gR (A0 d E) ≤ t / (12 * d) * (d * V1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : t / (12 * d) * (d * V1) = t * (1 / 12) * V1 := by field_simp
    linarith
  · have h1ηt := one_sub_gap_pos hd hE0 μ.2 hpd
    have h1 := large_E_case2_factor hd hE hcase h1ηt
    have h2 := large_t_ratio_lower_bound gaussModel hd hE0 μ.2 hpd
    simp only [gaussModel_g] at h1 h2
    exact (mul_le_mul_of_nonneg_right h1 hg0).trans h2

/-- For `E ≥ 8000 k^{5/2}`, `Q₁` minimizes `C` over `𝒰`. -/
theorem large_E_min (hd : 2 ≤ d) (hE1 : 1 < E) (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    (μ : StairDesign (d + 1) E) : CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) ≤ CU hE1 μ := by
  have h0 := CU_pos (by omega : 1 ≤ d) hE1 (kRR (by omega : 2 ≤ d + 1) hE1)
  have ht := CU_kRR_ne_top (by omega : 2 ≤ d + 1) hE1
  have h1 := stability hd hE1 hE μ
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0.ne') (Or.inl ht)] at h1
  refine le_trans ?_ h1
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + nonSingletonWeight (d + 1) E μ.1 / (12 * d)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := nonSingletonWeight_nonneg (by omega) hE1 μ.2
    have : 0 ≤ nonSingletonWeight (d + 1) E μ.1 / (12 * d) := by positivity
    linarith
  calc _ = 1 * CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- Singleton weights are forced by stochasticity. -/
lemma singleton_weights_unique {k : ℕ} (hk : 1 ≤ k) (hE : 1 < E) (ν : Fin k → ℝ)
    (h : ∀ x, ∑ i, ν i * staircasePattern E {i} x = 1) (i : Fin k) : ν i = 1 / (E + ((k : ℝ) - 1)) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ∀ x, ∑ i, ν i + (E - 1) * ν x = 1 := by
    intro x
    refine Eq.trans ?_ (h x)
    simp only [staircasePattern_eq_one_add, Finset.mem_singleton, mul_add, mul_one]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring) (by simp), if_pos rfl]
    ring
  have h2 : ∑ x : Fin k, (∑ i, ν i + (E - 1) * ν x) = k := by simp only [h1]; simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hN : 0 < E + ((k : ℝ) - 1) := by linarith
  have h3 := h1 i
  have hδ : 0 < E - 1 := by linarith
  rw [eq_div_iff hN.ne']
  have h4 : (E + ((k:ℝ) - 1)) * ∑ i, ν i = k := by linarith
  have h5 : (E - 1) * (ν i * (E + ((k : ℝ) - 1)) - 1) = 0 := by linear_combination (E + ((k:ℝ) - 1)) * h3 - h4
  linarith [(mul_eq_zero.mp h5).resolve_left hδ.ne']

/-- Splitting outputs of `Q₁` and adding unused labels does not increase the risk. -/
theorem splitKRR_risk_le {k m : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) (Q : DMC (Fin k) (Fin m))
    (hQ : IsSplitKRR ε Q) (n : ℕ) :
    minimaxRisk Q n ≤ minimaxRisk (stairCh (Real.one_lt_exp_iff.mpr hε)
      (kRR hk (Real.one_lt_exp_iff.mpr hε))) n := by
  classical
  have hE := Real.one_lt_exp_iff.mpr hε
  have hlab : ∀ y, ∃ (S : Finset (Fin k)) (c : ℝ), 0 ≤ c ∧ (∀ x, Q.trans x y = c * staircasePattern (Real.exp ε) S x) ∧
      ((c = 0 ∧ S = ∅) ∨ ∃ i, S = {i}) := by
    intro y
    rcases hQ y with h | ⟨i, c, hc, h⟩
    · exact ⟨∅, 0, le_rfl, fun x => by rw [h x, zero_mul], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨{i}, c, hc.le, h, Or.inr ⟨i, rfl⟩⟩
  choose L c hc hL hS using hlab
  let ν : Finset (Fin k) → ℝ := fun S => ∑ y, if L y = S then c y else 0
  have hν0 : ∀ S : Finset (Fin k), S.card ≠ 1 → ν S = 0 := by
    intro S hcard
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · rcases hS y with h1 | ⟨i, h1⟩
      · exact h1.1
      · exact absurd (by rw [← h, h1, Finset.card_singleton]) hcard
    · rfl
  have hsum : ∀ x, ∑ i, ν {i} * staircasePattern (Real.exp ε) {i} x = 1 := by
    intro x
    have h1 : ∑ i, ν {i} * staircasePattern (Real.exp ε) {i} x = ∑ S, ν S * staircasePattern (Real.exp ε) S x := by
      have h2 : ∑ S ∈ Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k))), ν S * staircasePattern (Real.exp ε) S x =
          ∑ i, ν {i} * staircasePattern (Real.exp ε) {i} x :=
        Finset.sum_image fun a _ b _ h => Finset.singleton_injective h
      rw [← h2]
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS' => ?_
      rw [hν0 S, zero_mul]
      intro h
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact hS' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [h1, ← Q.sum_one x]
    simp only [ν, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hL y x, Finset.sum_eq_single (L y) (fun S _ h => by rw [if_neg (Ne.symm h), zero_mul]) (by simp), if_pos rfl]
  have huniq := singleton_weights_unique (by omega) hE (fun i => ν {i}) hsum
  have hνeq : ∀ S, ν S = (kRR hk hE).1 S := by
    intro S
    simp only [kRR, kRRStaircase]
    split_ifs with h
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact huniq i
    · exact hν0 S h
  refine minimaxRisk_le_of_garbling _ _ (fun y S => if L y = S then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun y => by simp) (fun i S => ?_) n
  show _ = (kRR hk hE).1 S * staircasePattern (Real.exp ε) S i
  rw [← hνeq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hL y i]
  split_ifs with h
  · rw [h, one_mul]
  · rw [zero_mul, zero_mul]

/-- **Theorem 3(1), optimality and uniqueness.** For `k = d + 1 ≥ 3` and `E = e^ε ≥ 8000 k^{5/2}`:
`C^* = C_SS^* = C(Q₁) = (√(E+d)/(E-1)) g_d(I_d + J_d/E)`, and a finite-output `ε`-LDP channel attains
`C^*` exactly when every used output is a positive multiple of a singleton pattern, i.e. when it is
obtained from `Q₁` by splitting outputs and adding unused labels. -/
theorem large_E_optimality (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ Real.exp ε) :
    let hE1 := Real.one_lt_exp_iff.mpr hε
    let Q₁ := kRR (by omega : 2 ≤ d + 1) hE1
    Cstar (d + 1) hE1 = CU hE1 Q₁ ∧ CstarSS (d + 1) hE1 = CU hE1 Q₁ ∧
    CU hE1 Q₁ = ENNReal.ofReal (Real.sqrt (Real.exp ε + d) / (Real.exp ε - 1) * gR (A0 d (Real.exp ε))) ∧
    ∀ (m : ℕ) (Q : DMC (Fin (d + 1)) (Fin m)), IsEpsLDP ε Q →
      (Cgauss Q = Cstar (d + 1) hE1 ↔ IsSplitKRR ε Q) := by
  intro hE1 Q₁
  obtain ⟨-, -, hE2, -⟩ := large_E_facts hd hE
  obtain ⟨h1, h2⟩ := Cstar_eq_of_min (by omega : 2 ≤ d + 1) hE1 (large_E_min hd hE1 hE)
  refine ⟨h1, h2, ?_, fun m Q hQ => ?_⟩
  · have := CU_kRR (by omega : 1 ≤ d) hE1 hE2
    rwa [inv_sqrt_scaleFactor hE1] at this
  rw [h1]
  have hk : 0 < d + 1 := by omega
  constructor
  · intro h
    have h3 := refine2_Cgauss hk hε Q hQ
    rw [h] at h3
    have h0 := CU_pos (by omega : 1 ≤ d) hE1 Q₁
    have ht := CU_kRR_ne_top (by omega : 2 ≤ d + 1) hE1
    have h4 := stability hd hE1 hE (refine2 hk hε Q hQ)
    have h5 : CU hE1 (refine2 hk hε Q hQ) / CU hE1 (kRR (by omega : 2 ≤ d + 1) hE1) ≤ 1 := by
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]; exact h3
    have h6 := h4.trans h5
    rw [ENNReal.ofReal_le_one] at h6
    have h7 := nonSingletonWeight_nonneg hk hE1 (refine2 hk hε Q hQ).2
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h8 : nonSingletonWeight (d + 1) (Real.exp ε) (refine2 hk hε Q hQ).1 = 0 := by
      have h9 : nonSingletonWeight (d + 1) (Real.exp ε) (refine2 hk hε Q hQ).1 / (12 * d) ≤ 0 := by linarith
      rw [div_le_iff₀ (by positivity), zero_mul] at h9
      exact le_antisymm h9 h7
    exact (bernoulliRefinement_t_zero_iff (by omega : 2 ≤ d + 1) hε hQ).mp h8
  · intro h
    refine le_antisymm ?_ ?_
    · exact Cgauss_le_of_risk_le hk (epsLDP_usedPositive hQ) (stair_usedPositive hE1 _)
        (splitKRR_risk_le (by omega : 2 ≤ d + 1) hε Q h)
    · exact (large_E_min hd hE1 hE _).trans (refine2_Cgauss hk hε Q hQ)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
