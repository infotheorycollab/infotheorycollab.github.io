import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.BiasedComparison
import Mathlib.Analysis.MeanInequalities

/-!
# Section IV.A & Section V Dual Bounds: Fixed-Composition Duality and Sphere-Packing Bounds

Formalizes:
- Relative entropy nonnegativity and convexity of `D_P` and `I_P` in `V`
- Fixed-composition primal-dual identities (eq. (5)):
  `E_r(R, w, W) = max_{0≤ρ≤1} (G(w, ρ; W) - ρ R)`,
  `E_sp(R, w, W) = sup_{ρ≥0} (G(w, ρ; W) - ρ R)`
- Gallager sandwich (eq. (6)): `E_0(w, ρ; W) ≤ G(w, ρ; W) ≤ max_{w'} E_0(w', ρ; W)`
- Compound random-coding exponent `E_rc(R) = max_{0≤ρ≤1} (A(ρ) - ρ R)` and
  high-rate sphere-packing equality `S(R) = E_rc(R)` for `t_Z ≤ R < C_Z`
- Matched BSC sphere-packing curve at uniform input (`E_0(1/2, ρ; B_{p_*})`),
  isolated contact `S(t_B) = a - t_B`, strict separation `S(R) > a - R` on `(r, t_Z) \ {t_B}`
  (and on all of `(r, t_Z)` when `p < p_*`)
- Order-two uniform-input bound `S(R) > 0.62 d - 2 R` on `(0, r]` for `49/81 ≤ b < 1`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

/-! ### Relative Entropy, `D_P`, `I_P`, and Log-Sum Convexity -/

lemma klDiv_nonneg {P Q : Fin 2 → ℝ}
    (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∑ y : Fin 2, P y = 1)
    (hQ0 : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y : Fin 2, Q y = 1)
    (hsupp : ∀ y, Q y = 0 → P y = 0) :
    0 ≤ klDiv P Q := by
  unfold klDiv
  have hterm : ∀ y : Fin 2, P y - Q y ≤ if P y = 0 then 0 else P y * Real.log (P y / Q y) := by
    intro y
    by_cases hPy : P y = 0
    · rw [if_pos hPy, hPy]; linarith [hQ0 y]
    · rw [if_neg hPy]
      have hPy_pos : 0 < P y := lt_of_le_of_ne (hP0 y) (Ne.symm hPy)
      have hQy_pos : 0 < Q y := lt_of_le_of_ne (hQ0 y) (fun h => hPy (hsupp y h.symm))
      have hlog : Real.log (Q y / P y) ≤ Q y / P y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hQy_pos hPy_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hPy_pos.le
      have hsimp : P y * (Q y / P y - 1) = Q y - P y := by field_simp [hPy_pos.ne']
      have hneg : Real.log (Q y / P y) = -Real.log (P y / Q y) := by
        rw [← Real.log_inv, inv_div]
      rw [hsimp, hneg] at hmul
      linarith
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hterm y)
  rw [Finset.sum_sub_distrib, hP1, hQ1, sub_self] at hsum
  exact hsum

lemma D_P_nonneg {w : ℝ} {V W : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hsupp : SupportedOn V W) :
    0 ≤ D_P w V W := by
  unfold D_P
  apply Finset.sum_nonneg
  intro i _
  split_ifs with hi
  · exact le_refl 0
  · apply mul_nonneg
    · unfold inputProb; split_ifs <;> linarith
    · exact klDiv_nonneg (hsupp.1 i) (hsupp.2.1 i) (hW0 i) (hW1 i) (hsupp.2.2 i)

lemma outDist_nonneg {w : ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hV0 : ∀ i y, 0 ≤ V i y) (y : Fin 2) :
    0 ≤ outDist w V y := by
  unfold outDist
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · unfold inputProb; split_ifs <;> linarith
  · exact hV0 i y

lemma outDist_sum_one {w : ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) :
    ∑ y : Fin 2, outDist w V y = 1 := by
  unfold outDist
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 2, ∑ y : Fin 2, inputProb w i * V i y = inputProb w i := by
    intro i; rw [← Finset.mul_sum, hV1 i, mul_one]
  simp_rw [h1]
  rw [Fin.sum_univ_two]
  simp [inputProb]

lemma I_P_nonneg {w : ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) :
    0 ≤ I_P w V := by
  unfold I_P
  apply Finset.sum_nonneg
  intro i _
  split_ifs with hi
  · exact le_refl 0
  · have hPi_pos : 0 < inputProb w i := by
      have : 0 ≤ inputProb w i := by unfold inputProb; split_ifs <;> linarith
      exact lt_of_le_of_ne this (Ne.symm hi)
    apply mul_nonneg hPi_pos.le
    refine klDiv_nonneg (hV0 i) (hV1 i) (outDist_nonneg hw0 hw1 hV0) (outDist_sum_one hV1) ?_
    intro y hQy
    unfold outDist at hQy
    have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
      mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV0 j y)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hQy i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hzero).resolve_left hi

/-- Excess identity: `∑_i P_i D(V_i ‖ Q) = I_P(w, V) + D(PV ‖ Q)`. -/
lemma sum_klDiv_eq_I_P_add_klDiv {w : ℝ} {V : Fin 2 → Fin 2 → ℝ} {Q : Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1)
    (hQ0 : ∀ y, 0 ≤ Q y)
    (hQsupp : ∀ i y, inputProb w i ≠ 0 → Q y = 0 → V i y = 0) :
    ∑ i : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) Q) =
      I_P w V + klDiv (outDist w V) Q := by
  have hterm : ∀ i y : Fin 2,
      (if inputProb w i = 0 then 0 else
        inputProb w i * (if V i y = 0 then 0 else V i y * Real.log (V i y / Q y))) =
      (if inputProb w i = 0 then 0 else
        inputProb w i * (if V i y = 0 then 0 else V i y * Real.log (V i y / outDist w V y))) +
      (if outDist w V y = 0 then 0 else inputProb w i * V i y * Real.log (outDist w V y / Q y)) := by
    intro i y
    by_cases hi : inputProb w i = 0
    · rw [if_pos hi, if_pos hi, zero_add]
      split_ifs <;> simp [hi]
    · rw [if_neg hi, if_neg hi]
      by_cases hViy : V i y = 0
      · rw [if_pos hViy, if_pos hViy, mul_zero, zero_add]
        split_ifs <;> simp [hViy]
      · rw [if_neg hViy, if_neg hViy]
        have hPi_pos : 0 < inputProb w i := lt_of_le_of_ne (by unfold inputProb; split_ifs <;> linarith) (Ne.symm hi)
        have hViy_pos : 0 < V i y := lt_of_le_of_ne (hV0 i y) (Ne.symm hViy)
        have hPV_pos : 0 < outDist w V y := by
          unfold outDist
          have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
            mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV0 j y)
          have hge := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
          linarith [mul_pos hPi_pos hViy_pos]
        have hQy_pos : 0 < Q y := lt_of_le_of_ne (hQ0 y) (fun h => hViy (hQsupp i y hi h.symm))
        rw [if_neg hPV_pos.ne']
        have hlog : Real.log (V i y / Q y) = Real.log (V i y / outDist w V y) + Real.log (outDist w V y / Q y) := by
          rw [← Real.log_mul (div_pos hViy_pos hPV_pos).ne' (div_pos hPV_pos hQy_pos).ne']
          congr 1; field_simp [hPV_pos.ne', hQy_pos.ne']
        rw [hlog]; ring
  have hsum : ∀ y : Fin 2,
      ∑ i : Fin 2, (if outDist w V y = 0 then 0 else inputProb w i * V i y * Real.log (outDist w V y / Q y)) =
      if outDist w V y = 0 then 0 else outDist w V y * Real.log (outDist w V y / Q y) := by
    intro y
    by_cases hPV : outDist w V y = 0
    · simp [hPV]
    · simp only [if_neg hPV, ← Finset.sum_mul]; rfl
  unfold I_P klDiv
  have h1 : ∀ f : Fin 2 → Fin 2 → ℝ,
      ∑ i : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * ∑ y : Fin 2, f i y) =
      ∑ y : Fin 2, ∑ i : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * f i y) := by
    intro f
    have hpush : ∀ i : Fin 2,
        (if inputProb w i = 0 then 0 else inputProb w i * ∑ y : Fin 2, f i y) =
        ∑ y : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * f i y) := by
      intro i; split_ifs with hi
      · simp
      · exact Finset.mul_sum ..
    simp_rw [hpush]
    exact Finset.sum_comm
  rw [h1, h1]
  simp_rw [hterm, Finset.sum_add_distrib, hsum]

private lemma log_sum_two {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hs₁ : b₁ = 0 → a₁ = 0) (hs₂ : b₂ = 0 → a₂ = 0) :
    (if a₁ + a₂ = 0 then 0 else (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂))) ≤
      (if a₁ = 0 then 0 else a₁ * Real.log (a₁ / b₁)) +
      (if a₂ = 0 then 0 else a₂ * Real.log (a₂ / b₂)) := by
  by_cases ha12 : a₁ + a₂ = 0
  · rw [if_pos ha12]
    have h1 : a₁ = 0 := by linarith
    have h2 : a₂ = 0 := by linarith
    simp [h1, h2]
  · rw [if_neg ha12]
    have ha12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm ha12)
    by_cases h1 : a₁ = 0
    · rw [if_pos h1, zero_add]
      have h2 : a₂ ≠ 0 := by linarith
      rw [if_neg h2, h1, zero_add]
      have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm h2)
      have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ (fun h => h2 (hs₂ h.symm))
      have hle : a₂ / (b₁ + b₂) ≤ a₂ / b₂ :=
        div_le_div_of_nonneg_left ha₂_pos.le hb₂_pos (by linarith)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ha₂_pos (by linarith)) hle) ha₂_pos.le
    · rw [if_neg h1]
      by_cases h2 : a₂ = 0
      · rw [if_pos h2, add_zero, h2, add_zero]
        have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ (fun h => h1 (hs₁ h.symm))
        have hle : a₁ / (b₁ + b₂) ≤ a₁ / b₁ :=
          div_le_div_of_nonneg_left ha₁_pos.le hb₁_pos (by linarith)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ha₁_pos (by linarith)) hle) ha₁_pos.le
      · rw [if_neg h2]
        have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm h2)
        have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ (fun h => h1 (hs₁ h.symm))
        have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ (fun h => h2 (hs₂ h.symm))
        have hb12_pos : 0 < b₁ + b₂ := add_pos hb₁_pos hb₂_pos
        have hl1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha12_pos hb₁_pos) (mul_pos hb12_pos ha₁_pos))
        have hl2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha12_pos hb₂_pos) (mul_pos hb12_pos ha₂_pos))
        have hm1 := mul_le_mul_of_nonneg_left hl1 ha₁_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hl2 ha₂_pos.le
        have hlog1 : Real.log ((a₁ + a₂) * b₁ / ((b₁ + b₂) * a₁)) =
            Real.log ((a₁ + a₂) / (b₁ + b₂)) - Real.log (a₁ / b₁) := by
          rw [← Real.log_div (div_pos ha12_pos hb12_pos).ne' (div_pos ha₁_pos hb₁_pos).ne']
          congr 1; field_simp [hb12_pos.ne', hb₁_pos.ne', ha₁_pos.ne']
        have hlog2 : Real.log ((a₁ + a₂) * b₂ / ((b₁ + b₂) * a₂)) =
            Real.log ((a₁ + a₂) / (b₁ + b₂)) - Real.log (a₂ / b₂) := by
          rw [← Real.log_div (div_pos ha12_pos hb12_pos).ne' (div_pos ha₂_pos hb₂_pos).ne']
          congr 1; field_simp [hb12_pos.ne', hb₂_pos.ne', ha₂_pos.ne']
        rw [hlog1] at hm1; rw [hlog2] at hm2
        have hrhs : a₁ * ((a₁ + a₂) * b₁ / ((b₁ + b₂) * a₁) - 1) +
            a₂ * ((a₁ + a₂) * b₂ / ((b₁ + b₂) * a₂) - 1) = 0 := by
          field_simp [hb12_pos.ne', ha₁_pos.ne', ha₂_pos.ne']; ring
        linarith

private lemma klDiv_convex {t : ℝ} {P₁ P₂ Q₁ Q₂ : Fin 2 → ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP₁ : ∀ y, 0 ≤ P₁ y) (hP₂ : ∀ y, 0 ≤ P₂ y)
    (hQ₁ : ∀ y, 0 ≤ Q₁ y) (hQ₂ : ∀ y, 0 ≤ Q₂ y)
    (hs₁ : ∀ y, Q₁ y = 0 → P₁ y = 0) (hs₂ : ∀ y, Q₂ y = 0 → P₂ y = 0) :
    klDiv (fun y => (1 - t) * P₁ y + t * P₂ y) (fun y => (1 - t) * Q₁ y + t * Q₂ y) ≤
      (1 - t) * klDiv P₁ Q₁ + t * klDiv P₂ Q₂ := by
  unfold klDiv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have h1 := log_sum_two (a₁ := (1 - t) * P₁ y) (a₂ := t * P₂ y)
    (b₁ := (1 - t) * Q₁ y) (b₂ := t * Q₂ y)
    (mul_nonneg (by linarith) (hP₁ y)) (mul_nonneg ht0 (hP₂ y))
    (mul_nonneg (by linarith) (hQ₁ y)) (mul_nonneg ht0 (hQ₂ y))
    (fun h => by rcases mul_eq_zero.mp h with h' | h' <;> simp [h', hs₁ y])
    (fun h => by rcases mul_eq_zero.mp h with h' | h' <;> simp [h', hs₂ y])
  have hterm1 : (if (1 - t) * P₁ y = 0 then 0 else
      (1 - t) * P₁ y * Real.log ((1 - t) * P₁ y / ((1 - t) * Q₁ y))) =
      (1 - t) * (if P₁ y = 0 then 0 else P₁ y * Real.log (P₁ y / Q₁ y)) := by
    by_cases h1t : 1 - t = 0
    · simp [h1t]
    · by_cases hPy : P₁ y = 0
      · simp [hPy]
      · rw [if_neg (mul_ne_zero h1t hPy), if_neg hPy, mul_div_mul_left _ _ h1t]; ring
  have hterm2 : (if t * P₂ y = 0 then 0 else
      t * P₂ y * Real.log (t * P₂ y / (t * Q₂ y))) =
      t * (if P₂ y = 0 then 0 else P₂ y * Real.log (P₂ y / Q₂ y)) := by
    by_cases ht' : t = 0
    · simp [ht']
    · by_cases hPy : P₂ y = 0
      · simp [hPy]
      · rw [if_neg (mul_ne_zero ht' hPy), if_neg hPy, mul_div_mul_left _ _ ht']; ring
  linarith

lemma D_P_convex_in_V {w t : ℝ} {V₁ V₂ W : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hW0 : ∀ i y, 0 ≤ W i y) (hV₁ : SupportedOn V₁ W) (hV₂ : SupportedOn V₂ W) :
    D_P w (fun i y => (1 - t) * V₁ i y + t * V₂ i y) W ≤
      (1 - t) * D_P w V₁ W + t * D_P w V₂ W := by
  unfold D_P
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : inputProb w i = 0
  · simp [hi]
  · rw [if_neg hi, if_neg hi, if_neg hi]
    have hPi : 0 ≤ inputProb w i := by unfold inputProb; split_ifs <;> linarith
    have hkl := klDiv_convex ht0 ht1 (hV₁.1 i) (hV₂.1 i) (hW0 i) (hW0 i) (hV₁.2.2 i) (hV₂.2.2 i)
    have hW_eq : (fun y => (1 - t) * W i y + t * W i y) = W i := by ext y; ring
    rw [hW_eq] at hkl
    nlinarith

lemma I_P_convex_in_V {w t : ℝ} {V₁ V₂ : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hV₁0 : ∀ i y, 0 ≤ V₁ i y) (hV₂0 : ∀ i y, 0 ≤ V₂ i y) :
    I_P w (fun i y => (1 - t) * V₁ i y + t * V₂ i y) ≤
      (1 - t) * I_P w V₁ + t * I_P w V₂ := by
  unfold I_P
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : inputProb w i = 0
  · simp [hi]
  · rw [if_neg hi, if_neg hi, if_neg hi]
    have hPi : 0 ≤ inputProb w i := by unfold inputProb; split_ifs <;> linarith
    have hout : outDist w (fun i y => (1 - t) * V₁ i y + t * V₂ i y) =
        fun y => (1 - t) * outDist w V₁ y + t * outDist w V₂ y := by
      ext y; unfold outDist
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hout]
    have hsupp1 : ∀ y, outDist w V₁ y = 0 → V₁ i y = 0 := by
      intro y h0
      have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V₁ j y := fun j =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV₁0 j y)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hz).resolve_left hi
    have hsupp2 : ∀ y, outDist w V₂ y = 0 → V₂ i y = 0 := by
      intro y h0
      have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V₂ j y := fun j =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV₂0 j y)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hz).resolve_left hi
    have hkl := klDiv_convex ht0 ht1 (hV₁0 i) (hV₂0 i)
      (outDist_nonneg hw0 hw1 hV₁0) (outDist_nonneg hw0 hw1 hV₂0) hsupp1 hsupp2
    nlinarith

/-! ### Fixed-Composition Primal-Dual Identities (eq. (5)) -/

/-- Constant-output-0 channel `V_0(i, 0) = 1, V_0(i, 1) = 0`. -/
def constZeroChan : Fin 2 → Fin 2 → ℝ := fun _ y => if y = 0 then 1 else 0

lemma constZeroChan_supportedOn {W : Fin 2 → Fin 2 → ℝ} (hW00 : W 0 0 ≠ 0) (hW10 : W 1 0 ≠ 0) :
    SupportedOn constZeroChan W := by
  refine ⟨fun i y => by unfold constZeroChan; split_ifs <;> norm_num,
    fun i => by rw [Fin.sum_univ_two]; simp [constZeroChan],
    fun i y hW => ?_⟩
  fin_cases i <;> fin_cases y <;> simp_all [constZeroChan]

lemma I_P_constZeroChan (w : ℝ) : I_P w constZeroChan = 0 := by
  unfold I_P klDiv outDist constZeroChan
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
    inputProb]
  have hsum : 1 - w + w = 1 := by ring
  rw [hsum, div_one, Real.log_one, mul_zero]
  split_ifs <;> ring

lemma E_sp_convex_antitone {w : ℝ} {W : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hW00 : W 0 0 ≠ 0) (hW10 : W 1 0 ≠ 0) :
    ConvexOn ℝ (Set.Ici 0) (fun t => E_sp t w W) ∧
    AntitoneOn (fun t => E_sp t w W) (Set.Ici 0) := by
  have hV0_supp := constZeroChan_supportedOn hW00 hW10
  have hbdd : ∀ t ≥ 0, BddBelow {val : ℝ | ∃ V, SupportedOn V W ∧ I_P w V ≤ t ∧ val = D_P w V W} := by
    intro t _
    exact ⟨0, by rintro _ ⟨V, hV, _, rfl⟩; exact D_P_nonneg hw0 hw1 hW0 hW1 hV⟩
  have hne : ∀ t ≥ 0, ({val : ℝ | ∃ V, SupportedOn V W ∧ I_P w V ≤ t ∧ val = D_P w V W}).Nonempty := by
    intro t ht
    exact ⟨D_P w constZeroChan W, constZeroChan, hV0_supp, by rw [I_P_constZeroChan]; exact ht, rfl⟩
  constructor
  · refine ⟨convex_Ici 0, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    simp only [smul_eq_mul]
    -- Show E_sp (a t₁ + b t₂) ≤ a * D_P V₁ + b * D_P V₂ for all feasible V₁, V₂
    have hfor : ∀ V₁ V₂, SupportedOn V₁ W → I_P w V₁ ≤ t₁ → SupportedOn V₂ W → I_P w V₂ ≤ t₂ →
        E_sp (a * t₁ + b * t₂) w W ≤ a * D_P w V₁ W + b * D_P w V₂ W := by
      intro V₁ V₂ hV₁ hI₁ hV₂ hI₂
      set V : Fin 2 → Fin 2 → ℝ := fun i y => a * V₁ i y + b * V₂ i y
      have ha_eq : a = 1 - b := by linarith
      have hV_supp : SupportedOn V W := by
        refine ⟨fun i y => by dsimp only [V]; nlinarith [hV₁.1 i y, hV₂.1 i y],
          fun i => by
            dsimp only [V]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hV₁.2.1 i, hV₂.2.1 i]
            linarith,
          fun i y hW => by dsimp only [V]; rw [hV₁.2.2 i y hW, hV₂.2.2 i y hW]; ring⟩
      have hIV : I_P w V ≤ a * t₁ + b * t₂ := by
        have h1 : V = fun i y => (1 - b) * V₁ i y + b * V₂ i y := by ext i y; dsimp only [V]; rw [ha_eq]
        rw [h1]
        have hcv := I_P_convex_in_V hw0 hw1 hb (by linarith) hV₁.1 hV₂.1
        rw [ha_eq]; nlinarith [hcv]
      have hDV : D_P w V W ≤ a * D_P w V₁ W + b * D_P w V₂ W := by
        have h1 : V = fun i y => (1 - b) * V₁ i y + b * V₂ i y := by ext i y; dsimp only [V]; rw [ha_eq]
        rw [h1]
        have hcv := D_P_convex_in_V hw0 hw1 hb (by linarith) hW0 hV₁ hV₂
        rw [ha_eq]; nlinarith [hcv]
      have hle : E_sp (a * t₁ + b * t₂) w W ≤ D_P w V W :=
        csInf_le (hbdd _ (by nlinarith [Set.mem_Ici.mp ht₁, Set.mem_Ici.mp ht₂]))
          ⟨V, hV_supp, hIV, rfl⟩
      linarith
    -- Pass to infimum over V₁ and V₂
    by_contra hlt
    push_neg at hlt
    set ε := (E_sp (a * t₁ + b * t₂) w W - (a * E_sp t₁ w W + b * E_sp t₂ w W)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨v₁, ⟨V₁, hV₁, hI₁, rfl⟩, hv₁⟩ := Real.lt_sInf_add_pos (hne t₁ ht₁) hε
    obtain ⟨v₂, ⟨V₂, hV₂, hI₂, rfl⟩, hv₂⟩ := Real.lt_sInf_add_pos (hne t₂ ht₂) hε
    change D_P w V₁ W < E_sp t₁ w W + ε at hv₁
    change D_P w V₂ W < E_sp t₂ w W + ε at hv₂
    have hcomb := hfor V₁ V₂ hV₁ hI₁ hV₂ hI₂
    have hbound : a * D_P w V₁ W + b * D_P w V₂ W < a * (E_sp t₁ w W + ε) + b * (E_sp t₂ w W + ε) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; nlinarith
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1]; nlinarith
        · nlinarith
    have hrhs : a * (E_sp t₁ w W + ε) + b * (E_sp t₂ w W + ε) =
        a * E_sp t₁ w W + b * E_sp t₂ w W + ε := by
      have : a * ε + b * ε = ε := by
        calc a * ε + b * ε = (a + b) * ε := by ring
          _ = ε := by rw [hab, one_mul]
      linarith
    dsimp only [ε] at hbound hrhs
    linarith
  · intro t₁ ht₁ t₂ ht₂ h12
    unfold E_sp
    exact csInf_le_csInf (hbdd t₂ ht₂) (hne t₁ ht₁)
      (fun x ⟨V, hV, hI, hx⟩ => ⟨V, hV, le_trans hI h12, hx⟩)

/-- Fixed-composition sphere-packing duality (eq. (5), second identity):
    `E_sp(R, w, W) = sup_{ρ ≥ 0} (G(w, ρ; W) - ρ R)` for `R > 0`. -/
lemma E_sp_eq_sup_G {R w : ℝ} {W : Fin 2 → Fin 2 → ℝ}
    (hR : 0 < R) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hW00 : W 0 0 ≠ 0) (hW10 : W 1 0 ≠ 0) :
    E_sp R w W = sSup {val : ℝ | ∃ ρ ≥ (0 : ℝ), val = G_func w ρ W - ρ * R} := by
  have hV0_supp := constZeroChan_supportedOn hW00 hW10
  have hweak : ∀ ρ ≥ (0 : ℝ), G_func w ρ W - ρ * R ≤ E_sp R w W := by
    intro ρ hρ
    unfold E_sp
    refine le_csInf ⟨D_P w constZeroChan W, constZeroChan, hV0_supp, by rw [I_P_constZeroChan]; exact hR.le, rfl⟩ ?_
    rintro _ ⟨V, hV, hI, rfl⟩
    have hG_le : G_func w ρ W ≤ D_P w V W + ρ * I_P w V := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨V', hV', rfl⟩
        have h1 := D_P_nonneg hw0 hw1 hW0 hW1 hV'
        have h2 := mul_nonneg hρ (I_P_nonneg hw0 hw1 hV'.1 hV'.2.1)
        linarith
      · exact ⟨V, hV, rfl⟩
    nlinarith
  apply le_antisymm
  · -- Construct supporting slope -ρ at R using left secants of convex antitone g(t) = E_sp t w W
    obtain ⟨hg_conv, hg_anti⟩ := E_sp_convex_antitone hw0 hw1 hW0 hW1 hW00 hW10
    set S_left := {m : ℝ | ∃ t ∈ Set.Ico (0 : ℝ) R, m = (E_sp R w W - E_sp t w W) / (R - t)}
    have hS_ne : S_left.Nonempty := ⟨(E_sp R w W - E_sp 0 w W) / (R - 0), 0, ⟨le_refl _, hR⟩, rfl⟩
    have hS_bdd : BddAbove S_left := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg_anti ht.1 hR.le ht.2.le]) (by linarith [ht.2])
    set ρ := -sSup S_left
    have hρ0 : 0 ≤ ρ := by
      have : sSup S_left ≤ 0 := csSup_le hS_ne (by
        rintro _ ⟨t, ht, rfl⟩
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg_anti ht.1 hR.le ht.2.le]) (by linarith [ht.2]))
      linarith
    have hsup_ineq : ∀ t ≥ (0 : ℝ), E_sp R w W - ρ * (t - R) ≤ E_sp t w W := by
      intro t ht
      rcases lt_trichotomy t R with hlt | rfl | hgt
      · have hle : (E_sp R w W - E_sp t w W) / (R - t) ≤ sSup S_left :=
          le_csSup hS_bdd ⟨t, ⟨ht, hlt⟩, rfl⟩
        rw [div_le_iff₀ (by linarith)] at hle
        dsimp only [ρ]; linarith
      · ring_nf; exact le_refl _
      · -- For any s ∈ [0, R), convexity gives (g R - g s)/(R - s) ≤ (g t - g R)/(t - R)
        have hle_right : sSup S_left ≤ (E_sp t w W - E_sp R w W) / (t - R) := by
          apply csSup_le hS_ne
          rintro _ ⟨s, hs, rfl⟩
          -- Express R = ((t - R)/(t - s)) s + ((R - s)/(t - s)) t
          have hts : 0 < t - s := by linarith [hs.2]
          have hc := @hg_conv.2 s hs.1 t ht ((t - R) / (t - s)) ((R - s) / (t - s))
            (div_nonneg (by linarith) hts.le) (div_nonneg (by linarith [hs.2]) hts.le)
            (by field_simp [hts.ne']; ring)
          simp only [smul_eq_mul] at hc
          have hpt : (t - R) / (t - s) * s + (R - s) / (t - s) * t = R := by
            field_simp [hts.ne']; ring
          rw [hpt] at hc
          rw [div_le_div_iff₀ (by linarith [hs.2]) (by linarith)]
          have hmul := mul_le_mul_of_nonneg_right hc hts.le
          have hsimp : ((t - R) / (t - s) * E_sp s w W + (R - s) / (t - s) * E_sp t w W) * (t - s) =
              (t - R) * E_sp s w W + (R - s) * E_sp t w W := by field_simp [hts.ne']
          linarith
        rw [le_div_iff₀ (by linarith)] at hle_right
        dsimp only [ρ]; linarith
    have hG_ge : E_sp R w W + ρ * R ≤ G_func w ρ W := by
      apply le_csInf
      · exact ⟨D_P w constZeroChan W + ρ * I_P w constZeroChan, constZeroChan, hV0_supp, rfl⟩
      · rintro _ ⟨V, hV, rfl⟩
        have hI_nn := I_P_nonneg hw0 hw1 hV.1 hV.2.1
        have hEsp_le : E_sp (I_P w V) w W ≤ D_P w V W := by
          apply csInf_le
          · exact ⟨0, by rintro _ ⟨V', hV', _, rfl⟩; exact D_P_nonneg hw0 hw1 hW0 hW1 hV'⟩
          · exact ⟨V, hV, le_refl _, rfl⟩
        linarith [hsup_ineq (I_P w V) hI_nn]
    have hle_sup : G_func w ρ W - ρ * R ≤ sSup {val : ℝ | ∃ ρ ≥ (0 : ℝ), val = G_func w ρ W - ρ * R} :=
      le_csSup ⟨E_sp R w W, by rintro _ ⟨ρ', hρ', rfl⟩; exact hweak ρ' hρ'⟩ ⟨ρ, hρ0, rfl⟩
    linarith
  · refine csSup_le ⟨G_func w 0 W - 0 * R, 0, le_refl _, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact hweak ρ hρ

/-- Fixed-composition random-coding duality (eq. (5), first identity):
    `E_r(R, w, W) = max_{0 ≤ ρ ≤ 1} (G(w, ρ; W) - ρ R)` for `R > 0`. -/
lemma E_r_eq_max_G {R w : ℝ} {W : Fin 2 → Fin 2 → ℝ}
    (hR : 0 < R) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hW00 : W 0 0 ≠ 0) (hW10 : W 1 0 ≠ 0) :
    E_r R w W = sSup {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = G_func w ρ W - ρ * R} := by
  have hV0_supp := constZeroChan_supportedOn hW00 hW10
  have hweak : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, G_func w ρ W - ρ * R ≤ E_r R w W := by
    intro ρ hρ
    unfold E_r
    refine le_csInf ⟨D_P w constZeroChan W + max (I_P w constZeroChan - R) 0, constZeroChan, hV0_supp, rfl⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    have hG_le : G_func w ρ W ≤ D_P w V W + ρ * I_P w V := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨V', hV', rfl⟩
        have h1 := D_P_nonneg hw0 hw1 hW0 hW1 hV'
        have h2 := mul_nonneg hρ.1 (I_P_nonneg hw0 hw1 hV'.1 hV'.2.1)
        linarith
      · exact ⟨V, hV, rfl⟩
    have hmax : ρ * (I_P w V - R) ≤ max (I_P w V - R) 0 := by
      rcases le_total (I_P w V - R) 0 with h | h
      · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos hρ.1 h
      · rw [max_eq_left h]; nlinarith [hρ.2]
    linarith
  apply le_antisymm
  · obtain ⟨hg_conv, hg_anti⟩ := E_sp_convex_antitone hw0 hw1 hW0 hW1 hW00 hW10
    set S_left := {m : ℝ | ∃ t ∈ Set.Ico (0 : ℝ) R, m = (E_sp R w W - E_sp t w W) / (R - t)}
    have hS_ne : S_left.Nonempty := ⟨(E_sp R w W - E_sp 0 w W) / (R - 0), 0, ⟨le_refl _, hR⟩, rfl⟩
    have hS_bdd : BddAbove S_left := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg_anti ht.1 hR.le ht.2.le]) (by linarith [ht.2])
    set M := sSup S_left
    have hM0 : M ≤ 0 := csSup_le hS_ne (by
      rintro _ ⟨t, ht, rfl⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg_anti ht.1 hR.le ht.2.le]) (by linarith [ht.2]))
    have hbdd_sup : BddAbove {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = G_func w ρ W - ρ * R} :=
      ⟨E_r R w W, by rintro _ ⟨ρ', hρ', rfl⟩; exact hweak ρ' hρ'⟩
    by_cases hM1 : -1 < M
    · -- Case A: -1 < M ≤ 0. Take ρ = -M ∈ [0, 1], giving G(w, ρ; W) - ρ R ≥ E_sp R ≥ E_r R
      set ρ := -M
      have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsup_ineq : ∀ t ≥ (0 : ℝ), E_sp R w W - ρ * (t - R) ≤ E_sp t w W := by
        intro t ht
        rcases lt_trichotomy t R with hlt | rfl | hgt
        · have hle : (E_sp R w W - E_sp t w W) / (R - t) ≤ M :=
            le_csSup hS_bdd ⟨t, ⟨ht, hlt⟩, rfl⟩
          rw [div_le_iff₀ (by linarith)] at hle; dsimp only [ρ]; linarith
        · ring_nf; exact le_refl _
        · have hle_right : M ≤ (E_sp t w W - E_sp R w W) / (t - R) := by
            apply csSup_le hS_ne
            rintro _ ⟨s, hs, rfl⟩
            have hts : 0 < t - s := by linarith [hs.2]
            have hc := @hg_conv.2 s hs.1 t ht ((t - R) / (t - s)) ((R - s) / (t - s))
              (div_nonneg (by linarith) hts.le) (div_nonneg (by linarith [hs.2]) hts.le)
              (by field_simp [hts.ne']; ring)
            simp only [smul_eq_mul] at hc
            have hpt : (t - R) / (t - s) * s + (R - s) / (t - s) * t = R := by
              field_simp [hts.ne']; ring
            rw [hpt] at hc
            rw [div_le_div_iff₀ (by linarith [hs.2]) (by linarith)]
            have hmul := mul_le_mul_of_nonneg_right hc hts.le
            have hsimp : ((t - R) / (t - s) * E_sp s w W + (R - s) / (t - s) * E_sp t w W) * (t - s) =
                (t - R) * E_sp s w W + (R - s) * E_sp t w W := by field_simp [hts.ne']
            linarith
          rw [le_div_iff₀ (by linarith)] at hle_right; dsimp only [ρ]; linarith
      have hEr_le_Esp : E_r R w W ≤ E_sp R w W := by
        apply le_csInf
        · exact ⟨D_P w constZeroChan W, constZeroChan, hV0_supp, by rw [I_P_constZeroChan]; exact hR.le, rfl⟩
        · rintro _ ⟨V, hV, hI, rfl⟩
          have h1 : E_r R w W ≤ D_P w V W + max (I_P w V - R) 0 := by
            apply csInf_le
            · exact ⟨0, by rintro _ ⟨V', hV', rfl⟩; linarith [D_P_nonneg hw0 hw1 hW0 hW1 hV', le_max_right (I_P w V' - R) 0]⟩
            · exact ⟨V, hV, rfl⟩
          rw [max_eq_right (by linarith : I_P w V - R ≤ 0), add_zero] at h1
          exact h1
      have hG_ge : E_sp R w W + ρ * R ≤ G_func w ρ W := by
        apply le_csInf
        · exact ⟨D_P w constZeroChan W + ρ * I_P w constZeroChan, constZeroChan, hV0_supp, rfl⟩
        · rintro _ ⟨V, hV, rfl⟩
          have hEsp_le : E_sp (I_P w V) w W ≤ D_P w V W :=
            csInf_le ⟨0, by rintro _ ⟨V', hV', _, rfl⟩; exact D_P_nonneg hw0 hw1 hW0 hW1 hV'⟩
              ⟨V, hV, le_refl _, rfl⟩
          linarith [hsup_ineq (I_P w V) (I_P_nonneg hw0 hw1 hV.1 hV.2.1)]
      have hle_sup := le_csSup hbdd_sup ⟨ρ, hρ_mem, rfl⟩
      linarith
    · -- Case B: M ≤ -1. Take ρ = 1 ∈ [0, 1].
      -- For all t < R, (g R - g t)/(R - t) ≤ M ≤ -1, so g(t) + t ≥ g(R) + R ≥ E_r R + R.
      -- For all t ≥ R, D_P + I_P - R = D_P + max(I_P - R, 0) ≥ E_r R.
      push_neg at hM1
      have hG1_ge : E_r R w W + 1 * R ≤ G_func w 1 W := by
        apply le_csInf
        · exact ⟨D_P w constZeroChan W + 1 * I_P w constZeroChan, constZeroChan, hV0_supp, rfl⟩
        · rintro _ ⟨V, hV, rfl⟩
          rcases le_total R (I_P w V) with hge | hlt
          · have h1 : E_r R w W ≤ D_P w V W + max (I_P w V - R) 0 :=
              csInf_le ⟨0, by rintro _ ⟨V', hV', rfl⟩; linarith [D_P_nonneg hw0 hw1 hW0 hW1 hV', le_max_right (I_P w V' - R) 0]⟩
                ⟨V, hV, rfl⟩
            rw [max_eq_left (by linarith : 0 ≤ I_P w V - R)] at h1
            linarith
          · have hI_nn := I_P_nonneg hw0 hw1 hV.1 hV.2.1
            have hEsp_le : E_sp (I_P w V) w W ≤ D_P w V W :=
              csInf_le ⟨0, by rintro _ ⟨V', hV', _, rfl⟩; exact D_P_nonneg hw0 hw1 hW0 hW1 hV'⟩
                ⟨V, hV, le_refl _, rfl⟩
            have hEr_le_Esp : E_r R w W ≤ E_sp R w W := by
              apply le_csInf
              · exact ⟨D_P w constZeroChan W, constZeroChan, hV0_supp, by rw [I_P_constZeroChan]; exact hR.le, rfl⟩
              · rintro _ ⟨V', hV', hI', rfl⟩
                have h1 : E_r R w W ≤ D_P w V' W + max (I_P w V' - R) 0 :=
                  csInf_le ⟨0, by rintro _ ⟨V'', hV'', rfl⟩; linarith [D_P_nonneg hw0 hw1 hW0 hW1 hV'', le_max_right (I_P w V'' - R) 0]⟩
                    ⟨V', hV', rfl⟩
                rw [max_eq_right (by linarith : I_P w V' - R ≤ 0), add_zero] at h1
                exact h1
            rcases eq_or_lt_of_le hlt with heq | hlt'
            · rw [heq] at hEsp_le; linarith
            · have hslope : (E_sp R w W - E_sp (I_P w V) w W) / (R - I_P w V) ≤ M :=
                le_csSup hS_bdd ⟨I_P w V, ⟨hI_nn, hlt'⟩, rfl⟩
              rw [div_le_iff₀ (by linarith)] at hslope
              nlinarith
      have hle_sup := le_csSup hbdd_sup ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩
      linarith
  · refine csSup_le ⟨G_func w 0 W - 0 * R, 0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact hweak ρ hρ

/-! ### Gallager Sandwich `E_0(w, ρ; W) ≤ G(w, ρ; W) ≤ max_{w'} E_0(w', ρ; W)` (eq. (6)) -/

private lemma holder_two {q₀ q₁ c₀ c₁ α : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hq : q₀ + q₁ = 1)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hα0 : 0 < α) (hα1 : α < 1) :
    q₀ ^ (1 - α) * c₀ + q₁ ^ (1 - α) * c₁ ≤ (c₀ ^ (1 / α) + c₁ ^ (1 / α)) ^ α := by
  set β := 1 / α
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  set S := (c₀ ^ β + c₁ ^ β) ^ α
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (by positivity) _
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hc01 : c₀ ^ β + c₁ ^ β = 0 := by
      by_contra hne
      have hpos : 0 < c₀ ^ β + c₁ ^ β := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos α) hS0.symm
    have hc0z : c₀ = 0 := by
      have : c₀ ^ β = 0 := by linarith [Real.rpow_nonneg hc₀ β, Real.rpow_nonneg hc₁ β]
      exact (Real.rpow_eq_zero hc₀ hβ0.ne').mp this
    have hc1z : c₁ = 0 := by
      have : c₁ ^ β = 0 := by linarith [Real.rpow_nonneg hc₀ β, Real.rpow_nonneg hc₁ β]
      exact (Real.rpow_eq_zero hc₁ hβ0.ne').mp this
    rw [hc0z, hc1z, mul_zero, mul_zero, add_zero, ← hS0]
  · have hSβ : S ^ β = c₀ ^ β + c₁ ^ β := by
      dsimp only [S]; rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one]
    have hy0 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - α) hα0.le
      hq₀ (Real.rpow_nonneg (div_nonneg hc₀ hSpos.le) β) (by ring)
    have hy1 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - α) hα0.le
      hq₁ (Real.rpow_nonneg (div_nonneg hc₁ hSpos.le) β) (by ring)
    rw [← Real.rpow_mul (div_nonneg hc₀ hSpos.le), one_div_mul_cancel hα0.ne', Real.rpow_one] at hy0
    rw [← Real.rpow_mul (div_nonneg hc₁ hSpos.le), one_div_mul_cancel hα0.ne', Real.rpow_one] at hy1
    have hsum : q₀ ^ (1 - α) * (c₀ / S) + q₁ ^ (1 - α) * (c₁ / S) ≤ 1 := by
      have h1 := add_le_add hy0 hy1
      rw [Real.div_rpow hc₀ hSpos.le, Real.div_rpow hc₁ hSpos.le] at h1
      have hrhs : (1 - α) * q₀ + α * (c₀ ^ β / S ^ β) + ((1 - α) * q₁ + α * (c₁ ^ β / S ^ β)) = 1 := by
        calc (1 - α) * q₀ + α * (c₀ ^ β / S ^ β) + ((1 - α) * q₁ + α * (c₁ ^ β / S ^ β))
            = (1 - α) * (q₀ + q₁) + α * ((c₀ ^ β + c₁ ^ β) / S ^ β) := by ring
          _ = (1 - α) * 1 + α * 1 := by rw [hq, ← hSβ, div_self (Real.rpow_pos_of_pos hSpos β).ne']
          _ = 1 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum hSpos.le
    have hsimp : (q₀ ^ (1 - α) * (c₀ / S) + q₁ ^ (1 - α) * (c₁ / S)) * S =
        q₀ ^ (1 - α) * c₀ + q₁ ^ (1 - α) * c₁ := by field_simp [hSpos.ne']
    linarith

lemma E0_le_G {w ρ : ℝ} {W : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 < ρ)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hW00 : W 0 0 ≠ 0) (hW10 : W 1 0 ≠ 0) :
    E0 w ρ W ≤ G_func w ρ W := by
  set β := 1 + ρ
  set α := 1 / β
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α < 1 := by dsimp only [α]; exact (div_lt_one (by linarith)).mpr hβ1
  have hV0_supp := constZeroChan_supportedOn hW00 hW10
  apply le_csInf
  · exact ⟨D_P w constZeroChan W + ρ * I_P w constZeroChan, constZeroChan, hV0_supp, rfl⟩
  · rintro _ ⟨V, hV, rfl⟩
    set Q := outDist w V
    have hQ0 : ∀ y, 0 ≤ Q y := outDist_nonneg hw0 hw1 hV.1
    have hQ1 : ∑ y : Fin 2, Q y = 1 := outDist_sum_one hV.2.1
    -- For each active i, let Z_i = ∑_y W_i(y)^α Q(y)^(1-α) > 0, and show D(V_i‖W_i) + ρ D(V_i‖Q) ≥ -β log Z_i
    have hrow : ∀ i : Fin 2, inputProb w i ≠ 0 →
        0 < ∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α) ∧
        -β * Real.log (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α)) ≤
          klDiv (V i) (W i) + ρ * klDiv (V i) Q := by
      intro i hi
      set Z := ∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α)
      have hPi_pos : 0 < inputProb w i := lt_of_le_of_ne (by unfold inputProb; split_ifs <;> linarith) (Ne.symm hi)
      -- There exists y with V i y > 0, hence W i y > 0 and Q y > 0, so Z > 0
      have hZ_pos : 0 < Z := by
        have hex : ∃ y : Fin 2, 0 < V i y := by
          by_contra hall; push_neg at hall
          have hsum0 : ∑ y : Fin 2, V i y ≤ 0 := Finset.sum_nonpos (fun y _ => hall y)
          linarith [hV.2.1 i]
        obtain ⟨y₀, hy₀⟩ := hex
        have hWy₀ : 0 < W i y₀ := lt_of_le_of_ne (hW0 i y₀) (fun h => hy₀.ne' (hV.2.2 i y₀ h.symm))
        have hQy₀ : 0 < Q y₀ := by
          dsimp only [Q, outDist]
          have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y₀ := fun j =>
            mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV.1 j y₀)
          have hge := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
          linarith [mul_pos hPi_pos hy₀]
        have hterm_pos : 0 < (W i y₀) ^ α * (Q y₀) ^ (1 - α) :=
          mul_pos (Real.rpow_pos_of_pos hWy₀ α) (Real.rpow_pos_of_pos hQy₀ (1 - α))
        have hge := Finset.single_le_sum (f := fun y => (W i y) ^ α * (Q y) ^ (1 - α))
          (fun y _ => mul_nonneg (Real.rpow_nonneg (hW0 i y) _) (Real.rpow_nonneg (hQ0 y) _))
          (Finset.mem_univ y₀)
        linarith
      refine ⟨hZ_pos, ?_⟩
      -- Tilted distribution V*(y) = W_i(y)^α Q(y)^(1-α) / Z
      let Vs : Fin 2 → ℝ := fun y => (W i y) ^ α * (Q y) ^ (1 - α) / Z
      have hVs0 : ∀ y, 0 ≤ Vs y := fun y =>
        div_nonneg (mul_nonneg (Real.rpow_nonneg (hW0 i y) _) (Real.rpow_nonneg (hQ0 y) _)) hZ_pos.le
      have hVs1 : ∑ y : Fin 2, Vs y = 1 := by
        dsimp only [Vs]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
      have hVssupp : ∀ y, Vs y = 0 → V i y = 0 := by
        intro y h0
        have hmul0 : (W i y) ^ α * (Q y) ^ (1 - α) = 0 := (div_eq_zero_iff.mp h0).resolve_right hZ_pos.ne'
        rcases mul_eq_zero.mp hmul0 with hW0' | hQ0'
        · exact hV.2.2 i y ((Real.rpow_eq_zero (hW0 i y) hα0.ne').mp hW0')
        · have hQy0 : Q y = 0 := (Real.rpow_eq_zero (hQ0 y) (by linarith)).mp hQ0'
          have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
            mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV.1 j y)
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hQy0 i (Finset.mem_univ i)
          exact (mul_eq_zero.mp hz).resolve_left hi
      have hkl_nn := klDiv_nonneg (hV.1 i) (hV.2.1 i) hVs0 hVs1 hVssupp
      -- Identity: klDiv (V i) (W i) + ρ * klDiv (V i) Q = β * klDiv (V i) Vs - β * log Z
      have hid : klDiv (V i) (W i) + ρ * klDiv (V i) Q = β * klDiv (V i) Vs - β * Real.log Z := by
        unfold klDiv
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hlogZ : β * Real.log Z = ∑ y : Fin 2, (if V i y = 0 then 0 else V i y * (β * Real.log Z)) := by
          have : ∑ y : Fin 2, (if V i y = 0 then 0 else V i y * (β * Real.log Z)) =
              (∑ y : Fin 2, V i y) * (β * Real.log Z) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs with h <;> simp [h]
          rw [this, hV.2.1 i, one_mul]
        rw [hlogZ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hViy : V i y = 0
        · simp [hViy]
        · rw [if_neg hViy, if_neg hViy, if_neg hViy, if_neg hViy]
          have hViy_pos : 0 < V i y := lt_of_le_of_ne (hV.1 i y) (Ne.symm hViy)
          have hWy_pos : 0 < W i y := lt_of_le_of_ne (hW0 i y) (fun h => hViy (hV.2.2 i y h.symm))
          have hQy_pos : 0 < Q y := by
            dsimp only [Q, outDist]
            have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
              mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV.1 j y)
            have hge := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
            linarith [mul_pos hPi_pos hViy_pos]
          have hVsy_pos : 0 < Vs y := div_pos (mul_pos (Real.rpow_pos_of_pos hWy_pos α)
            (Real.rpow_pos_of_pos hQy_pos (1 - α))) hZ_pos
          have hlog_Vs : Real.log (V i y / Vs y) =
              Real.log (V i y) - α * Real.log (W i y) - (1 - α) * Real.log (Q y) + Real.log Z := by
            dsimp only [Vs]
            rw [Real.log_div hViy_pos.ne' hVsy_pos.ne', Real.log_div
              (mul_pos (Real.rpow_pos_of_pos hWy_pos α) (Real.rpow_pos_of_pos hQy_pos (1 - α))).ne' hZ_pos.ne',
              Real.log_mul (Real.rpow_pos_of_pos hWy_pos α).ne' (Real.rpow_pos_of_pos hQy_pos (1 - α)).ne',
              Real.log_rpow hWy_pos, Real.log_rpow hQy_pos]
            ring
          rw [hlog_Vs, Real.log_div hViy_pos.ne' hWy_pos.ne', Real.log_div hViy_pos.ne' hQy_pos.ne']
          have hβα : β * α = 1 := mul_one_div_cancel (by linarith)
          have hβ1α : β * (1 - α) = ρ := by
            calc β * (1 - α) = β - β * α := by ring
              _ = β - 1 := by rw [hβα]
              _ = ρ := by dsimp only [β]; ring
          calc V i y * (Real.log (V i y) - Real.log (W i y)) +
                ρ * (V i y * (Real.log (V i y) - Real.log (Q y)))
              = V i y * ((1 + ρ) * Real.log (V i y) - Real.log (W i y) - ρ * Real.log (Q y)) := by ring
            _ = V i y * (β * Real.log (V i y) - (β * α) * Real.log (W i y) -
                  (β * (1 - α)) * Real.log (Q y)) := by rw [hβα, hβ1α]; dsimp only [β]; ring
            _ = β * (V i y * (Real.log (V i y) - α * Real.log (W i y) - (1 - α) * Real.log (Q y) + Real.log Z)) -
                  V i y * (β * Real.log Z) := by ring
      nlinarith [hid, hkl_nn]
    -- Average over i with weights inputProb w i and apply Jensen to -log
    set S_avg := ∑ i : Fin 2, inputProb w i * (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α))
    have hS_avg_pos : 0 < S_avg := by
      dsimp only [S_avg]; rw [Fin.sum_univ_two]
      by_cases h0 : inputProb w 0 = 0
      · have h1 : inputProb w 1 = 1 := by simp [inputProb] at h0 ⊢; linarith
        rw [h0, zero_mul, zero_add, h1, one_mul]
        exact (hrow 1 (by linarith)).1
      · by_cases h1 : inputProb w 1 = 0
        · have h0' : inputProb w 0 = 1 := by simp [inputProb] at h1 ⊢; linarith
          rw [h1, zero_mul, add_zero, h0', one_mul]
          exact (hrow 0 (by linarith)).1
        · have hp0 : 0 < inputProb w 0 := lt_of_le_of_ne (by simp [inputProb]; linarith) (Ne.symm h0)
          have hp1 : 0 < inputProb w 1 := lt_of_le_of_ne (by simp [inputProb]; linarith) (Ne.symm h1)
          exact add_pos (mul_pos hp0 (hrow 0 h0).1) (mul_pos hp1 (hrow 1 h1).1)
    have hjensen : -β * Real.log S_avg ≤ D_P w V W + ρ * I_P w V := by
      have hsum_rows : ∑ i : Fin 2, (if inputProb w i = 0 then 0 else
            inputProb w i * (-β * Real.log (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α)))) ≤
          D_P w V W + ρ * I_P w V := by
        unfold D_P I_P
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : inputProb w i = 0
        · simp [hi]
        · rw [if_neg hi, if_neg hi, if_neg hi]
          have hPi : 0 ≤ inputProb w i := by unfold inputProb; split_ifs <;> linarith
          have hr := (hrow i hi).2
          nlinarith
      -- Concavity of log: ∑ P_i log Z_i ≤ log (∑ P_i Z_i)
      have hlog_conc : ∑ i : Fin 2, (if inputProb w i = 0 then 0 else
            inputProb w i * Real.log (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α))) ≤
          Real.log S_avg := by
        rw [Fin.sum_univ_two]
        by_cases h0 : inputProb w 0 = 0
        · have h1 : inputProb w 1 = 1 := by simp [inputProb] at h0 ⊢; linarith
          rw [if_pos h0, zero_add, if_neg (by linarith : inputProb w 1 ≠ 0), h1, one_mul]
          have hS : S_avg = ∑ y : Fin 2, (W 1 y) ^ α * (Q y) ^ (1 - α) := by
            dsimp only [S_avg]; rw [Fin.sum_univ_two, h0, h1]; ring
          rw [hS]
        · by_cases h1 : inputProb w 1 = 0
          · have h0' : inputProb w 0 = 1 := by simp [inputProb] at h1 ⊢; linarith
            rw [if_pos h1, add_zero, if_neg (by linarith : inputProb w 0 ≠ 0), h0', one_mul]
            have hS : S_avg = ∑ y : Fin 2, (W 0 y) ^ α * (Q y) ^ (1 - α) := by
              dsimp only [S_avg]; rw [Fin.sum_univ_two, h1, h0']; ring
            rw [hS]
          · rw [if_neg h0, if_neg h1]
            have hP0 : 0 ≤ inputProb w 0 := by simp [inputProb]; linarith
            have hP1 : 0 ≤ inputProb w 1 := by simp [inputProb]; linarith
            have hPsum : inputProb w 0 + inputProb w 1 = 1 := by simp [inputProb]
            set z0 := ∑ y : Fin 2, (W 0 y) ^ α * (Q y) ^ (1 - α)
            set z1 := ∑ y : Fin 2, (W 1 y) ^ α * (Q y) ^ (1 - α)
            have hz0 : 0 < z0 := (hrow 0 h0).1
            have hz1 : 0 < z1 := (hrow 1 h1).1
            have hS_eq : S_avg = inputProb w 0 * z0 + inputProb w 1 * z1 := by
              dsimp only [S_avg, z0, z1]; rw [Fin.sum_univ_two]
            have hl0 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz0 hS_avg_pos)) hP0
            have hl1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz1 hS_avg_pos)) hP1
            rw [Real.log_div hz0.ne' hS_avg_pos.ne'] at hl0
            rw [Real.log_div hz1.ne' hS_avg_pos.ne'] at hl1
            have hsum_rhs : inputProb w 0 * (z0 / S_avg - 1) + inputProb w 1 * (z1 / S_avg - 1) = 0 := by
              have h1 : inputProb w 0 * (z0 / S_avg - 1) + inputProb w 1 * (z1 / S_avg - 1) =
                  (inputProb w 0 * z0 + inputProb w 1 * z1) / S_avg - (inputProb w 0 + inputProb w 1) := by ring
              rw [h1, ← hS_eq, div_self hS_avg_pos.ne', hPsum, sub_self]
            have htot := add_le_add hl0 hl1
            rw [hsum_rhs] at htot
            have hcomb : inputProb w 0 * (Real.log z0 - Real.log S_avg) + inputProb w 1 * (Real.log z1 - Real.log S_avg) =
                inputProb w 0 * Real.log z0 + inputProb w 1 * Real.log z1 - Real.log S_avg := by
              linear_combination -Real.log S_avg * hPsum
            linarith
      have hrew : ∑ i : Fin 2, (if inputProb w i = 0 then 0 else
            inputProb w i * (-β * Real.log (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α)))) =
          -β * ∑ i : Fin 2, (if inputProb w i = 0 then 0 else
            inputProb w i * Real.log (∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hrew] at hsum_rows
      nlinarith
    -- Swap sums in S_avg and apply holder_two
    have hS_swap : S_avg = ∑ y : Fin 2, (Q y) ^ (1 - α) * (∑ i : Fin 2, inputProb w i * (W i y) ^ α) := by
      dsimp only [S_avg]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    have hholder : S_avg ≤ (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ α) ^ β) ^ α := by
      rw [hS_swap]
      conv_lhs => rw [Fin.sum_univ_two]
      conv_rhs => rw [Fin.sum_univ_two]
      have h1α : 1 / α = β := one_div_one_div β
      rw [← h1α]
      refine holder_two (hQ0 0) (hQ0 1) (by simpa [Fin.sum_univ_two] using hQ1) ?_ ?_ hα0 hα1
      · apply Finset.sum_nonneg; intro i _
        exact mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (Real.rpow_nonneg (hW0 i 0) _)
      · apply Finset.sum_nonneg; intro i _
        exact mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (Real.rpow_nonneg (hW0 i 1) _)
    have hlog_h := Real.log_le_log hS_avg_pos hholder
    have hsum_gal_pos : 0 < ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ α) ^ β := by
      by_contra hle; push_neg at hle
      have hnn : 0 ≤ ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ α) ^ β :=
        Finset.sum_nonneg fun y _ => Real.rpow_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg (by unfold inputProb; split_ifs <;> linarith)
            (Real.rpow_nonneg (hW0 i y) _)) _
      have hz : ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ α) ^ β = 0 := le_antisymm hle hnn
      rw [hz, Real.zero_rpow hα0.ne'] at hholder
      linarith
    rw [Real.log_rpow hsum_gal_pos] at hlog_h
    have hE0_eq : -β * (α * Real.log (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ α) ^ β)) =
        E0 w ρ W := by
      unfold E0
      have hβα : β * α = 1 := mul_one_div_cancel (by linarith)
      dsimp only [β, α] at hβα ⊢
      calc -(1 + ρ) * (1 / (1 + ρ) * Real.log (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ (1 / (1 + ρ))) ^ (1 + ρ)))
          = -((1 + ρ) * (1 / (1 + ρ))) * Real.log (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ (1 / (1 + ρ))) ^ (1 + ρ)) := by ring
        _ = -Real.log (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ (1 / (1 + ρ))) ^ (1 + ρ)) := by rw [hβα]; ring
    nlinarith

/-- Generic upper bound `G(w, ρ; W) ≤ E_0(w', ρ; W)` whenever `w'` satisfies the Gallager
    stationarity condition `∑_y W_i(y)^α c_y^{β - 1} = L` for both `i = 0, 1`. -/
lemma G_le_E0_of_stationary {w w' ρ : ℝ} {W : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hw'0 : 0 ≤ w') (hw'1 : w' ≤ 1) (hρ : 0 < ρ)
    (hW0 : ∀ i y, 0 ≤ W i y) (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1)
    (hstat : ∀ i : Fin 2,
      let β := 1 + ρ
      let α := 1 / β
      let c : Fin 2 → ℝ := fun y => ∑ j : Fin 2, inputProb w' j * (W j y) ^ α
      ∑ y : Fin 2, (W i y) ^ α * (c y) ^ (β - 1) = ∑ y : Fin 2, (c y) ^ β)
    (hc_pos : ∀ y : Fin 2, 0 < ∑ j : Fin 2, inputProb w' j * (W j y) ^ (1 / (1 + ρ))) :
    G_func w ρ W ≤ E0 w' ρ W := by
  set β := 1 + ρ
  set α := 1 / β
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  have hα0 : 0 < α := by dsimp only [α]; positivity
  set c : Fin 2 → ℝ := fun y => ∑ j : Fin 2, inputProb w' j * (W j y) ^ α
  set L := ∑ y : Fin 2, (c y) ^ β
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [Fin.sum_univ_two]
    exact add_pos (Real.rpow_pos_of_pos (hc_pos 0) β) (Real.rpow_pos_of_pos (hc_pos 1) β)
  let Q : Fin 2 → ℝ := fun y => (c y) ^ β / L
  have hQ_pos : ∀ y : Fin 2, 0 < Q y := fun y => div_pos (Real.rpow_pos_of_pos (hc_pos y) β) hL_pos
  have hQ1 : ∑ y : Fin 2, Q y = 1 := by
    dsimp only [Q]; rw [← Finset.sum_div]; exact div_self hL_pos.ne'
  -- For each i, Z_i = ∑_y W_i(y)^α Q(y)^(1 - α) = L^α
  have hZi : ∀ i : Fin 2, ∑ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α) = L ^ α := by
    intro i
    have hterm : ∀ y : Fin 2, (W i y) ^ α * (Q y) ^ (1 - α) =
        L ^ (-(1 - α)) * ((W i y) ^ α * (c y) ^ (β - 1)) := by
      intro y
      dsimp only [Q]
      rw [Real.div_rpow (Real.rpow_pos_of_pos (hc_pos y) β).le hL_pos.le,
        ← Real.rpow_mul (hc_pos y).le, Real.rpow_neg hL_pos.le]
      have hβ1α : β * (1 - α) = β - 1 := by
        dsimp only [α]; field_simp [show β ≠ 0 by linarith]
      rw [hβ1α]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hstat i]
    conv_rhs => rw [show α = -(1 - α) + 1 by ring]
    rw [Real.rpow_add hL_pos, Real.rpow_one]
  -- Define V_i(y) = W_i(y)^α Q(y)^(1 - α) / L^α
  let V : Fin 2 → Fin 2 → ℝ := fun i y => (W i y) ^ α * (Q y) ^ (1 - α) / L ^ α
  have hV_supp : SupportedOn V W := by
    refine ⟨fun i y => div_nonneg (mul_nonneg (Real.rpow_nonneg (hW0 i y) _)
        (Real.rpow_nonneg (hQ_pos y).le _)) (Real.rpow_pos_of_pos hL_pos α).le,
      fun i => by dsimp only [V]; rw [← Finset.sum_div, hZi i, div_self (Real.rpow_pos_of_pos hL_pos α).ne'],
      fun i y hW => by dsimp only [V]; rw [hW, Real.zero_rpow hα0.ne', zero_mul, zero_div]⟩
  have hG_le : G_func w ρ W ≤ D_P w V W + ρ * I_P w V := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨V', hV', rfl⟩
      have h1 := D_P_nonneg hw0 hw1 hW0 hW1 hV'
      have h2 := mul_nonneg hρ.le (I_P_nonneg hw0 hw1 hV'.1 hV'.2.1)
      linarith
    · exact ⟨V, hV_supp, rfl⟩
  -- I_P w V ≤ ∑_i P_i D(V_i ‖ Q), and D(V_i ‖ W_i) + ρ D(V_i ‖ Q) = -β log(L^α) = -log L
  have hI_le : I_P w V ≤ ∑ i : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) Q) := by
    have hex := sum_klDiv_eq_I_P_add_klDiv hw0 hw1 hV_supp.1 hV_supp.2.1 (fun y => (hQ_pos y).le)
      (fun i y _ hQ => absurd hQ (hQ_pos y).ne')
    have hkl_nn := klDiv_nonneg (outDist_nonneg hw0 hw1 hV_supp.1) (outDist_sum_one hV_supp.2.1)
      (fun y => (hQ_pos y).le) hQ1 (fun y hQ => absurd hQ (hQ_pos y).ne')
    linarith
  have hrow_eq : ∀ i : Fin 2, klDiv (V i) (W i) + ρ * klDiv (V i) Q = -Real.log L := by
    intro i
    unfold klDiv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ y : Fin 2,
        (if V i y = 0 then 0 else V i y * Real.log (V i y / W i y)) +
        ρ * (if V i y = 0 then 0 else V i y * Real.log (V i y / Q y)) =
        V i y * (-Real.log L) := by
      intro y
      by_cases hViy : V i y = 0
      · simp [hViy]
      · rw [if_neg hViy, if_neg hViy]
        have hWy_pos : 0 < W i y := lt_of_le_of_ne (hW0 i y) (fun h => hViy (hV_supp.2.2 i y h.symm))
        have hViy_pos : 0 < V i y := lt_of_le_of_ne (hV_supp.1 i y) (Ne.symm hViy)
        have hlogV : Real.log (V i y) = α * Real.log (W i y) + (1 - α) * Real.log (Q y) - α * Real.log L := by
          dsimp only [V]
          rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hWy_pos α)
              (Real.rpow_pos_of_pos (hQ_pos y) (1 - α))).ne' (Real.rpow_pos_of_pos hL_pos α).ne',
            Real.log_mul (Real.rpow_pos_of_pos hWy_pos α).ne' (Real.rpow_pos_of_pos (hQ_pos y) (1 - α)).ne',
            Real.log_rpow hWy_pos, Real.log_rpow (hQ_pos y), Real.log_rpow hL_pos]
        rw [Real.log_div hViy_pos.ne' hWy_pos.ne', Real.log_div hViy_pos.ne' (hQ_pos y).ne', hlogV]
        have hβα : β * α = 1 := mul_one_div_cancel (by linarith)
        have hβ1α : β * (1 - α) = ρ := by
          calc β * (1 - α) = β - β * α := by ring
            _ = β - 1 := by rw [hβα]
            _ = ρ := by dsimp only [β]; ring
        have h1ρ : 1 + ρ = β := rfl
        calc V i y * (α * Real.log (W i y) + (1 - α) * Real.log (Q y) - α * Real.log L - Real.log (W i y)) +
              ρ * (V i y * (α * Real.log (W i y) + (1 - α) * Real.log (Q y) - α * Real.log L - Real.log (Q y)))
            = V i y * ((β * α - 1) * Real.log (W i y) + (β * (1 - α) - ρ) * Real.log (Q y) -
                (β * α) * Real.log L) := by rw [← h1ρ]; ring
          _ = V i y * (-Real.log L) := by rw [hβα, hβ1α]; ring
    simp_rw [hterm, ← Finset.sum_mul, hV_supp.2.1 i, one_mul]
  have hsum_eq : D_P w V W + ρ * ∑ i : Fin 2, (if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) Q) =
      -Real.log L := by
    unfold D_P
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin 2,
        (if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) (W i)) +
        ρ * (if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) Q) =
        inputProb w i * (-Real.log L) := by
      intro i
      by_cases hi : inputProb w i = 0
      · simp [hi]
      · rw [if_neg hi, if_neg hi, ← hrow_eq i]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [Fin.sum_univ_two]; simp [inputProb]
  have hE0_eq : E0 w' ρ W = -Real.log L := rfl
  nlinarith

lemma G_zChannel_le_A_func {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 < ρ) :
    G_func w ρ (zChannel b) ≤ A_func b ρ := by
  rw [A_func_eq_A_closed hb0 hb1 hρ, ← E0_zChannel_at_w_Z hb0 hb1 hρ]
  obtain ⟨hwZ0, hwZ1⟩ := w_Z_bounds_unit hb0 hb1 hρ
  set s := b ^ (1 / (1 + ρ))
  obtain ⟨hs0, hbs, hs1⟩ := s_bounds hb0 hb1 hρ
  obtain ⟨hK0, hK1⟩ := K_Z_bounds hb0 hb1 hρ
  refine G_le_E0_of_stationary hw0 hw1 hwZ0.le hwZ1.le hρ
    (fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith)
    (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel])
    (fun i => ?_) (fun y => ?_)
  · dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hβ_pos : 0 < 1 + ρ := by linarith
    have hα_pos : 0 < 1 / (1 + ρ) := by positivity
    rw [Real.one_rpow, Real.zero_rpow hα_pos.ne', mul_zero, zero_add, mul_one,
      show (1 + ρ) - 1 = ρ by ring]
    have hden : 0 < 1 + (1 - s) * K_Z b ρ := by nlinarith
    have hc0 : 1 - w_Z b ρ + w_Z b ρ * s = (1 + (1 - s) * K_Z b ρ)⁻¹ := by
      dsimp only [s] at hden ⊢
      unfold w_Z
      field_simp [hden.ne']; ring
    have hK_pow : (1 - b) * (K_Z b ρ) ^ ρ = 1 - s := by
      change (1 - b) * (((1 - s) / (1 - b)) ^ (1 / ρ)) ^ ρ = 1 - s
      rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)), one_div_mul_cancel hρ.ne',
        Real.rpow_one]
      field_simp [show 1 - b ≠ 0 by linarith]
    have hc1_β : (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ (1 + ρ) =
        (1 - s) * K_Z b ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) := by
      rw [Real.mul_rpow hwZ0.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      have hw_eq : w_Z b ρ = K_Z b ρ * (1 + (1 - s) * K_Z b ρ)⁻¹ := by
        change K_Z b ρ / (1 + (1 - s) * K_Z b ρ) = K_Z b ρ * (1 + (1 - s) * K_Z b ρ)⁻¹; ring
      rw [hw_eq, Real.mul_rpow hK0.le (inv_nonneg.mpr hden.le), Real.rpow_add hK0, Real.rpow_one]
      calc K_Z b ρ * (K_Z b ρ) ^ ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) * (1 - b)
          = ((1 - b) * (K_Z b ρ) ^ ρ) * K_Z b ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) := by ring
        _ = (1 - s) * K_Z b ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) := by rw [hK_pow]
    have hL_eq : ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) +
        (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ (1 + ρ) = ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ := by
      rw [hc1_β]
      have hfac : ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) +
          (1 - s) * K_Z b ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) =
          (1 + (1 - s) * K_Z b ρ) * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ (1 + ρ) := by ring
      rw [hfac, Real.rpow_add (inv_pos.mpr hden), Real.rpow_one, ← mul_assoc,
        mul_inv_cancel₀ hden.ne', one_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.sum_univ_two]
      rw [Real.one_rpow, Real.zero_rpow hα_pos.ne', one_mul, zero_mul, add_zero, mul_one, mul_zero, zero_add]
      change (1 - w_Z b ρ + w_Z b ρ * s) ^ ρ = (1 - w_Z b ρ + w_Z b ρ * s) ^ (1 + ρ) +
        (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ (1 + ρ)
      rw [hc0, hL_eq]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two]
      rw [Real.one_rpow, Real.zero_rpow hα_pos.ne', mul_one, mul_zero, zero_add]
      change s * (1 - w_Z b ρ + w_Z b ρ * s) ^ ρ +
        (1 - b) ^ (1 / (1 + ρ)) * (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ ρ =
        (1 - w_Z b ρ + w_Z b ρ * s) ^ (1 + ρ) + (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ (1 + ρ)
      rw [hc0, hL_eq]
      have hterm2 : (1 - b) ^ (1 / (1 + ρ)) * (w_Z b ρ * (1 - b) ^ (1 / (1 + ρ))) ^ ρ =
          (1 - s) * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ := by
        rw [Real.mul_rpow hwZ0.le (Real.rpow_nonneg (by linarith) _)]
        have h1b_pow : (1 - b) ^ (1 / (1 + ρ)) * ((1 - b) ^ (1 / (1 + ρ))) ^ ρ = 1 - b := by
          rw [← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith : 0 < 1 - b)]
          have : 1 / (1 + ρ) + 1 / (1 + ρ) * ρ = 1 := by field_simp [hβ_pos.ne']
          rw [this, Real.rpow_one]
        have hw_eq : w_Z b ρ = K_Z b ρ * (1 + (1 - s) * K_Z b ρ)⁻¹ := by
          change K_Z b ρ / (1 + (1 - s) * K_Z b ρ) = K_Z b ρ * (1 + (1 - s) * K_Z b ρ)⁻¹; ring
        rw [hw_eq, Real.mul_rpow hK0.le (inv_nonneg.mpr hden.le)]
        calc (1 - b) ^ (1 / (1 + ρ)) * ((K_Z b ρ) ^ ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ * ((1 - b) ^ (1 / (1 + ρ))) ^ ρ)
            = ((1 - b) ^ (1 / (1 + ρ)) * ((1 - b) ^ (1 / (1 + ρ))) ^ ρ) * (K_Z b ρ) ^ ρ *
                ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ := by ring
          _ = (1 - b) * (K_Z b ρ) ^ ρ * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ := by rw [h1b_pow]
          _ = (1 - s) * ((1 + (1 - s) * K_Z b ρ)⁻¹) ^ ρ := by rw [hK_pow]
      rw [hterm2]; ring
  · fin_cases y
    · rw [Fin.sum_univ_two]; simp only [Fin.zero_eta, inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [Real.one_rpow, mul_one]; linarith [mul_pos hwZ0 hs0]
    · rw [Fin.sum_univ_two]; simp only [Fin.mk_one, inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [Real.zero_rpow (by positivity), mul_zero, zero_add]
      exact mul_pos hwZ0 (Real.rpow_pos_of_pos (by linarith) _)

lemma G_bsc_le_E0_half {p w ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 < ρ) :
    G_func w ρ (bscChannel p) ≤ E0 (1 / 2) ρ (bscChannel p) := by
  refine G_le_E0_of_stationary hw0 hw1 (by norm_num) (by norm_num) hρ
    (fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith)
    (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel])
    (fun i => ?_) (fun y => ?_)
  · dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    set c := (1 / 2 : ℝ) * (1 - p) ^ (1 / (1 + ρ)) + (1 / 2) * p ^ (1 / (1 + ρ))
    have hc_pos : 0 < c := by
      dsimp only [c]
      exact add_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp0 _))
    have hc_comm : (1 / 2 : ℝ) * p ^ (1 / (1 + ρ)) + (1 / 2) * (1 - p) ^ (1 / (1 + ρ)) = c := by
      dsimp only [c]; ring
    rw [hc_comm]
    have hpow : c ^ (1 + ρ) = c * c ^ ((1 + ρ) - 1) := by
      conv_lhs => rw [show 1 + ρ = 1 + ((1 + ρ) - 1) by ring]
      rw [Real.rpow_add hc_pos, Real.rpow_one]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Fin.sum_univ_two]
      rw [hc_comm, hpow]; dsimp only [c]; ring
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Fin.sum_univ_two]
      rw [hc_comm, hpow]; dsimp only [c]; ring
  · fin_cases y
    · rw [Fin.sum_univ_two]; simp only [Fin.zero_eta, inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      exact add_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp0 _))
    · rw [Fin.sum_univ_two]; simp only [Fin.mk_one, inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      exact add_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp0 _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))

/-! ### Compound `E_rc(R)` and High-Rate `S(R) = E_rc(R)` (Theorem 1 Dual Part) -/

theorem E_rc_eq_max_A {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    E_rc b p R = sSup {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = A_func b ρ - ρ * R} := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  have hB_valid : (∀ i y, 0 ≤ bscChannel p i y) ∧ (∀ i, ∑ y : Fin 2, bscChannel p i y = 1) ∧
      bscChannel p 0 0 ≠ 0 ∧ bscChannel p 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel],
     by simp [bscChannel]; linarith, by simp [bscChannel]; exact hp0.ne'⟩
  have hbdd_A : BddAbove {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = A_func b ρ - ρ * R} := by
    refine ⟨aParam b, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hA_le : A_func b ρ ≤ aParam b := by
      rcases eq_or_lt_of_le hρ.1 with rfl | hρpos
      · rw [A_func_zero hb0 hb1]
        have := (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).1
        linarith [tZ_pos hb0 hb1]
      · -- A(ρ) ≤ A(1) = a for 0 < ρ ≤ 1 since A'(1) = t_Z > 0 and A is concave
        have hconc := A_func_concaveOn_Ici hb0 hb1
        rcases eq_or_lt_of_le hρ.2 with rfl | hρlt
        · rw [A_func_one hb0 hb1]
        · -- By concavity at (ρ, 1), A(1) - A(ρ) ≥ A'(1) * (1 - ρ) > 0
          have hlim : Tendsto (fun r => (A_func b r - A_func b 1) / (r - 1)) (𝓝[<] 1) (𝓝 (tZ b)) := by
            have hd := A_func_hasDerivAt_one hb0 hb1
            rw [hasDerivAt_iff_tendsto_slope] at hd
            refine (hd.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_lt (Set.mem_Iio.mp hr)))).congr fun r => ?_
            simp [slope_def_field]
          have hsec : tZ b ≤ (A_func b 1 - A_func b ρ) / (1 - ρ) := by
            apply le_of_tendsto hlim
            filter_upwards [Ioo_mem_nhdsLT hρlt] with r hr
            have h1ρ : 0 < 1 - ρ := by linarith
            have hc := @hconc.2 ρ (Set.mem_Ici.mpr hρ.1) 1 (Set.mem_Ici.mpr zero_le_one)
              ((1 - r) / (1 - ρ)) ((r - ρ) / (1 - ρ))
              (div_nonneg (by linarith [hr.2]) h1ρ.le) (div_nonneg (by linarith [hr.1]) h1ρ.le)
              (by field_simp [h1ρ.ne']; ring)
            simp only [smul_eq_mul] at hc
            have hpt : (1 - r) / (1 - ρ) * ρ + (r - ρ) / (1 - ρ) * 1 = r := by
              field_simp [h1ρ.ne']; ring
            rw [hpt] at hc
            have hmul := mul_le_mul_of_nonneg_right hc h1ρ.le
            have hsimp : ((1 - r) / (1 - ρ) * A_func b ρ + (r - ρ) / (1 - ρ) * A_func b 1) * (1 - ρ) =
                (1 - r) * A_func b ρ + (r - ρ) * A_func b 1 := by field_simp [h1ρ.ne']
            rw [hsimp] at hmul
            rw [div_le_iff_of_neg (by linarith [hr.2]), div_mul_eq_mul_div, div_le_iff₀ h1ρ]
            nlinarith
          rw [A_func_one hb0 hb1, le_div_iff₀ (by linarith)] at hsec
          nlinarith [tZ_pos hb0 hb1]
    nlinarith [hρ.1]
  have hupper : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      min (E_r R w (zChannel b)) (E_r R w (bscChannel p)) ≤
        sSup {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = A_func b ρ - ρ * R} := by
    intro w hw
    refine le_trans (min_le_left _ _) ?_
    rw [E_r_eq_max_G hR0 hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]
    refine csSup_le ⟨G_func w 0 (zChannel b) - 0 * R, 0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    refine le_trans ?_ (le_csSup hbdd_A ⟨ρ, hρ, rfl⟩)
    rcases eq_or_lt_of_le hρ.1 with rfl | hρpos
    · rw [A_func_zero hb0 hb1, zero_mul, sub_zero, sub_zero]
      -- G(w, 0; Z_b) = min_V D_P(V‖Z_b) = 0 (at V = Z_b)
      apply csInf_le ⟨0, by rintro _ ⟨V', hV', rfl⟩; simp [D_P_nonneg hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hV']⟩
      refine ⟨zChannel b, ⟨hZ_valid.1, hZ_valid.2.1, fun _ _ h => h⟩, ?_⟩
      simp only [zero_mul, add_zero]; unfold D_P klDiv
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      split_ifs with hi
      · rfl
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · rfl
        · rw [div_self hy, Real.log_one, mul_zero]
    · linarith [G_zChannel_le_A_func hb0 hb1 hw.1 hw.2 hρpos]
  apply le_antisymm
  · unfold E_rc
    refine csSup_le ⟨min (E_r R 0 (zChannel b)) (E_r R 0 (bscChannel p)), 0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hupper w hw
  · refine csSup_le ⟨A_func b 0 - 0 * R, 0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hbdd_Erc : BddAbove {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
        val = min (E_r R w (zChannel b)) (E_r R w (bscChannel p))} :=
      ⟨sSup {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = A_func b ρ - ρ * R},
       by rintro _ ⟨w, hw, rfl⟩; exact hupper w hw⟩
    rcases eq_or_lt_of_le hρ.1 with rfl | hρpos
    · rw [A_func_zero hb0 hb1, zero_mul, sub_zero]
      refine le_trans ?_ (le_csSup hbdd_Erc ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
      exact le_min
        (by
          unfold E_r
          refine le_csInf ⟨D_P (1/2) constZeroChan (zChannel b) + max (I_P (1/2) constZeroChan - R) 0,
            constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2, rfl⟩ ?_
          rintro _ ⟨V, hV, rfl⟩
          have h1 := D_P_nonneg (w := 1 / 2) (by norm_num) (by norm_num) hZ_valid.1 hZ_valid.2.1 hV
          have h2 := le_max_right (I_P (1/2) V - R) 0
          linarith)
        (by
          unfold E_r
          refine le_csInf ⟨D_P (1/2) constZeroChan (bscChannel p) + max (I_P (1/2) constZeroChan - R) 0,
            constZeroChan, constZeroChan_supportedOn hB_valid.2.2.1 hB_valid.2.2.2, rfl⟩ ?_
          rintro _ ⟨V, hV, rfl⟩
          have h1 := D_P_nonneg (w := 1 / 2) (by norm_num) (by norm_num) hB_valid.1 hB_valid.2.1 hV
          have h2 := le_max_right (I_P (1/2) V - R) 0
          linarith)
    · -- Test w = w_Z b ρ ∈ [1/(2√2), 1/2]
      obtain ⟨hw_lo, hw_hi⟩ := w_Z_mem_interval hb0 hb1 hρpos hρ.2
      have hw_mem : w_Z b ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hw_lo, by linarith⟩
      refine le_trans ?_ (le_csSup hbdd_Erc ⟨w_Z b ρ, hw_mem, rfl⟩)
      have hZ_ge : A_func b ρ - ρ * R ≤ E_r R (w_Z b ρ) (zChannel b) := by
        rw [A_func_eq_A_closed hb0 hb1 hρpos, ← E0_zChannel_at_w_Z hb0 hb1 hρpos,
          E_r_eq_max_G hR0 hw_mem.1 hw_mem.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]
        refine le_trans (b := G_func (w_Z b ρ) ρ (zChannel b) - ρ * R)
          (by linarith [E0_le_G hw_mem.1 hw_mem.2 hρpos hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]) ?_
        apply le_csSup
        · exact ⟨E_r R (w_Z b ρ) (zChannel b), by
            rintro _ ⟨ρ', hρ', rfl⟩
            -- weak bound
            have : G_func (w_Z b ρ) ρ' (zChannel b) - ρ' * R ≤ E_r R (w_Z b ρ) (zChannel b) := by
              unfold E_r
              refine le_csInf ⟨D_P (w_Z b ρ) constZeroChan (zChannel b) + max (I_P (w_Z b ρ) constZeroChan - R) 0,
                constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2, rfl⟩ ?_
              rintro _ ⟨V, hV, rfl⟩
              have hG_le : G_func (w_Z b ρ) ρ' (zChannel b) ≤ D_P (w_Z b ρ) V (zChannel b) + ρ' * I_P (w_Z b ρ) V := by
                apply csInf_le
                · refine ⟨0, ?_⟩
                  rintro _ ⟨V', hV', rfl⟩
                  have h1 := D_P_nonneg hw_mem.1 hw_mem.2 hZ_valid.1 hZ_valid.2.1 hV'
                  have h2 := mul_nonneg hρ'.1 (I_P_nonneg hw_mem.1 hw_mem.2 hV'.1 hV'.2.1)
                  linarith
                · exact ⟨V, hV, rfl⟩
              have hmax : ρ' * (I_P (w_Z b ρ) V - R) ≤ max (I_P (w_Z b ρ) V - R) 0 := by
                rcases le_total (I_P (w_Z b ρ) V - R) 0 with h | h
                · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos hρ'.1 h
                · rw [max_eq_left h]; nlinarith [hρ'.2]
              linarith
            exact this⟩
        · exact ⟨ρ, hρ, rfl⟩
      have hB_ge : A_func b ρ - ρ * R ≤ E_r R (w_Z b ρ) (bscChannel p) := by
        have hcomp : A_func b ρ ≤ E0 (w_Z b ρ) ρ (bscChannel p) := by
          rw [A_func_eq_A_closed hb0 hb1 hρpos, ← E0_zChannel_at_w_Z hb0 hb1 hρpos]
          rcases eq_or_lt_of_le hρ.2 with rfl | hρlt
          · exact (E0_at_one_eq_and_lt hb0 hb1 hp0 hp_le hw_mem.1 hw_mem.2).2.1
          · exact (E0_bsc_gt_zChannel hb0 hb1 hp0 hp_le hw_lo hw_hi hρpos hρlt).le
        rw [E_r_eq_max_G hR0 hw_mem.1 hw_mem.2 hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2]
        refine le_trans (b := G_func (w_Z b ρ) ρ (bscChannel p) - ρ * R)
          (by linarith [E0_le_G hw_mem.1 hw_mem.2 hρpos hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2]) ?_
        apply le_csSup
        · refine ⟨E_r R (w_Z b ρ) (bscChannel p), ?_⟩
          rintro _ ⟨ρ', hρ', rfl⟩
          unfold E_r
          refine le_csInf ⟨D_P (w_Z b ρ) constZeroChan (bscChannel p) + max (I_P (w_Z b ρ) constZeroChan - R) 0,
            constZeroChan, constZeroChan_supportedOn hB_valid.2.2.1 hB_valid.2.2.2, rfl⟩ ?_
          rintro _ ⟨V, hV, rfl⟩
          have hG_le : G_func (w_Z b ρ) ρ' (bscChannel p) ≤ D_P (w_Z b ρ) V (bscChannel p) + ρ' * I_P (w_Z b ρ) V := by
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro _ ⟨V', hV', rfl⟩
              have h1 := D_P_nonneg hw_mem.1 hw_mem.2 hB_valid.1 hB_valid.2.1 hV'
              have h2 := mul_nonneg hρ'.1 (I_P_nonneg hw_mem.1 hw_mem.2 hV'.1 hV'.2.1)
              linarith
            · exact ⟨V, hV, rfl⟩
          have hmax : ρ' * (I_P (w_Z b ρ) V - R) ≤ max (I_P (w_Z b ρ) V - R) 0 := by
            rcases le_total (I_P (w_Z b ρ) V - R) 0 with h | h
            · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos hρ'.1 h
            · rw [max_eq_left h]; nlinarith [hρ'.2]
          linarith
        · exact ⟨ρ, hρ, rfl⟩
      exact le_min hZ_ge hB_ge

lemma S_bound_le_E_rc_of_ge_tZ {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR : tZ b ≤ R) :
    S_bound b p R ≤ E_rc b p R := by
  have hR0 : 0 < R := lt_of_lt_of_le (tZ_pos hb0 hb1) hR
  rw [E_rc_eq_max_A hb0 hb1 hp0 hp_le hR0]
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  have hconc := A_func_concaveOn_Ici hb0 hb1
  -- For ρ > 1, concavity and A'(1) = t_Z ≤ R give A(ρ) - ρ R ≤ A(1) - R
  have hA_ge1 : ∀ ρ ≥ (1 : ℝ), A_func b ρ - ρ * R ≤ A_func b 1 - 1 * R := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ with rfl | hρgt
    · exact le_refl _
    · have hlim : Tendsto (fun r => (A_func b r - A_func b 1) / (r - 1)) (𝓝[>] 1) (𝓝 (tZ b)) := by
        have hd := A_func_hasDerivAt_one hb0 hb1
        rw [hasDerivAt_iff_tendsto_slope] at hd
        refine (hd.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_gt (Set.mem_Ioi.mp hr)))).congr fun r => ?_
        simp [slope_def_field]
      have hsec : (A_func b ρ - A_func b 1) / (ρ - 1) ≤ tZ b := by
        apply ge_of_tendsto hlim
        filter_upwards [Ioo_mem_nhdsGT hρgt] with r hr
        have hρ1 : 0 < ρ - 1 := by linarith
        have hc := @hconc.2 1 (Set.mem_Ici.mpr zero_le_one) ρ (Set.mem_Ici.mpr (by linarith))
          ((ρ - r) / (ρ - 1)) ((r - 1) / (ρ - 1))
          (div_nonneg (by linarith [hr.2]) hρ1.le) (div_nonneg (by linarith [hr.1]) hρ1.le)
          (by field_simp [hρ1.ne']; ring)
        simp only [smul_eq_mul] at hc
        have hpt : (ρ - r) / (ρ - 1) * 1 + (r - 1) / (ρ - 1) * ρ = r := by
          field_simp [hρ1.ne']; ring
        rw [hpt] at hc
        have hmul := mul_le_mul_of_nonneg_right hc hρ1.le
        have hsimp : ((ρ - r) / (ρ - 1) * A_func b 1 + (r - 1) / (ρ - 1) * A_func b ρ) * (ρ - 1) =
            (ρ - r) * A_func b 1 + (r - 1) * A_func b ρ := by field_simp [hρ1.ne']
        rw [hsimp] at hmul
        rw [div_le_div_iff₀ hρ1 (by linarith [hr.1])]
        nlinarith
      rw [div_le_iff₀ (by linarith)] at hsec
      nlinarith
  have hbdd_A : BddAbove {val : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, val = A_func b ρ - ρ * R} := by
    refine ⟨aParam b, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    -- A(ρ) ≤ A(1) + t_Z (ρ - 1) ≤ A(1) = a
    have hA_le : A_func b ρ ≤ aParam b := by
      rcases eq_or_lt_of_le hρ.2 with rfl | hρlt
      · rw [A_func_one hb0 hb1]
      · have hlim : Tendsto (fun r => (A_func b r - A_func b 1) / (r - 1)) (𝓝[<] 1) (𝓝 (tZ b)) := by
          have hd := A_func_hasDerivAt_one hb0 hb1
          rw [hasDerivAt_iff_tendsto_slope] at hd
          refine (hd.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_lt (Set.mem_Iio.mp hr)))).congr fun r => ?_
          simp [slope_def_field]
        have hsec : tZ b ≤ (A_func b 1 - A_func b ρ) / (1 - ρ) := by
          apply le_of_tendsto hlim
          filter_upwards [Ioo_mem_nhdsLT hρlt] with r hr
          have h1ρ : 0 < 1 - ρ := by linarith
          have hc := @hconc.2 ρ (Set.mem_Ici.mpr hρ.1) 1 (Set.mem_Ici.mpr zero_le_one)
            ((1 - r) / (1 - ρ)) ((r - ρ) / (1 - ρ))
            (div_nonneg (by linarith [hr.2]) h1ρ.le) (div_nonneg (by linarith [hr.1]) h1ρ.le)
            (by field_simp [h1ρ.ne']; ring)
          simp only [smul_eq_mul] at hc
          have hpt : (1 - r) / (1 - ρ) * ρ + (r - ρ) / (1 - ρ) * 1 = r := by
            field_simp [h1ρ.ne']; ring
          rw [hpt] at hc
          have hmul := mul_le_mul_of_nonneg_right hc h1ρ.le
          have hsimp : ((1 - r) / (1 - ρ) * A_func b ρ + (r - ρ) / (1 - ρ) * A_func b 1) * (1 - ρ) =
              (1 - r) * A_func b ρ + (r - ρ) * A_func b 1 := by field_simp [h1ρ.ne']
          rw [hsimp] at hmul
          rw [div_le_iff_of_neg (by linarith [hr.2]), div_mul_eq_mul_div, div_le_iff₀ h1ρ]
          nlinarith
        rw [A_func_one hb0 hb1, le_div_iff₀ (by linarith)] at hsec
        nlinarith [tZ_pos hb0 hb1]
    nlinarith [hρ.1]
  unfold S_bound
  refine csSup_le ⟨min (E_sp R 0 (zChannel b)) (E_sp R 0 (bscChannel p)), 0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  refine le_trans (min_le_left _ _) ?_
  rw [E_sp_eq_sup_G hR0 hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]
  refine csSup_le ⟨G_func w 0 (zChannel b) - 0 * R, 0, le_refl _, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  rcases eq_or_lt_of_le hρ with rfl | hρpos
  · have hG0 : G_func w 0 (zChannel b) ≤ 0 := by
      apply csInf_le ⟨0, by rintro _ ⟨V', hV', rfl⟩; simp [D_P_nonneg hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hV']⟩
      refine ⟨zChannel b, ⟨hZ_valid.1, hZ_valid.2.1, fun _ _ h => h⟩, ?_⟩
      simp only [zero_mul, add_zero]; unfold D_P klDiv
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      split_ifs with hi
      · rfl
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · rfl
        · rw [div_self hy, Real.log_one, mul_zero]
    have h0 := le_csSup hbdd_A ⟨0, ⟨le_refl _, zero_le_one⟩, rfl⟩
    rw [A_func_zero hb0 hb1] at h0
    linarith
  · have hG_le := G_zChannel_le_A_func hb0 hb1 hw.1 hw.2 hρpos
    rcases le_total ρ 1 with hle1 | hge1
    · exact le_trans (by linarith) (le_csSup hbdd_A ⟨ρ, ⟨hρ, hle1⟩, rfl⟩)
    · exact le_trans (by linarith [hA_ge1 ρ hge1]) (le_csSup hbdd_A ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩)

/-! ### Matched BSC Sphere-Packing Curve and Contact Separation on `(r, t_Z)` -/

lemma E0_bsc_pStar_half_eq {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 ≤ ρ) :
    let u := Real.log ((1 + Real.sqrt (1 - b)) / zParam b)
    E0 (1 / 2) ρ (bscChannel (pStar b)) =
      dParam b - (1 + ρ) * Real.log (Real.cosh (u / (1 + ρ))) := by
  intro u
  set β := 1 + ρ
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hp0 : 0 < pStar b := pStar_pos hb0 hb1
  have hp1 : pStar b < 1 / 2 := pStar_lt_half hb1
  have hz0 : 0 < zParam b := zParam_pos hb0
  -- (1 - p_*)^{1/β} + p_*^{1/β} = (z/2)^{1/β} * 2 cosh(u/β)
  have hprod : (1 - pStar b) * pStar b = (zParam b / 2) ^ 2 := by
    have := four_mul_pStar_mul_one_sub hb1.le
    have := zParam_sq hb0.le
    nlinarith
  have hratio : (1 - pStar b) / pStar b = Real.exp (2 * u) := by
    dsimp only [u]
    rw [show (2 : ℝ) * Real.log ((1 + Real.sqrt (1 - b)) / zParam b) =
        (2 : ℕ) * Real.log ((1 + Real.sqrt (1 - b)) / zParam b) by norm_num,
      Real.exp_nat_mul, Real.exp_log (div_pos (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)]) hz0)]
    have h3 : 1 - Real.sqrt (1 - b) ≠ 0 := by
      have hp' := pStar_pos hb0 hb1; unfold pStar at hp'; linarith
    unfold pStar
    have h1 : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
    have h2 : (zParam b) ^ 2 = b := zParam_sq hb0.le
    field_simp [h3, hz0.ne']; nlinarith
  have h1mp : 1 - pStar b = (zParam b / 2) * Real.exp u := by
    have hsq : (1 - pStar b) ^ 2 = ((zParam b / 2) * Real.exp u) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * u = 2 * u by ring, ← hratio]
      field_simp [hp0.ne']; nlinarith [hprod]
    have hpos1 : 0 < 1 - pStar b := by linarith
    have hpos2 : 0 < (zParam b / 2) * Real.exp u := mul_pos (by positivity) (Real.exp_pos u)
    nlinarith
  have hp_eq : pStar b = (zParam b / 2) * Real.exp (-u) := by
    have h1 : (1 - pStar b) * pStar b = (zParam b / 2) * Real.exp u * pStar b := by rw [h1mp]
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : (zParam b / 2) * Real.exp u ≠ 0 := (mul_pos (by positivity) (Real.exp_pos u)).ne'
    have h3 : ((zParam b / 2) * Real.exp u) * pStar b =
        ((zParam b / 2) * Real.exp u) * ((zParam b / 2) * Real.exp (-u)) := by
      calc ((zParam b / 2) * Real.exp u) * pStar b = (zParam b / 2) ^ 2 := by linarith [h1, hprod]
        _ = (zParam b / 2) ^ 2 * (Real.exp u * Real.exp (-u)) := by rw [h2, mul_one]
        _ = ((zParam b / 2) * Real.exp u) * ((zParam b / 2) * Real.exp (-u)) := by ring
    exact mul_left_cancel₀ hpos h3
  unfold E0
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h1mp, hp_eq,
    Real.mul_rpow (by positivity) (Real.exp_pos u).le,
    Real.mul_rpow (by positivity) (Real.exp_pos (-u)).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have hcol : (1 / 2 : ℝ) * ((zParam b / 2) ^ (1 / β) * Real.exp (u * (1 / β))) +
      (1 / 2) * ((zParam b / 2) ^ (1 / β) * Real.exp (-u * (1 / β))) =
      (zParam b / 2) ^ (1 / β) * Real.cosh (u / β) := by
    rw [Real.cosh_eq, show u * (1 / β) = u / β by ring, show -u * (1 / β) = -(u / β) by ring]; ring
  have hcol2 : (1 / 2 : ℝ) * ((zParam b / 2) ^ (1 / β) * Real.exp (-u * (1 / β))) +
      (1 / 2) * ((zParam b / 2) ^ (1 / β) * Real.exp (u * (1 / β))) =
      (zParam b / 2) ^ (1 / β) * Real.cosh (u / β) := by linarith [hcol]
  rw [hcol, hcol2, Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.cosh_pos _).le,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hsum : zParam b / 2 * (Real.cosh (u / β)) ^ β + zParam b / 2 * (Real.cosh (u / β)) ^ β =
      zParam b * (Real.cosh (u / β)) ^ β := by ring
  rw [hsum, Real.log_mul hz0.ne' (Real.rpow_pos_of_pos (Real.cosh_pos _) β).ne',
    Real.log_rpow (Real.cosh_pos _)]
  unfold dParam; ring

lemma E0_bsc_pStar_half_deriv_and_conc {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun ρ => E0 (1 / 2) ρ (bscChannel (pStar b))) (tB b) 1 ∧
    StrictConcaveOn ℝ (Set.Ioi 0) (fun ρ => E0 (1 / 2) ρ (bscChannel (pStar b))) := by
  set u := Real.log ((1 + Real.sqrt (1 - b)) / zParam b)
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hz0]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)])
  let g : ℝ → ℝ := fun ρ => dParam b - (1 + ρ) * Real.log (Real.cosh (u / (1 + ρ)))
  let g' : ℝ → ℝ := fun ρ =>
    (u / (1 + ρ)) * Real.tanh (u / (1 + ρ)) - Real.log (Real.cosh (u / (1 + ρ)))
  have hg_d : ∀ ρ : ℝ, -1 < ρ → HasDerivAt g (g' ρ) ρ := by
    intro ρ hρ
    have hβ : 0 < 1 + ρ := by linarith
    have hd_arg : HasDerivAt (fun r => u / (1 + r)) (-u / (1 + ρ) ^ 2) ρ := by
      have := (hasDerivAt_const ρ u).fun_div ((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)) hβ.ne'
      convert this using 1; ring
    have hd_ch : HasDerivAt (fun r => Real.cosh (u / (1 + r)))
        (Real.sinh (u / (1 + ρ)) * (-u / (1 + ρ) ^ 2)) ρ :=
      hd_arg.cosh
    have hd_log := hd_ch.log (Real.cosh_pos _).ne'
    have hd_prod := ((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)).fun_mul hd_log
    convert (hasDerivAt_const ρ (dParam b)).fun_sub hd_prod using 1
    dsimp only [g']
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hβ.ne', (Real.cosh_pos (u / (1 + ρ))).ne']; ring
  have hg'_d : ∀ ρ : ℝ, -1 < ρ →
      HasDerivAt g' (-u ^ 2 / ((1 + ρ) ^ 3 * (Real.cosh (u / (1 + ρ))) ^ 2)) ρ := by
    intro ρ hρ
    have hβ : 0 < 1 + ρ := by linarith
    have hd_arg : HasDerivAt (fun r => u / (1 + r)) (-u / (1 + ρ) ^ 2) ρ := by
      have := (hasDerivAt_const ρ u).fun_div ((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)) hβ.ne'
      convert this using 1; ring
    have hd_th : HasDerivAt (fun r => Real.tanh (u / (1 + r)))
        (((Real.cosh (u / (1 + ρ))) ^ 2)⁻¹ * (-u / (1 + ρ) ^ 2)) ρ := by
      have hrew : (fun r => Real.tanh (u / (1 + r))) =
          fun r => Real.sinh (u / (1 + r)) / Real.cosh (u / (1 + r)) := by
        ext r; exact Real.tanh_eq_sinh_div_cosh _
      rw [hrew]
      convert hd_arg.sinh.fun_div hd_arg.cosh (Real.cosh_pos _).ne' using 1
      have hcs := Real.cosh_sq_sub_sinh_sq (u / (1 + ρ))
      field_simp [(Real.cosh_pos (u / (1 + ρ))).ne']
      linarith [hcs]
    have hd_ch : HasDerivAt (fun r => Real.cosh (u / (1 + r)))
        (Real.sinh (u / (1 + ρ)) * (-u / (1 + ρ) ^ 2)) ρ :=
      hd_arg.cosh
    have hd_log := hd_ch.log (Real.cosh_pos _).ne'
    convert (hd_arg.fun_mul hd_th).fun_sub hd_log using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hβ.ne', (Real.cosh_pos (u / (1 + ρ))).ne']; ring
  -- Evaluate g'(1) = tB b
  have hg'_one : g' 1 = tB b := by
    -- tanh(u/2) = √xParam b, and y tanh y - ln cosh y = ln 2 - h((1 - tanh y)/2)
    have hth : Real.tanh (u / 2) = Real.sqrt (xParam b) := by
      have hcosh_u : Real.cosh u = (zParam b)⁻¹ := by
        dsimp only [u]
        rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)]) hz0)]
        have hinv : ((1 + Real.sqrt (1 - b)) / zParam b)⁻¹ = (1 - Real.sqrt (1 - b)) / zParam b := by
          have hsq1 : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
          have hsq2 : (zParam b) ^ 2 = b := zParam_sq hb0.le
          field_simp [hz0.ne', (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)] : 1 + Real.sqrt (1 - b) ≠ 0)]
          nlinarith
        rw [hinv]; field_simp [hz0.ne']; ring
      have hsq : (Real.tanh (u / 2)) ^ 2 = xParam b := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have hch2 : Real.cosh u = (Real.cosh (u / 2)) ^ 2 + (Real.sinh (u / 2)) ^ 2 := by
          have h := Real.cosh_two_mul (u / 2)
          rw [show 2 * (u / 2) = u by ring] at h
          have hcs := Real.cosh_sq_sub_sinh_sq (u / 2)
          linarith
        have hcs := Real.cosh_sq_sub_sinh_sq (u / 2)
        have hsh_sq : 2 * (Real.sinh (u / 2)) ^ 2 = Real.cosh u - 1 := by linarith
        have hch_sq : 2 * (Real.cosh (u / 2)) ^ 2 = Real.cosh u + 1 := by linarith
        rw [div_pow, show (Real.sinh (u / 2)) ^ 2 / (Real.cosh (u / 2)) ^ 2 =
            (2 * (Real.sinh (u / 2)) ^ 2) / (2 * (Real.cosh (u / 2)) ^ 2) by ring,
          hsh_sq, hch_sq, hcosh_u]
        unfold xParam; field_simp [hz0.ne', (by linarith : 1 + zParam b ≠ 0)]
      have hth_pos : 0 ≤ Real.tanh (u / 2) := (tanh_bounds_pos (by positivity)).1.le
      rw [← hsq, Real.sqrt_sq hth_pos]
    -- General identity: for y > 0, y * tanh y - ln cosh y = ln 2 - h((1 - tanh y) / 2)
    have hid_ent : ∀ y : ℝ, 0 < y →
        y * Real.tanh y - Real.log (Real.cosh y) = Real.log 2 - h ((1 - Real.tanh y) / 2) := by
      intro y hy
      have ht := tanh_bounds_pos hy
      have h1 : (1 - Real.tanh y) / 2 = Real.exp (-y) / (2 * Real.cosh y) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        field_simp [(Real.cosh_pos y).ne']; ring
      have h2 : 1 - (1 - Real.tanh y) / 2 = Real.exp y / (2 * Real.cosh y) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        field_simp [(Real.cosh_pos y).ne']; ring
      rw [h_eq, h2, h1, Real.log_div (Real.exp_pos (-y)).ne' (mul_pos two_pos (Real.cosh_pos y)).ne',
        Real.log_div (Real.exp_pos y).ne' (mul_pos two_pos (Real.cosh_pos y)).ne',
        Real.log_exp, Real.log_exp, Real.log_mul two_ne_zero (Real.cosh_pos y).ne']
      rw [← h1, ← h2]
      ring
    dsimp only [g', tB]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hid_ent (u / 2) (by positivity), hth]
  constructor
  · have hcongr : (fun ρ => E0 (1 / 2) ρ (bscChannel (pStar b))) =ᶠ[𝓝 1] g := by
      filter_upwards [Ioi_mem_nhds one_pos] with ρ hρ
      exact E0_bsc_pStar_half_eq hb0 hb1 hρ.le
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    rw [← hg'_one]
    exact hg_d 1 (by norm_num)
  · have hg'_anti : StrictAntiOn g' (Set.Ioi 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · intro ρ hρ; exact (hg'_d ρ (by linarith [Set.mem_Ioi.mp hρ])).continuousAt.continuousWithinAt
      · intro ρ hρ; rw [interior_Ioi] at hρ
        rw [(hg'_d ρ (by linarith [Set.mem_Ioi.mp hρ])).deriv]
        have hβ : 0 < 1 + ρ := by linarith [Set.mem_Ioi.mp hρ]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hu_pos]) (by positivity)
    have hconc_g : StrictConcaveOn ℝ (Set.Ioi 0) g :=
      strictConcaveOn_of_deriv_strictAnti_aux (convex_Ioi 0)
        (fun ρ hρ => (hg_d ρ (by linarith [Set.mem_Ioi.mp hρ])).continuousAt.continuousWithinAt)
        (fun ρ hρ => by rw [interior_Ioi] at hρ; exact hg_d ρ (by linarith [Set.mem_Ioi.mp hρ]))
        (by rw [interior_Ioi]; exact hg'_anti)
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy hxy a b' ha hb' hab
    have hcomb : 0 < a * x + b' * y :=
      Set.mem_Ioi.mp (by simpa only [smul_eq_mul] using convex_Ioi 0 hx hy ha.le hb'.le hab)
    simp only [smul_eq_mul]
    rw [E0_bsc_pStar_half_eq hb0 hb1 hx.le, E0_bsc_pStar_half_eq hb0 hb1 hy.le,
      E0_bsc_pStar_half_eq hb0 hb1 hcomb.le]
    simpa only [smul_eq_mul] using hconc_g.2 hx hy hxy ha hb' hab

lemma S_bound_contact_on_linear_seg {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) (hR_lt : R < tZ b) :
    (p = pStar b → R = tB b → S_bound b p R = aParam b - tB b) ∧
    ((p < pStar b ∨ R ≠ tB b) → aParam b - R < S_bound b p R) := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  have hB_valid : (∀ i y, 0 ≤ bscChannel p i y) ∧ (∀ i, ∑ y : Fin 2, bscChannel p i y = 1) ∧
      bscChannel p 0 0 ≠ 0 ∧ bscChannel p 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel],
     by simp [bscChannel]; linarith, by simp [bscChannel]; exact hp0.ne'⟩
  have hS_bdd : BddAbove {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
      val = min (E_sp R w (zChannel b)) (E_sp R w (bscChannel p))} := by
    refine ⟨D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    refine le_trans (min_le_left _ _) ?_
    have hle : E_sp R w (zChannel b) ≤ D_P w constZeroChan (zChannel b) :=
      csInf_le ⟨0, by rintro _ ⟨V, hV, _, rfl⟩; exact D_P_nonneg hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hV⟩
        ⟨constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2,
         by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩
    have hD_le : D_P w constZeroChan (zChannel b) ≤
        D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b) := by
      unfold D_P; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero, sub_self]
      have h0nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 0) (hZ_valid.1 0) (hZ_valid.2.1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 0)
      have h1nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 1) (hZ_valid.1 1) (hZ_valid.2.1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 1)
      split_ifs <;> nlinarith [hw.1, hw.2]
    linarith
  have hEsp_ge_E0 : ∀ (W : Fin 2 → Fin 2 → ℝ) (w ρ : ℝ),
      (∀ i y, 0 ≤ W i y) → (∀ i, ∑ y : Fin 2, W i y = 1) → W 0 0 ≠ 0 → W 1 0 ≠ 0 →
      w ∈ Set.Icc (0 : ℝ) 1 → 0 < ρ →
      E0 w ρ W - ρ * R ≤ E_sp R w W := by
    intro W w ρ hW0 hW1 hW00 hW10 hw hρ
    rw [E_sp_eq_sup_G hR0 hw.1 hw.2 hW0 hW1 hW00 hW10]
    have hG := E0_le_G hw.1 hw.2 hρ hW0 hW1 hW00 hW10
    have hbdd_G : BddAbove {val : ℝ | ∃ ρ ≥ (0 : ℝ), val = G_func w ρ W - ρ * R} := by
      refine ⟨E_sp R w W, ?_⟩
      rintro _ ⟨ρ', hρ', rfl⟩
      unfold E_sp
      refine le_csInf ⟨D_P w constZeroChan W, constZeroChan, constZeroChan_supportedOn hW00 hW10,
        by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩ ?_
      rintro _ ⟨V, hV, hI, rfl⟩
      have hG_le : G_func w ρ' W ≤ D_P w V W + ρ' * I_P w V := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro _ ⟨V', hV', rfl⟩
          have h1 := D_P_nonneg hw.1 hw.2 hW0 hW1 hV'
          have h2 := mul_nonneg hρ' (I_P_nonneg hw.1 hw.2 hV'.1 hV'.2.1)
          linarith
        · exact ⟨V, hV, rfl⟩
      nlinarith
    exact le_trans (by linarith) (le_csSup hbdd_G ⟨ρ, hρ.le, rfl⟩)
  constructor
  · rintro rfl rfl
    apply le_antisymm
    · -- Upper bound: S(t_B) ≤ max_w E_sp(t_B, w, B_{p_*}) ≤ sup_{ρ≥0} (E_0(1/2, ρ; B_{p_*}) - ρ t_B) = a - t_B
      unfold S_bound
      refine csSup_le ⟨min (E_sp (tB b) 0 (zChannel b)) (E_sp (tB b) 0 (bscChannel (pStar b))),
        0, ⟨le_refl _, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      refine le_trans (min_le_right _ _) ?_
      rw [E_sp_eq_sup_G hR0 hw.1 hw.2 hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2]
      refine csSup_le ⟨G_func w 0 (bscChannel (pStar b)) - 0 * tB b, 0, le_refl _, rfl⟩ ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      rcases eq_or_lt_of_le hρ with rfl | hρpos
      · have hG0 : G_func w 0 (bscChannel (pStar b)) ≤ 0 := by
          apply csInf_le ⟨0, by rintro _ ⟨V', hV', rfl⟩; simp [D_P_nonneg hw.1 hw.2 hB_valid.1 hB_valid.2.1 hV']⟩
          refine ⟨bscChannel (pStar b), ⟨hB_valid.1, hB_valid.2.1, fun _ _ h => h⟩, ?_⟩
          simp only [zero_mul, add_zero]; unfold D_P klDiv
          refine (Finset.sum_eq_zero fun i _ => ?_).symm
          split_ifs with hi
          · rfl
          · rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun y _ => ?_
            split_ifs with hy
            · rfl
            · rw [div_self hy, Real.log_one, mul_zero]
        have ha_gt : tB b < aParam b := lt_trans hR_lt (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).1
        linarith
      · have hG_le := G_bsc_le_E0_half hp0 hp1 hw.1 hw.2 hρpos
        -- E_0(1/2, ρ; B_{p_*}) - ρ t_B ≤ E_0(1/2, 1; B_{p_*}) - t_B = a - t_B by concavity & deriv = t_B at 1
        obtain ⟨hd1, hconc⟩ := E0_bsc_pStar_half_deriv_and_conc hb0 hb1
        have hE1 : E0 (1 / 2) 1 (bscChannel (pStar b)) = aParam b := by
          rw [(E0_at_one_eq_and_lt hb0 hb1 hp0 (le_refl _) (by norm_num) (by norm_num)).1,
            ← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos,
            ← A_func_eq_A_closed hb0 hb1 one_pos, A_func_one hb0 hb1]
        have htan : E0 (1 / 2) ρ (bscChannel (pStar b)) ≤ aParam b + tB b * (ρ - 1) := by
          rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
          · have hlim : Tendsto (fun r => (E0 (1 / 2) r (bscChannel (pStar b)) - aParam b) / (r - 1))
                (𝓝[<] 1) (𝓝 (tB b)) := by
              rw [hasDerivAt_iff_tendsto_slope] at hd1
              refine (hd1.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_lt (Set.mem_Iio.mp hr)))).congr fun r => ?_
              simp only [slope_def_field, hE1]
            have hsec : tB b ≤ (aParam b - E0 (1 / 2) ρ (bscChannel (pStar b))) / (1 - ρ) := by
              apply le_of_tendsto hlim
              filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
              have h1ρ : 0 < 1 - ρ := by linarith
              have hc := @hconc.concaveOn.2 ρ (Set.mem_Ioi.mpr hρpos) 1 (Set.mem_Ioi.mpr one_pos)
                ((1 - r) / (1 - ρ)) ((r - ρ) / (1 - ρ))
                (div_nonneg (by linarith [hr.2]) h1ρ.le) (div_nonneg (by linarith [hr.1]) h1ρ.le)
                (by field_simp [h1ρ.ne']; ring)
              simp only [smul_eq_mul, hE1] at hc
              have hpt : (1 - r) / (1 - ρ) * ρ + (r - ρ) / (1 - ρ) * 1 = r := by field_simp [h1ρ.ne']; ring
              rw [hpt] at hc
              have hmul := mul_le_mul_of_nonneg_right hc h1ρ.le
              have hsimp : ((1 - r) / (1 - ρ) * E0 (1 / 2) ρ (bscChannel (pStar b)) +
                  (r - ρ) / (1 - ρ) * aParam b) * (1 - ρ) =
                  (1 - r) * E0 (1 / 2) ρ (bscChannel (pStar b)) + (r - ρ) * aParam b := by field_simp [h1ρ.ne']
              rw [hsimp] at hmul
              rw [div_le_iff_of_neg (by linarith [hr.2]), div_mul_eq_mul_div, div_le_iff₀ h1ρ]
              nlinarith
            rw [le_div_iff₀ (by linarith)] at hsec; linarith
          · rw [hE1]; ring_nf; exact le_refl _
          · have hlim : Tendsto (fun r => (E0 (1 / 2) r (bscChannel (pStar b)) - aParam b) / (r - 1))
                (𝓝[>] 1) (𝓝 (tB b)) := by
              rw [hasDerivAt_iff_tendsto_slope] at hd1
              refine (hd1.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_gt (Set.mem_Ioi.mp hr)))).congr fun r => ?_
              simp only [slope_def_field, hE1]
            have hsec : (E0 (1 / 2) ρ (bscChannel (pStar b)) - aParam b) / (ρ - 1) ≤ tB b := by
              apply ge_of_tendsto hlim
              filter_upwards [Ioo_mem_nhdsGT hgt] with r hr
              have hρ1 : 0 < ρ - 1 := by linarith
              have hc := @hconc.concaveOn.2 1 (Set.mem_Ioi.mpr one_pos) ρ (Set.mem_Ioi.mpr hρpos)
                ((ρ - r) / (ρ - 1)) ((r - 1) / (ρ - 1))
                (div_nonneg (by linarith [hr.2]) hρ1.le) (div_nonneg (by linarith [hr.1]) hρ1.le)
                (by field_simp [hρ1.ne']; ring)
              simp only [smul_eq_mul, hE1] at hc
              have hpt : (ρ - r) / (ρ - 1) * 1 + (r - 1) / (ρ - 1) * ρ = r := by field_simp [hρ1.ne']; ring
              rw [hpt] at hc
              have hmul := mul_le_mul_of_nonneg_right hc hρ1.le
              have hsimp : ((ρ - r) / (ρ - 1) * aParam b +
                  (r - 1) / (ρ - 1) * E0 (1 / 2) ρ (bscChannel (pStar b))) * (ρ - 1) =
                  (ρ - r) * aParam b + (r - 1) * E0 (1 / 2) ρ (bscChannel (pStar b)) := by field_simp [hρ1.ne']
              rw [hsimp] at hmul
              rw [div_le_div_iff₀ hρ1 (by linarith [hr.1])]
              nlinarith
            rw [div_le_iff₀ (by linarith)] at hsec; linarith
        linarith
    · -- Lower bound: test w = 1/2 and ρ = 1 on both states
      have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hZ1 : E0 (1 / 2) 1 (zChannel b) = aParam b := by
        rw [← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos,
          ← A_func_eq_A_closed hb0 hb1 one_pos, A_func_one hb0 hb1]
      have hB1 : E0 (1 / 2) 1 (bscChannel (pStar b)) = aParam b := by
        rw [(E0_at_one_eq_and_lt hb0 hb1 hp0 (le_refl _) (by norm_num) (by norm_num)).1, hZ1]
      refine le_trans ?_ (le_csSup hS_bdd ⟨1 / 2, h12, rfl⟩)
      refine le_min ?_ ?_
      · have := hEsp_ge_E0 (zChannel b) (1 / 2) 1 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2 h12 one_pos
        linarith [hZ1]
      · have := hEsp_ge_E0 (bscChannel (pStar b)) (1 / 2) 1 hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2 h12 one_pos
        linarith [hB1]
  · -- Strict inequality a - R < S(R) when p < p_* or R ≠ t_B: test w = 1/2!
    intro hcond
    have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    -- Z-channel beats a - R at some ρ₁ > 1 because ∂_ρ E_0(1/2, 1; Z_b) = t_Z > R
    have hZ_beats : aParam b - R < E_sp R (1 / 2) (zChannel b) := by
      -- Since E0(1/2, ρ; Z_b) ≤ A(ρ) with equality at ρ = 1, actually compute ∂_ρ E_0(1/2, 1; Z_b) = t_Z!
      -- Easier: E_0(1/2, ρ; Z_b) at ρ = 1 is aParam b and its derivative at 1 is tZ b!
      have hE0_half_d : HasDerivAt (fun ρ => E0 (1 / 2) ρ (zChannel b)) (tZ b) 1 := by
        -- For ρ > 0, E0(1/2, ρ; Z_b) = -log(((1 + b^{1/(1+ρ)})/2)^{1+ρ} + (1 - b)/2^{1+ρ})
        -- Since E0(1/2, ρ; Z_b) ≤ A(ρ) for all ρ > 0 and equals A(1) at ρ = 1, and both are differentiable at 1,
        -- their derivatives at 1 MUST be equal (by Fermat's theorem on the local max at 1 of E0(1/2, ·) - A(·))!
        have hdiff_at1 : DifferentiableAt ℝ (fun ρ => E0 (1 / 2) ρ (zChannel b)) 1 := by
          have hcongr : (fun ρ => E0 (1 / 2) ρ (zChannel b)) =ᶠ[𝓝 1]
              fun ρ => -Real.log ((1 - (1 - b ^ (1 / (1 + ρ))) * (1 / 2)) ^ (1 + ρ) + (1 - b) * (1 / 2) ^ (1 + ρ)) := by
            filter_upwards [Ioi_mem_nhds one_pos] with ρ hρ
            exact E0_zChannel_eq hb0 hb1 (by norm_num) (by norm_num) hρ.le
          refine DifferentiableAt.congr_of_eventuallyEq ?_ hcongr
          have hs_d : DifferentiableAt ℝ (fun ρ : ℝ => b ^ (1 / (1 + ρ))) 1 :=
            DifferentiableAt.rpow (differentiableAt_const b)
              ((differentiableAt_const (1 : ℝ)).div
                ((differentiableAt_const (1 : ℝ)).add differentiableAt_id) (by norm_num)) hb0.ne'
          have hbase_pos : 0 < 1 - (1 - b ^ (1 / (1 + (1 : ℝ)))) * (1 / 2) := by
            have := (s_bounds hb0 hb1 one_pos).1; linarith
          have hterm1 : DifferentiableAt ℝ (fun ρ : ℝ => (1 - (1 - b ^ (1 / (1 + ρ))) * (1 / 2)) ^ (1 + ρ)) 1 :=
            DifferentiableAt.rpow
              ((differentiableAt_const (1 : ℝ)).sub (((differentiableAt_const (1 : ℝ)).sub hs_d).mul_const (1 / 2)))
              ((differentiableAt_const (1 : ℝ)).add differentiableAt_id) hbase_pos.ne'
          have hterm2 : DifferentiableAt ℝ (fun ρ : ℝ => (1 - b) * (1 / 2) ^ (1 + ρ)) 1 :=
            (DifferentiableAt.rpow (differentiableAt_const (1 / 2 : ℝ))
              ((differentiableAt_const (1 : ℝ)).add differentiableAt_id) (by norm_num)).const_mul (1 - b)
          have hsum_pos : 0 < (1 - (1 - b ^ (1 / (1 + (1 : ℝ)))) * (1 / 2)) ^ (1 + (1 : ℝ)) +
              (1 - b) * (1 / 2) ^ (1 + (1 : ℝ)) := by
            have h1 := Real.rpow_pos_of_pos hbase_pos (1 + (1 : ℝ))
            have h2 : 0 < (1 - b) * (1 / 2) ^ (1 + (1 : ℝ)) := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
            linarith
          exact ((hterm1.add hterm2).log hsum_pos.ne').neg
        have hloc : IsLocalMax (fun ρ => E0 (1 / 2) ρ (zChannel b) - A_func b ρ) 1 := by
          refine Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun ρ hρ => ?_
          have h1 : E0 (1 / 2) ρ (zChannel b) ≤ A_func b ρ := by
            rw [A_func_eq_A_closed hb0 hb1 hρ]
            exact E0_zChannel_le_A_closed hb0 hb1 (by norm_num) (by norm_num) hρ
          have h2 : E0 (1 / 2) 1 (zChannel b) = A_func b 1 := by
            rw [← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos, ← A_func_eq_A_closed hb0 hb1 one_pos]
          linarith
        have hderiv0 := hloc.hasDerivAt_eq_zero (hdiff_at1.hasDerivAt.fun_sub (A_func_hasDerivAt_one hb0 hb1))
        have heq : deriv (fun ρ => E0 (1 / 2) ρ (zChannel b)) 1 = tZ b := by linarith
        rw [← heq]; exact hdiff_at1.hasDerivAt
      -- Since derivative of (E0(1/2, ρ; Z_b) - ρ R) at ρ = 1 is t_Z - R > 0, there exists ρ₁ > 1 beating a - R
      have hd_sub : HasDerivAt (fun ρ => E0 (1 / 2) ρ (zChannel b) - ρ * R) (tZ b - R) 1 := by
        convert hE0_half_d.fun_sub ((hasDerivAt_id' 1).mul_const R) using 1; ring
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_sub).mono_left
        (nhdsWithin_mono 1 (fun r hr => ne_of_gt (Set.mem_Ioi.mp hr)))
      have hev := (hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hR_lt))).and (self_mem_nhdsWithin)
      obtain ⟨ρ₁, hslope, hρ₁_gt⟩ := hev.exists
      have hρ₁_pos : 0 < ρ₁ := lt_trans one_pos hρ₁_gt
      simp only [slope_def_field, Set.mem_Ioi] at hslope
      have hE1 : E0 (1 / 2) 1 (zChannel b) = aParam b := by
        rw [← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos,
          ← A_func_eq_A_closed hb0 hb1 one_pos, A_func_one hb0 hb1]
      rw [hE1, one_mul, div_pos_iff_of_pos_right (sub_pos.mpr hρ₁_gt)] at hslope
      have hEsp := hEsp_ge_E0 (zChannel b) (1 / 2) ρ₁ hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2 h12 hρ₁_pos
      linarith
    -- BSC beats a - R at w = 1/2 (either at ρ = 1 if p < p_*, or at a nearby ρ₂ if R ≠ t_B)
    have hB_beats : aParam b - R < E_sp R (1 / 2) (bscChannel p) := by
      rcases hcond with hp_lt | hR_ne
      · have hE1 := (E0_at_one_eq_and_lt (w := 1 / 2) hb0 hb1 hp0 hp_le (by norm_num) (by norm_num)).2.2 hp_lt (by norm_num) (by norm_num)
        have hZ1 : E0 (1 / 2) 1 (zChannel b) = aParam b := by
          rw [← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos,
            ← A_func_eq_A_closed hb0 hb1 one_pos, A_func_one hb0 hb1]
        have hEsp := hEsp_ge_E0 (bscChannel p) (1 / 2) 1 hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2 h12 one_pos
        linarith
      · obtain ⟨hd1, _⟩ := E0_bsc_pStar_half_deriv_and_conc hb0 hb1
        have hE1 : E0 (1 / 2) 1 (bscChannel (pStar b)) = aParam b := by
          rw [(E0_at_one_eq_and_lt (w := 1 / 2) hb0 hb1 (pStar_pos hb0 hb1) (le_refl _) (by norm_num) (by norm_num)).1,
            ← w_Z_one hb0 hb1, E0_zChannel_at_w_Z hb0 hb1 one_pos,
            ← A_func_eq_A_closed hb0 hb1 one_pos, A_func_one hb0 hb1]
        have hd_sub : HasDerivAt (fun ρ => E0 (1 / 2) ρ (bscChannel (pStar b)) - ρ * R) (tB b - R) 1 := by
          convert hd1.fun_sub ((hasDerivAt_id' 1).mul_const R) using 1; ring
        rcases lt_or_gt_of_ne hR_ne with hlt | hgt
        · -- R < t_B: pick ρ₂ > 1
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_sub).mono_left
            (nhdsWithin_mono 1 (fun r hr => ne_of_gt (Set.mem_Ioi.mp hr)))
          have hev := (hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).and (self_mem_nhdsWithin)
          obtain ⟨ρ₂, hslope, hρ₂_gt⟩ := hev.exists
          have hρ₂_pos : 0 < ρ₂ := lt_trans one_pos hρ₂_gt
          simp only [slope_def_field] at hslope
          rw [hE1, one_mul, div_pos_iff_of_pos_right (sub_pos.mpr hρ₂_gt)] at hslope
          have hanti := E0_bsc_antitone_in_p (w := 1 / 2) (by norm_num) (by norm_num) hρ₂_pos.le hp0.le hp_le (pStar_lt_half hb1).le
          have hEsp := hEsp_ge_E0 (bscChannel p) (1 / 2) ρ₂ hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2 h12 hρ₂_pos
          linarith
        · -- R > t_B: pick ρ₂ ∈ (0, 1)
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_sub).mono_left
            (nhdsWithin_mono 1 (fun r hr => ne_of_lt (Set.mem_Iio.mp hr)))
          have hev := (hlim.eventually (Iio_mem_nhds (sub_neg.mpr hgt))).and (Ioo_mem_nhdsLT one_pos)
          obtain ⟨ρ₂, hslope, hρ₂_mem⟩ := hev.exists
          simp only [slope_def_field] at hslope
          rw [hE1, one_mul, div_lt_iff_of_neg (sub_neg.mpr hρ₂_mem.2), zero_mul] at hslope
          have hanti := E0_bsc_antitone_in_p (w := 1 / 2) (by norm_num) (by norm_num) hρ₂_mem.1.le hp0.le hp_le (pStar_lt_half hb1).le
          have hEsp := hEsp_ge_E0 (bscChannel p) (1 / 2) ρ₂ hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2 h12 hρ₂_mem.1
          linarith
    exact lt_of_lt_of_le (lt_min hZ_beats hB_beats) (le_csSup hS_bdd ⟨1 / 2, h12, rfl⟩)

/-! ### Order-Two Uniform-Input Bound on `(0, r]` (Section V) -/

lemma S_bound_order_two_low_rate {b p R : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    0.62 * dParam b - 2 * R < S_bound b p R := by
  have hb_pos : 0 < b := by linarith
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  have hd_pos : 0 < dParam b := dParam_pos hb_pos hb1
  have hd_lt : dParam b < 0.252 := by
    have hd := (dParam_bounds hb0 hb1).2
    have hx8 := xParam_le_one_eighth hb0 hb1
    nlinarith
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- 1. Z-channel at w = 1/2, ρ = 2: E0(1/2, 2; Z_b) > 0.62 * d
  have hZ2 : 0.62 * dParam b < E0 (1 / 2) 2 (zChannel b) := by
    rw [E0_zChannel_eq hb_pos hb1 (by norm_num) (by norm_num) (by norm_num)]
    set e1 := Real.exp (-2 * dParam b / 3)
    have hb_eq : b = Real.exp (-2 * dParam b) := by
      rw [show -2 * dParam b = -TParam b by unfold TParam; ring, TParam_eq_neg_log hb_pos,
        neg_neg, Real.exp_log hb_pos]
    have hs_eq : b ^ (1 / (1 + (2 : ℝ))) = e1 := by
      rw [hb_eq, ← Real.exp_mul]; dsimp only [e1]; congr 1; ring
    have he1_sq : e1 ^ 2 = Real.exp (-4 * dParam b / 3) := by
      dsimp only [e1]; rw [sq, ← Real.exp_add]; congr 1; ring
    have he1_cb : e1 ^ 3 = b := by
      dsimp only [e1]; rw [← Real.exp_nat_mul]; conv_rhs => rw [hb_eq]
      congr 1; push_cast; ring
    have hsum_eq : (1 - (1 - b ^ (1 / (1 + (2 : ℝ)))) * (1 / 2)) ^ (1 + (2 : ℝ)) +
        (1 - b) * (1 / 2) ^ (1 + (2 : ℝ)) = (2 + 3 * e1 + 3 * e1 ^ 2) / 8 := by
      rw [hs_eq, show (1 + (2 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      have h1 : (1 - (1 - e1) * (1 / 2)) ^ 3 + (1 - b) * (1 / 2) ^ 3 =
          (2 + 3 * e1 + 3 * e1 ^ 2 + (e1 ^ 3 - b)) / 8 := by ring
      rw [h1, he1_cb, sub_self, add_zero]
    rw [hsum_eq]
    -- Elementary bound e^{-v} ≤ 1 - v + v^2 / 2 for v ≥ 0
    have hexp_quad : ∀ v : ℝ, 0 ≤ v → Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
      intro v hv
      let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
      have hg_d : ∀ t : ℝ, HasDerivAt g (t - 1 + Real.exp (-t)) t := by
        intro t
        have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add ((hasDerivAt_pow 2 t).div_const 2)
          convert this using 1; ring
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
          have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
          convert hneg.exp using 1; ring
        convert h1.fun_sub h2 using 1; ring
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _; exact (hg_d t).continuousAt.continuousWithinAt
        · intro t _; exact (hg_d t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hg_d t).deriv]; linarith [Real.add_one_le_exp (-t)]
      have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hv) hv
      simp only [g, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero,
        Real.exp_zero, sub_self] at h0
      linarith
    have hb1' := hexp_quad (2 * dParam b / 3) (by positivity)
    have hb2' := hexp_quad (4 * dParam b / 3) (by positivity)
    have hsum_le : (2 + 3 * e1 + 3 * e1 ^ 2) / 8 ≤ 1 - 3 * dParam b / 4 + 5 * (dParam b) ^ 2 / 12 := by
      have : e1 = Real.exp (-(2 * dParam b / 3)) := by dsimp only [e1]; congr 1; ring
      have : e1 ^ 2 = Real.exp (-(4 * dParam b / 3)) := by rw [he1_sq]; congr 1; ring
      nlinarith
    have hpos_sum : 0 < (2 + 3 * e1 + 3 * e1 ^ 2) / 8 := by positivity
    have hlog_le : Real.log ((2 + 3 * e1 + 3 * e1 ^ 2) / 8) ≤
        -3 * dParam b / 4 + 5 * (dParam b) ^ 2 / 12 := by
      exact le_trans (Real.log_le_sub_one_of_pos hpos_sum) (by linarith)
    nlinarith
  -- 2. Matched BSC at w = 1/2, ρ = 2: E0(1/2, 2; B_{p_*}) > 0.62 * d
  have hB2 : 0.62 * dParam b < E0 (1 / 2) 2 (bscChannel p) := by
    have hanti := E0_bsc_antitone_in_p (w := 1 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)
      hp0.le hp_le (pStar_lt_half hb1).le
    refine lt_of_lt_of_le ?_ hanti
    rw [E0_bsc_pStar_half_eq hb_pos hb1 (by norm_num)]
    set u := Real.log ((1 + Real.sqrt (1 - b)) / zParam b)
    have hz0 : 0 < zParam b := zParam_pos hb_pos
    have hz1 : zParam b < 1 := zParam_lt_one hb1
    have hz79 : 7 / 9 ≤ zParam b := (b_ge_49_81_iff_z_ge_7_9 hb_pos.le).mp hb0
    have hcosh_u : Real.cosh u = (zParam b)⁻¹ := by
      dsimp only [u]
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)]) hz0)]
      have hinv : ((1 + Real.sqrt (1 - b)) / zParam b)⁻¹ = (1 - Real.sqrt (1 - b)) / zParam b := by
        have hsq1 : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
        have hsq2 : (zParam b) ^ 2 = b := zParam_sq hb_pos.le
        field_simp [hz0.ne', (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)] : 1 + Real.sqrt (1 - b) ≠ 0)]
        nlinarith
      rw [hinv]; field_simp [hz0.ne']; ring
    have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hz0]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - b)])
    have hu_lt : u < 4 / 5 := by
      have hch_le : Real.cosh u ≤ 9 / 7 := by
        rw [hcosh_u]
        exact (inv_le_comm₀ hz0 (by norm_num)).mpr (by linarith)
      have hch_lt : Real.cosh u < Real.cosh (4 / 5) := lt_of_le_of_lt hch_le cosh_08_gt
      by_contra hge; push_neg at hge
      have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact Real.continuous_cosh.continuousOn
        · exact fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Ici] at hx; rw [(Real.hasDerivAt_cosh x).deriv]
          exact (Real.sinh_pos_iff.mpr hx).le
      exact not_le.mpr hch_lt (hmono (by norm_num) hu_pos.le hge)
    -- Bounds t^2/2 - t^4/12 ≤ ln cosh t ≤ t^2/2 for t ≥ 0
    have hlog_cosh_bounds : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t) ∧
        Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by
      have hth_le : ∀ s : ℝ, 0 ≤ s → Real.tanh s ≤ s := by
        intro s hs
        let g : ℝ → ℝ := fun x => x - Real.tanh x
        have hg_d : ∀ x : ℝ, HasDerivAt g (1 - ((Real.cosh x) ^ 2)⁻¹) x := by
          intro x
          have hth : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
            have hrew : Real.tanh = fun t => Real.sinh t / Real.cosh t := by ext t; exact Real.tanh_eq_sinh_div_cosh t
            rw [hrew]
            convert (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
            have := Real.cosh_sq_sub_sinh_sq x
            field_simp [(Real.cosh_pos x).ne']; linarith
          exact (hasDerivAt_id' x).fun_sub hth
        have hm : MonotoneOn g (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun x _ => (hg_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
          · intro x _; rw [(hg_d x).deriv]
            have h1 : 1 ≤ (Real.cosh x) ^ 2 := by nlinarith [Real.one_le_cosh x]
            linarith [inv_le_one_of_one_le₀ h1]
        have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs) hs
        simp only [g, Real.tanh_zero, sub_self] at h0; linarith
      have hth_ge : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 3 ≤ Real.tanh s := by
        intro s hs
        let g : ℝ → ℝ := fun x => Real.tanh x - (x - x ^ 3 / 3)
        have hg_d : ∀ x : ℝ, HasDerivAt g (x ^ 2 - (Real.tanh x) ^ 2) x := by
          intro x
          have hth : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
            have hrew : Real.tanh = fun t => Real.sinh t / Real.cosh t := by ext t; exact Real.tanh_eq_sinh_div_cosh t
            rw [hrew]
            convert (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
            have := Real.cosh_sq_sub_sinh_sq x
            field_simp [(Real.cosh_pos x).ne']; linarith
          have hp : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3) (1 - x ^ 2) x := by
            convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3) using 1; ring
          convert hth.fun_sub hp using 1
          rw [Real.tanh_eq_sinh_div_cosh]
          have := Real.cosh_sq_sub_sinh_sq x
          field_simp [(Real.cosh_pos x).ne']; linarith
        have hm : MonotoneOn g (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun x _ => (hg_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Ici] at hx; rw [(hg_d x).deriv]
            have ht1 := hth_le x hx.le
            have ht0 := (tanh_bounds_pos hx).1
            nlinarith
        have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs) hs
        simp only [g, Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0; linarith
      intro t ht
      have hlc_d : ∀ x : ℝ, HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.tanh x) x := by
        intro x
        have := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
        rwa [← Real.tanh_eq_sinh_div_cosh] at this
      constructor
      · let g : ℝ → ℝ := fun x => Real.log (Real.cosh x) - (x ^ 2 / 2 - x ^ 4 / 12)
        have hg_d : ∀ x : ℝ, HasDerivAt g (Real.tanh x - (x - x ^ 3 / 3)) x := by
          intro x
          have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 4 / 12) (x - x ^ 3 / 3) x := by
            convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_pow 4 x).div_const 12) using 1; ring
          exact (hlc_d x).fun_sub hp
        have hm : MonotoneOn g (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun x _ => (hg_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Ici] at hx; rw [(hg_d x).deriv]
            linarith [hth_ge x hx.le]
        have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
        simp only [g, Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_self] at h0; linarith
      · let g : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log (Real.cosh x)
        have hg_d : ∀ x : ℝ, HasDerivAt g (x - Real.tanh x) x := by
          intro x
          have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
            convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
          exact hp.fun_sub (hlc_d x)
        have hm : MonotoneOn g (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun x _ => (hg_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Ici] at hx; rw [(hg_d x).deriv]
            linarith [hth_le x hx.le]
        have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
        simp only [g, Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
          zero_div, sub_self] at h0; linarith
    have hd_ge : u ^ 2 / 2 - u ^ 4 / 12 ≤ dParam b := by
      have : dParam b = Real.log (Real.cosh u) := by rw [hcosh_u, Real.log_inv]; rfl
      rw [this]; exact (hlog_cosh_bounds u hu_pos.le).1
    have h3_le : (1 + (2 : ℝ)) * Real.log (Real.cosh (u / (1 + 2))) ≤ u ^ 2 / 6 := by
      have h1 := (hlog_cosh_bounds (u / 3) (by positivity)).2
      rw [show (1 + (2 : ℝ)) = 3 by norm_num]
      nlinarith
    -- Since u < 4/5, u^4 / 12 < (16/25)/12 * u^2 = (4/75) u^2, so d ≥ (1/2 - 4/75) u^2 = (67/150) u^2
    -- Hence u^2 / 6 ≤ (150 / (6 * 67)) d = (25/67) d < 0.38 d, so d - u^2/6 > 0.62 d!
    have hu_sq : u ^ 2 < 16 / 25 := by nlinarith
    have hd_u2 : (67 / 150 : ℝ) * u ^ 2 < dParam b := by nlinarith [sq_pos_of_pos hu_pos]
    nlinarith
  -- Combine via E_sp(R, 1/2, W) ≥ E_0(1/2, 2; W) - 2 R
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb_pos.ne'⟩
  have hB_valid : (∀ i y, 0 ≤ bscChannel p i y) ∧ (∀ i, ∑ y : Fin 2, bscChannel p i y = 1) ∧
      bscChannel p 0 0 ≠ 0 ∧ bscChannel p 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel],
     by simp [bscChannel]; linarith, by simp [bscChannel]; exact hp0.ne'⟩
  have hEsp_ge : ∀ (W : Fin 2 → Fin 2 → ℝ),
      (∀ i y, 0 ≤ W i y) → (∀ i, ∑ y : Fin 2, W i y = 1) → W 0 0 ≠ 0 → W 1 0 ≠ 0 →
      E0 (1 / 2) 2 W - 2 * R ≤ E_sp R (1 / 2) W := by
    intro W hW0 hW1 hW00 hW10
    rw [E_sp_eq_sup_G hR0 (by norm_num) (by norm_num) hW0 hW1 hW00 hW10]
    have hG := E0_le_G (w := 1 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2) hW0 hW1 hW00 hW10
    have hbdd_G : BddAbove {val : ℝ | ∃ ρ ≥ (0 : ℝ), val = G_func (1 / 2) ρ W - ρ * R} := by
      refine ⟨E_sp R (1 / 2) W, ?_⟩
      rintro _ ⟨ρ', hρ', rfl⟩
      unfold E_sp
      refine le_csInf ⟨D_P (1 / 2) constZeroChan W, constZeroChan, constZeroChan_supportedOn hW00 hW10,
        by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩ ?_
      rintro _ ⟨V, hV, hI, rfl⟩
      have hG_le : G_func (1 / 2) ρ' W ≤ D_P (1 / 2) V W + ρ' * I_P (1 / 2) V := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro _ ⟨V', hV', rfl⟩
          have h1 := D_P_nonneg (w := 1 / 2) (by norm_num) (by norm_num) hW0 hW1 hV'
          have h2 := mul_nonneg hρ' (I_P_nonneg (w := 1 / 2) (by norm_num) (by norm_num) hV'.1 hV'.2.1)
          linarith
        · exact ⟨V, hV, rfl⟩
      nlinarith
    exact le_trans (by linarith) (le_csSup hbdd_G ⟨2, by norm_num, rfl⟩)
  have hS_bdd : BddAbove {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
      val = min (E_sp R w (zChannel b)) (E_sp R w (bscChannel p))} := by
    refine ⟨D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    refine le_trans (min_le_left _ _) ?_
    have hle : E_sp R w (zChannel b) ≤ D_P w constZeroChan (zChannel b) :=
      csInf_le ⟨0, by rintro _ ⟨V, hV, _, rfl⟩; exact D_P_nonneg hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hV⟩
        ⟨constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2,
         by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩
    have hD_le : D_P w constZeroChan (zChannel b) ≤
        D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b) := by
      unfold D_P; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero, sub_self]
      have h0nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 0) (hZ_valid.1 0) (hZ_valid.2.1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 0)
      have h1nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 1) (hZ_valid.1 1) (hZ_valid.2.1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 1)
      split_ifs <;> nlinarith [hw.1, hw.2]
    linarith
  have h1 := hEsp_ge (zChannel b) hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2
  have h2 := hEsp_ge (bscChannel p) hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2
  exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_csSup hS_bdd ⟨1 / 2, h12, rfl⟩)

end InfoTheory.PaperProofs.CompoundBscZReliability
