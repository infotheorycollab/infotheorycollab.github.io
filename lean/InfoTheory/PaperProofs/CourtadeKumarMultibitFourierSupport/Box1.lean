import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Numeric

/-!
# One-parameter boxes for the sign statement of Lemma 7

A box `[v₁,v₂]` carries rational constants `αmax, s_min, P̂, Ê, q₀`; `Box1.ok` is a finite
list of rational inequalities decided by kernel evaluation. `Box1.sound` turns it into the
lower bound `μ ≤ M(v, α m)` for all `v ∈ [v₁,v₂]` and all `m ∈ [-1,1]^n` with `‖m‖² = v`.
-/

open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- Interval covering check: the intervals `[lo' p, hi' p]` of the list cover `[lo, hi]`. -/
def coversB {β : Type*} (lo' hi' : β → ℚ) (lo hi : ℚ) : List β → Bool
  | [] => false
  | p :: t => decide (lo' p ≤ lo) && (decide (hi ≤ hi' p) || coversB lo' hi' (hi' p) hi t)

theorem coversB_sound {β : Type*} (lo' hi' : β → ℚ) :
    ∀ (l : List β) (lo hi : ℚ), coversB lo' hi' lo hi l = true →
      ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → ∃ p ∈ l, (lo' p : ℝ) ≤ x ∧ x ≤ hi' p
  | [], _, _, h => by simp [coversB] at h
  | p :: t, lo, hi, h => by
    intro x hx1 hx2
    simp only [coversB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : (lo' p : ℝ) ≤ lo := by exact_mod_cast h1
    rcases le_or_gt x (hi' p) with hle | hlt
    · exact ⟨p, List.mem_cons_self, by linarith, hle⟩
    · rcases h2 with h3 | h3
      · have : (hi : ℝ) ≤ hi' p := by exact_mod_cast h3
        linarith
      · obtain ⟨q, hq, hq1, hq2⟩ := coversB_sound lo' hi' t (hi' p) hi h3 x hlt.le hx2
        exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

/-- A one-parameter box with its certificate constants. -/
structure Box1 where
  v1 : ℚ
  v2 : ℚ
  am : ℚ
  smin : ℚ
  P : ℚ
  E : ℚ
  q0 : ℚ

namespace Box1

/-- The three nontrivial entries of the lower bound for `Δ`. -/
def D' (b : Box1) : ℚ :=
  min (min (1 - 12 * b.P) (1 - b.E - 12 * b.P)) (1 - b.q0 ^ 3 - 12 * b.P)

/-- The certified lower bound for `M` on the box. -/
def margin (b : Box1) : ℚ := bonusLo b.v1 b.v2 + Kc b.v2 * min b.D' 0

/-- The rational checks (all decided by kernel evaluation). -/
@[reducible] def ok (b : Box1) (mu : ℚ) : Prop :=
  1 ≤ b.v1 ∧ b.v1 ≤ b.v2 ∧ 4 ≤ b.am * (b.v1 + 1) ∧ b.am < 3 / 2 ∧
  0 ≤ b.smin ∧ b.smin * (b.v2 + 1) ^ 2 ≤ 16 * b.v2 ∧ 0 ≤ b.P ∧
  1 ≤ b.P * (expTay (PL ^ 2 * b.smin / 8) 24).2 ∧
  0 ≤ b.smin - b.am ^ 2 ∧ 0 ≤ b.E ∧
  1 ≤ b.E * (expTay (PL ^ 2 * (b.smin - b.am ^ 2) / 2) 24).2 ∧
  0 ≤ b.q0 ∧ b.q0 ≤ 1 ∧ ((1 - b.q0) / 2) ^ 3 ≤ b.P ^ 2 ∧ mu ≤ b.margin

/-- The extra check covering the case of two coordinates with `|w_i| > 1`. -/
@[reducible] def okSin (b : Box1) : Prop :=
  b.am ≤ 1 ∨ (1 ≤ b.am ∧ 0 ≤ b.smin - 2 * b.am ^ 2 ∧
    (1 - cosPiLo (b.am - 1)) / 2 ≤ b.P * (expTay (PL ^ 2 * (b.smin - 2 * b.am ^ 2) / 8) 24).2)

theorem w_bounds (b : Box1) {mu : ℚ} (hb : b.ok mu) {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) {v : ℝ} (hv : ∑ i, m i ^ 2 = v) (h1 : (b.v1 : ℝ) ≤ v)
    (h2 : v ≤ b.v2) :
    (∀ i, |αv v * m i| ≤ b.am) ∧ (b.smin : ℝ) ≤ ∑ i, (αv v * m i) ^ 2 ∧
      ∑ i, (αv v * m i) ^ 2 ≤ 4 := by
  obtain ⟨hv1, -, ham, -, -, hsm, -⟩ := hb
  have hv1' : (1 : ℝ) ≤ b.v1 := by exact_mod_cast hv1
  have ham' : (4 : ℝ) ≤ b.am * (b.v1 + 1) := by exact_mod_cast ham
  have hsm' : (b.smin : ℝ) * (b.v2 + 1) ^ 2 ≤ 16 * b.v2 := by exact_mod_cast hsm
  have hα := alpha_le (by linarith) h1 ham'
  have hα0 := alpha_pos (v := v) (by linarith)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hα0]
    calc αv v * |m i| ≤ αv v * 1 := mul_le_mul_of_nonneg_left (hm i) hα0.le
      _ ≤ _ := by linarith
  · rw [sum_w_sq m hv]; exact sw_ge (by linarith) h2 hsm'
  · rw [sum_w_sq m hv]; exact sw_le_four (by linarith)

/-- `P(w) ≤ P̂` on the box (all sign patterns). -/
theorem Pw_le_P (b : Box1) {mu : ℚ} (hb : b.ok mu) (hs : b.okSin) {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) {v : ℝ} (hv : ∑ i, m i ^ 2 = v) (h1 : (b.v1 : ℝ) ≤ v)
    (h2 : v ≤ b.v2) : Pw (fun i => αv v * m i) ≤ b.P := by
  obtain ⟨hw, hsmin, hs4⟩ := b.w_bounds hb m hm hv h1 h2
  obtain ⟨-, -, -, ham32, hsm0, -, hP0, hP1, -⟩ := hb
  have ham32' : (b.am : ℝ) < 3 / 2 := by
    have := qcast_lt ham32; push_cast at this; exact this
  refine Pw_le _ ham32' hw hs4 ?_ ?_
  · apply exp_neg_le 24 (by positivity) _ hP0 hP1
    push_cast
    have := PL_sq_le_pi_sq
    have h0 : (0 : ℝ) ≤ b.smin := by exact_mod_cast hsm0
    have := mul_le_mul this hsmin h0 (sq_nonneg π)
    linarith
  · intro hgt
    rcases hs with hle | ⟨h1a, h0s, hcert⟩
    · exact absurd hgt (not_lt.mpr (by exact_mod_cast hle))
    · have ht : (0 : ℚ) ≤ b.am - 1 := by linarith
      have hsin := sin_sq_le_of_cosPiLo ht
      push_cast at hsin
      have hexp := mul_exp_neg_le (y := π ^ 2 * (∑ i, (αv v * m i) ^ 2 - 2 * (b.am : ℝ) ^ 2) / 8)
        24 (by positivity) ?_ hP0 hcert
      · calc Real.sin (π * (b.am - 1) / 2) ^ 2 *
              Real.exp (-(π ^ 2 * (∑ i, (αv v * m i) ^ 2 - 2 * (b.am : ℝ) ^ 2) / 8))
            ≤ ((1 - (cosPiLo (b.am - 1) : ℝ)) / 2) *
              Real.exp (-(π ^ 2 * (∑ i, (αv v * m i) ^ 2 - 2 * (b.am : ℝ) ^ 2) / 8)) :=
              mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le
          _ ≤ b.P := by push_cast at hexp; exact hexp
      · push_cast
        have h0 : (0 : ℝ) ≤ b.smin - 2 * b.am ^ 2 := by exact_mod_cast h0s
        have := mul_le_mul PL_sq_le_pi_sq (by linarith : (b.smin : ℝ) - 2 * b.am ^ 2 ≤
          ∑ i, (αv v * m i) ^ 2 - 2 * b.am ^ 2) h0 (sq_nonneg π)
        linarith

/-- **Soundness of a one-parameter box.** -/
theorem sound (b : Box1) {mu : ℚ} (hb : b.ok mu) {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) {v : ℝ} (hv : ∑ i, m i ^ 2 = v) (h1 : (b.v1 : ℝ) ≤ v)
    (h2 : v ≤ b.v2) (hPw : Pw (fun i => αv v * m i) ≤ b.P) :
    (mu : ℝ) ≤ Mvw v (fun i => αv v * m i) ∧
      (0 ≤ b.D' → 0 ≤ Δw (fun i => αv v * m i)) := by
  obtain ⟨hw, hsmin, -⟩ := b.w_bounds hb m hm hv h1 h2
  obtain ⟨hv1, -, -, ham32, -, -, hP0, -, hsa, hE0, hE, hq0, hq1, hcert, hmu⟩ := hb
  have ham32' : (b.am : ℝ) < 3 / 2 := by
    have := qcast_lt ham32; push_cast at this; exact this
  have hEb : Real.exp (-(π ^ 2 * (∑ i, (αv v * m i) ^ 2 - (b.am : ℝ) ^ 2) / 2)) ≤ b.E := by
    apply exp_neg_le 24 (by positivity) _ hE0 hE
    push_cast
    have h0 : (0 : ℝ) ≤ b.smin - b.am ^ 2 := by exact_mod_cast hsa
    have := mul_le_mul PL_sq_le_pi_sq (by linarith : (b.smin : ℝ) - b.am ^ 2 ≤
      ∑ i, (αv v * m i) ^ 2 - b.am ^ 2) h0 (sq_nonneg π)
    linarith
  have hcert' : ((1 - (b.q0 : ℝ)) / 2) ^ 3 ≤ (b.P : ℝ) ^ 2 := by exact_mod_cast hcert
  have hΔ := Δw_lower (fun i => αv v * m i) ham32' hw hPw (by exact_mod_cast hP0) hEb
    (by exact_mod_cast hq0) (by exact_mod_cast hq1) hcert'
  have hΔ' : ((min b.D' 0 : ℚ) : ℝ) ≤ Δw (fun i => αv v * m i) := by
    refine le_trans (le_of_eq ?_) hΔ
    unfold D'; push_cast
    simp only [min_assoc]
  refine ⟨?_, fun hD => ?_⟩
  · have := M_ge_of_delta (fun i => αv v * m i) hv1 h1 h2 hΔ'
    have hmu' : (mu : ℝ) ≤ b.margin := by exact_mod_cast hmu
    unfold margin at hmu'; push_cast at hmu' this
    linarith
  · have : ((min b.D' 0 : ℚ) : ℝ) = 0 := by rw [min_eq_right hD]; simp
    linarith

end Box1

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
