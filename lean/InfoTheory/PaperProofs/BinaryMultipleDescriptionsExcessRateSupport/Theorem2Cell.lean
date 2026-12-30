import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Reflected

/-!
# Theorem 2, cell level: the good/bad split of Step 2 in one inequality

For every `ε > 0` there is `γ ∈ (0, 1/10]` such that every cell law `P` on `{±1}²` satisfying the
cell inequality with parameter `η ≥ 0` has
`c ≤ η (κ + ε) + η² (46 + 1/γ) + η (2(|m| - s)² + 2ζ²)/γ²`,
where `μ, ν` are the means, `c` the covariance, `m = (μ+ν)/2` and `ζ = (μ-ν)/2`.

This is Step 2 of the proof of the upper bound of Theorem 2 written cell by cell: on good cells
(`η ≤ γ` and both means within `γ` of `ς s`, `ς` the sign of `m`) it is Lemma 8 together with the
continuity of `F` at `(s,s)` (`F(s,s) = κ`, `F` even); on bad cells it is Lemma 5 (`c ≤ η`)
together with `(μ - ς s)² + (ν - ς s)² = 2(|m| - s)² + 2ζ² > γ²`, which is the Markov step of the
paper; and when `η > γ` it is Lemma 5 with `η ≤ η²/γ`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

lemma kappaC_pos : 0 < kappaC := by
  unfold kappaC
  rw [one_sub_s_sq]
  exact mul_pos (by linarith [sC_pos]) (Real.arsinh_pos_iff.mpr one_pos)

lemma atanhR_neg (x : ℝ) : atanhR (-x) = -atanhR x := by
  unfold atanhR
  rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring, Real.log_inv]
  ring

/-- `F` is even. -/
lemma Frefl_neg (μ ν : ℝ) : Frefl (-μ) (-ν) = Frefl μ ν := by
  unfold Frefl; rw [atanhR_neg, atanhR_neg]; ring

lemma atanhR_contAt : ContinuousAt atanhR sC := by
  have hs := sC_bounds
  have h1 : (0 : ℝ) < 1 - sC := by linarith
  have h2 : (0 : ℝ) < 1 + sC := by linarith
  have hc : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) sC :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1.ne'
  have hlog : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) sC :=
    hc.log (div_pos h2 h1).ne'
  exact hlog.div_const 2

lemma Frefl_contAt : ContinuousAt (fun p : ℝ × ℝ => Frefl p.1 p.2) (sC, sC) := by
  have hs := sC_pos
  have hA1 : ContinuousAt (fun p : ℝ × ℝ => atanhR p.1) (sC, sC) :=
    ContinuousAt.comp (g := atanhR) atanhR_contAt continuousAt_fst
  have hA2 : ContinuousAt (fun p : ℝ × ℝ => atanhR p.2) (sC, sC) :=
    ContinuousAt.comp (g := atanhR) atanhR_contAt continuousAt_snd
  show ContinuousAt (fun p : ℝ × ℝ => (1 - p.1 ^ 2) * (1 - p.2 ^ 2) / (2 * p.1 * p.2)
    * (p.1 * atanhR p.1 + p.2 * atanhR p.2)) (sC, sC)
  refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) ?_
  · exact (continuousAt_const.sub (continuousAt_fst.pow 2)).mul
      (continuousAt_const.sub (continuousAt_snd.pow 2))
  · exact (continuousAt_const.mul continuousAt_fst).mul continuousAt_snd
  · exact mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') hs.ne'
  · exact (continuousAt_fst.mul hA1).add (continuousAt_snd.mul hA2)

/-- Continuity of `F` at `(s,s)`, where `F(s,s) = κ`. -/
lemma Frefl_near (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∀ μ ν : ℝ, |μ - sC| < γ → |ν - sC| < γ → Frefl μ ν < kappaC + ε := by
  obtain ⟨γ, hγ, h⟩ := Metric.continuousAt_iff.mp Frefl_contAt ε hε
  refine ⟨γ, hγ, fun μ ν h1 h2 => ?_⟩
  have hd : dist (μ, ν) (sC, sC) < γ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
  have := h hd
  simp only at this
  rw [Real.dist_eq, Frefl_s] at this
  linarith [(abs_lt.mp this).2]

/-- **Step 2 of Theorem 2, cell form.** -/
theorem cell_bound (ε : ℝ) (hε : 0 < ε) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 10 ∧
    ∀ η : ℝ, 0 ≤ η → ∀ P : Bool × Bool → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 → CellIneq η P →
      ∑ x, P x * (sg x.1 * sg x.2) - (∑ x, P x * sg x.1) * (∑ x, P x * sg x.2)
        ≤ η * (kappaC + ε) + η ^ 2 * (46 + 1 / γ)
          + η * (2 * (|((∑ x, P x * sg x.1) + (∑ x, P x * sg x.2)) / 2| - sC) ^ 2
              + 2 * (((∑ x, P x * sg x.1) - (∑ x, P x * sg x.2)) / 2) ^ 2) / γ ^ 2 := by
  obtain ⟨γ1, hγ1, hF⟩ := Frefl_near ε hε
  have hγ0 : 0 < min (γ1 / 2) (1 / 10 : ℝ) := lt_min (by positivity) (by norm_num)
  refine ⟨min (γ1 / 2) (1 / 10), hγ0, min_le_right _ _, ?_⟩
  set γ := min (γ1 / 2) (1 / 10 : ℝ) with hγdef
  have hγlt : γ < γ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hγ10 : γ ≤ 1 / 10 := min_le_right _ _
  intro η hη P hP hsum hcell
  have hcη := residual_correlation_le η hη P hP hsum hcell
  set μ := ∑ x, P x * sg x.1 with hμ
  set ν := ∑ x, P x * sg x.2 with hν
  set c := ∑ x, P x * (sg x.1 * sg x.2) - μ * ν with hc
  have hk := kappaC_pos
  set X := 2 * (|(μ + ν) / 2| - sC) ^ 2 + 2 * ((μ - ν) / 2) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hT1 : 0 ≤ η * (kappaC + ε) := mul_nonneg hη (by linarith)
  have hT2 : 0 ≤ η * X / γ ^ 2 := by positivity
  have hT3 : 0 ≤ η ^ 2 * (46 + 1 / γ) := by positivity
  have hcle : c ≤ η := (le_abs_self c).trans hcη
  rcases lt_or_ge γ η with hlt | hle
  · -- `η > γ`: `c ≤ η ≤ η²/γ`
    have h1 : η ≤ η ^ 2 / γ := by rw [le_div_iff₀ hγ0]; nlinarith
    have h2 : η ^ 2 / γ ≤ η ^ 2 * (46 + 1 / γ) := by
      rw [mul_add, mul_one_div]; nlinarith [sq_nonneg η]
    linarith
  · set ς : ℝ := if 0 ≤ μ + ν then 1 else -1 with hς
    have hςpm : ς = 1 ∨ ς = -1 := by rw [hς]; split_ifs <;> simp
    have hXid : X = (μ - ς * sC) ^ 2 + (ν - ς * sC) ^ 2 := by
      rw [hX, hς]; split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    by_cases hgood : |μ - ς * sC| ≤ γ ∧ |ν - ς * sC| ≤ γ
    · -- good cell: Lemma 8
      have hη10 : η ≤ 1 / 10 := hle.trans hγ10
      have hr := reflected_product η hη hη10 P hP hsum hcell ς hςpm
      simp only at hr
      have hr' := hr (hgood.1.trans hγ10) (hgood.2.trans hγ10)
      have hFb : Frefl μ ν ≤ kappaC + ε := by
        rcases hςpm with h1 | h1
        · rw [h1, one_mul] at hgood
          exact (hF μ ν (lt_of_le_of_lt hgood.1 hγlt) (lt_of_le_of_lt hgood.2 hγlt)).le
        · rw [h1] at hgood
          rw [← Frefl_neg]
          have e1 : |-μ - sC| = |μ - -1 * sC| := by
            rw [show -μ - sC = -(μ - -1 * sC) by ring, abs_neg]
          have e2 : |-ν - sC| = |ν - -1 * sC| := by
            rw [show -ν - sC = -(ν - -1 * sC) by ring, abs_neg]
          exact (hF (-μ) (-ν) (by rw [e1]; exact lt_of_le_of_lt hgood.1 hγlt)
            (by rw [e2]; exact lt_of_le_of_lt hgood.2 hγlt)).le
      have h1 : η * Frefl μ ν ≤ η * (kappaC + ε) := mul_le_mul_of_nonneg_left hFb hη
      have h2 : 46 * η ^ 2 ≤ η ^ 2 * (46 + 1 / γ) := by
        have : 0 ≤ η ^ 2 * (1 / γ) := by positivity
        nlinarith
      linarith
    · -- bad cell: Lemma 5 and the Markov step
      have hγX : γ ^ 2 < X := by
        rw [hXid]
        have ha := sq_nonneg (μ - ς * sC)
        have hb := sq_nonneg (ν - ς * sC)
        rcases not_and_or.mp hgood with h | h
        · push_neg at h
          have := mul_self_lt_mul_self hγ0.le h
          rw [abs_mul_abs_self] at this
          nlinarith
        · push_neg at h
          have := mul_self_lt_mul_self hγ0.le h
          rw [abs_mul_abs_self] at this
          nlinarith
      have h1 : η ≤ η * X / γ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
