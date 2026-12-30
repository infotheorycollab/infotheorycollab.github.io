import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.AppReturns

/-!
# Infinite circuit sums (Lemma 4(ii))

The probability bounds give summability by comparison with the exponential series.
The finite-cutoff results in AppReturns allow the cutoff to depend on the blocklength.
For each blocklength, choose a cutoff approximating the corresponding infinite sum.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open Finset Filter Topology
open scoped BigOperators

private lemma subsetReturnProb_bounds {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : S.Nonempty) (j : ℕ) :
    0 ≤ subsetReturnProb S j ∧ subsetReturnProb S j ≤ 1 := by
  unfold subsetReturnProb
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  refine ⟨by positivity, (div_le_one (pow_pos hcard j)).2 ?_⟩
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin j → ↥S))
    (fun U => (∑ i : Fin j, (U i).1) ∈ S)
  have hcard_fun : (Finset.univ : Finset (Fin j → ↥S)).card = S.card ^ j := by
    simp
  rw [hcard_fun] at h
  exact_mod_cast h

/-- Circuit return weights, extended by zero below the smallest circuit index. -/
noncomputable def circuitSeriesTerm (lam : ℝ) (P : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 2 ≤ j then lam ^ j / ((j + 1).factorial : ℝ) * P j else 0

theorem circuitSeriesTerm_summable {lam : ℝ} (hlam : 0 ≤ lam) (P : ℕ → ℝ)
    (hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1) :
    Summable (circuitSeriesTerm lam P) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (Real.summable_pow_div_factorial lam)
  · intro j
    unfold circuitSeriesTerm
    split_ifs
    · exact mul_nonneg (by positivity) (hP j).1
    · exact le_rfl
  · intro j
    unfold circuitSeriesTerm
    split_ifs
    · calc
        lam ^ j / ((j + 1).factorial : ℝ) * P j ≤ lam ^ j / ((j + 1).factorial : ℝ) :=
          mul_le_of_le_one_right (by positivity) (hP j).2
        _ ≤ lam ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hlam j) (by positivity)
            (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))
    · positivity

private lemma tendsto_tsum_of_tendsto_cutoffs (term : ℕ → ℕ → ℝ)
    (hsum : ∀ᶠ n in atTop, Summable fun j => if 2 ≤ j then term n j else 0)
    (hcut : ∀ M : ℕ → ℕ,
      Tendsto (fun n => ∑ j ∈ Finset.Icc 2 (M n), term n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j : ℕ, if 2 ≤ j then term n j else 0) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hApprox (n : ℕ) (hn : Summable fun j => if 2 ≤ j then term n j else 0) :
      ∃ M : ℕ, dist (∑ j ∈ Finset.Icc 2 M, term n j)
        (∑' j : ℕ, if 2 ≤ j then term n j else 0) < ε / 2 := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hn.hasSum.tendsto_sum_nat (ε / 2) hε2
    refine ⟨M, ?_⟩
    have hRange : (Finset.range (M + 1)).filter (fun j => 2 ≤ j) = Finset.Icc 2 M := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have h := hM (M + 1) (Nat.le_succ M)
    simpa only [← Finset.sum_filter, hRange] using h
  let cutoff (n : ℕ) : ℕ :=
    if hn : Summable fun j => if 2 ≤ j then term n j else 0 then (hApprox n hn).choose else 0
  rw [← Filter.eventually_atTop]
  filter_upwards [hsum, (hcut cutoff).eventually (Metric.ball_mem_nhds _ hε2)] with n hn hsmall
  have hclose : dist (∑ j ∈ Finset.Icc 2 (cutoff n), term n j)
      (∑' j : ℕ, if 2 ≤ j then term n j else 0) < ε / 2 := by
    simpa only [cutoff, dite_eq_left hn] using (hApprox n hn).choose_spec
  change dist (∑ j ∈ Finset.Icc 2 (cutoff n), term n j) 0 < ε / 2 at hsmall
  calc
    _ ≤ dist (∑' j : ℕ, if 2 ≤ j then term n j else 0)
        (∑ j ∈ Finset.Icc 2 (cutoff n), term n j) +
        dist (∑ j ∈ Finset.Icc 2 (cutoff n), term n j) 0 := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (∑' j : ℕ, if 2 ≤ j then term n j else 0)]; linarith

private lemma tendsto_circuitSeries (lam : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop, 0 ≤ lam n)
    (hP : ∀ n j, 0 ≤ P n j ∧ P n j ≤ 1)
    (hcut : ∀ M : ℕ → ℕ, Tendsto
      (fun n => ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * P n j)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, circuitSeriesTerm (lam n) (P n) j) atTop (𝓝 0) := by
  apply tendsto_tsum_of_tendsto_cutoffs
    (fun n j => (lam n) ^ j / ((j + 1).factorial : ℝ) * P n j) _ hcut
  exact hlam.mono fun n hn => circuitSeriesTerm_summable hn (P n) (hP n)

private lemma hammingReturn_bounds (n t j : ℕ) :
    0 ≤ binReturnProb n t j ∧ binReturnProb n t j ≤ 1 := by
  rw [← subsetReturnProb_hammingBall]
  exact subsetReturnProb_bounds _ ⟨0, zero_mem_hammingBall n t⟩ j

private lemma balancedReturn_bounds (n t j : ℕ) :
    0 ≤ binBalancedReturnProb n t j ∧ binBalancedReturnProb n t j ≤ 1 :=
  subsetReturnProb_bounds _ ⟨0, Finset.mem_union_left _ (zero_mem_hammingBall n t)⟩ j

/-- **Lemma 4(ii), interior and Plotkin case.** Both full circuit sums vanish. -/
theorem circuit_series_interior_plotkin (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2)
    (t : ℕ → ℕ)
    (ht_range : ∀ᶠ n : ℕ in atTop, θ₀ ≤ (t n : ℝ) / (n : ℝ) ∧ (t n : ℝ) / (n : ℝ) < 1 / 2)
    (hnu2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop)
    (β' : ℝ) (hβ' : 0 < β') (hβ'₁ : β' < 1) (lam : ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop,
      let B := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      0 ≤ lam n ∧ lam n ≤ β' * B) :
    Tendsto (fun n => ∑' j, circuitSeriesTerm (lam n) (binReturnProb n (t n)) j) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑' j, circuitSeriesTerm (lam n) (binBalancedReturnProb n (t n)) j)
      atTop (𝓝 0) := by
  have h := (circuit_sums_interior_plotkin θ₀ hθ₀ hθ₀' t ht_range hnu2).2 β' hβ' hβ'₁ lam
  have hlam0 := hlam.mono fun _ hn => hn.1
  exact ⟨tendsto_circuitSeries lam _ hlam0 (fun n => hammingReturn_bounds n (t n))
      (fun M => (h M hlam).1),
    tendsto_circuitSeries lam _ hlam0 (fun n => balancedReturn_bounds n (t n))
      (fun M => (h M hlam).2)⟩

/-- **Lemma 4(ii), diverging sublinear case.** Both full circuit sums vanish. -/
theorem circuit_series_sublinear (t : ℕ → ℕ)
    (ht_top : Tendsto (fun n : ℕ => (t n : ℝ)) atTop atTop)
    (ht_zero : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (β' : ℝ) (hβ' : 0 < β') (hβ'₁ : β' < 1) (lam : ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop,
      let B := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      0 ≤ lam n ∧ lam n ≤ β' * B) :
    Tendsto (fun n => ∑' j, circuitSeriesTerm (lam n) (binReturnProb n (t n)) j) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑' j, circuitSeriesTerm (lam n) (binBalancedReturnProb n (t n)) j)
      atTop (𝓝 0) := by
  have h := (circuit_sums_sublinear t ht_top ht_zero).2.2 β' hβ' hβ'₁ lam
  have hlam0 := hlam.mono fun _ hn => hn.1
  exact ⟨tendsto_circuitSeries lam _ hlam0 (fun n => hammingReturn_bounds n (t n))
      (fun M => (h M hlam).1),
    tendsto_circuitSeries lam _ hlam0 (fun n => balancedReturn_bounds n (t n))
      (fun M => (h M hlam).2)⟩

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
