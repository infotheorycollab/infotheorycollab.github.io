import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Deterministic bounds and the tail rescaling for the logarithmic vertex-deletion
drops in Theorem 5. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-- The linear-log upper bound on binary entropy used for each vertex drop. -/
theorem binaryEntropyNat_le_mul_one_sub_log {p : ℝ} (hp : p ≤ 1) :
    binaryEntropyNat p ≤ p * (1 - Real.log p) := by
  rcases hp.lt_or_eq with h | rfl
  · have hq : 0 < 1 - p := sub_pos.mpr h
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hq)) hq.le
    rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at hlog
    unfold binaryEntropyNat
    nlinarith
  · norm_num [binaryEntropyNat]

private theorem hasDerivAt_mul_logScale_pow (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x * (1 - Real.log x) ^ r)
      ((1 - Real.log x) ^ r - (r : ℝ) * (1 - Real.log x) ^ (r - 1)) x := by
  have hlog := (Real.hasDerivAt_log hx.ne').const_sub 1
  convert (hasDerivAt_id x).mul (hlog.pow r) using 1
  · funext y
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, one_mul]
    field_simp [hx.ne'] <;> ring

private theorem monotoneOn_mul_logScale_pow (r : ℕ) (hr : r = 1 ∨ r = 2) :
    MonotoneOn (fun x : ℝ => x * (1 - Real.log x) ^ r) (Set.Ioc 0 (Real.exp (-1))) := by
  have hd (x : ℝ) (hx : 0 < x) := hasDerivAt_mul_logScale_pow r hx
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx'.1).deriv]
    have hlog : Real.log x ≤ -1 := by
      have h := Real.log_le_log hx'.1 hx'.2
      rwa [Real.log_exp] at h
    rcases hr with rfl | rfl
    · simp; linarith
    · norm_num
      nlinarith [mul_nonneg (show 0 ≤ 1 - Real.log x by linarith)
        (show 0 ≤ -1 - Real.log x by linarith)]

/-- Common maximum-drop and sum-of-squares bounds from a uniform cap on occurrence
frequencies. The numbers `drop v` are the nonnegative deletion drops. -/
theorem rate_drop_bounds_of_frequency_cap {V : Type*} [Fintype V]
    (p drop : V → ℝ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ Real.exp (-1))
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ q) (hsum : ∑ v, p v = 1)
    (hdrop : ∀ v, 0 ≤ drop v ∧ drop v ≤ binaryEntropyNat (p v)) :
    (∀ v, drop v ≤ q * (1 - Real.log q)) ∧
      ∑ v, (drop v) ^ 2 ≤ q * (1 - Real.log q) ^ 2 := by
  have hqLog : Real.log q ≤ -1 := by simpa using Real.log_le_log hq hq'
  have hq1 : q ≤ 1 := hq'.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hfreq (r : ℕ) (hr : r = 1 ∨ r = 2) (v : V) :
      p v * (1 - Real.log (p v)) ^ r ≤ q * (1 - Real.log q) ^ r := by
    by_cases hv : p v = 0
    · simp [hv, mul_nonneg hq.le (pow_nonneg (by linarith : 0 ≤ 1 - Real.log q) r)]
    · exact monotoneOn_mul_logScale_pow r hr
        ⟨lt_of_le_of_ne (hp v).1 (Ne.symm hv), (hp v).2.trans hq'⟩ ⟨hq, hq'⟩ (hp v).2
  have hLin (v : V) : drop v ≤ p v * (1 - Real.log (p v)) :=
    (hdrop v).2.trans (binaryEntropyNat_le_mul_one_sub_log ((hp v).2.trans hq1))
  refine ⟨fun v => (hLin v).trans (by simpa only [pow_one] using hfreq 1 (Or.inl rfl) v), ?_⟩
  calc
    _ ≤ ∑ v, p v * (q * (1 - Real.log q) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _ ≤ (p v * (1 - Real.log (p v))) ^ 2 := pow_le_pow_left₀ (hdrop v).1 (hLin v) 2
        _ = p v * (p v * (1 - Real.log (p v)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hfreq 2 (Or.inr rfl) v) (hp v).1
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The finite-length deletion bound forces the occurrence frequency below `3/s`,
where `s ≤ k` and `s ≤ √t` for a large transitive subtournament of order `t`. -/
theorem rate_frequency_cap {k s t p Δ : ℝ} (hs : 0 < s) (hsk : s ≤ k)
    (ht : 1 < t) (hst : s ≤ Real.sqrt t) (htLarge : 6 * (1 + Real.log 2) ≤ Real.log t)
    (hp : p ≤ 1) (hΔ : 0 ≤ Δ)
    (hbound : Δ ≤ binaryEntropyNat p - p * Real.log (t / 2) + Real.log t / k) :
    p ≤ 3 / s := by
  have hk : 0 < k := hs.trans_le hsk
  by_cases hv : p < 1 / s
  · exact hv.le.trans (div_le_div_of_nonneg_right (by norm_num) hs.le)
  · push_neg at hv
    have hp0 : 0 < p := (one_div_pos.mpr hs).trans_le hv
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlogs := Real.log_le_log hs hst
    rw [Real.log_sqrt ht0.le] at hlogs
    have hlogp := Real.log_le_log (one_div_pos.mpr hs) hv
    rw [one_div, Real.log_inv] at hlogp
    have hlogt : 0 < Real.log t := Real.log_pos ht
    have hdiff : Real.log (t / 2) - (1 - Real.log p) =
        Real.log p + Real.log t - (1 + Real.log 2) := by
      rw [Real.log_div ht0.ne' two_ne_zero]
      ring
    have hlam : Real.log t / 3 ≤ Real.log (t / 2) - (1 - Real.log p) := by
      rw [hdiff]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlam hp0.le
    have hpc := binaryEntropyNat_le_mul_one_sub_log hp
    have hlim : p * (Real.log t / 3) ≤ Real.log t / k := by linarith
    have hpos : 0 < Real.log t / 3 := by positivity
    have : p ≤ (Real.log t / k) / (Real.log t / 3) := (le_div_iff₀ hpos).mpr hlim
    have hcancel : (Real.log t / k) / (Real.log t / 3) = 3 / k := by
      field_simp [hlogt.ne', hk.ne']
    exact (this.trans_eq hcancel).trans (div_le_div_of_nonneg_left (by norm_num) hs hsk)

/-- Rescaling by the maximum drop turns a deterministic sum-of-squares bound into
the two-sided exponential estimate in Theorem 5. -/
theorem tournament_logRate_tails_of_drops (hBLM : BoucheronLugosiMassartInput)
    {n : ℕ} {M V : ℝ} (hM : 0 < M) (hV : 0 < V)
    (f : TournamentBits n → ℝ) (fv : Fin n → TournamentBits n → ℝ)
    (hdep : ∀ v ori₁ ori₂,
      (∀ e : { p : Fin n × Fin n // p.1 < p.2 }, e.1.1 ≠ v → e.1.2 ≠ v → ori₁ e = ori₂ e) →
      fv v ori₁ = fv v ori₂)
    (hdrop : ∀ v ori, 0 ≤ f ori - fv v ori ∧ f ori - fv v ori ≤ M)
    (hvar : ∀ ori, ∑ v : Fin n, (f ori - fv v ori) ^ 2 ≤ V) {z : ℝ} (hz : 0 < z) :
    randomTournamentProb n (fun ori => |f ori - randomTournamentExpect n f| > z) ≤
      Real.exp (-(z ^ 2 / (2 * V))) + Real.exp (-(z ^ 2 / (2 * V + (2 / 3 : ℝ) * M * z))) := by
  apply hBLM.two_sided_tail_a0 (f := f) (fv := fv) hM hV ?_ z hz
  refine ⟨fun v ori₁ ori₂ h => congrArg (· / M) (hdep v ori₁ ori₂ h), ?_, ?_⟩
  · intro v ori
    rw [← sub_div]
    exact ⟨div_nonneg (hdrop v ori).1 hM.le, (div_le_one hM).mpr (hdrop v ori).2⟩
  · intro ori
    simp_rw [← sub_div, div_pow, ← Finset.sum_div, zero_mul, zero_add]
    exact div_le_div_of_nonneg_right (hvar ori) (sq_nonneg M)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
