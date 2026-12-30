import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Pole
import InfoTheory.Known.CostConstrainedCoding
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp

open Filter Finset Set InfoTheory.Bridge InfoTheory.Known.CostConstrainedCoding
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Substituting the zeta limit into the normalized logarithm of the
coefficient upper bound gives the scalar saddlepoint objective. -/
theorem poleObjective_of_zetaLimits (m s r Z : ℕ → ℝ) {a σ ρ z : ℝ}
    (hm : Tendsto m atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 σ))
    (hr : Tendsto r atTop (𝓝 ρ)) (hZ : Tendsto Z atTop (𝓝 (-Real.log (1 - z)))) :
    Tendsto (fun k => -(m k - s k) * Real.log z + Z k + (1 - r k) * Real.log (1 - z))
      atTop (𝓝 (poleObjective a σ ρ z)) := by
  have h := (((hm.sub hs).neg.mul_const (Real.log z)).add hZ).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const (Real.log (1 - z)))
  convert h using 2
  unfold poleObjective
  ring

/-- The normalized logarithm of the actual coefficient bound converges
to the saddlepoint objective for every fixed argument in the zeta interval. -/
theorem poleObjective_of_coefficientBound (n m s r : ℕ → ℕ) (Z : ℕ → ℝ) {a σ ρ z : ℝ}
    (hn : ∀ k, 0 < n k) (hrn : ∀ k, r k ≤ n k) (hZpos : ∀ k, 0 < Z k)
    (hz : 0 < z) (hz₁ : z < 1)
    (hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a))
    (hs : Tendsto (fun k => (s k : ℝ) / n k) atTop (𝓝 σ))
    (hr : Tendsto (fun k => (r k : ℝ) / n k) atTop (𝓝 ρ))
    (hZ : Tendsto (fun k => Real.log (Z k) / n k) atTop (𝓝 (-Real.log (1 - z)))) :
    Tendsto (fun k =>
      Real.log (z ^ (-((m k : ℝ) - (s k : ℝ))) * Z k * (1 - z) ^ (n k - r k)) / n k)
        atTop (𝓝 (poleObjective a σ ρ z)) := by
  refine (poleObjective_of_zetaLimits _ _ _ _ hm hs hr hZ).congr (fun k => ?_)
  have hbase := sub_pos.mpr hz₁
  have hp := Real.rpow_pos_of_pos hz (-((m k : ℝ) - (s k : ℝ)))
  rw [Real.log_mul (mul_pos hp (hZpos k)).ne' (pow_ne_zero _ hbase.ne'),
    Real.log_mul hp.ne' (hZpos k).ne', Real.log_rpow hz, Real.log_pow, Nat.cast_sub (hrn k)]
  have hn' : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k).ne'
  field_simp [hn']
  <;> ring

/-- The logarithmic shell term has the profile exponent used in
the pole-boundary cancellation. -/
theorem generalJetShell_logLimit {Q : ℝ} (hQ : 1 < Q) (r : ℕ)
    (n s full : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hfull : ∀ k, full k ≤ n k)
    {σ ρ : ℝ}
    (hs : Tendsto (fun k => (s k : ℝ) / n k) atTop (𝓝 σ))
    (hρ : Tendsto (fun k => (full k : ℝ) / n k) atTop (𝓝 ρ)) :
    Tendsto (fun k => Real.log ((Q ^ (s k) / Q ^ (r * n k)) /
      (1 - 1 / Q) ^ (n k - full k)) / (n k : ℝ)) atTop
      (𝓝 ((σ - r) * Real.log Q - (1 - ρ) * Real.log (1 - 1 / Q))) := by
  have hQ₀ := zero_lt_one.trans hQ
  have hB := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ)
  have hlim := ((hs.sub (tendsto_const_nhds (x := (r : ℝ)))).mul_const (Real.log Q)).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hρ).mul_const (Real.log (1 - 1 / Q)))
  refine hlim.congr (fun k => ?_)
  have h₁ := pow_ne_zero (s k) hQ₀.ne'
  have h₂ := pow_ne_zero (r * n k) hQ₀.ne'
  rw [Real.log_div (div_ne_zero h₁ h₂) (pow_ne_zero _ hB.ne'), Real.log_div h₁ h₂,
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_sub (hfull k)]
  have hn' : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k).ne'
  field_simp [hn']
  <;> ring

/-- The class-number and shell terms are constant in the evaluation
argument. At the pole their sum with the saddlepoint objective gives the
uniform random-code exponent. -/
theorem polePairExponent_leftLimit {Q a σ ρ γ r : ℝ} (hQ : 1 < Q) (hρ : 0 ≤ ρ)
    (hcond : σ + ρ / (Q - 1) < a) :
    Tendsto (fun z => poleObjective a σ ρ z + (-γ * Real.log Q + Real.log (1 - 1 / Q)) +
      ((σ - r) * Real.log Q - (1 - ρ) * Real.log (1 - 1 / Q)))
      (𝓝[<] (1 / Q)) (𝓝 ((a - r - γ) * Real.log Q)) := by
  have hΦ := (poleObjective_infimum hQ hρ hcond).2.1
  have he : poleObjective a σ ρ (1 / Q) = (a - σ) * Real.log Q - ρ * Real.log (1 - 1 / Q) := by
    unfold poleObjective
    rw [Real.log_div one_ne_zero (zero_lt_one.trans hQ).ne', Real.log_one]
    ring
  rw [← he] at hΦ
  have h := (hΦ.add_const (-γ * Real.log Q + Real.log (1 - 1 / Q))).add_const
    ((σ - r) * Real.log Q - (1 - ρ) * Real.log (1 - 1 / Q))
  simpa only [poleProfile_cancellation hQ a σ ρ γ r] using h

/-- The typical profile drift is the sum of the proper-prefix match
probabilities with the full-match correction in Proposition 4. -/
theorem poleDrift_eq_prefixTail {ι : Type*} [Fintype ι] {Q : ℝ} (hQ : 1 < Q)
    {r : ℕ} (hr : 1 ≤ r) (v : ι → ℕ) (hv : ∀ i, v i ≤ r) (p : ι → ℝ) :
    (∑ i, p i * (v i : ℝ)) + (∑ i, if v i = r then p i else 0) / (Q - 1) =
      (∑ j ∈ range (r - 1), ∑ i, if j < v i then p i else 0) +
        Q / (Q - 1) * (∑ i, if v i = r then p i else 0) := by
  have hcount (i : ι) : (∑ j ∈ range r, if j < v i then (1 : ℝ) else 0) = v i := by
    rw [← sum_filter]
    have hfilter : (range r).filter (fun j => j < v i) = range (v i) := by
      ext j
      simp only [mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (hv i), h⟩⟩
    rw [hfilter]
    simp [nsmul_eq_mul]
  have htail : (∑ i, p i * (v i : ℝ)) = ∑ j ∈ range r, ∑ i, if j < v i then p i else 0 := by
    calc
      _ = ∑ i, p i * (∑ j ∈ range r, if j < v i then (1 : ℝ) else 0) :=
        sum_congr rfl (fun i _ => by rw [hcount i])
      _ = _ := by
        simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
        exact sum_comm
  have hsplit :
      (∑ j ∈ range r, ∑ i, if j < v i then p i else 0) =
        (∑ j ∈ range (r - 1), ∑ i, if j < v i then p i else 0) +
          (∑ i, if v i = r then p i else 0) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, sum_range_succ]
    have hlast (i : ι) : r - 1 < v i ↔ v i = r := by
      have hi := hv i
      omega
    simp only [hlast]
  rw [htail, hsplit]
  field_simp [(sub_pos.mpr hQ).ne']
  <;> ring

/-- Once the empirical profile converges to its auxiliary-law means,
the strict drift gap eventually puts that profile in the pole regime. -/
theorem eventually_poleCondition {Q a a₀ E σ ρ : ℝ} (hE : E < a₀) (ha : a₀ ≤ a)
    (hmean : σ + ρ / (Q - 1) = E) {S R : ℕ → ℝ}
    (hS : Tendsto S atTop (𝓝 σ)) (hR : Tendsto R atTop (𝓝 ρ)) :
    ∀ᶠ k in atTop, S k + R k / (Q - 1) < a := by
  have hp := hS.add (hR.div_const (Q - 1))
  rw [hmean] at hp
  exact hp.eventually_lt_const (hE.trans_le ha)

/-- The auxiliary product law puts all but an order-`1/n` probability in
the pole regime when the prefix-tail expectation is strictly below the
degree ratio. Equality at the threshold is included in the bad event. -/
theorem poleCondition_badProbability_le {ι : Type*} [Fintype ι] {Q a : ℝ} (hQ : 1 < Q)
    (P : ProbDist ι) {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (v : ι → ℕ) (hv : ∀ i, v i ≤ r) :
    let E := (∑ j ∈ range (r - 1), ∑ i, if j < v i then P.pmf i else 0) +
      Q / (Q - 1) * (∑ i, if v i = r then P.pmf i else 0)
    let b (i : ι) : ℝ := v i + (if v i = r then 1 else 0) / (Q - 1)
    E < a →
    (∑ x : Fin n → ι, if (n : ℝ) * a ≤ ∑ i, b (x i) then (iidDist P n).pmf x else 0) ≤
      varCost P b / ((n : ℝ) * ((E + a) / 2 - E) ^ 2) := by
  dsimp only
  intro hE
  let E := (∑ j ∈ range (r - 1), ∑ i, if j < v i then P.pmf i else 0) +
    Q / (Q - 1) * (∑ i, if v i = r then P.pmf i else 0)
  let b (i : ι) : ℝ := v i + (if v i = r then 1 else 0) / (Q - 1)
  let B := (E + a) / 2
  have hmean : meanCost P b = E := by
    rw [show E = (∑ i, P.pmf i * (v i : ℝ)) +
      (∑ i, if v i = r then P.pmf i else 0) / (Q - 1) from
        (poleDrift_eq_prefixTail hQ hr v hv P.pmf).symm]
    simp only [meanCost, b, mul_add, sum_add_distrib, div_eq_mul_inv, ← mul_assoc,
      mul_ite, mul_one, mul_zero, ← sum_mul]
  have hB : meanCost P b < B := by
    rw [hmean]
    dsimp only [B]
    linarith
  have hBa : B < a := by dsimp only [B]; linarith
  calc
    _ ≤ violProb P b B n := by
      unfold violProb
      apply sum_le_sum
      intro x _
      change (if (n : ℝ) * a ≤ ∑ i, b (x i) then (iidDist P n).pmf x else 0) ≤ _
      by_cases hx : (n : ℝ) * a ≤ ∑ i, b (x i)
      · have hx' : CostViol b B x :=
          (mul_lt_mul_of_pos_left hBa (Nat.cast_pos.mpr hn)).trans_le hx
        simp only [hx, hx', ite_true, le_refl]
      · simp only [hx, ite_false]
        split_ifs <;> simp [(iidDist P n).nonneg x]
    _ ≤ _ := by simpa only [hmean] using violProb_le P b hB hn

/-- The strict drift gap puts an auxiliary product sample in the
pole regime with probability tending to one. -/
theorem poleCondition_badProbability_tendsto_zero {ι : Type*} [Fintype ι] {Q a : ℝ} (hQ : 1 < Q)
    (P : ProbDist ι) {r : ℕ} (hr : 1 ≤ r) (v : ι → ℕ) (hv : ∀ i, v i ≤ r) :
    let E := (∑ j ∈ range (r - 1), ∑ i, if j < v i then P.pmf i else 0) +
      Q / (Q - 1) * (∑ i, if v i = r then P.pmf i else 0)
    let b (i : ι) : ℝ := v i + (if v i = r then 1 else 0) / (Q - 1)
    E < a →
    Tendsto (fun n : ℕ =>
      ∑ x : Fin n → ι, if (n : ℝ) * a ≤ ∑ i, b (x i) then (iidDist P n).pmf x else 0)
      atTop (𝓝 0) := by
  dsimp only
  intro hE
  let E := (∑ j ∈ range (r - 1), ∑ i, if j < v i then P.pmf i else 0) +
    Q / (Q - 1) * (∑ i, if v i = r then P.pmf i else 0)
  let b (i : ι) : ℝ := v i + (if v i = r then 1 else 0) / (Q - 1)
  have hgap : 0 < (E + a) / 2 - E := by
    change E < a at hE
    linarith
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * ((E + a) / 2 - E) ^ 2) atTop atTop :=
    Tendsto.atTop_mul_const (pow_pos hgap 2) tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => varCost P b / ((n : ℝ) * ((E + a) / 2 - E) ^ 2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun n => sum_nonneg fun x _ => by split_ifs <;> simp [(iidDist P n).nonneg x]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact poleCondition_badProbability_le hQ P hr hn v hv hE

/-- Every evaluation point in the open zeta interval gives a nonnegative
bad-pair certificate exponent in the pole regime at or above the
Gilbert–Varshamov rate threshold. -/
theorem poleBound_nonnegative {Q a σ ρ γ r H h z : ℝ} (hQ : 1 < Q) (hρ : 0 ≤ ρ)
    (hcond : σ + ρ / (Q - 1) < a) (ha : r + γ - (H + h) / Real.log Q ≤ a)
    (hz : z ∈ Ioo 0 (1 / Q)) :
    0 ≤ H + h + poleObjective a σ ρ z + (-γ * Real.log Q + Real.log (1 - 1 / Q)) +
      ((σ - r) * Real.log Q - (1 - ρ) * Real.log (1 - 1 / Q)) := by
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hL : 0 < Real.log Q := Real.log_pos hQ
  have hboundary : poleObjective a σ ρ (1 / Q) =
      (a - σ) * Real.log Q - ρ * Real.log (1 - 1 / Q) := by
    unfold poleObjective
    rw [Real.log_div one_ne_zero hQ₀.ne', Real.log_one]
    ring
  have hmono : poleObjective a σ ρ (1 / Q) ≤ poleObjective a σ ρ z := by
    rw [hboundary]
    exact (poleObjective_infimum hQ hρ hcond).2.2.1 ⟨z, hz, rfl⟩
  have hexp : (a - (r + γ - (H + h) / Real.log Q)) * Real.log Q =
      H + h + (a - r - γ) * Real.log Q := by
    field_simp [hL.ne']
    <;> ring
  have hnonneg : 0 ≤ H + h + (a - r - γ) * Real.log Q :=
    hexp ▸ mul_nonneg (sub_nonneg.mpr ha) hL.le
  linarith only [hnonneg, hmono, poleProfile_cancellation hQ a σ ρ γ r]

open Lean in
run_cmd do
  for result in #[``poleObjective_of_zetaLimits, ``poleObjective_of_coefficientBound, ``generalJetShell_logLimit, ``polePairExponent_leftLimit, ``poleDrift_eq_prefixTail, ``eventually_poleCondition,
      ``poleCondition_badProbability_le, ``poleCondition_badProbability_tendsto_zero, ``poleBound_nonnegative] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
