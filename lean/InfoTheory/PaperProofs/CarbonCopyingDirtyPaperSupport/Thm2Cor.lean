import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm2W
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.StateParams

/-!
# Consequences of the weighted-genie converse

* `thm2_F_bBeta`: Theorem 2(2), "in particular": `C₀ ≤ F(b_β)` when `β > -1` or `Q₁ = Q₂`
  (the choice `κ = 1`, `q = min(b_β, T)`, with `B(1, q) = F(q)` for `q ∈ (0, T]`).
* `cor_ts_optimal`: Corollary 1, first inclusion: if `g_β ≥ T` then `C₀ = ¼ log₂(T/N)`, given the
  achievability of time-shared Costa coding (`TSAchievability`, a cited input: Costa's
  dirty-paper coding used for each receiver on half of the block).
-/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- `B(1, q) = F(q)` for `0 < q ≤ T`. -/
theorem Bfun_one {P N q : ℝ} (hP : 0 < P) (hN : 0 < N) (hq : 0 < q) (hqT : q ≤ P + N) :
    Bfun P N 1 q = F2 P N q := by
  unfold Bfun F2
  have e4 : (1 + (1 : ℝ)) ^ 2 = 4 := by norm_num
  rw [e4]
  by_cases hlt : 4 * q < 4 * N
  · rw [if_pos hlt, if_pos (by linarith)]
    have hx : (1 + 1) / (2 * Real.sqrt 1) * (P + N + 1 * q) / (N + 4 / 4 * q) =
        (P + N + q) / (N + q) := by
      rw [Real.sqrt_one]; ring
    rw [hx]
  · rw [if_neg hlt]
    have hNq : N ≤ q := by linarith
    have hsq : Real.sqrt (1 * q * N) = Real.sqrt (N * q) := by rw [one_mul, mul_comm]
    rw [hsq, one_mul]
    rcases eq_or_lt_of_le hNq with heq | hlt2
    · -- `q = N`: both branches give `(T + N)/(2N)`
      subst heq
      rw [if_pos le_rfl, Real.sqrt_mul_self hN.le, show (2 : ℝ) * N = N + N by ring]
    · rw [if_neg (not_le.mpr hlt2)]
      rcases eq_or_lt_of_le hqT with heqT | hltT
      · -- `q = T`: `½ log₂(2T/(2√(NT))) = ¼ log₂(T/N)`
        subst heqT
        rw [if_neg (lt_irrefl _)]
        have hT : 0 < P + N := by linarith
        have hs1 : Real.sqrt (P + N) ^ 2 = P + N := Real.sq_sqrt hT.le
        have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
        have hsT : 0 < Real.sqrt (P + N) := Real.sqrt_pos.mpr hT
        have hx : (P + N + (P + N)) / (2 * Real.sqrt (N * (P + N))) =
            Real.sqrt ((P + N) / N) := by
          rw [Real.sqrt_mul hN.le, Real.sqrt_div hT.le,
            div_eq_div_iff (by positivity) hsN.ne']
          have : (P + N + (P + N)) * Real.sqrt N =
              Real.sqrt (P + N) * (2 * (Real.sqrt N * Real.sqrt (P + N))) := by
            have h2 : Real.sqrt (P + N) * (2 * (Real.sqrt N * Real.sqrt (P + N))) =
                2 * Real.sqrt N * Real.sqrt (P + N) ^ 2 := by ring
            rw [h2, hs1]; ring
          exact this
        rw [hx]
        simp only [Real.logb]
        rw [Real.log_sqrt (by positivity)]
        ring
      · rw [if_pos hltT]

/-- `F(min(b, T)) = F(b)` for `b ≥ 0`. -/
theorem F2_min_T {P N b : ℝ} (hP : 0 < P) (hN : 0 < N) (hb : 0 ≤ b) :
    F2 P N (min b (P + N)) = F2 P N b := by
  rcases le_total b (P + N) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold F2
    rw [if_neg (by linarith), if_neg (lt_irrefl _), if_neg (by linarith), if_neg (not_lt.mpr h)]

/-- `q_max(1) = b_β` for `β ∈ (-1, 1)`. -/
theorem qmax_one {Q1 Q2 β : ℝ} (hb1 : -1 < β) : qmax Q1 Q2 β 1 = bBeta Q1 Q2 β := by
  unfold qmax sigG bBeta
  rw [if_neg (fun h => by linarith [h.1])]
  congr 1
  ring

theorem bBeta_pos {Q1 Q2 β : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb1 : -1 < β) (hb2 : β < 1) :
    0 < bBeta Q1 Q2 β := by
  rw [← qmax_one hb1]
  exact (weighted_cov_identities h1 h2 hb1 hb2 one_pos).2.1

/-- **Theorem 2(2), in particular:** `C₀ ≤ F(b_β)` when `β ∈ (-1, 1)`, or `β = -1` and
`Q₁ = Q₂`. -/
theorem thm2_F_bBeta {P N Q1 Q2 β : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1) (h2 : 0 < Q2)
    (hb : (-1 < β ∧ β < 1) ∨ (β = -1 ∧ Q1 = Q2)) :
    C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) ≤ F2 P N (bBeta Q1 Q2 β) := by
  have hT : 0 < P + N := by linarith
  rcases hb with ⟨hb1, hb2⟩ | ⟨hbe, hQ⟩
  · have hbpos := bBeta_pos h1 h2 hb1 hb2
    set q := min (bBeta Q1 Q2 β) (P + N) with hq
    have hq0 : 0 < q := lt_min hbpos hT
    have hqm : q ≤ qmax Q1 Q2 β 1 := by rw [qmax_one hb1]; exact min_le_left _ _
    have := (thm2_weighted hP hN h1 h2 hb1 hb2 one_pos hq0 hqm).2
    rw [Bfun_one hP hN hq0 (min_le_right _ _), hq, F2_min_T hP hN hbpos.le] at this
    exact this
  · subst hbe; subst hQ
    have hb : bBeta Q1 Q1 (-1) = Q1 := by unfold bBeta; rw [if_pos ⟨rfl, rfl⟩]
    have hk : kappaStar Q1 Q1 = 1 := by unfold kappaStar; rw [div_self h1.ne', Real.sqrt_one]
    set q := min Q1 (P + N) with hq
    have hq0 : 0 < q := lt_min h1 hT
    have := (thm2_weighted_neg_one hP hN h1 h1 hq0 (min_le_left _ _)).2
    rw [hk, Bfun_one hP hN hq0 (min_le_right _ _), hq, F2_min_T hP hN h1.le] at this
    rw [hb]
    exact this

/-- Rate form of Theorem 2(3): every achievable rate is at most `F(g_β)` when `g_β ≥ N`. -/
theorem thm2_gm_rate {P N Q1 Q2 β : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1) (h2 : 0 < Q2)
    (hb1 : -1 ≤ β) (hb2 : β < 1) (hg : N ≤ gBeta Q1 Q2 β) {R : ℝ}
    (hR : Achievable 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) R) :
    R ≤ F2 P N (gBeta Q1 Q2 β) := by
  obtain ⟨hq0, hqle, -, hB⟩ := geometric_choice hP hN h1 h2 hb1 hb2 hg
  rw [← hB]
  have hk := kappaStar_pos h1 h2
  obtain ⟨hr1, hr2⟩ := rhoStar_mem hN hk hq0
  rw [← weightedRHS_rhoStar hP hN hk hq0]
  rcases eq_or_lt_of_le hb1 with hbe | hbl
  · subst hbe
    have hk2 : kappaStar Q1 Q2 ^ 2 = Q2 / Q1 := by
      unfold kappaStar; exact Real.sq_sqrt (by positivity)
    have hkQ : kappaStar Q1 Q2 * Q1 = Real.sqrt (Q1 * Q2) := by
      have := kappaStar_qmax_neg_one h1 h2
      rw [this]; unfold gBeta; ring
    exact thm2_rate_le_core hP hN hk le_rfl hq0 (by linarith) (by linarith) hr2
      (a := 0) (qm := Q1) (by ring) (by rw [hkQ]; ring)
      (by rw [hk2, div_mul_cancel₀ _ h1.ne']; ring) hR
  · obtain ⟨hσ, -, i1, i12, i2⟩ := weighted_cov_identities h1 h2 hbl hb2 hk
    have hqm := (kappaStar_qmax h1 h2 hbl hb2).1
    exact thm2_rate_le_core hP hN hk hσ.le hq0 (by rw [hqm]; exact hqle) (by linarith) hr2
      i1 i12 i2 hR

/-- **Cited input (time-sharing achievability).** Time-sharing two Costa dirty-paper codes, each
receiver served on half of the block with power `P`, achieves every rate below
`¼ log₂(1 + P/N)` (Costa 1983, *Writing on dirty paper*, IEEE Trans. Inf. Theory 29(3)). -/
def TSAchievability (P N Q1 Q2 β : ℝ) : Prop :=
  ∀ R, 0 ≤ R → R < 1 / 4 * logb 2 ((P + N) / N) →
    Achievable 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) R

/-- Non-vacuity of the cited input: its `R = 0` instance holds and is proved. -/
theorem tsAchievability_zero_instance {P : ℝ} (hP : 0 ≤ P) (N Q1 Q2 β : ℝ) :
    Achievable 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) 0 :=
  achievable_zero _ hP _ _

/-- **Corollary 1 (exact time-sharing optimality).** If `g_β ≥ T = P + N`, then
`C₀ = ¼ log₂(T/N)`, given the time-sharing achievability. -/
theorem cor_ts_optimal {P N Q1 Q2 β : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1) (h2 : 0 < Q2)
    (hb1 : -1 ≤ β) (hb2 : β < 1) (hg : P + N ≤ gBeta Q1 Q2 β)
    (hach : TSAchievability P N Q1 Q2 β) :
    C0 2 P (cov2 Q1 Q2 β) (fun _ => N.toNNReal) = 1 / 4 * logb 2 ((P + N) / N) := by
  have hF : F2 P N (gBeta Q1 Q2 β) = 1 / 4 * logb 2 ((P + N) / N) := by
    unfold F2
    rw [if_neg (by linarith), if_neg (not_lt.mpr hg)]
  have h0 : 0 ≤ 1 / 4 * logb 2 ((P + N) / N) := by
    apply mul_nonneg (by norm_num)
    apply Real.logb_nonneg one_lt_two
    rw [le_div_iff₀ hN]; linarith
  refine C0_eq_of h0 (fun R hR => ?_) hach
  rw [← hF]
  exact thm2_gm_rate hP hN h1 h2 hb1 hb2 (by linarith) hR

open Lean in
run_cmd do
  for decl in #[``Bfun_one, ``F2_min_T, ``qmax_one, ``bBeta_pos, ``thm2_F_bBeta,
      ``thm2_gm_rate, ``tsAchievability_zero_instance, ``cor_ts_optimal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
