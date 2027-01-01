import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.LowRate
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Moment
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Prefix
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Defs
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.ChannelAnalytics
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.ThreeMsgAndBzh
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.StreamingCut
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.GreedyAndTwoSlopeMgf
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.GlobalSeparation

/-!
# Anytime Capacity of the Binary Symmetric Channel With Feedback: Zero-Rate Threshold and Bounds

Top-level entry module exporting the kernel-verified theorems, lemmas, propositions, and
corollaries of the preprint *Anytime Capacity of the Binary Symmetric Channel With Feedback:
Zero-Rate Threshold and Bounds* (`paper/anytime-bsc-feedback-capacity/main.tex`), together
with a standard-axiom guard certifying that every exported declaration depends solely on
`propext`, `Classical.choice`, and `Quot.sound`.

## Numbered paper results
1. **Theorem 1** (`theorem_1_zero_rate`): Exact zero-rate anytime reliability threshold
   `α*(0⁺) = F₃(q)` and strict feedback separation `F₃(q) > D(q)/2 ≥ α*_nofb(0⁺)`.
2. **Lemma 1** (`lemma_1_three_msg`): Three-message feedback lower bound `P_f(n, 3) ≥ c_q 2^(-n F₃(q))`.
3. **Theorem 2** (`theorem_2a_streaming_cut`, `theorem_2b_gallager_tilt_strict`,
   `theorem_2b_gallager_tilt_eq_iff`, `theorem_2b_gallager_tilt_sharp`, `theorem_2b_tendsto_rho_x`,
   `theorem_2c_streaming_floor`): Age-weighted maximum-cut streaming code, strict Gallager-tilt
   dominance on `(0, 3]` with high-noise sharpness `ρ_x(q) → 3`, and sphere-packing floor down
   to `R₃(q) = E₀'(3) < R_crit(q)`.
4. **Corollary 1** (`corollary_1_sqrt_rate`): Explicit `O_q(√R)` zero-rate achievability bound.
5. **Lemma 2** (`lemma_2a_root_order`, `lemma_2b_root_order`): `ρ ∈ (0, 1)` dominance and root
   ordering `λ₂(θ) < min s (1-s)`.
6. **Proposition 1** (`proposition_1_greedy`): Greedy descending two-bin partitioning preserves
   both the half-cut and automatic-isolation invariants.
7. **Lemma 3** (`lemma_3_bzh_bound`): Self-contained BZH straight-line upper bound
   `E_f(q, R) ≤ E_BZH(q, R)`.
8. **Theorem 8 (analytic core, Appendix D)** (`theorem_8_analytic_core`): Global strict
   separation `R_BZH(θ) < R_WC(θ)` for all `q ∈ (0, 1/2)` and `θ ∈ (0, F₃(q))`.
9. **Theorem 3 and Proposition 1**: Packet moment bound for maximal cuts and greedy scans.
10. **Theorem 4**: Individual-sequence prefix guarantee for all strict stack rates.
11. **Theorem 5**: Focusing floor, near-capacity slope bounds, both noise limits.
12. **Theorem 6**: Linear deficit with quadratic remainder, exact stack-family
    limit, slope comparison and endpoint separation.
13. **Theorem 7**: Combined converse and scalar prefix obstruction.
14. **Theorem 8**: Strict operational separation on the full open rate interval.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacity

open InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

/-- **Theorem 1** (Zero-Rate Threshold and Strict Feedback Separation). -/
theorem theorem_1_zero_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (Filter.Tendsto (anytimeReliability q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F3_bsc q)) ∧
     (∀ α : ℝ, 0 < α → α < F3_bsc q → 0 < anytimeCapacity q α) ∧
     (∀ α : ℝ, F3_bsc q < α → anytimeCapacity q α = 0)) ∧
    ((∀ R α : ℝ, IsAnytimeAchievableNoFeedback q R α → α ≤ D_bsc q / 2) ∧
     D_bsc q / 2 < F3_bsc q ∧
     (∀ α : ℝ, D_bsc q / 2 < α → anytimeCapacityNF q α = 0) ∧
     (∀ α : ℝ, D_bsc q / 2 < α → α < F3_bsc q →
       anytimeCapacityNF q α = 0 ∧ 0 < anytimeCapacity q α)) :=
  thm_zero_rate hq0 hq1

/-- **Lemma 1** (Three-Message Feedback Lower Bound). -/
theorem lemma_1_three_msg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) ≤ P_f q n 3 :=
  lem_three_msg hq0 hq1

/-- **Theorem 2(a)** (Age-Weighted Maximum-Cut Streaming Code). -/
theorem theorem_2a_streaming_cut {q ρ s R α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (hR0 : 0 < R) (hR1 : R < 1) (hα0 : 0 < α) (hα_lt : α < E_cut q ρ s - ρ * R) :
    IsAnytimeAchievableIndivPrefix q R α :=
  thm_streaming_cut_a hq0 hq1 hρ0 hs0 hs1 hR0 hR1 hα0 hα_lt

/-- **Theorem 2(b)** (Strict Gallager-Tilt Dominance on `(0, 3]` for `q ∈ (0, 1/2)`). -/
theorem theorem_2b_gallager_tilt_strict {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3) :
    A_cut q (ρ / (1 + ρ)) < B_cut q ρ (ρ / (1 + ρ)) ∧
      B_cut q ρ (ρ / (1 + ρ)) = (2 : ℝ) ^ (-E0_bsc q ρ) ∧
      E_cut q ρ (ρ / (1 + ρ)) = E0_bsc q ρ :=
  gallager_tilt_strict_lt hq0 hq1 hρ0 hρ3

/-- **Theorem 2(b)** (Gallager-Tilt Equality Characterization `q = 1/2`). -/
theorem theorem_2b_gallager_tilt_eq_iff {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3) :
    A_cut q (ρ / (1 + ρ)) = B_cut q ρ (ρ / (1 + ρ)) ↔ q = 1 / 2 :=
  gallager_tilt_eq_iff hq0 hq1 hρ0 hρ3

/-- **Theorem 2(b)** (Sharpness of `ρ = 3`: Failure for `ρ > 3` Near `q = 1/2`). -/
theorem theorem_2b_gallager_tilt_sharp {ρ : ℝ} (hρ3 : 3 < ρ) :
    ∃ δ > 0, ∀ q : ℝ, 1 / 2 - δ < q → q < 1 / 2 →
      B_cut q ρ (ρ / (1 + ρ)) < A_cut q (ρ / (1 + ρ)) :=
  gallager_tilt_sharp_gt3 hρ3

/-- **Theorem 2(b)** (High-Noise Crossing Limit `lim_{q ↑ 1/2} ρ_x(q) = 3`). -/
theorem theorem_2b_tendsto_rho_x :
    Filter.Tendsto rho_x_bsc (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 3) :=
  tendsto_rho_x_at_half

/-- **Theorem 2(c)** (Sphere-Packing Floor Down to `R₃(q) = E₀'(3)` and Threshold Ordering). -/
theorem theorem_2c_streaming_floor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∀ R : ℝ, 0 < R → R < C_bsc q → E_le3_bsc q R ≤ anytimeReliability q R) ∧
    (R_tan_bsc q < R_3 q ∧ R_3 q < R_crit q) ∧
    (∀ R : ℝ, R_3 q ≤ R → R < C_bsc q →
      E_sp q R ≤ anytimeReliability q R ∧ E_f_bsc q R ≤ E_sp q R) :=
  thm_streaming_cut_c hq0 hq1

/-- **Corollary 1** (`O_q(√R)` Zero-Rate Achievability). -/
theorem corollary_1_sqrt_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ R_max > 0, ∃ C_q > 0, ∀ R : ℝ, 0 < R → R < R_max →
      0 ≤ F3_bsc q - anytimeReliability q R ∧
      F3_bsc q - anytimeReliability q R ≤
        (2 * L_bsc q / Real.sqrt (27 * Real.log 2)) * Real.sqrt R + C_q * R :=
  cor_sqrt_rate hq0 hq1

/-- **Lemma 2(a)** (`ρ ∈ (0, 1)` Dominance `g'(1/2) < 0` and `B(ρ, s) > A(s)`). -/
theorem lemma_2a_root_order {q ρ s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    A_cut q s < B_cut q ρ s ∧ E_cut q ρ s = -InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.log2 (B_cut q ρ s) :=
  lem_root_order_a hq0 hq1 hρ0 hρ1 hs0 hs1

/-- **Lemma 2(b)** (Existence and Root Ordering `λ₁(θ) ≤ λ₂(θ) < 1/2`). -/
theorem lemma_2b_root_order {q ρ s θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (hθ0 : 0 < θ) (hθE : θ < E_cut q ρ s) :
    θ < D_bsc q ∧ lambda2_bsc q θ < s ∧ s + lambda2_bsc q θ < 1 :=
  lem_root_order_b hq0 hq1 hρ0 hs0 hs1 hθ0 hθE

/-- **Proposition 1** (Greedy Descending Two-Bin Partitioning Invariants). -/
theorem proposition_1_greedy {M : Type*} [Fintype M] [DecidableEq M]
    (w : M → ℝ) (hw : ∀ v, 0 < w v) :
    IsValidCut w (greedyCut w) :=
  prop_greedy w hw

/-- **Lemma 3** (Self-Contained BZH Straight-Line Upper Bound `E_f(q, R) ≤ E_BZH(q, R)`). -/
theorem lemma_3_bzh_bound {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR0 : 0 < R) (hRC : R < C_bsc q) :
    E_f_bsc q R ≤ E_BZH_bsc q R :=
  lem_bzh_bound hq0 hq1 hR0 hRC

/-- **Theorem 8 (analytic core, Appendix D)** (`R_BZH(θ) < R_WC(θ)` for all `θ ∈ (0, F₃(q))`). -/
theorem theorem_8_analytic_core {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθF : θ < F3_bsc q) :
    R_BZH_bsc q θ < R_WC_bsc q θ :=
  R_BZH_lt_R_WC hq0 hq1 hθ0 hθF

/-- Theorem 3 for the deterministic posterior maximum cut. The bound holds for
every truncation, including the contribution from paths that have not stopped. -/
theorem theorem_3_two_slope_mgf {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]
    {q ρ s θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) (hsρ : s ≤ ρ)
    (hθ : 0 < θ) (hE : θ < E_cut q ρ s)
    (A : M → ℝ) (hA : ∀ i, ell_bsc q ≤ A i)
    (cut : Weights M → M → Bool)
    (hcut : ∀ w : Weights M, ∀ alt : M → Bool,
      let W := fun i => w.val i ^ (s/ρ)
      cutWeight (fun u v => if u = v then 0 else W u * W v) alt ≤
      cutWeight (fun u v => if u = v then 0 else W u * W v) (cut w))
    (u : M) (π : Weights M) :
    PacketMomentLE q θ hq hq' A cut u π
      (momentCoeff s (lambda2_bsc q θ) (ell_bsc q) (A u) * max 1 ((rival (s/ρ) u π)^ρ)) :=
  packet_mgf hq hq' hρ hs hs1 hsρ hθ hE A hA cut (fun w =>
    maxCut_isValidCut _ (fun i => Real.rpow_pos_of_pos (w.property i) _) _ (hcut w)) u π

theorem proposition_1_greedy_mgf {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]
    {q ρ s θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) (hsρ : s ≤ ρ)
    (hθ : 0 < θ) (hE : θ < E_cut q ρ s)
    (A : M → ℝ) (hA : ∀ i, ell_bsc q ≤ A i)
    (u : M) (π : Weights M) :
    PacketMomentLE q θ hq hq' A (fun w => greedyCut (fun i => w.val i ^ (s/ρ))) u π
      (momentCoeff s (lambda2_bsc q θ) (ell_bsc q) (A u) * max 1 ((rival (s/ρ) u π)^ρ)) :=
  packet_mgf hq hq' hρ hs hs1 hsρ hθ hE A hA _ (fun w =>
    prop_greedy _ (fun i => Real.rpow_pos_of_pos (w.property i) _)) u π

theorem theorem_4_positive {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hθ : 0 < θ) (hF : θ < F3_bsc q) : 0 < R_WC_bsc q θ :=
  (stack_bounds hq0 hq1 hθ hF).2.1

theorem theorem_5a_floor {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hθ : 0 < θ) (h3 : θ ≤ E0_bsc q 3) :
    (1 - 2 * lambda2_bsc q θ) / (1 - lambda2_bsc q θ + (lambda2_bsc q θ)^2) *
      C_focus q θ ≤ R_WC_bsc q θ :=
  focusing_ratio hq0 hq1 hθ h3

theorem theorem_6b_dominance {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2) :
    max 8 (L_bsc q / 2 - 1) < rhoStar_bsc q ∧
    5 * (L_bsc q)^2 / (54 * F3_bsc q * Real.log 2) < rhoStar_bsc q ∧
    rhoStar_bsc q = F3_bsc q / R_0_bsc q :=
  stack_slope_dominance hq0 hq1

theorem theorem_7_combined {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hRC : R < C_bsc q) :
    anytimeReliability q R ≤ prefixTransform (E_f_bsc q) R ∧
    prefixTransform (E_f_bsc q) R = min (F3_bsc q) (E_focus q R) ∧
    prefixTransform (E_BZH_bsc q) R = min (F3_bsc q) (E_focus q R) ∧
    (R < R_0_bsc q → F3_bsc q < E_focus q R) ∧
    (R ≤ R_0_bsc q → prefixTransform (E_BZH_bsc q) R = F3_bsc q) :=
  combined_converse hq0 hq1 hR hRC

theorem theorem_7b_scalar {U : ℝ → ℝ} {F R₁ K R : ℝ}
    (hK : 0 < K) (hU : U 0 ≤ F) (hline : ∀ r ∈ Set.Icc 0 R₁, F - K * r ≤ U r)
    (hR : 0 < R) (hmax : R ≤ min R₁ (F / K)) :
    prefixTransform U R = U 0 :=
  prefixTransform_flat hK hU hline hR hmax

theorem theorem_8_from_stack {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hRC : R < C_bsc q)
    (hstack : ∀ t, 0 < t → t < F3_bsc q → R_WC_bsc q t ≤ anytimeCapacity q t) :
    E_BZH_bsc q R < anytimeReliability q R ∧ E_f_bsc q R ≤ E_BZH_bsc q R :=
  separation_from_stack hq0 hq1 hR hRC hstack

theorem theorem_4_stack {q θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hθ : 0 < θ) (hF : θ < F3_bsc q) :
    0 < R_WC_bsc q θ ∧
    (∀ R : ℝ, 0 < R → R < R_WC_bsc q θ → IsAnytimeAchievableIndivPrefix q R θ) ∧
    R_WC_bsc q θ ≤ anytimeCapacity q θ :=
  stack_code hq hq' hθ hF

theorem theorem_5a_focusing {q θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hθ : 0 < θ) (h3 : θ ≤ E0_bsc q 3) :
    R_WC_bsc q θ ≤ anytimeCapacity q θ ∧
    (1 - 2 * lambda2_bsc q θ) / (1 - lambda2_bsc q θ + (lambda2_bsc q θ)^2) *
      C_focus q θ ≤ R_WC_bsc q θ :=
  ⟨(stack_code hq hq' hθ (h3.trans_lt (high_domain hq hq' (by norm_num : (0 : ℝ) < 3)
    le_rfl).2.1)).2.2, focusing_ratio hq hq' hθ h3⟩

theorem theorem_8_separation {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hRC : R < C_bsc q) :
    E_BZH_bsc q R < anytimeReliability q R ∧ E_f_bsc q R ≤ E_BZH_bsc q R :=
  separation_from_stack hq0 hq1 hR hRC (fun _ h h' => (stack_code hq0 hq1 h h').2.2)


theorem proposition_1_scan (m : ℕ) (w : Fin m → ℝ) :
    (scanGreedy m w).side = greedyAssign m w ∧ (scanGreedy m w).ops = 2*m :=
  ⟨(scanGreedy_spec m w).1,(scanGreedy_spec m w).2.1⟩

/-- Combining the ordinary balanced mergesort recurrence with the exact
post-sort scan. The supplied comparison budget charges at most m comparisons
to merge lists with m elements in total. -/
theorem proposition_1_total_ops (C : ℕ → ℕ) (base : ∀ m, m ≤ 1 → C m = 0)
    (merge : ∀ m, 1 < m → C m ≤ C (m/2) + C (m-m/2) + m)
    (m : ℕ) (w : Fin m → ℝ) :
    C m + (scanGreedy m w).ops ≤ m * (Nat.clog 2 m + 2) := by
  have bound : ∀ k n : ℕ, n ≤ 2^k → C n ≤ n*k := by
    intro k
    induction k with
    | zero =>
      intro n hn
      rw [base n (by simpa using hn)]
      exact Nat.zero_le _
    | succ k ih =>
      intro n hn
      rw [pow_succ] at hn
      by_cases h : n ≤ 1
      · rw [base n h]; exact Nat.zero_le _
      refine (merge n (by omega)).trans ?_
      have hx := ih (n/2) (by omega)
      have hy := ih (n-n/2) (by omega)
      rw [Nat.sub_mul] at hy
      rw [Nat.mul_succ]
      have hz := Nat.mul_le_mul_right k (show n/2 ≤ n by omega)
      omega
  rw [(scanGreedy_spec m w).2.1,Nat.mul_add,mul_comm 2 m]
  exact Nat.add_le_add_right (bound _ _ (Nat.le_pow_clog (by decide : 1 < 2) m)) _

open Filter Topology

theorem theorem_5b_slope {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    C_bsc q / loss q ≤ liminf (slopeAt q) (𝓝[<] (C_bsc q)) ∧
    liminf (slopeAt q) (𝓝[<] (C_bsc q)) ≤ limsup (slopeAt q) (𝓝[<] (C_bsc q)) ∧
    limsup (slopeAt q) (𝓝[<] (C_bsc q)) ≤ 2*C_bsc q/V_bsc q :=
  slope_sandwich hq hq'

theorem theorem_5b_comparison {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    (V_bsc q/(2*C_bsc q) + C_bsc q/E0_bsc q 1)⁻¹ < C_bsc q / loss q ∧
    (V_bsc q/(2*C_bsc q) + C_bsc q/C1_bsc q)⁻¹ = C_bsc q / loss q ∧
    C_bsc q / loss q = 2*C_bsc q*C1_bsc q/(V_bsc q*C1_bsc q + 2*(C_bsc q)^2) ∧
    (C_bsc q / loss q)/(2*C_bsc q/V_bsc q) = highRatio q ∧
    highRatio q = (1 + 2*(C_bsc q)^2/(V_bsc q*C1_bsc q))⁻¹ :=
  slope_comparison hq hq'

theorem theorem_5b_limits :
    Tendsto highRatio (𝓝[<] (1/2)) (𝓝 (4/5)) ∧ Tendsto highRatio (𝓝[>] 0) (𝓝 0) :=
  ⟨ratio_half,ratio_zero⟩

theorem theorem_6a_deficit {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in 𝓝[>] (0:ℝ),
      0 ≤ F3_bsc q - anytimeReliability q R ∧
      F3_bsc q - anytimeReliability q R ≤ 5*(L_bsc q)^2/(54*F3_bsc q*Real.log 2)*R+c*R^2 :=
  Low.deficit hq hq'

theorem theorem_6a_exact {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (fun θ => (F3_bsc q-θ)/R_WC_bsc q θ) (𝓝[<] (F3_bsc q))
      (𝓝 (5*(L_bsc q)^2/(54*F3_bsc q*Real.log 2))) :=
  Low.exact_limit hq hq'

theorem theorem_6c_endpoints {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    (∀ᶠ R in 𝓝[>] (0:ℝ), E_BZH_bsc q R < anytimeReliability q R ∧ E_f_bsc q R ≤ E_BZH_bsc q R) ∧
    (∀ᶠ R in 𝓝[<] (C_bsc q), E_BZH_bsc q R < anytimeReliability q R ∧ E_f_bsc q R ≤ E_BZH_bsc q R) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (C_bsc_pos hq hq'))] with R h h'
    exact theorem_8_separation hq hq' h h'
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (C_bsc_pos hq hq'))] with R h h'
    exact theorem_8_separation hq hq' h' h

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.AnytimeBscFeedbackCapacity
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked < 33 then
    throwError "AnytimeBscFeedbackCapacity axiom guard found only {checked} theorems (expected ≥ 33)."
  logInfo m!"AnytimeBscFeedbackCapacity axiom guard passed for {checked} exported theorems."

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacity
