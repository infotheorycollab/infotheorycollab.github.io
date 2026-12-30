import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrier
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.IndexZero

/-!
# Theorem 1: Exact Three-User Stability Region for Bernoulli and Geometric Arrivals

Conditional reductions for Theorem 1 (`thm:main-3user`) of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Part 1: Strict interior positive correlation `Cov_{S₁}(I₂, I₃) > 0` and strict
  decoupling gap `μ₁ < μ₁^ind` (whenever `p₁ ∈ (0, 1)`) for both Bernoulli and
  Geometric arrivals across Branch 1 (and symmetrically Branch 2), given the
  analytic domain, kernel-boundary data, and continued stationary PGF.
- Part 2: Fixed-`p` decoupling outer bound `Λ₃(p) ⊆ Λ̂₃(p) ⊆ M₃` for every
  `p ∈ [0, 1]³` given the conditional dominant-region inclusions.
- Part 3: Resolution of the 1979 Tsybakov–Mikhailov conjecture at `N = 3`:
  `S_ALOHA^(3) = M₃` follows from the same dominant-region inclusions
  and the dominance characterization.
-/

noncomputable section

open Real Complex Set Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-! ### Part 1: Strict Interior Positive Correlation and Decoupling Gap -/

/-- Branch-1 core theorem of Theorem 1(1): combining Lemma 3 (`lemma3_canonical_weight`),
Theorem 2 (`thm2_part1_pole_margin`, `thm2_part2_bernoulli`, `thm2_part2_geometric`),
the harmonic barrier principle (`KW.harmonic_strict_barrier`), and Proposition 1(3)
(`prop1_part3_ratio_iff`, `prop1_part3_cov_iff_mu1`) yields `Cov(I₂, I₃) > 0` and
(for `p₁ > 0`) `μ₁ < μ₁^ind`. -/
theorem thm1_part1_branch1 {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (S : StationaryQuadrants P)
    (D : SymmetricJordanDomain) (KW : KelloggWarschawskiInput D)
    (hx2_gt1 : 1 < D.x2) (hx2_lt : D.x2 < P.xEq law)
    (hclosure_sub : closure D.Ω ⊆ {z : ℂ | ‖z‖ ≤ D.x2})
    (yOfX : ℂ → ℝ)
    (hBoundary : Params3.SmoothKernelBoundary P law D yOfX)
    (H2hat : ℂ → ℂ)
    (hH2_diff : DifferentiableOn ℂ H2hat D.Ω)
    (hH2_cont : ContinuousOn H2hat (closure D.Ω))
    (hH2_real : ∀ t ∈ Set.Icc D.x1 D.x2, (H2hat (t : ℂ)).im = 0)
    (hH2_zero : H2hat 0 = 0)
    (hH2_one : H2hat 1 = ((S.pi10 / S.pi00 : ℝ) : ℂ))
    (hH2_bc : ∀ x ∈ D.Γ, (P.bcCoeff x (yOfX x : ℂ) * H2hat x).im =
      (P.bcRhs x (yOfX x : ℂ)).im) :
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  -- Step 1: Obtain canonical weight `W` from Lemma 3.
  rcases P.lemma3_canonical_weight hB1 law D KW yOfX hBoundary with
    ⟨W, hW_diff, -, hW_cont, hW_ne, hW_real, hW_one, hW_phase⟩
  -- Step 2: Obtain pole-margin properties of `H2Ind` from Theorem 2(1).
  rcases P.thm2_part1_pole_margin hB1 law hx2_gt1 hx2_lt S with
    ⟨hg_pos, hg_lt, hxeq_inv_lt, hH2ind_zero, hH2ind_one, hH2ind_den_ne, hH2ind_diff, hH2ind_cont⟩
  have hΩ_sub_ball : D.Ω ⊆ {z : ℂ | ‖z‖ < (P.gInd law)⁻¹} := by
    intro z hz
    have hle : ‖z‖ ≤ D.x2 := hclosure_sub (subset_closure hz)
    have hx2_pos : 0 < D.x2 := by linarith
    have hx2_lt_ginv : D.x2 < (P.gInd law)⁻¹ :=
      (lt_inv_comm₀ hg_pos hx2_pos).mp (lt_trans hg_lt hxeq_inv_lt)
    exact lt_of_le_of_lt hle hx2_lt_ginv
  -- Step 3: Define `g(z) = W(z) * (H2Ind(z) - H2hat(z))`.
  let g : ℂ → ℂ := fun z => W z * (P.H2Ind law z - H2hat z)
  have hg_diff : DifferentiableOn ℂ g D.Ω :=
    hW_diff.mul ((hH2ind_diff.mono hΩ_sub_ball).sub hH2_diff)
  have hg_cont : ContinuousOn g (closure D.Ω) :=
    hW_cont.mul ((hH2ind_cont.mono hclosure_sub).sub hH2_cont)
  have hg_real : ∀ t ∈ Set.Icc D.x1 D.x2, (g (t : ℂ)).im = 0 := by
    intro t ht
    dsimp only [g]
    have hWi : (W (t : ℂ)).im = 0 := (hW_real t ht).1
    have hHi : (H2hat (t : ℂ)).im = 0 := hH2_real t ht
    have hIndi : (P.H2Ind law (t : ℂ)).im = 0 := by
      cases law with
      | bernoulli =>
        unfold Params3.H2Ind
        have : ((P.q2Ind : ℂ) * (t : ℂ)) /
            ((P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) * (1 - (P.gInd .bernoulli : ℂ) * (t : ℂ))) =
            (((P.q2Ind * t) / (P.p2 * (1 - P.lam2) * (1 - P.gInd .bernoulli * t)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this]; exact Complex.ofReal_im _
      | geometric =>
        unfold Params3.H2Ind
        have : ((P.q2Ind : ℂ) * (t : ℂ)) /
            ((P.p2 : ℂ) * (1 - (P.gInd .geometric : ℂ) * (t : ℂ))) =
            (((P.q2Ind * t) / (P.p2 * (1 - P.gInd .geometric * t)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this]; exact Complex.ofReal_im _
    simp [Complex.mul_im, hWi, hHi, hIndi]
  have hg_zero : g 0 = 0 := by
    dsimp only [g]; rw [hH2ind_zero, hH2_zero, sub_self, mul_zero]
  -- Step 4: Verify `Im g(x) > 0` for all `x ∈ D.Γ` using Theorem 2(2).
  have hg_im_pos : ∀ x ∈ D.Γ, 0 < (g x).im := by
    intro x hx
    dsimp only [g]
    rw [hW_phase x hx]
    have hx_cl : x ∈ closure D.Ω := frontier_subset_closure (D.hΓ_sub hx)
    have hWx_pos : 0 < ‖W x‖ := norm_pos_iff.mpr (hW_ne x hx_cl)
    rcases hBoundary.parameter x (D.hΓ_sub hx) with ⟨hy0, hylt, hR⟩
    have hxim : 0 < x.im := D.hΓ_im_pos x hx
    have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
    have hy1 : yOfX x < 1 := lt_of_lt_of_le hylt (P.yMax_le_one law)
    have hre_pos : 0 < (P.bcCoeff x (yOfX x : ℂ)).re :=
      P.lemma3_re_coeff_pos hB1 law hxim hy0 hylt hR
    have hc_ne : P.bcCoeff x (yOfX x : ℂ) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hre_pos; linarith
    have hcx_pos : 0 < ‖P.bcCoeff x (yOfX x : ℂ)‖ := norm_pos_iff.mpr hc_ne
    have hscale : 0 < ‖W x‖ / ‖P.bcCoeff x (yOfX x : ℂ)‖ := div_pos hWx_pos hcx_pos
    apply mul_pos hscale
    have hcv_ne := (P.cv_sub_s2u_im_pos x (y := yOfX x) hxim).2.2
    have hden_g_ne : (1 : ℂ) - (P.gInd law : ℂ) * x ≠ 0 := hH2ind_den_ne x (hclosure_sub hx_cl)
    cases law with
    | bernoulli =>
      have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
      have h1ml2c : (1 : ℂ) - (P.lam2 : ℂ) ≠ 0 := by exact_mod_cast h1ml2.ne'
      have hfac2_ne : (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)) ≠ 0 := by
        intro h0
        have heq : (P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) * (1 - (P.gInd .bernoulli : ℂ) * x) =
            x * (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)) := by
          unfold Params3.gInd; push_cast
          field_simp [hx_ne, Complex.ofReal_ne_zero.mpr P.hp2_pos.ne', h1ml2c]; ring
        rw [h0, mul_zero] at heq
        have hnz : (P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) * (1 - (P.gInd .bernoulli : ℂ) * x) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hp2_pos.ne') h1ml2c) hden_g_ne
        exact hnz heq
      exact (P.thm2_part2_bernoulli hB1 S hxim hy0 hy1 hR (H2hat x) (hH2_bc x hx)
        (mul_ne_zero hcv_ne hfac2_ne)).2
    | geometric =>
      have hfac2_ne : (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * (x⁻¹ - 1)) ≠ 0 := by
        intro h0
        have heq : (P.p2 : ℂ) * (1 - (P.gInd .geometric : ℂ) * x) =
            x * (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * (x⁻¹ - 1)) := by
          unfold Params3.gInd; push_cast
          field_simp [hx_ne, Complex.ofReal_ne_zero.mpr P.hp2_pos.ne']; ring
        rw [h0, mul_zero] at heq
        have hnz : (P.p2 : ℂ) * (1 - (P.gInd .geometric : ℂ) * x) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hp2_pos.ne') hden_g_ne
        exact hnz heq
      exact (P.thm2_part2_geometric hB1 S hxim hy0 hy1 hR (H2hat x) (hH2_bc x hx)
        (mul_ne_zero hcv_ne hfac2_ne)).2
  -- Step 5: Apply the harmonic strict barrier principle to get `(g 1).re > 0`.
  have hg1_pos : 0 < (g 1).re :=
    KW.harmonic_strict_barrier g hg_diff hg_cont hg_real hg_zero hg_im_pos
  have hratio_lt : S.pi10 / S.pi00 < P.q2Ind / (P.p2 - P.q2Ind) := by
    dsimp only [g] at hg1_pos
    rw [hW_one, one_mul, hH2ind_one, hH2_one] at hg1_pos
    simp only [Complex.sub_re, Complex.ofReal_re] at hg1_pos
    linarith
  -- Step 6: Conclude `Cov(I₂, I₃) > 0` and `μ₁ < μ₁^ind` via Proposition 1(3).
  have hcov_pos : 0 < S.covI2I3 := (prop1_part3_ratio_iff hB1 S).2.1.mpr hratio_lt
  refine ⟨hcov_pos, fun hp1 => ?_⟩
  exact (prop1_part3_cov_iff_mu1 hp1 (Or.inl hB1) S).1.mpr hcov_pos

/-- Symmetric Branch-2 version of Theorem 1(1), obtained directly by swapping users 2 and 3. -/
theorem thm1_part1_branch2 {P : Params3} (hB2 : P.Branch2) (law : ArrivalLaw)
    (S : StationaryQuadrants P)
    (D : SymmetricJordanDomain) (KW : KelloggWarschawskiInput D)
    (hx2_gt1 : 1 < D.x2) (hx2_lt : D.x2 < P.swap23.xEq law)
    (hclosure_sub : closure D.Ω ⊆ {z : ℂ | ‖z‖ ≤ D.x2})
    (yOfX : ℂ → ℝ)
    (hBoundary : Params3.SmoothKernelBoundary P.swap23 law D yOfX)
    (H3hat : ℂ → ℂ)
    (hH3_diff : DifferentiableOn ℂ H3hat D.Ω)
    (hH3_cont : ContinuousOn H3hat (closure D.Ω))
    (hH3_real : ∀ t ∈ Set.Icc D.x1 D.x2, (H3hat (t : ℂ)).im = 0)
    (hH3_zero : H3hat 0 = 0)
    (hH3_one : H3hat 1 = ((S.pi01 / S.pi00 : ℝ) : ℂ))
    (hH3_bc : ∀ x ∈ D.Γ, (P.swap23.bcCoeff x (yOfX x : ℂ) * H3hat x).im =
      (P.swap23.bcRhs x (yOfX x : ℂ)).im) :
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  have hB1' : P.swap23.Branch1 := P.branch1_swap23.mpr hB2
  have hres := thm1_part1_branch1 hB1' law S.swap23 D KW hx2_gt1 hx2_lt hclosure_sub
    yOfX hBoundary H3hat hH3_diff hH3_cont hH3_real hH3_zero hH3_one hH3_bc
  have hcov_eq : S.swap23.covI2I3 = S.covI2I3 := by
    unfold StationaryQuadrants.covI2I3 StationaryQuadrants.rho2 StationaryQuadrants.rho3
      StationaryQuadrants.swap23
    ring
  have hmu1_eq : S.swap23.mu1 = S.mu1 := by
    unfold StationaryQuadrants.mu1 StationaryQuadrants.swap23 Params3.swap23
    ring
  rw [hcov_eq, hmu1_eq, swap23_mu1Ind] at hres
  exact hres

/-! ### Parts 2 and 3: Fixed-`p` Outer Bound and Tsybakov–Mikhailov Resolution `S_ALOHA^(3) = M₃` -/

/-- Whenever `μ₁ ≤ μ₁^ind` holds for a point `(λ₁, λ₂, λ₃)` with `0 ≤ λ₁ < μ₁`
and `(λ₂, λ₃)` on Branch 1 or Branch 2 (so `0 < q₂ < p₂`, `0 < q₃ < p₃`),
the vector `(λ₁, λ₂, λ₃)` lies in `Λ̂₃(p)`. -/
lemma mem_hatLambda3_of_mu1_le {P : Params3} (hB : P.Branch1 ∨ P.Branch2)
    (S : StationaryQuadrants P) {lam1 : ℝ} (hlam1_nonneg : 0 ≤ lam1)
    (hlam1_lt : lam1 ≤ P.mu1Ind) :
    (fun i : Fin 3 => ![lam1, P.lam2, P.lam3] i) ∈
      hatLambda (fun i : Fin 3 => ![P.p1, P.p2, P.p3] i) := by
  have hbounds : 0 < P.q2Ind ∧ P.q2Ind < P.p2 ∧ 0 < P.q3Ind ∧ P.q3Ind < P.p3 ∧
      P.a2 = P.q2Ind * (1 - P.q3Ind) ∧ P.a3 = P.q3Ind * (1 - P.q2Ind) ∧
      P.mu1Ind = P.p1 * (1 - P.q2Ind) * (1 - P.q3Ind) := by
    rcases hB with hB1 | hB2
    · rcases prop1_part2 hB1 S with
        ⟨_, _, _, _, _, _, _, _, hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, _, _, _, _, hmu1_eq⟩
      exact ⟨hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, hmu1_eq⟩
    · have hB1' : P.swap23.Branch1 := P.branch1_swap23.mpr hB2
      rcases prop1_part2 hB1' S.swap23 with
        ⟨_, _, _, _, _, _, _, _, hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, _, _, _, _, hmu1_eq⟩
      have hq2' : P.swap23.q2Ind = P.q3Ind := by
        unfold Params3.q2Ind Params3.q3Ind; rw [swap23_xMinusInd]; rfl
      have hq3' : P.swap23.q3Ind = P.q2Ind := by
        unfold Params3.q2Ind Params3.q3Ind; rw [swap23_xMinusInd]; rfl
      rw [hq2'] at hq2_pos hq2_lt ha2_eq ha3_eq hmu1_eq
      rw [hq3'] at hq3_pos hq3_lt ha2_eq ha3_eq hmu1_eq
      rw [swap23_mu1Ind] at hmu1_eq
      dsimp only [Params3.swap23] at hmu1_eq
      exact ⟨hq3_pos, hq3_lt, hq2_pos, hq2_lt, ha3_eq, ha2_eq, by linarith⟩
  rcases hbounds with ⟨hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, hmu1_eq⟩
  refine ⟨fun i => by fin_cases i <;> dsimp <;> linarith [P.hlam2_pos, P.hlam3_pos],
    ![P.p1, P.q2Ind, P.q3Ind], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨P.hp1_nonneg, le_rfl⟩
    · exact ⟨hq2_pos.le, hq2_lt.le⟩
    · exact ⟨hq3_pos.le, hq3_lt.le⟩
  · intro i
    fin_cases i
    · change lam1 ≤ ![P.p1, P.q2Ind, P.q3Ind] 0 *
        ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![P.p1, P.q2Ind, P.q3Ind] j)
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]
      simp; linarith
    · change P.lam2 ≤ ![P.p1, P.q2Ind, P.q3Ind] 1 *
        ∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - ![P.p1, P.q2Ind, P.q3Ind] j)
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)]
      simp; rw [P.lam2_eq, ha2_eq]; unfold Params3.q1; ring_nf; exact le_rfl
    · change P.lam3 ≤ ![P.p1, P.q2Ind, P.q3Ind] 2 *
        ∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - ![P.p1, P.q2Ind, P.q3Ind] j)
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      simp; rw [P.lam3_eq, ha3_eq]; unfold Params3.q1; ring_nf; exact le_rfl

/-- Theorem 1(2) & (3) (`thm:main-3user`): whenever every dominant-system region
satisfies `R_k(p) ⊆ Λ̂_N(p)` for all `p ∈ [0, 1]^N`, we obtain
`Λ_N(p) ⊆ Λ̂_N(p) ⊆ M_N` for every `p ∈ [0, 1]^N`, and
`S_ALOHA^(N) = M_N`. -/
theorem thm1_parts2_and_3 {N : ℕ} (Dom : SzpankowskiDominanceInput N)
    (hdom : ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      ∀ k : Fin N, Dom.R_dom k p ⊆ hatLambda p) :
    (∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      Dom.Lambda p ⊆ hatLambda p ∧ hatLambda p ⊆ regionM N) ∧
    regionSALOHA Dom = regionM N := by
  have hpart2 : ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      Dom.Lambda p ⊆ hatLambda p ∧ hatLambda p ⊆ regionM N := by
    intro p hp
    have hUnion : (⋃ k : Fin N, Dom.R_dom k p) ⊆ hatLambda p :=
      Set.iUnion_subset fun k => hdom p hp k
    have hcl : closure (⋃ k : Fin N, Dom.R_dom k p) ⊆ hatLambda p :=
      closure_minimal hUnion (hatLambda_isClosed fun i => (hp i).1)
    exact ⟨(Dom.szpankowski_upper p hp).trans hcl, hatLambda_subset_regionM hp⟩
  refine ⟨hpart2, Set.Subset.antisymm ?_ ?_⟩
  · -- `S_ALOHA^(N) ⊆ M_N`
    refine closure_minimal ?_ (regionM_isClosed N)
    refine Set.iUnion₂_subset fun p hp => ?_
    exact (hpart2 p hp).1.trans (hpart2 p hp).2
  · -- `M_N ⊆ S_ALOHA^(N)`: for any `λ ∈ M_N` witnessed by `q ∈ [0, 1]^N`,
    -- approximate `λ` by `(1 - ε) λ` (or `(1 - ε) * (q_i ∏_{j≠i} (1-q_j))` capped by `λ_i`).
    intro lam hlam
    rcases hlam with ⟨hlam0, q, hq, hle⟩
    unfold regionSALOHA
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- For each `i`, if `alohaThroughput q i = 0` then `lam i = 0`, wait: `persistent_dom`
    -- requires strict `< alohaThroughput q i`, so we perturb `q` slightly into `(0, 1)^N`!
    -- Choose `δ ∈ (0, 1/2)` small enough so `q'_i = (1 - δ) q_i + δ / 2 ∈ (0, 1)`,
    -- then `alohaThroughput q' i > 0` for all `i`, and `‖lam' - lam‖ < ε` with `lam' i < alohaThroughput q' i`.
    -- Specifically, `q' ↦ alohaThroughput q'` is continuous at `q`.
    let Φ : (Fin N → ℝ) → (Fin N → ℝ) := fun r i => alohaThroughput r i
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun i => ?_
      dsimp only [Φ]; unfold alohaThroughput; fun_prop
    -- For `t ∈ (0, 1)`, let `r(t)_i = (1 - t) q_i + t / 2 ∈ (0, 1)`.
    let r : ℝ → (Fin N → ℝ) := fun t i => (1 - t) * q i + t / 2
    have hr_cont : Continuous r := by
      refine continuous_pi fun i => ?_; fun_prop
    have hr_zero : r 0 = q := by ext i; simp [r]
    have hΦr_tendsto : Tendsto (fun t => Φ (r t)) (𝓝 (0 : ℝ)) (𝓝 (Φ q)) := by
      have := ((hΦ_cont.comp hr_cont).continuousAt (x := (0 : ℝ))).tendsto
      simpa [Function.comp_def, hr_zero] using this
    -- Pick `t ∈ (0, 1/2)` such that `dist (Φ (r t)) (Φ q) < ε / 2`.
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), dist (Φ (r t)) (Φ q) < ε / 2 :=
      hΦr_tendsto.eventually (Metric.ball_mem_nhds _ (by linarith))
    rcases Metric.eventually_nhds_iff.mp hball with ⟨δ, hδ_pos, hδ⟩
    set t := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hΦ_close : dist (Φ (r t)) (Φ q) < ε / 2 := hδ ht_dist
    have hr_mem : ∀ i, 0 < r t i ∧ r t i < 1 := fun i => by
      dsimp only [r]; constructor <;> nlinarith [(hq i).1, (hq i).2]
    have hΦ_pos : ∀ i, 0 < Φ (r t) i := fun i => by
      dsimp only [Φ]; unfold alohaThroughput
      exact mul_pos (hr_mem i).1 (Finset.prod_pos fun j _ => by linarith [(hr_mem j).2])
    -- Now define `lam'_i = max 0 (min (lam i) (Φ (r t) i - η))` where `η = min (ε/2) ((1/2) * min_i Φ(r t) i)`?
    -- Even simpler: `lam'_i = (1 - s) * min (lam i) (Φ (r t) i)` for tiny `s ∈ (0, 1)`!
    set M := ∑ i : Fin N, (lam i + 1)
    have hM_pos : 0 < M + 1 := by
      have : 0 ≤ M := Finset.sum_nonneg fun i _ => by linarith [hlam0 i]
      linarith
    set s := min (1 / 2) (ε / (4 * (M + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε (by linarith))
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let lam' : Fin N → ℝ := fun i => (1 - s) * min (lam i) (Φ (r t) i)
    have hlam'_in : lam' ∈ Dom.Lambda (r t) := by
      refine Dom.persistent_dom (r t) lam' (fun i => ⟨(hr_mem i).1.le, (hr_mem i).2.le⟩) (fun i => ?_)
      refine ⟨mul_nonneg (by linarith) (le_min (hlam0 i) (hΦ_pos i).le), ?_⟩
      have h1 : min (lam i) (Φ (r t) i) ≤ Φ (r t) i := min_le_right _ _
      have h2 : (1 - s) * Φ (r t) i < Φ (r t) i := by nlinarith [hΦ_pos i]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by linarith)) h2
    refine ⟨lam', Set.mem_iUnion₂.mpr ⟨r t, fun i => ⟨(hr_mem i).1.le, (hr_mem i).2.le⟩, hlam'_in⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hle_lam : lam' i ≤ lam i := by
      dsimp only [lam']
      have h1 : min (lam i) (Φ (r t) i) ≤ lam i := min_le_left _ _
      nlinarith [hlam0 i]
    have hdiff_Φ : |Φ (r t) i - Φ q i| < ε / 2 := by
      have h1 := (dist_pi_lt_iff (by linarith : 0 < ε / 2)).mp hΦ_close i
      rwa [Real.dist_eq] at h1
    have hmin_ge : lam i - ε / 2 < min (lam i) (Φ (r t) i) := by
      refine lt_min (by linarith) ?_
      have h1 : Φ q i - ε / 2 < Φ (r t) i := by linarith [(abs_lt.mp hdiff_Φ).1]
      exact lt_of_le_of_lt (by linarith [hle i]) h1
    have hlam_le_M : lam i ≤ M := by
      have h1 : lam i ≤ lam i + 1 := by linarith
      exact le_trans h1 (Finset.single_le_sum (f := fun j => lam j + 1)
        (fun j _ => by linarith [hlam0 j]) (Finset.mem_univ i))
    have hs_lam : s * lam i < ε / 2 := by
      have hs_le : s ≤ ε / (4 * (M + 1)) := min_le_right _ _
      have h1 : s * lam i ≤ (ε / (4 * (M + 1))) * M :=
        mul_le_mul hs_le hlam_le_M (hlam0 i) (by positivity)
      have h2 : (ε / (4 * (M + 1))) * M < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) two_pos]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    rw [abs_of_nonneg (by linarith)]
    dsimp only [lam']
    have hmin_le : min (lam i) (Φ (r t) i) ≤ lam i := min_le_left _ _
    nlinarith

open Lean Elab Command in
run_cmd do
  for n in [``thm1_part1_branch1, ``thm1_part1_branch2,
      ``mem_hatLambda3_of_mu1_le, ``thm1_parts2_and_3] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
