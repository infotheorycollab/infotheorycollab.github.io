import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model

/-!
# Exact Product-Split Law — Part (b): Matching Product-Split Lift (Theorem 5(b))

Formalizes Theorem 5(b) (`thm:product-split`) of the paper:
* `productSplitLift`: lifts any pure-DP odometer `U_pure` with cap `δ_bad` by reporting
  `U_pure` on `D_t ≤ δ_bad` and `⊤` on `D_t > δ_bad`.
* `product_split_lift_d2`: lifting a valid pure-DP **(D2)** odometer at
  `δ_good = (δ_g - δ_bad) / (1 - δ_bad)` yields a valid approximate-DP **(D2)** odometer at `δ_g`.
* `product_split_lift_d3`: lifting a valid pure-DP **(D1)** odometer at
  `δ_good = (δ_g - δ_bad) / (1 - δ_bad)` yields a valid approximate-DP **(D3)** odometer at `δ_g`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-- Exact product-split lift of a pure-DP odometer `U_pure` with cap `δ_bad`. -/
noncomputable def productSplitLift (δ_bad : ℝ) (U_pure : Odometer) : Odometer :=
  fun s =>
    if schedD s ≤ δ_bad then
      U_pure (s.map (fun p => Param.pure p.eps p.eps_nonneg))
    else ⊤

/-- The pure-DP adversary extracted from a `CoupledAdversary`. -/
def pureComponentAdv {A : AdaptiveAdversary} (C : CoupledAdversary A) : AdaptiveAdversary where
  param h := Param.pure (A.param h).eps (A.param h).eps_nonneg
  p h := (C.decomp h).p'
  q h := (C.decomp h).q'
  isDP h := (C.decomp h).pureDP

lemma pureComponentAdv_isPure {A : AdaptiveAdversary} (C : CoupledAdversary A) :
    (pureComponentAdv C).IsPure := fun _ => rfl

lemma pureComponentAdv_sched {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    sched (pureComponentAdv C) h = (sched A h).map (fun p => Param.pure p.eps p.eps_nonneg) := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    simp only [sched, ih, List.map_append, List.map_cons, List.map_nil]; rfl

lemma pureComponentAdv_transP {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    transP (pureComponentAdv C) h = pureTransP C h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [transP, pureTransP, ih]; rfl

lemma pureComponentAdv_transQ {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    transQ (pureComponentAdv C) h = pureTransQ C h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [transQ, pureTransQ, ih]; rfl

lemma pureComponentAdv_privLoss {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    privLoss (pureComponentAdv C) h = coupledPrivLoss C h := by
  simp [privLoss, coupledPrivLoss, pureComponentAdv_transP, pureComponentAdv_transQ]

lemma transP_ge_surv_mul_pure {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    schedSurv (sched A h) * pureTransP C h ≤ transP A h := by
  induction h with
  | nil => simp [sched, schedSurv, pureTransP, transP]
  | cons y h ih =>
    simp only [sched, pureTransP, transP]
    rw [schedSurv_append]
    have hsurv1 : schedSurv [A.param h] = 1 - (A.param h).delta := by simp [schedSurv]
    rw [hsurv1]
    have hstep : (1 - (A.param h).delta) * (C.decomp h).p'.pmf y ≤ (A.p h).pmf y := by
      rw [(C.decomp h).decompP y]
      have h1 : 0 ≤ (A.param h).delta * (C.decomp h).rp.pmf y :=
        mul_nonneg (A.param h).delta_nonneg ((C.decomp h).rp.nonneg y)
      linarith
    have hnn2 : 0 ≤ (1 - (A.param h).delta) * (C.decomp h).p'.pmf y :=
      mul_nonneg (le_of_lt (sub_pos.mpr (A.param h).delta_lt_one)) ((C.decomp h).p'.nonneg y)
    calc schedSurv (sched A h) * (1 - (A.param h).delta) * (pureTransP C h * (C.decomp h).p'.pmf y)
        = (schedSurv (sched A h) * pureTransP C h) *
            ((1 - (A.param h).delta) * (C.decomp h).p'.pmf y) := by ring
      _ ≤ transP A h * (A.p h).pmf y :=
          mul_le_mul ih hstep hnn2 (transP_nonneg A h)

lemma transQ_ge_surv_mul_pure {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    schedSurv (sched A h) * pureTransQ C h ≤ transQ A h := by
  induction h with
  | nil => simp [sched, schedSurv, pureTransQ, transQ]
  | cons y h ih =>
    simp only [sched, pureTransQ, transQ]
    rw [schedSurv_append]
    have hsurv1 : schedSurv [A.param h] = 1 - (A.param h).delta := by simp [schedSurv]
    rw [hsurv1]
    have hstep : (1 - (A.param h).delta) * (C.decomp h).q'.pmf y ≤ (A.q h).pmf y := by
      rw [(C.decomp h).decompQ y]
      have h1 : 0 ≤ (A.param h).delta * (C.decomp h).rq.pmf y :=
        mul_nonneg (A.param h).delta_nonneg ((C.decomp h).rq.nonneg y)
      linarith
    have hnn2 : 0 ≤ (1 - (A.param h).delta) * (C.decomp h).q'.pmf y :=
      mul_nonneg (le_of_lt (sub_pos.mpr (A.param h).delta_lt_one)) ((C.decomp h).q'.nonneg y)
    calc schedSurv (sched A h) * (1 - (A.param h).delta) * (pureTransQ C h * (C.decomp h).q'.pmf y)
        = (schedSurv (sched A h) * pureTransQ C h) *
            ((1 - (A.param h).delta) * (C.decomp h).q'.pmf y) := by ring
      _ ≤ transQ A h * (A.q h).pmf y :=
          mul_le_mul ih hstep hnn2 (transQ_nonneg A h)

lemma pureComponentAdv_supp_subset {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ h ∈ stoppedLeaves (pureComponentAdv C) stop T,
      pureTransP C h = 0 ∨ h ∈ stoppedLeaves A stop T := by
  intro h hh
  by_cases hP : pureTransP C h = 0
  · exact Or.inl hP
  · right
    have hPpos : 0 < pureTransP C h :=
      lt_of_le_of_ne (by rw [← pureComponentAdv_transP]; exact transP_nonneg _ _) (Ne.symm hP)
    have hAp_pos : 0 < transP A h :=
      lt_of_lt_of_le (mul_pos (schedSurv_pos _) hPpos) (transP_ge_surv_mul_pure C h)
    clear hP hPpos
    induction T generalizing h with
    | zero => simpa [stoppedLeaves] using hh
    | succ T ih =>
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh ⊢
      rcases hh with ⟨w, hw, hh⟩
      by_cases hs : stop w = true
      · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hh
        rw [hh] at hAp_pos ⊢
        exact ⟨w, ih w hw hAp_pos, by simp [hs]⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hh
        rcases hh with ⟨y, _, rfl⟩
        have hPw_pos : 0 < transP A w := by
          by_contra hle; push Not at hle
          have hw0 : transP A w = 0 := le_antisymm hle (transP_nonneg A w)
          simp [transP, hw0] at hAp_pos
        have hpy_pos : 0 < (A.p w).pmf y := by
          by_contra hle; push Not at hle
          have hy0 : (A.p w).pmf y = 0 := le_antisymm hle ((A.p w).nonneg y)
          simp [transP, hy0] at hAp_pos
        have hy_supp : y ∈ (A.p w).supp := by
          by_contra hnot
          linarith [(A.p w).zero_of_not_mem y hnot]
        refine ⟨w, ih w hw hPw_pos, ?_⟩
        simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
        exact ⟨y, Finset.mem_union_left _ hy_supp, rfl⟩

lemma pureComponentAdv_zero_outside {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) :
    ∀ T, ∀ h ∈ stoppedLeaves A stop T, h ∉ stoppedLeaves (pureComponentAdv C) stop T →
      pureTransP C h = 0 ∧ pureTransQ C h = 0 := by
  intro T
  induction T with
  | zero =>
    intro h hh hnot
    exact absurd hh hnot
  | succ T ih =>
    intro h hh hnot
    simp only [stoppedLeaves, Finset.mem_biUnion] at hh
    rcases hh with ⟨w, hw, hh⟩
    by_cases hs : stop w = true
    · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hh
      rw [hh] at hnot ⊢
      have hw_not : w ∉ stoppedLeaves (pureComponentAdv C) stop T := by
        intro hmem
        apply hnot
        simp only [stoppedLeaves, Finset.mem_biUnion]
        exact ⟨w, hmem, by simp [hs]⟩
      exact ih w hw hw_not
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hh
      rcases hh with ⟨y, _, rfl⟩
      by_cases hw_in : w ∈ stoppedLeaves (pureComponentAdv C) stop T
      · have hy_not : y ∉ ((pureComponentAdv C).p w).supp ∪ ((pureComponentAdv C).q w).supp := by
          intro hy_in
          apply hnot
          simp only [stoppedLeaves, Finset.mem_biUnion]
          refine ⟨w, hw_in, ?_⟩
          simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
          exact ⟨y, hy_in, rfl⟩
        simp only [Finset.mem_union, not_or] at hy_not
        exact ⟨by simp [pureTransP, (C.decomp w).p'.zero_of_not_mem y hy_not.1],
               by simp [pureTransQ, (C.decomp w).q'.zero_of_not_mem y hy_not.2]⟩
      · obtain ⟨hP0, hQ0⟩ := ih w hw hw_in
        exact ⟨by simp [pureTransP, hP0], by simp [pureTransQ, hQ0]⟩

/-- **Theorem 5(b) (`D2` lift):** Lifting any valid pure-DP **(D2)** odometer at
`δ_good = (δ_g - δ_bad) / (1 - δ_bad)` via `productSplitLift δ_bad` yields a valid
approximate-DP **(D2)** odometer at `δ_g`. -/
theorem product_split_lift_d2
    {δ_g δ_bad : ℝ} (hδ_bad0 : 0 ≤ δ_bad) (hδ_bad_le : δ_bad ≤ δ_g) (hδ_g1 : δ_g < 1)
    {U_pure : Odometer} (hD2p : D2ValidPure ((δ_g - δ_bad) / (1 - δ_bad)) U_pure) :
    D2Valid δ_g (productSplitLift δ_bad U_pure) := by
  have h1mb_pos : 0 < 1 - δ_bad := by linarith
  let δ_good := (δ_g - δ_bad) / (1 - δ_bad)
  intro A stop T S hsub hfin
  let C : CoupledAdversary A :=
    ⟨fun h => pureDecomp_exists (A.param h).eps_nonneg (A.param h).delta_nonneg
      (A.param h).delta_lt_one (A.isDP h)⟩
  let Ap := pureComponentAdv C
  have hS_D : ∀ h ∈ S, schedD (sched A h) ≤ δ_bad ∧ U_pure (sched Ap h) ≠ ⊤ := by
    intro h hh
    have hf := hfin h hh
    by_cases hD : schedD (sched A h) ≤ δ_bad
    · refine ⟨hD, ?_⟩
      simp only [productSplitLift, hD, ↓reduceIte] at hf
      rwa [pureComponentAdv_sched C h]
    · simp [productSplitLift, hD] at hf
  have hQ_rem_nn : ∀ h ∈ S, 0 ≤ transQ A h - (1 - δ_bad) * pureTransQ C h := by
    intro h hh
    have hD := (hS_D h hh).1
    have hsurv : 1 - δ_bad ≤ schedSurv (sched A h) := by unfold schedD at hD; linarith
    have hqnn : 0 ≤ pureTransQ C h := by rw [← pureComponentAdv_transQ]; exact transQ_nonneg _ _
    have h1 := transQ_ge_surv_mul_pure C h
    nlinarith
  let S_pure := S ∩ stoppedLeaves Ap stop T
  have hD2_pure : ∑ h ∈ S_pure, pureTransP C h -
      ∑ h ∈ S_pure, Real.exp (U_pure (sched Ap h)).toReal * pureTransQ C h ≤ δ_good := by
    have h := hD2p Ap (pureComponentAdv_isPure C) stop T S_pure Finset.inter_subset_right
      (fun h hh => (hS_D h (Finset.mem_inter.mp hh).1).2)
    simpa only [Ap, pureComponentAdv_transP, pureComponentAdv_transQ] using h
  have hS_pure_P : ∑ h ∈ S, pureTransP C h = ∑ h ∈ S_pure, pureTransP C h := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro h hh hnot
    have hnotAp : h ∉ stoppedLeaves Ap stop T := fun hmem => hnot (Finset.mem_inter.mpr ⟨hh, hmem⟩)
    exact (pureComponentAdv_zero_outside C stop T h (hsub hh) hnotAp).1
  have hS_pure_Q : ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal * pureTransQ C h =
      ∑ h ∈ S_pure, Real.exp (U_pure (sched Ap h)).toReal * pureTransQ C h := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro h hh hnot
    have hnotAp : h ∉ stoppedLeaves Ap stop T := fun hmem => hnot (Finset.mem_inter.mpr ⟨hh, hmem⟩)
    rw [(pureComponentAdv_zero_outside C stop T h (hsub hh) hnotAp).2, mul_zero]
  let stop' : StoppingRule := fun h =>
    stop h || decide (δ_bad < schedD (sched A h ++ [A.param h]))
  have hleaves'_D : ∀ n, ∀ h ∈ stoppedLeaves A stop' n, schedD (sched A h) ≤ δ_bad := by
    intro n
    induction n with
    | zero =>
      intro h hh
      simp only [stoppedLeaves, Finset.mem_singleton] at hh
      subst hh; simp [sched, schedD_nil, hδ_bad0]
    | succ n ih =>
      intro h hh
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh
      rcases hh with ⟨w, hw, hh⟩
      by_cases hs : stop' w = true
      · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hh
        rw [hh]; exact ih w hw
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hh
        rcases hh with ⟨y, _, rfl⟩
        simp only [stop', Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hs
        simpa [sched] using hs.2
  have hS_sub_leaves' : ∀ n, ∀ h ∈ stoppedLeaves A stop n, schedD (sched A h) ≤ δ_bad →
      h ∈ stoppedLeaves A stop' n := by
    intro n
    induction n with
    | zero => intro h hh _; exact hh
    | succ n ih =>
      intro h hh hD
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh ⊢
      rcases hh with ⟨w, hw, hh⟩
      by_cases hs : stop w = true
      · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hh
        rw [hh] at hD ⊢
        have hs' : stop' w = true := by simp [stop', hs]
        exact ⟨w, ih w hw hD, by simp [hs']⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hh
        rcases hh with ⟨y, hy, rfl⟩
        have hDw : schedD (sched A w) ≤ δ_bad := by
          have : schedD (sched A w) ≤ schedD (sched A (y :: w)) := by
            simp only [sched]; exact schedD_mono_append _ _
          linarith
        have hDnext : ¬ (δ_bad < schedD (sched A w ++ [A.param w])) := by
          simp only [sched] at hD; linarith
        have hs' : stop' w = false := by
          simp only [stop', Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by cases h : stop w <;> simp_all, hDnext⟩
        refine ⟨w, ih w hw hDw, ?_⟩
        simp only [hs', Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
        exact ⟨y, hy, rfl⟩
  have hS_sub' : S ⊆ stoppedLeaves A stop' T :=
    fun h hh => hS_sub_leaves' T h (hsub hh) (hS_D h hh).1
  have hsum_pure_leaves' : ∑ h ∈ stoppedLeaves A stop' T, pureTransP C h = 1 := by
    have h1 := sum_stoppedLeaves_transP Ap stop' T
    have hfilt : ∑ h ∈ stoppedLeaves Ap stop' T, pureTransP C h =
        ∑ h ∈ stoppedLeaves Ap stop' T ∩ stoppedLeaves A stop' T, pureTransP C h := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro h hh hnot
      rcases pureComponentAdv_supp_subset C stop' T h hh with h0 | hmem
      · exact h0
      · exact absurd (Finset.mem_inter.mpr ⟨hh, hmem⟩) hnot
    have hfilt2 : ∑ h ∈ stoppedLeaves A stop' T, pureTransP C h =
        ∑ h ∈ stoppedLeaves Ap stop' T ∩ stoppedLeaves A stop' T, pureTransP C h := by
      symm
      apply Finset.sum_subset Finset.inter_subset_right
      intro h hh hnot
      have hnotAp : h ∉ stoppedLeaves Ap stop' T :=
        fun hmem => hnot (Finset.mem_inter.mpr ⟨hmem, hh⟩)
      exact (pureComponentAdv_zero_outside C stop' T h hh hnotAp).1
    rw [hfilt2, ← hfilt]
    simpa only [Ap, pureComponentAdv_transP] using h1
  have hrem_bound : ∑ h ∈ S, (transP A h - (1 - δ_bad) * pureTransP C h) ≤ δ_bad := by
    calc ∑ h ∈ S, (transP A h - (1 - δ_bad) * pureTransP C h)
        ≤ ∑ h ∈ stoppedLeaves A stop' T, (transP A h - (1 - δ_bad) * pureTransP C h) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS_sub'
          intro h hh _
          have hD := hleaves'_D T h hh
          have hsurv : 1 - δ_bad ≤ schedSurv (sched A h) := by unfold schedD at hD; linarith
          have hpnn : 0 ≤ pureTransP C h := by
            rw [← pureComponentAdv_transP]; exact transP_nonneg _ _
          have h1 := transP_ge_surv_mul_pure C h
          nlinarith
      _ = ∑ h ∈ stoppedLeaves A stop' T, transP A h -
          (1 - δ_bad) * ∑ h ∈ stoppedLeaves A stop' T, pureTransP C h := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 1 - (1 - δ_bad) * 1 := by rw [sum_stoppedLeaves_transP, hsum_pure_leaves']
      _ = δ_bad := by ring
  have hU_eq : ∀ h ∈ S,
      (productSplitLift δ_bad U_pure (sched A h)).toReal = (U_pure (sched Ap h)).toReal := by
    intro h hh
    simp only [productSplitLift, (hS_D h hh).1, ↓reduceIte]
    dsimp only [Ap]
    rw [pureComponentAdv_sched]
  have hQ_drop : 0 ≤ ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal *
      (transQ A h - (1 - δ_bad) * pureTransQ C h) :=
    Finset.sum_nonneg (fun h hh => mul_nonneg (Real.exp_nonneg _) (hQ_rem_nn h hh))
  have hdecomp_eq : ∑ h ∈ S, transP A h -
      ∑ h ∈ S, Real.exp (productSplitLift δ_bad U_pure (sched A h)).toReal * transQ A h =
      ∑ h ∈ S, (transP A h - (1 - δ_bad) * pureTransP C h) +
      (1 - δ_bad) * (∑ h ∈ S, pureTransP C h -
        ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal * pureTransQ C h) -
      ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal *
        (transQ A h - (1 - δ_bad) * pureTransQ C h) := by
    have hUsum : ∑ h ∈ S, Real.exp (productSplitLift δ_bad U_pure (sched A h)).toReal * transQ A h =
        ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal * transQ A h :=
      Finset.sum_congr rfl (fun h hh => by rw [hU_eq h hh])
    rw [hUsum]
    simp only [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    have hmul : ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal * ((1 - δ_bad) * pureTransQ C h) =
        (1 - δ_bad) * ∑ h ∈ S, Real.exp (U_pure (sched Ap h)).toReal * pureTransQ C h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _; ring
    rw [hmul]; ring
  rw [hdecomp_eq, hS_pure_P, hS_pure_Q]
  have hprod : δ_bad + (1 - δ_bad) * δ_good = δ_g := by
    simp only [δ_good]; field_simp [ne_of_gt h1mb_pos]; ring
  nlinarith

/-! ## Helper Trees for `product_split_lift_d3` -/

/-- `k`-step coupled extensions of an augmented history `g₀`. -/
private def extCoupled {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool)) :
    ℕ → Finset (List (ℕ × Bool))
  | 0 => {g₀}
  | k + 1 =>
    (extCoupled C g₀ k).biUnion (fun g =>
      let h := g.map Prod.fst
      let d := C.decomp h
      let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
      (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g)))

/-- `k`-step pure extensions of a history `h₀`. -/
def extPure (A : AdaptiveAdversary) (h₀ : List ℕ) : ℕ → Finset (List ℕ)
  | 0 => {h₀}
  | k + 1 =>
    (extPure A h₀ k).biUnion (fun h =>
      ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h))

private lemma extCoupled_nil {A : AdaptiveAdversary} (C : CoupledAdversary A) (T : ℕ) :
    extCoupled C [] T = coupledSupp C T := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [extCoupled, coupledSupp, ih]

lemma extPure_nil (A : AdaptiveAdversary) (T : ℕ) :
    extPure A [] T = histSupp A T := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [extPure, histSupp, ih]

private lemma coupledP_nonneg {A : AdaptiveAdversary} (C : CoupledAdversary A) (g : List (ℕ × Bool)) :
    0 ≤ coupledP C g := by
  induction g with
  | nil => simp [coupledP]
  | cons yb g ih =>
    rcases yb with ⟨y, b⟩
    simp only [coupledP]
    apply mul_nonneg ih
    split_ifs
    · exact mul_nonneg (le_of_lt (sub_pos.mpr (A.param _).delta_lt_one)) ((C.decomp _).p'.nonneg y)
    · exact mul_nonneg (A.param _).delta_nonneg ((C.decomp _).rp.nonneg y)

private lemma sum_extCoupled {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool)) :
    ∀ k, ∑ x ∈ extCoupled C g₀ k, coupledP C x = coupledP C g₀ := by
  intro k
  induction k with
  | zero => simp [extCoupled]
  | succ k ih =>
    simp only [extCoupled]
    rw [Finset.sum_biUnion]
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro g _
      let h := g.map Prod.fst
      let d := C.decomp h
      let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
      have hdisj : Disjoint (ys.image (fun y => (y, true) :: g))
          (ys.image (fun y => (y, false) :: g)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨y1, _, rfl⟩; rcases hx2 with ⟨y2, _, h2⟩
        have := (List.cons.inj h2).1; simp at this
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1),
        Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1)]
      simp only [coupledP, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
      have hp1 : ∑ y ∈ ys, d.p'.pmf y = 1 :=
        d.p'.sum_of_subset (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
      have hrp1 : ∑ y ∈ ys, d.rp.pmf y = 1 :=
        d.rp.sum_of_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      change coupledP C g * ((1 - (A.param h).delta) * ∑ y ∈ ys, d.p'.pmf y) +
        coupledP C g * ((A.param h).delta * ∑ y ∈ ys, d.rp.pmf y) = coupledP C g
      rw [hp1, hrp1]; ring
    · intro g1 _ g2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y1, _, rfl⟩ | ⟨y1, _, rfl⟩ <;>
      rcases hx2 with ⟨y2, _, h2⟩ | ⟨y2, _, h2⟩ <;>
      exact hne (List.cons.inj h2).2.symm

lemma sum_extPure (A : AdaptiveAdversary) (h₀ : List ℕ) :
    ∀ k, ∑ x ∈ extPure A h₀ k, transP A x = transP A h₀ := by
  intro k
  induction k with
  | zero => simp [extPure]
  | succ k ih =>
    simp only [extPure]
    rw [Finset.sum_biUnion]
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
      simp only [transP, ← Finset.mul_sum]
      rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
    · intro h1 _ h2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y1, _, rfl⟩; rcases hx2 with ⟨y2, _, h2⟩
      exact hne (List.cons.inj h2).2.symm

private lemma extCoupled_succ_left {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool)) :
    ∀ k, extCoupled C g₀ (k + 1) =
      (let h := g₀.map Prod.fst
       let d := C.decomp h
       let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
       (ys.image (fun y => (y, true) :: g₀)) ∪ (ys.image (fun y => (y, false) :: g₀))).biUnion
        (fun g' => extCoupled C g' k) := by
  intro k
  induction k with
  | zero => simp [extCoupled]
  | succ k ih =>
    change (extCoupled C g₀ (k + 1)).biUnion _ = _
    rw [ih, Finset.biUnion_biUnion]
    rfl

lemma extPure_succ_left (A : AdaptiveAdversary) (h₀ : List ℕ) :
    ∀ k, extPure A h₀ (k + 1) =
      (((A.p h₀).supp ∪ (A.q h₀).supp).image (fun y => y :: h₀)).biUnion
        (fun h' => extPure A h' k) := by
  intro k
  induction k with
  | zero => simp [extPure]
  | succ k ih =>
    change (extPure A h₀ (k + 1)).biUnion _ = _
    rw [ih, Finset.biUnion_biUnion]
    rfl

private lemma extCoupled_drop {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool)) :
    ∀ k, ∀ x ∈ extCoupled C g₀ k, x.length = g₀.length + k ∧ x.drop k = g₀ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [extCoupled, Finset.mem_singleton] at hx
    rw [hx]; simp
  | succ k ih =>
    intro x hx
    simp only [extCoupled, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨w, hw, ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩⟩
    · obtain ⟨hwlen, hwdrop⟩ := ih w hw
      exact ⟨by simp [hwlen]; omega, by simp [hwdrop]⟩
    · obtain ⟨hwlen, hwdrop⟩ := ih w hw
      exact ⟨by simp [hwlen]; omega, by simp [hwdrop]⟩

lemma extPure_drop (A : AdaptiveAdversary) (h₀ : List ℕ) :
    ∀ k, ∀ x ∈ extPure A h₀ k, x.drop k = h₀ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [extPure, Finset.mem_singleton] at hx
    rw [hx]; simp
  | succ k ih =>
    intro x hx
    simp only [extPure, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨w, hw, y, _, rfl⟩
    simp [ih w hw]

lemma coupledP_good {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    coupledP C (h.map (fun y => (y, true))) =
      schedSurv (sched A h) * transP (pureComponentAdv C) h := by
  induction h with
  | nil => simp [coupledP, sched, schedSurv, transP]
  | cons y h ih =>
    have hmap : (h.map (fun y => (y, true))).map Prod.fst = h := by
      rw [List.map_map]; simp [Function.comp_def]
    have hsurv1 : schedSurv [A.param h] = 1 - (A.param h).delta := by simp [schedSurv]
    simp only [List.map_cons, coupledP, ↓reduceIte, ih, sched, transP]
    rw [hmap, schedSurv_append, hsurv1]
    change schedSurv (sched A h) * transP (pureComponentAdv C) h *
        ((1 - (A.param h).delta) * (C.decomp h).p'.pmf y) =
      schedSurv (sched A h) * (1 - (A.param h).delta) *
        (transP (pureComponentAdv C) h * (C.decomp h).p'.pmf y)
    ring

/-- **Theorem 5(b) (`D3` lift):** Lifting any valid pure-DP **(D1)** odometer at
`δ_good = (δ_g - δ_bad) / (1 - δ_bad)` via `productSplitLift δ_bad` yields a valid
approximate-DP **(D3)** odometer at `δ_g`. -/
theorem product_split_lift_d3
    {δ_g δ_bad : ℝ} (hδ_bad0 : 0 ≤ δ_bad) (hδ_bad_le : δ_bad ≤ δ_g) (hδ_g1 : δ_g < 1)
    {U_pure : Odometer} (hD1p : D1ValidPure ((δ_g - δ_bad) / (1 - δ_bad)) U_pure) :
    D3Valid δ_g (productSplitLift δ_bad U_pure) := by
  have h1mb_pos : 0 < 1 - δ_bad := by linarith
  let δ_good := (δ_g - δ_bad) / (1 - δ_bad)
  intro A
  let C : CoupledAdversary A :=
    ⟨fun h => pureDecomp_exists (A.param h).eps_nonneg (A.param h).delta_nonneg
      (A.param h).delta_lt_one (A.isDP h)⟩
  refine ⟨C, fun T => ?_⟩
  let Ap := pureComponentAdv C
  let badD3 : List (ℕ × Bool) → Prop := fun g =>
    ∃ t ∈ Finset.Icc 1 T,
      let gt := g.drop (T - t)
      let ht := gt.map Prod.fst
      productSplitLift δ_bad U_pure (sched A ht) ≠ ⊤ ∧
        (allGood gt = false ∨ coupledPrivLoss C ht > (productSplitLift δ_bad U_pure (sched A ht) : EReal))
  let badPure : List ℕ → Prop := fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss Ap (h.drop (T - t)) > (U_pure (sched Ap (h.drop (T - t))) : EReal)
  have hD_drop : ∀ r (l : List ℕ), schedD (sched A (l.drop r)) ≤ schedD (sched A l) := by
    intro r l
    induction r generalizing l with
    | zero => simp
    | succ r ihr =>
      cases l with
      | nil => simp
      | cons y l' =>
        simp only [List.drop_succ_cons, sched]
        exact le_trans (ihr l') (schedD_mono_append _ _)
  have hback : ∀ k, k ≤ T → ∀ h : List ℕ, h.length = T - k →
      schedD (sched A h) ≤ δ_bad →
      (∀ t ∈ Finset.Icc 1 (T - k),
        ¬ (privLoss Ap (h.drop (T - k - t)) > (U_pure (sched Ap (h.drop (T - k - t))) : EReal))) →
      (1 - δ_bad) * ∑ x ∈ (extPure Ap h k).filter (fun x => ¬ badPure x), transP Ap x ≤
        ∑ g ∈ (extCoupled C (h.map (fun y => (y, true))) k).filter (fun g => ¬ badD3 g),
          coupledP C g := by
    intro k
    induction k with
    | zero =>
      intro _ h hlen hD hsafe
      simp only [extPure, extCoupled, Nat.sub_zero] at hlen hsafe ⊢
      have hnot_badPure : ¬ badPure h := by
        rintro ⟨t, ht, hgt⟩; exact hsafe t ht hgt
      have hnot_badD3 : ¬ badD3 (h.map (fun y => (y, true))) := by
        rintro ⟨t, ht, hfin_t, hbad⟩
        have hdrop_map : ((h.map (fun y => (y, true))).drop (T - t)).map Prod.fst = h.drop (T - t) := by
          rw [← List.map_drop, List.map_map]; simp [Function.comp_def]
        have hallgood : allGood ((h.map (fun y => (y, true))).drop (T - t)) = true := by
          rw [← List.map_drop, allGood, List.all_map]; simp [Function.comp_def]
        rcases hbad with hfalse | hgt
        · rw [hallgood] at hfalse; exact absurd hfalse (by decide)
        · rw [hdrop_map] at hfin_t hgt
          have hDt : schedD (sched A (h.drop (T - t))) ≤ δ_bad := by
            by_contra hgtD; simp [productSplitLift, hgtD] at hfin_t
          simp only [productSplitLift, hDt, ↓reduceIte, ← pureComponentAdv_sched C,
            ← pureComponentAdv_privLoss C] at hgt
          exact hsafe t ht hgt
      rw [Finset.filter_singleton, if_pos hnot_badPure, Finset.sum_singleton,
        Finset.filter_singleton, if_pos hnot_badD3, Finset.sum_singleton, coupledP_good]
      have hsurv : 1 - δ_bad ≤ schedSurv (sched A h) := by unfold schedD at hD; linarith
      exact mul_le_mul_of_nonneg_right hsurv (transP_nonneg Ap h)
    | succ k ih =>
      intro hk h hlen hD hsafe
      by_cases hDnext : schedD (sched A h ++ [A.param h]) ≤ δ_bad
      · rw [extPure_succ_left, extCoupled_succ_left]
        have hmap_id : (h.map (fun y => (y, true))).map Prod.fst = h := by
          rw [List.map_map]; simp [Function.comp_def]
        let ys_pure := (Ap.p h).supp ∪ (Ap.q h).supp
        let g0 := h.map (fun z => (z, true))
        have hdisj_pure : ∀ h₁ ∈ ys_pure.image (fun y => y :: h),
            ∀ h₂ ∈ ys_pure.image (fun y => y :: h), h₁ ≠ h₂ →
            Disjoint (extPure Ap h₁ k) (extPure Ap h₂ k) := by
          intro h₁ _ h₂ _ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((extPure_drop Ap h₁ k x hx1).symm.trans (extPure_drop Ap h₂ k x hx2))
        have hdisj_coupled : ∀ g₁ ∈ ys_pure.image (fun y => (y, true) :: g0),
            ∀ g₂ ∈ ys_pure.image (fun y => (y, true) :: g0), g₁ ≠ g₂ →
            Disjoint (extCoupled C g₁ k) (extCoupled C g₂ k) := by
          intro g₁ _ g₂ _ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((extCoupled_drop C g₁ k x hx1).2.symm.trans (extCoupled_drop C g₂ k x hx2).2)
        have hsub_coupled : (ys_pure.image (fun y => (y, true) :: g0)).biUnion (fun g' => extCoupled C g' k) ⊆
            ((((C.decomp (g0.map Prod.fst)).p'.supp ∪ (C.decomp (g0.map Prod.fst)).q'.supp ∪
              (C.decomp (g0.map Prod.fst)).rp.supp ∪ (C.decomp (g0.map Prod.fst)).rq.supp).image
                (fun y => (y, true) :: g0)) ∪
             (((C.decomp (g0.map Prod.fst)).p'.supp ∪ (C.decomp (g0.map Prod.fst)).q'.supp ∪
              (C.decomp (g0.map Prod.fst)).rp.supp ∪ (C.decomp (g0.map Prod.fst)).rq.supp).image
                (fun y => (y, false) :: g0))).biUnion (fun g' => extCoupled C g' k) := by
          apply Finset.biUnion_subset_biUnion_of_subset_left
          refine Finset.Subset.trans ?_ Finset.subset_union_left
          apply Finset.image_subset_image
          rw [hmap_id]
          exact Finset.subset_union_left.trans Finset.subset_union_left
        have hLHS_eq : ∑ x ∈ ((ys_pure.image (fun y => y :: h)).biUnion (fun h' => extPure Ap h' k)).filter
              (fun x => ¬ badPure x), transP Ap x =
            ∑ y ∈ ys_pure, ∑ x ∈ (extPure Ap (y :: h) k).filter (fun x => ¬ badPure x), transP Ap x := by
          rw [Finset.filter_biUnion, Finset.sum_biUnion]
          · rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
          · intro h₁ hh1 h₂ hh2 hne
            exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (hdisj_pure h₁ hh1 h₂ hh2 hne)
        have hRHS_ge : ∑ y ∈ ys_pure,
              ∑ g ∈ (extCoupled C ((y, true) :: g0) k).filter (fun g => ¬ badD3 g), coupledP C g ≤
            ∑ g ∈ (((((C.decomp (g0.map Prod.fst)).p'.supp ∪ (C.decomp (g0.map Prod.fst)).q'.supp ∪
              (C.decomp (g0.map Prod.fst)).rp.supp ∪ (C.decomp (g0.map Prod.fst)).rq.supp).image
                (fun y => (y, true) :: g0)) ∪
             (((C.decomp (g0.map Prod.fst)).p'.supp ∪ (C.decomp (g0.map Prod.fst)).q'.supp ∪
              (C.decomp (g0.map Prod.fst)).rp.supp ∪ (C.decomp (g0.map Prod.fst)).rq.supp).image
                (fun y => (y, false) :: g0))).biUnion (fun g' => extCoupled C g' k)).filter
              (fun g => ¬ badD3 g), coupledP C g := by
          calc ∑ y ∈ ys_pure,
                ∑ g ∈ (extCoupled C ((y, true) :: g0) k).filter (fun g => ¬ badD3 g), coupledP C g
              = ∑ g ∈ ((ys_pure.image (fun y => (y, true) :: g0)).biUnion
                  (fun g' => extCoupled C g' k)).filter (fun g => ¬ badD3 g), coupledP C g := by
                rw [Finset.filter_biUnion, Finset.sum_biUnion]
                · rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1)]
                · intro g₁ hg1 g₂ hg2 hne
                  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                    (hdisj_coupled g₁ hg1 g₂ hg2 hne)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ hsub_coupled) (fun g _ _ => coupledP_nonneg C g)
        rw [hLHS_eq, Finset.mul_sum]
        refine le_trans ?_ hRHS_ge
        apply Finset.sum_le_sum
        intro y _
        by_cases hviol : privLoss Ap (y :: h) > (U_pure (sched Ap (y :: h)) : EReal)
        · have hempty : (extPure Ap (y :: h) k).filter (fun x => ¬ badPure x) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx
            push Not
            refine ⟨T - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            have hsub : T - (T - k) = k := by omega
            rw [hsub, extPure_drop Ap (y :: h) k x hx]
            exact hviol
          rw [hempty, Finset.sum_empty, mul_zero]
          exact Finset.sum_nonneg (fun g _ => coupledP_nonneg C g)
        · have hlen_y : (y :: h).length = T - k := by simp [hlen]; omega
          have hD_y : schedD (sched A (y :: h)) ≤ δ_bad := by simpa [sched] using hDnext
          have hsafe_y : ∀ t ∈ Finset.Icc 1 (T - k),
              ¬ (privLoss Ap ((y :: h).drop (T - k - t)) >
                (U_pure (sched Ap ((y :: h).drop (T - k - t))) : EReal)) := by
            intro t ht
            rw [Finset.mem_Icc] at ht
            by_cases ht_eq : t = T - k
            · subst ht_eq; simpa using hviol
            · have ht_le : t ≤ T - (k + 1) := by omega
              have hpos : T - k - t = (T - (k + 1) - t) + 1 := by omega
              rw [hpos, List.drop_succ_cons]
              exact hsafe t (Finset.mem_Icc.mpr ⟨ht.1, ht_le⟩)
          exact ih (Nat.le_of_succ_le hk) (y :: h) hlen_y hD_y hsafe_y
      · have hall_safe : ∀ g ∈ extCoupled C (h.map (fun y => (y, true))) (k + 1), ¬ badD3 g := by
          intro g hg
          obtain ⟨hglen, hgdrop⟩ := extCoupled_drop C (h.map (fun y => (y, true))) (k + 1) g hg
          rintro ⟨t, ht, hfin_t, hbad⟩
          rw [Finset.mem_Icc] at ht
          by_cases htle : t ≤ T - (k + 1)
          · have hdrop_eq : g.drop (T - t) = (h.map (fun y => (y, true))).drop (T - (k + 1) - t) := by
              have h1 : T - t = (k + 1) + (T - (k + 1) - t) := by omega
              rw [h1, ← List.drop_drop, hgdrop]
            rw [hdrop_eq] at hfin_t hbad
            have hdrop_map : ((h.map (fun y => (y, true))).drop (T - (k + 1) - t)).map Prod.fst =
                h.drop (T - (k + 1) - t) := by
              rw [← List.map_drop, List.map_map]; simp [Function.comp_def]
            have hallgood : allGood ((h.map (fun y => (y, true))).drop (T - (k + 1) - t)) = true := by
              rw [← List.map_drop, allGood, List.all_map]; simp [Function.comp_def]
            rcases hbad with hfalse | hgt
            · rw [hallgood] at hfalse; exact absurd hfalse (by decide)
            · rw [hdrop_map] at hfin_t hgt
              have hDt : schedD (sched A (h.drop (T - (k + 1) - t))) ≤ δ_bad := by
                by_contra hgtD; simp [productSplitLift, hgtD] at hfin_t
              simp only [productSplitLift, hDt, ↓reduceIte, ← pureComponentAdv_sched C,
                ← pureComponentAdv_privLoss C] at hgt
              exact hsafe t (Finset.mem_Icc.mpr ⟨ht.1, htle⟩) hgt
          · have hgt_D : δ_bad < schedD (sched A ((g.drop (T - t)).map Prod.fst)) := by
              let ht := (g.drop (T - t)).map Prod.fst
              have hht_len : ht.length = t := by
                simp only [ht, List.length_map, List.length_drop, hglen, List.length_map, hlen]
                omega
              have hdrop_h : ht.drop (t - (T - (k + 1))) = h := by
                simp only [ht, ← List.map_drop, List.drop_drop]
                have hsum : T - t + (t - (T - (k + 1))) = k + 1 := by omega
                rw [hsum, hgdrop, List.map_map]; simp [Function.comp_def]
              let d1 := t - (T - (k + 1)) - 1
              have hlt_len : d1 < ht.length := by omega
              have hdrop_cons : ht.drop d1 = ht[d1]'hlt_len :: h := by
                rw [List.drop_eq_getElem_cons hlt_len]
                congr 1
                have : d1 + 1 = t - (T - (k + 1)) := by omega
                rw [this, hdrop_h]
              have h1 := hD_drop d1 ht
              rw [hdrop_cons, sched] at h1
              linarith
            have hnotle : ¬ (schedD (sched A ((g.drop (T - t)).map Prod.fst)) ≤ δ_bad) :=
              not_le.mpr hgt_D
            simp only [productSplitLift, hnotle, ↓reduceIte] at hfin_t
            exact hfin_t rfl
        rw [Finset.filter_true_of_mem hall_safe, sum_extCoupled, coupledP_good]
        calc (1 - δ_bad) * ∑ x ∈ (extPure Ap h (k + 1)).filter (fun x => ¬ badPure x), transP Ap x
            ≤ (1 - δ_bad) * ∑ x ∈ extPure Ap h (k + 1), transP Ap x :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => transP_nonneg Ap _)) (le_of_lt h1mb_pos)
          _ = (1 - δ_bad) * transP Ap h := by rw [sum_extPure]
          _ ≤ schedSurv (sched A h) * transP Ap h := by
              have hsurv : 1 - δ_bad ≤ schedSurv (sched A h) := by unfold schedD at hD; linarith
              exact mul_le_mul_of_nonneg_right hsurv (transP_nonneg Ap h)
  have hmain := hback T le_rfl [] (by simp) (by simp [sched, schedD_nil, hδ_bad0]) (by simp)
  rw [extPure_nil, List.map_nil, extCoupled_nil] at hmain
  have hbad_pure : ∑ x ∈ (histSupp Ap T).filter badPure, transP Ap x ≤ δ_good := by
    have h1 := hD1p Ap (pureComponentAdv_isPure C) T
    have heq : (histSupp Ap T).filter badPure = (histSupp Ap T).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T,
          privLoss Ap (h.drop (T - t)) > (U_pure (sched Ap (h.drop (T - t))) : EReal)) := by
      ext x; simp [badPure]
    rw [heq]; exact h1
  have hsum_pure_split : ∑ x ∈ (histSupp Ap T).filter badPure, transP Ap x +
      ∑ x ∈ (histSupp Ap T).filter (fun x => ¬ badPure x), transP Ap x = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_histSupp_transP Ap T
  have hsum_coupled_split : ∑ g ∈ (coupledSupp C T).filter badD3, coupledP C g +
      ∑ g ∈ (coupledSupp C T).filter (fun g => ¬ badD3 g), coupledP C g = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, ← extCoupled_nil C T, sum_extCoupled]
    rfl
  have hprod : δ_bad + (1 - δ_bad) * δ_good = δ_g := by
    simp only [δ_good]; field_simp [ne_of_gt h1mb_pos]; ring
  have hgoal : ∑ g ∈ (coupledSupp C T).filter badD3, coupledP C g ≤ δ_g := by nlinarith
  have heqD3 : (coupledSupp C T).filter (fun g =>
      ∃ t ∈ Finset.Icc 1 T,
        let gt := g.drop (T - t)
        let ht := gt.map Prod.fst
        productSplitLift δ_bad U_pure (sched A ht) ≠ ⊤ ∧
          (allGood gt = false ∨ coupledPrivLoss C ht > (productSplitLift δ_bad U_pure (sched A ht) : EReal))) =
      (coupledSupp C T).filter badD3 := by
    ext g; simp [badD3]
  rw [heqD3]; exact hgoal

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
