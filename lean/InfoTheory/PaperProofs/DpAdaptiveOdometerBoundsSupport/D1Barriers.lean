import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model

/-!
# Section III: Sharp Basic-Composition Slacks, Exact Prefix-Branching Domain,
and Impossibility under Unaugmented (D1)

Formalizes:
- **Theorem 1 (`thm:basic-slack`)**: adaptive submeasure backward induction, sharp additive
  slacks `A₁(B) = log(δ_g / (δ_g - B))` and `A₂(B) = log((δ_g + B) / (δ_g - B))` under `(D1)`,
  zero-slack `(D2)` validity on `D(s) ≤ δ_g`, and the single-round lower bound (part (b)).
- **Theorem 2 (`thm:branching`)**: exact prefix-branching domain characterization
  `B_r(U) < δ_g`, explicit blow-up lower bound `eq:branch-blowup`, and matching sufficiency
  for both one-sided and two-sided `(D1)`.
- **Corollary 1 (`cor:no-smallest`)**: non-existence of any pointwise-smallest `(D1)` odometer
  and one-round refutation of Whitehouse et al. (2023, Thm. 3) confirming their Section 4
  conjecture under ordinary `(εᵢ, δᵢ)`-DP.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Shifted Adversaries and Adaptive Submeasure Backward Induction -/

/-- Shift an adaptive adversary `A` to start after a fixed prefix `h₀`. -/
def shiftAdv (A : AdaptiveAdversary) (h₀ : List ℕ) : AdaptiveAdversary where
  param h := A.param (h ++ h₀)
  p h := A.p (h ++ h₀)
  q h := A.q (h ++ h₀)
  isDP h := A.isDP (h ++ h₀)

lemma transP_append (A : AdaptiveAdversary) (h h₀ : List ℕ) :
    transP A (h ++ h₀) = transP A h₀ * transP (shiftAdv A h₀) h := by
  induction h with
  | nil => simp [transP]
  | cons y h ih =>
    simp only [List.cons_append, transP, ih, shiftAdv]
    ring

lemma transQ_append (A : AdaptiveAdversary) (h h₀ : List ℕ) :
    transQ A (h ++ h₀) = transQ A h₀ * transQ (shiftAdv A h₀) h := by
  induction h with
  | nil => simp [transQ]
  | cons y h ih =>
    simp only [List.cons_append, transQ, ih, shiftAdv]
    ring

lemma sched_append (A : AdaptiveAdversary) (h h₀ : List ℕ) :
    sched A (h ++ h₀) = sched A h₀ ++ sched (shiftAdv A h₀) h := by
  induction h with
  | nil => simp [sched]
  | cons y h ih =>
    simp only [List.cons_append, sched, ih, shiftAdv, List.append_assoc]

/-- Exact characterization of `stoppedLeaves` by peeling off the first round. -/
lemma stoppedLeaves_succ_peel (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    stoppedLeaves A stop (T + 1) =
      if stop [] then {[]}
      else ((A.p []).supp ∪ (A.q []).supp).biUnion (fun y =>
        (stoppedLeaves (shiftAdv A [y]) (fun h => stop (h ++ [y])) T).image (fun h => h ++ [y])) := by
  induction T with
  | zero =>
    simp only [stoppedLeaves]
    by_cases hs : stop [] = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.singleton_biUnion]
      ext x
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, [], rfl, rfl⟩
      · rintro ⟨y, hy, _, rfl, rfl⟩; exact ⟨y, hy, rfl⟩
  | succ T ih =>
    conv_lhs => unfold stoppedLeaves
    rw [ih]
    by_cases hs : stop [] = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.biUnion_biUnion]
      congr 1; funext y
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨h, hh, rfl⟩, hx⟩
        by_cases hsh : stop (h ++ [y]) = true
        · simp only [hsh, ↓reduceIte, Finset.mem_singleton] at hx
          subst hx
          refine ⟨h, ?_, rfl⟩
          simp only [stoppedLeaves, Finset.mem_biUnion]
          exact ⟨h, hh, by simp [hsh]⟩
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hx
          rcases hx with ⟨z, hz, rfl⟩
          refine ⟨z :: h, ?_, rfl⟩
          simp only [stoppedLeaves, Finset.mem_biUnion]
          refine ⟨h, hh, ?_⟩
          simp only [hsh, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, shiftAdv]
          exact ⟨z, hz, rfl⟩
      · rintro ⟨h', hh', rfl⟩
        simp only [stoppedLeaves, Finset.mem_biUnion] at hh'
        rcases hh' with ⟨h, hh, hh'⟩
        by_cases hsh : stop (h ++ [y]) = true
        · simp only [hsh, ↓reduceIte, Finset.mem_singleton] at hh'
          rw [hh']
          exact ⟨h ++ [y], ⟨h, hh, rfl⟩, by simp [hsh]⟩
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, shiftAdv] at hh'
          rcases hh' with ⟨z, hz, rfl⟩
          refine ⟨h ++ [y], ⟨h, hh, rfl⟩, ?_⟩
          simp only [hsh, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
          exact ⟨z, hz, rfl⟩

/-- **Adaptive Submeasure Backward Induction (Equation (4) of `main.tex`).**
For any adversary `A`, horizon `T`, cap `B < 1`, stopping rule `stop` keeping `D_τ ≤ B`
on every stopped leaf, and any event `F : List ℕ → Bool`:
`∑_{h ∈ leaves} (if F h then e^{E(h)} Q(h) else P(h)) ≥ 1 - B`. -/
theorem submeasure_backward_induction (T : ℕ) :
    ∀ (A : AdaptiveAdversary) (B : ℝ), B < 1 →
      ∀ (stop : StoppingRule),
        (∀ h ∈ stoppedLeaves A stop T, schedD (sched A h) ≤ B) →
        ∀ (F : List ℕ → Bool),
          1 - B ≤ ∑ h ∈ stoppedLeaves A stop T,
            if F h then Real.exp (schedE (sched A h)) * transQ A h else transP A h := by
  induction T with
  | zero =>
    intro A B _ stop hcap F
    have hD0 := hcap [] (by simp [stoppedLeaves])
    simp only [sched, schedD_nil] at hD0
    simp only [stoppedLeaves, Finset.sum_singleton, sched, schedE_nil, Real.exp_zero,
      transP, transQ, one_mul]
    split_ifs <;> linarith
  | succ T ih =>
    intro A B hB stop hcap F
    rw [stoppedLeaves_succ_peel]
    by_cases hs : stop [] = true
    · simp only [hs, ↓reduceIte, Finset.sum_singleton, sched, schedE_nil, Real.exp_zero,
        transP, transQ, one_mul]
      have hD0 : (0 : ℝ) ≤ B := by
        have := hcap [] (by rw [stoppedLeaves_succ_peel]; simp [hs])
        simpa [sched, schedD_nil] using this
      split_ifs <;> linarith
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      let p := A.p []
      let q := A.q []
      let ε := (A.param []).eps
      let δ := (A.param []).delta
      let U := p.supp ∪ q.supp
      have h1mδ : 0 < 1 - δ := sub_pos.mpr (A.param []).delta_lt_one
      -- Disjointness of branches `y ∈ U` (their last element is `y`)
      rw [Finset.sum_biUnion]
      · -- For each `y ∈ U`, apply IH to `shiftAdv A [y]` with remaining cap `B' := 1 - (1 - B) / (1 - δ)`
        let B' : ℝ := 1 - (1 - B) / (1 - δ)
        have hB' : B' < 1 := by
          simp only [B']
          have : 0 < (1 - B) / (1 - δ) := div_pos (sub_pos.mpr hB) h1mδ
          linarith
        have hchild : ∀ y ∈ U,
            (1 - B) / (1 - δ) ≤
              ∑ h ∈ stoppedLeaves (shiftAdv A [y]) (fun h => stop (h ++ [y])) T,
                if F (h ++ [y]) then Real.exp (schedE (sched (shiftAdv A [y]) h)) * transQ (shiftAdv A [y]) h
                else transP (shiftAdv A [y]) h := by
          intro y hy
          have hcap_y : ∀ h ∈ stoppedLeaves (shiftAdv A [y]) (fun h => stop (h ++ [y])) T,
              schedD (sched (shiftAdv A [y]) h) ≤ B' := by
            intro h hh
            have hmem : h ++ [y] ∈ stoppedLeaves A stop (T + 1) := by
              rw [stoppedLeaves_succ_peel]
              simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_image]
              exact ⟨y, hy, h, hh, rfl⟩
            have hle := hcap (h ++ [y]) hmem
            rw [sched_append] at hle
            unfold schedD at hle ⊢
            rw [schedSurv_append] at hle
            have hs1 : schedSurv (sched A [y]) = 1 - δ := by
              simp [sched, schedSurv, δ]
            rw [hs1] at hle
            simp only [B']
            have : (1 - B) / (1 - δ) ≤ schedSurv (sched (shiftAdv A [y]) h) := by
              rw [div_le_iff₀ h1mδ]; linarith
            linarith
          have := ih (shiftAdv A [y]) B' hB' (fun h => stop (h ++ [y])) hcap_y (fun h => F (h ++ [y]))
          simpa [B'] using this
        -- Common submeasure `μ(y) = min(p(y), e^ε q(y))`
        let μ : ℕ → ℝ := fun y => min (p.pmf y) (Real.exp ε * q.pmf y)
        have hμ_nn : ∀ y, 0 ≤ μ y := fun y =>
          le_min (p.nonneg y) (mul_nonneg (Real.exp_nonneg _) (q.nonneg y))
        have hμ_sum : 1 - δ ≤ ∑ y ∈ U, μ y := by
          have hsub : ∀ y, μ y = p.pmf y - max (p.pmf y - Real.exp ε * q.pmf y) 0 := by
            intro y; simp only [μ]
            rcases le_total (p.pmf y) (Real.exp ε * q.pmf y) with h | h
            · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
            · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
          calc 1 - δ ≤ 1 - hockeyStick ε p q := by linarith [(A.isDP []).1]
            _ = ∑ y ∈ U, p.pmf y - ∑ y ∈ U, max (p.pmf y - Real.exp ε * q.pmf y) 0 := by
                rw [p.sum_of_subset Finset.subset_union_left]; rfl
            _ = ∑ y ∈ U, (p.pmf y - max (p.pmf y - Real.exp ε * q.pmf y) 0) := by
                rw [Finset.sum_sub_distrib]
            _ = ∑ y ∈ U, μ y := Finset.sum_congr rfl (fun y _ => (hsub y).symm)
        have h1mB_nn : 0 ≤ (1 - B) / (1 - δ) := div_nonneg (le_of_lt (sub_pos.mpr hB)) (le_of_lt h1mδ)
        calc 1 - B = (1 - δ) * ((1 - B) / (1 - δ)) := by field_simp [ne_of_gt h1mδ]
          _ ≤ (∑ y ∈ U, μ y) * ((1 - B) / (1 - δ)) := mul_le_mul_of_nonneg_right hμ_sum h1mB_nn
          _ = ∑ y ∈ U, μ y * ((1 - B) / (1 - δ)) := Finset.sum_mul _ _ _
          _ ≤ ∑ y ∈ U, μ y * ∑ h ∈ stoppedLeaves (shiftAdv A [y]) (fun h => stop (h ++ [y])) T,
                (if F (h ++ [y]) then Real.exp (schedE (sched (shiftAdv A [y]) h)) * transQ (shiftAdv A [y]) h
                 else transP (shiftAdv A [y]) h) :=
              Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (hchild y hy) (hμ_nn y))
          _ ≤ ∑ y ∈ U, ∑ x ∈ (stoppedLeaves (shiftAdv A [y]) (fun h => stop (h ++ [y])) T).image (fun h => h ++ [y]),
                (if F x then Real.exp (schedE (sched A x)) * transQ A x else transP A x) := by
              apply Finset.sum_le_sum
              intro y _
              rw [Finset.sum_image (fun a _ b _ hab => List.append_cancel_right hab), Finset.mul_sum]
              apply Finset.sum_le_sum
              intro h _
              rw [sched_append, schedE_append, Real.exp_add, transP_append, transQ_append]
              have hE1 : schedE (sched A [y]) = ε := by simp [sched, schedE, ε]
              have hP1 : transP A [y] = p.pmf y := by simp [transP, p]
              have hQ1 : transQ A [y] = q.pmf y := by simp [transQ, q]
              rw [hE1, hP1, hQ1]
              split_ifs
              · have h1 : μ y ≤ Real.exp ε * q.pmf y := min_le_right _ _
                have h2 : 0 ≤ Real.exp (schedE (sched (shiftAdv A [y]) h)) * transQ (shiftAdv A [y]) h :=
                  mul_nonneg (Real.exp_nonneg _) (transQ_nonneg _ _)
                have hmul := mul_le_mul_of_nonneg_right h1 h2
                linarith
              · have h1 : μ y ≤ p.pmf y := min_le_left _ _
                exact mul_le_mul_of_nonneg_right h1 (transP_nonneg _ _)
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨h₁, _, rfl⟩
        rcases hx2 with ⟨h₂, _, h2⟩
        have hlast := congrArg List.getLast? h2
        simp at hlast
        exact hne hlast.symm

/-- Rearranged stopped hockey-stick bound from `submeasure_backward_induction`:
`∑_{h ∈ S} P(h) - ∑_{h ∈ S} e^{E(h)} Q(h) ≤ B`. -/
lemma submeasure_stopped_hs {A : AdaptiveAdversary} {B : ℝ} (hB : B < 1)
    {stop : StoppingRule} {T : ℕ}
    (hcap : ∀ h ∈ stoppedLeaves A stop T, schedD (sched A h) ≤ B)
    {S : Finset (List ℕ)} (hS : S ⊆ stoppedLeaves A stop T) :
    ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (schedE (sched A h)) * transQ A h ≤ B := by
  have h1 := submeasure_backward_induction T A B hB stop hcap (fun h => decide (h ∈ S))
  have hsplit : ∑ h ∈ stoppedLeaves A stop T,
      (if decide (h ∈ S) then Real.exp (schedE (sched A h)) * transQ A h else transP A h) =
      ∑ h ∈ S, Real.exp (schedE (sched A h)) * transQ A h +
      (1 - ∑ h ∈ S, transP A h) := by
    rw [← Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop T) (fun h => h ∈ S)]
    have hfilt : (stoppedLeaves A stop T).filter (fun h => h ∈ S) = S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hS)
    have hA : ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∈ S),
        (if decide (h ∈ S) then Real.exp (schedE (sched A h)) * transQ A h else transP A h) =
        ∑ h ∈ S, Real.exp (schedE (sched A h)) * transQ A h := by
      rw [hfilt]; apply Finset.sum_congr rfl; intro h hh; simp [hh]
    have hB' : ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∉ S),
        (if decide (h ∈ S) then Real.exp (schedE (sched A h)) * transQ A h else transP A h) =
        1 - ∑ h ∈ S, transP A h := by
      have htot := sum_stoppedLeaves_transP A stop T
      rw [← Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop T) (fun h => h ∈ S),
          hfilt] at htot
      have hcongr : ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∉ S),
          (if decide (h ∈ S) then Real.exp (schedE (sched A h)) * transQ A h else transP A h) =
          ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∉ S), transP A h := by
        apply Finset.sum_congr rfl; intro h hh; simp [(Finset.mem_filter.mp hh).2]
      linarith
    linarith
  linarith

/-! ## Theorem 1: Sharp Additive Slacks for Basic Composition -/

/-- Exact one-sided additive slack `A₁(B) = log(δ_g / (δ_g - B))`. -/
noncomputable def slackA1 (δ_g B : ℝ) : ℝ :=
  Real.log (δ_g / (δ_g - B))

/-- Exact two-sided additive slack `A₂(B) = log((δ_g + B) / (δ_g - B))`. -/
noncomputable def slackA2 (δ_g B : ℝ) : ℝ :=
  Real.log ((δ_g + B) / (δ_g - B))

/-- Shifted basic-composition odometer: `E(s) + A` if `D(s) ≤ B`, else `∞`. -/
noncomputable def shiftedBasicOdometer (B A : ℝ) : Odometer :=
  fun s => if schedD s ≤ B then ENNReal.ofReal (schedE s + A) else ⊤

/-- **Theorem 1(a) (Zero-slack `(D2)`):** `U(s) = E(s)` on `D(s) ≤ δ_g` (and `∞` otherwise)
is a valid `(D2)` odometer with zero additive slack. -/
theorem basic_slack_d2_zero {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1) :
    D2Valid δ_g (shiftedBasicOdometer δ_g 0) := by
  intro A stop T S hsub hfin
  -- Replace `stop` by `stop' h := stop h || decide (schedD (sched A h ++ [A.param h]) > δ_g)`
  -- Wait: any `h ∈ S` has `schedD (sched A h) ≤ δ_g`, and since `schedD` is monotone along prefixes,
  -- every prefix of `h` also had `schedD ≤ δ_g`, so `h ∈ stoppedLeaves A stop' T`!
  let stop' : StoppingRule := fun h => stop h || decide (schedD (sched A h ++ [A.param h]) > δ_g)
  have hcap : ∀ n, ∀ h ∈ stoppedLeaves A stop' n, schedD (sched A h) ≤ δ_g := by
    intro n
    induction n with
    | zero =>
      intro h hh; simp only [stoppedLeaves, Finset.mem_singleton] at hh
      rw [hh, sched, schedD_nil]; exact le_of_lt hδ0
    | succ n ih =>
      intro h hh
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh
      rcases hh with ⟨h', hh', hh⟩
      by_cases hs : stop' h' = true
      · simp [hs] at hh; rw [hh]; exact ih h' hh'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh
        rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        simp only [stop', Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hs
        simpa [sched] using hs.2
  have hS_in : S ⊆ stoppedLeaves A stop' T := by
    -- Any leaf `h ∈ stoppedLeaves A stop T` with `schedD (sched A h) ≤ δ_g` also lies in `stoppedLeaves A stop' T`
    have hgen : ∀ n, ∀ h ∈ stoppedLeaves A stop n, schedD (sched A h) ≤ δ_g →
        h ∈ stoppedLeaves A stop' n := by
      intro n
      induction n with
      | zero => intro h hh _; simpa [stoppedLeaves] using hh
      | succ n ihn =>
        intro h hh hD
        simp only [stoppedLeaves, Finset.mem_biUnion] at hh ⊢
        rcases hh with ⟨h', hh', hh⟩
        by_cases hs : stop h' = true
        · simp [hs] at hh; rw [hh] at hD ⊢
          refine ⟨h', ihn h' hh' hD, ?_⟩
          have hs' : stop' h' = true := by simp [stop', hs]
          simp [hs']
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh
          rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
          have hD' : schedD (sched A h') ≤ δ_g :=
            le_trans (schedD_mono_append (sched A h') [A.param h']) (by simpa [sched] using hD)
          refine ⟨h', ihn h' hh' hD', ?_⟩
          have hs' : stop' h' = false := by
            simp only [stop', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
            exact ⟨by cases h : stop h' <;> simp_all, by simpa [sched] using hD⟩
          simp only [hs', Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
          exact ⟨y, hy, rfl⟩
    intro h hh
    have hD : schedD (sched A h) ≤ δ_g := by
      have hf := hfin h hh
      simp only [shiftedBasicOdometer, ne_eq, ite_eq_right_iff, ENNReal.ofReal_ne_top,
        imp_false, not_not] at hf
      exact hf
    exact hgen T h (hsub hh) hD
  have hhs := submeasure_stopped_hs hδ1 (hcap T) hS_in
  have hEq : ∑ h ∈ S, Real.exp (shiftedBasicOdometer δ_g 0 (sched A h)).toReal * transQ A h =
      ∑ h ∈ S, Real.exp (schedE (sched A h)) * transQ A h := by
    apply Finset.sum_congr rfl
    intro h hh
    have hD : schedD (sched A h) ≤ δ_g := by
      have hf := hfin h hh
      simp only [shiftedBasicOdometer, ne_eq, ite_eq_right_iff, ENNReal.ofReal_ne_top,
        imp_false, not_not] at hf
      exact hf
    simp [shiftedBasicOdometer, hD, ENNReal.toReal_ofReal (schedE_nonneg _)]
  rw [hEq]
  exact hhs

/-- Helper: extending a stopped leaf `h₀` to `histSupp A T` preserves `transP`. -/
def extHist (A : AdaptiveAdversary) (h₀ : List ℕ) : ℕ → Finset (List ℕ)
  | 0 => {h₀}
  | k + 1 => (extHist A h₀ k).biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h))

lemma extHist_drop (A : AdaptiveAdversary) (h₀ : List ℕ) (k : ℕ) :
    ∀ h ∈ extHist A h₀ k, h.drop k = h₀ ∧ h.length = h₀.length + k := by
  induction k with
  | zero => intro h hh; simp [extHist] at hh; simp [hh]
  | succ k ih =>
    intro h hh
    simp only [extHist, Finset.mem_biUnion, Finset.mem_image] at hh
    rcases hh with ⟨h', hh', y, _, rfl⟩
    exact ⟨by simpa using (ih h' hh').1, by simp [(ih h' hh').2]; omega⟩

lemma sum_extHist_transP (A : AdaptiveAdversary) (h₀ : List ℕ) (k : ℕ) :
    ∑ h ∈ extHist A h₀ k, transP A h = transP A h₀ := by
  induction k with
  | zero => simp [extHist]
  | succ k ih =>
    unfold extHist
    rw [Finset.sum_biUnion]
    · calc ∑ h ∈ extHist A h₀ k,
            ∑ x ∈ ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h), transP A x
          = ∑ h ∈ extHist A h₀ k, transP A h := by
            apply Finset.sum_congr rfl
            intro h _
            rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
            simp only [transP, ← Finset.mul_sum]
            rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
        _ = transP A h₀ := ih
    · intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y₁, _, rfl⟩; rcases hx2 with ⟨y₂, _, h2⟩
      exact hne (List.cons.inj h2).2.symm

lemma stoppedLeaves_len_le (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    ∀ h ∈ stoppedLeaves A stop T, h.length ≤ T := by
  induction T with
  | zero => intro h hh; simp [stoppedLeaves] at hh; simp [hh]
  | succ T ih =>
    intro h hh
    simp only [stoppedLeaves, Finset.mem_biUnion] at hh
    rcases hh with ⟨h', hh', hh⟩
    split_ifs at hh
    · simp only [Finset.mem_singleton] at hh; rw [hh]; exact Nat.le_succ_of_le (ih h' hh')
    · simp only [Finset.mem_image] at hh; rcases hh with ⟨y, _, rfl⟩; exact Nat.succ_le_succ (ih h' hh')

/-- Every length-`T` history `h ∈ histSupp A T` has a unique stopped prefix in `stoppedLeaves A stop T`
such that `h ∈ extHist A h₀ (T - h₀.length)`. -/
lemma histSupp_covered_by_stoppedLeaves (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    ∀ h ∈ histSupp A T,
      ∃ h₀ ∈ stoppedLeaves A stop T, h ∈ extHist A h₀ (T - h₀.length) := by
  induction T with
  | zero =>
    intro h hh; simp only [histSupp, Finset.mem_singleton] at hh
    exact ⟨[], by simp [stoppedLeaves], by simp [hh, extHist]⟩
  | succ T ih =>
    intro h hh
    simp only [histSupp, Finset.mem_biUnion, Finset.mem_image] at hh
    rcases hh with ⟨h', hh', y, hy, rfl⟩
    rcases ih h' hh' with ⟨h₀, hh₀, hh'in⟩
    have hle := stoppedLeaves_len_le A stop T h₀ hh₀
    by_cases hs : stop h₀ = true
    · refine ⟨h₀, ?_, ?_⟩
      · simp only [stoppedLeaves, Finset.mem_biUnion]
        exact ⟨h₀, hh₀, by simp [hs]⟩
      · have harith : T + 1 - h₀.length = (T - h₀.length) + 1 := by omega
        rw [harith]
        simp only [extHist, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨h', hh'in, y, hy, rfl⟩
    · -- Since `stop h₀ = false`, `h₀.length = T`, so `h' = h₀`!
      have hlen_eq : ∀ m, ∀ x ∈ stoppedLeaves A stop m, stop x = false → x.length = m := by
        intro m
        induction m with
        | zero => intro x hx _; simp [stoppedLeaves] at hx; simp [hx]
        | succ m ihm =>
          intro x hx hsx
          simp only [stoppedLeaves, Finset.mem_biUnion] at hx
          rcases hx with ⟨p, hp, hx⟩
          split_ifs at hx with hsp
          · simp only [Finset.mem_singleton] at hx; rw [hx] at hsx; simp [hsp] at hsx
          · simp only [Finset.mem_image] at hx
            rcases hx with ⟨z, _, rfl⟩
            simp [ihm p hp (by cases h : stop p <;> simp_all)]
      have h0eq := hlen_eq T h₀ hh₀ (by cases h : stop h₀ <;> simp_all)
      have h0sub : T - h₀.length = 0 := by omega
      rw [h0sub] at hh'in
      simp only [extHist, Finset.mem_singleton] at hh'in
      rcases hh'in with rfl
      refine ⟨y :: h', ?_, ?_⟩
      · simp only [stoppedLeaves, Finset.mem_biUnion]
        refine ⟨h', hh₀, ?_⟩
        simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
        exact ⟨y, hy, rfl⟩
      · have : T + 1 - (y :: h').length = 0 := by simp [h0eq]
        rw [this]; simp [extHist]

/-- **Theorem 1(a) (One-sided `(D1)` achievability):** `U(s) = E(s) + A` on `D(s) ≤ B` is
one-sided `(D1)`-valid whenever `A ≥ A₁(B) = log(δ_g / (δ_g - B))`. -/
theorem basic_slack_d1_one_sided_achievability {δ_g B A : ℝ}
    (hB0 : 0 < B) (hBδ : B < δ_g) (hδ1 : δ_g < 1) (hA : slackA1 δ_g B ≤ A) :
    D1ValidOneSided δ_g (shiftedBasicOdometer B A) := by
  have hA_pos : 0 < A := by
    have h1 : 1 < δ_g / (δ_g - B) := (one_lt_div (by linarith)).mpr (by linarith)
    exact lt_of_lt_of_le (Real.log_pos h1) hA
  intro Adv T
  let stop : StoppingRule := fun h =>
    decide (privLoss Adv h > (shiftedBasicOdometer B A (sched Adv h) : EReal)) ||
    decide (schedD (sched Adv h ++ [Adv.param h]) > B)
  have hcap : ∀ n, ∀ h ∈ stoppedLeaves Adv stop n, schedD (sched Adv h) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro h hh; simp only [stoppedLeaves, Finset.mem_singleton] at hh
      rw [hh, sched, schedD_nil]; exact le_of_lt hB0
    | succ n ih =>
      intro h hh
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh
      rcases hh with ⟨h', hh', hh⟩
      by_cases hs : stop h' = true
      · simp [hs] at hh; rw [hh]; exact ih h' hh'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh
        rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        simp only [stop, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hs
        simpa [sched] using hs.2
  let Fplus := (stoppedLeaves Adv stop T).filter (fun h =>
    privLoss Adv h > (shiftedBasicOdometer B A (sched Adv h) : EReal))
  -- Every bad history `h ∈ histSupp Adv T` extends some leaf `h₀ ∈ Fplus`
  set bad := (histSupp Adv T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss Adv (h.drop (T - t)) > (shiftedBasicOdometer B A (sched Adv (h.drop (T - t))) : EReal))
  have hbad_sub : bad ⊆ Fplus.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)) := by
    intro h hh
    simp only [bad, Finset.mem_filter] at hh
    rcases hh with ⟨hhSupp, hbad⟩
    rcases histSupp_covered_by_stoppedLeaves Adv stop T h hhSupp with ⟨h₀, hh₀, hhin⟩
    have hdrop := (extHist_drop Adv h₀ (T - h₀.length) h hhin).1
    have hle := stoppedLeaves_len_le Adv stop T h₀ hh₀
    -- Show `h₀ ∈ Fplus`!
    -- If `h₀ ∉ Fplus`, then `stop` did not fire by crossing at `h₀` or earlier;
    -- wait: if `stop` fired because `D_{t+1} > B`, then for every `t > h₀.length`, `D_t > B` so `U_t = ⊤`!
    -- And for `t < h₀.length`, `stop` was false at `h.drop (T - t)` so no crossing happened!
    have hh₀_in : h₀ ∈ Fplus := by
      simp only [Fplus, Finset.mem_filter]
      refine ⟨hh₀, ?_⟩
      rcases hbad with ⟨t, ht, hcross⟩
      have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hUfin : shiftedBasicOdometer B A (sched Adv (h.drop (T - t))) ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top] at hcross; exact not_lt.mpr le_top hcross
      have hDt_le : schedD (sched Adv (h.drop (T - t))) ≤ B := by
        simp only [shiftedBasicOdometer, ne_eq, ite_eq_right_iff, ENNReal.ofReal_ne_top,
          imp_false, not_not] at hUfin
        exact hUfin
      -- Show `t = h₀.length`!
      -- First, can `t > h₀.length`? If `h₀.length < t`, then `h₀.length < T` so `stop h₀ = true`
      -- (because `stoppedLeaves` only leaves `h₀` with `h₀.length < T` if `stop h₀ = true`).
      -- Either `privLoss Adv h₀ > U(h₀)` (done!) or `schedD (sched Adv h₀ ++ [Adv.param h₀]) > B`,
      -- which contradicts `hDt_le` since `h.drop (T - t)` extends `h₀` by at least 1 step!
      by_cases hcr0 : privLoss Adv h₀ > (shiftedBasicOdometer B A (sched Adv h₀) : EReal)
      · exact hcr0
      · exfalso
        have hlen_h : h.length = T := mem_histSupp_length hhSupp
        rcases lt_trichotomy t h₀.length with hlt | heq | hgt
        · -- `t < h₀.length`: `h.drop (T - t)` is a strict prefix of `h₀`, so `stop` was false there!
          -- Every strict prefix `p` of a leaf `h₀ ∈ stoppedLeaves Adv stop T` has `stop p = false`!
          have hstrict_false : ∀ m, ∀ x ∈ stoppedLeaves Adv stop m, ∀ k, 0 < k → k ≤ x.length →
              stop (x.drop k) = false := by
            intro m
            induction m with
            | zero => intro x hx k hk hkle; simp [stoppedLeaves] at hx; subst hx; simp at hkle; omega
            | succ m ihm =>
              intro x hx k hk hkle
              simp only [stoppedLeaves, Finset.mem_biUnion] at hx
              rcases hx with ⟨p, hp, hx⟩
              by_cases hsp : stop p = true
              · simp [hsp] at hx; rw [hx] at hkle ⊢; exact ihm p hp k hk hkle
              · simp [hsp] at hx
                rcases hx with ⟨y, _, rfl⟩
                cases k with
                | zero => omega
                | succ k' =>
                  simp only [List.drop_succ_cons]
                  by_cases hk' : k' = 0
                  · subst hk'; simp only [List.drop_zero]; cases h : stop p <;> simp_all
                  · simp only [List.length_cons] at hkle
                    exact ihm p hp k' (by omega) (by omega)
          have harith : T - h₀.length + (h₀.length - t) = T - t := by omega
          have hpref : h.drop (T - t) = h₀.drop (h₀.length - t) := by
            conv_rhs => rw [← hdrop]
            rw [List.drop_drop, hdrop, harith]
          have hs_false := hstrict_false T h₀ hh₀ (h₀.length - t) (by omega) (by omega)
          rw [← hpref] at hs_false
          simp only [stop, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs_false
          exact hs_false.1 hcross
        · -- `t = h₀.length`: then `h.drop (T - t) = h₀`, contradicting `hcr0`!
          rw [heq, hdrop] at hcross
          exact hcr0 hcross
        · -- `h₀.length < t ≤ T`: `stop h₀ = true`, and since `¬hcr0`, `schedD (sched Adv h₀ ++ [Adv.param h₀]) > B`
          have hs0 : stop h₀ = true := by
            have hlen_eq : ∀ m, ∀ x ∈ stoppedLeaves Adv stop m, stop x = false → x.length = m := by
              intro m
              induction m with
              | zero => intro x hx _; simp [stoppedLeaves] at hx; simp [hx]
              | succ m ihm =>
                intro x hx hsx
                simp only [stoppedLeaves, Finset.mem_biUnion] at hx
                rcases hx with ⟨p, hp, hx⟩
                split_ifs at hx with hsp
                · simp only [Finset.mem_singleton] at hx; rw [hx] at hsx; simp [hsp] at hsx
                · simp only [Finset.mem_image] at hx
                  rcases hx with ⟨z, _, rfl⟩
                  simp [ihm p hp (by cases h : stop p <;> simp_all)]
            by_contra hsf
            have := hlen_eq T h₀ hh₀ (by cases h : stop h₀ <;> simp_all)
            omega
          simp only [stop, Bool.or_eq_true, decide_eq_true_eq] at hs0
          have hDnext : B < schedD (sched Adv h₀ ++ [Adv.param h₀]) := hs0.resolve_left hcr0
          -- `h.drop (T - t)` has length `t ≥ h₀.length + 1` and drops to `h₀`, so its schedule starts with `sched Adv h₀ ++ [Adv.param h₀]`!
          have hstep : ∃ y hrest, h.drop (T - t) = hrest ++ (y :: h₀) := by
            have h1 : (h.drop (T - t)).drop (t - h₀.length - 1) =
                (h.drop (T - h₀.length - 1)) := by
              rw [List.drop_drop]; congr 1; omega
            have hlen1 : (h.drop (T - h₀.length - 1)).length = h₀.length + 1 := by
              simp [hlen_h]; omega
            cases hsub : h.drop (T - h₀.length - 1) with
            | nil => simp [hsub] at hlen1
            | cons y tail =>
              have htail : tail = h₀ := by
                have h2 : (y :: tail).drop 1 = h₀ := by
                  rw [← hsub, List.drop_drop]
                  have : T - h₀.length - 1 + 1 = T - h₀.length := by omega
                  rw [this, hdrop]
                simpa using h2
              rw [htail] at hsub
              refine ⟨y, (h.drop (T - t)).take (t - h₀.length - 1), ?_⟩
              rw [← hsub, ← h1, List.take_append_drop]
          rcases hstep with ⟨y, hrest, heq_h⟩
          rw [heq_h, sched_append] at hDt_le
          have hmono := schedD_mono_append (sched Adv (y :: h₀)) (sched (shiftAdv Adv (y :: h₀)) hrest)
          simp only [sched] at hmono hDt_le
          linarith
    simp only [Finset.mem_biUnion]
    exact ⟨h₀, hh₀_in, hhin⟩
  have hP_bad : ∑ h ∈ bad, transP Adv h ≤ ∑ h₀ ∈ Fplus, transP Adv h₀ := by
    calc ∑ h ∈ bad, transP Adv h
        ≤ ∑ h ∈ Fplus.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)), transP Adv h :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun h _ _ => transP_nonneg Adv h)
      _ ≤ ∑ h₀ ∈ Fplus, ∑ h ∈ extHist Adv h₀ (T - h₀.length), transP Adv h := by
          clear hbad_sub
          induction Fplus using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hle_union : ∑ h ∈ extHist Adv a (T - a.length) ∪ s.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)), transP Adv h ≤
                ∑ h ∈ extHist Adv a (T - a.length), transP Adv h +
                ∑ h ∈ s.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)), transP Adv h := by
              rw [← Finset.sum_union_inter]
              have hnn : 0 ≤ ∑ h ∈ extHist Adv a (T - a.length) ∩ s.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)), transP Adv h :=
                Finset.sum_nonneg (fun h _ => transP_nonneg Adv h)
              linarith
            linarith
      _ = ∑ h₀ ∈ Fplus, transP Adv h₀ := by
          apply Finset.sum_congr rfl; intro h₀ _; exact sum_extHist_transP Adv h₀ _
  -- Apply `submeasure_stopped_hs` to `Fplus`: on `Fplus`, `e^{E(h)} Q(h) ≤ e^{-A} P(h)`!
  have hhs := submeasure_stopped_hs (lt_trans hBδ hδ1) (hcap T) (Finset.filter_subset _ _ : Fplus ⊆ _)
  have hQ_le : ∑ h ∈ Fplus, Real.exp (schedE (sched Adv h)) * transQ Adv h ≤
      Real.exp (-A) * ∑ h ∈ Fplus, transP Adv h := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    have hcr := (Finset.mem_filter.mp hh).2
    have hD : schedD (sched Adv h) ≤ B := hcap T h (Finset.mem_filter.mp hh).1
    by_cases hp : transP Adv h = 0
    · exfalso
      -- If `transP Adv h = 0`, `privLoss Adv h ≤ 0 ≤ U`, contradicting `hcr`
      unfold privLoss at hcr
      simp only [hp, ↓reduceIte] at hcr
      split_ifs at hcr
      · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
      · exact not_lt.mpr bot_le hcr
    · have hppos : 0 < transP Adv h := lt_of_le_of_ne (transP_nonneg Adv h) (Ne.symm hp)
      rw [privLoss_gt_iff hppos] at hcr
      have hUeq : (shiftedBasicOdometer B A (sched Adv h)).toReal = schedE (sched Adv h) + A := by
        simp only [shiftedBasicOdometer, hD, ↓reduceIte]
        exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched Adv h)])
      rw [hUeq, Real.exp_add] at hcr
      have hmul : Real.exp (-A) * (Real.exp (schedE (sched Adv h)) * Real.exp A * transQ Adv h) ≤
          Real.exp (-A) * transP Adv h :=
        mul_le_mul_of_nonneg_left (le_of_lt hcr.2) (Real.exp_nonneg _)
      have hcancel : Real.exp (-A) * (Real.exp (schedE (sched Adv h)) * Real.exp A * transQ Adv h) =
          Real.exp (schedE (sched Adv h)) * transQ Adv h := by
        calc Real.exp (-A) * (Real.exp (schedE (sched Adv h)) * Real.exp A * transQ Adv h)
            = (Real.exp (-A) * Real.exp A) * (Real.exp (schedE (sched Adv h)) * transQ Adv h) := by ring
          _ = Real.exp (schedE (sched Adv h)) * transQ Adv h := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
  have h1m_pos : 0 < 1 - Real.exp (-A) := by
    have : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hbound : (1 - Real.exp (-A)) * ∑ h ∈ Fplus, transP Adv h ≤ B := by linarith
  have hratio : B / (1 - Real.exp (-A)) ≤ δ_g := by
    have hA1 : Real.exp (-A) ≤ (δ_g - B) / δ_g := by
      calc Real.exp (-A) ≤ Real.exp (-(slackA1 δ_g B)) := Real.exp_le_exp.mpr (by linarith)
        _ = (δ_g / (δ_g - B))⁻¹ := by
            rw [Real.exp_neg, slackA1, Real.exp_log (div_pos (by linarith) (by linarith))]
        _ = (δ_g - B) / δ_g := inv_div _ _
    rw [div_le_iff₀ h1m_pos]
    have hδpos : 0 < δ_g := by linarith
    have h1 : 1 - (δ_g - B) / δ_g = B / δ_g := by field_simp [ne_of_gt hδpos]; ring
    have h2 : δ_g * (B / δ_g) = B := mul_div_cancel₀ B (ne_of_gt hδpos)
    nlinarith
  have hFplus_le : ∑ h ∈ Fplus, transP Adv h ≤ δ_g := by
    calc ∑ h ∈ Fplus, transP Adv h ≤ B / (1 - Real.exp (-A)) := (le_div_iff₀' h1m_pos).mpr hbound
      _ ≤ δ_g := hratio
  exact le_trans hP_bad hFplus_le

/-- **Theorem 1(a) (One-sided `(D1)` sharpness):** for any `b < A₁(B)`, no one-sided `(D1)`
odometer can report `≤ b` on the single-round schedule `[(0, B)]`. -/
theorem basic_slack_d1_one_sided_sharpness {δ_g B : ℝ} (hB0 : 0 < B) (hBδ : B < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidOneSided δ_g U) :
    ENNReal.ofReal (slackA1 δ_g B) ≤ U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] := by
  by_cases htop : U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push_neg at hlt
    set u := (U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)]).toReal
    -- Pick `b ∈ (max u 0, A₁(B))` close enough to `A₁(B)` that `p = B / (1 - e^{-b}) ∈ (δ_g, 1)`
    have hA1_pos : 0 < slackA1 δ_g B :=
      Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
    have hlow_lt : max u (Real.log (1 / (1 - B))) < slackA1 δ_g B := by
      refine max_lt hlt ?_
      unfold slackA1
      apply Real.log_lt_log (div_pos zero_lt_one (by linarith))
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    let b := (max u (Real.log (1 / (1 - B))) + slackA1 δ_g B) / 2
    have hb_def : b = (max u (Real.log (1 / (1 - B))) + slackA1 δ_g B) / 2 := rfl
    have hb_gt_u : u < b := by
      have := le_max_left u (Real.log (1 / (1 - B))); linarith
    have hb_gt_log : Real.log (1 / (1 - B)) < b := by
      have := le_max_right u (Real.log (1 / (1 - B))); linarith
    have hb_lt_A1 : b < slackA1 δ_g B := by linarith
    have hb_pos : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb_gt_u
    let z := Real.exp (-b)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_lt_one : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mz_pos : 0 < 1 - z := by linarith
    let p := B / (1 - z)
    have hp_mul : (1 - z) * p = B := by
      simp only [p]; rw [mul_comm]; exact div_mul_cancel₀ B (ne_of_gt h1mz_pos)
    have hp_gt_δ : δ_g < p := by
      have hz_gt : (δ_g - B) / δ_g < z := by
        calc (δ_g - B) / δ_g = Real.exp (-(slackA1 δ_g B)) := by
              rw [Real.exp_neg, slackA1, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
          _ < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
      rw [lt_div_iff₀ h1mz_pos]
      have hδpos : 0 < δ_g := by linarith
      have h1 : δ_g * (1 - (δ_g - B) / δ_g) = B := by field_simp [ne_of_gt hδpos]; ring
      nlinarith
    have hp_lt_one : p < 1 := by
      rw [div_lt_one h1mz_pos]
      have : z < 1 - B := by
        calc z = Real.exp (-b) := rfl
          _ < Real.exp (-Real.log (1 / (1 - B))) := Real.exp_lt_exp.mpr (by linarith)
          _ = 1 - B := by
              rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one (by linarith)), one_div, inv_inv]
      linarith
    -- Construct the 1-round `(0, B)`-DP 3-point adversary: `P = (p, 1 - p, 0)`, `Q = (zp, 1 - p, B)`
    let dP : FinDist := FinDist.threePoint p (1 - p) 0 (by linarith) (by linarith) le_rfl (by ring)
    let dQ : FinDist := FinDist.threePoint (z * p) (1 - p) B
      (mul_nonneg (le_of_lt hz_pos) (by linarith)) (by linarith) (le_of_lt hB0)
      (by linarith)
    have hdp : IsDP 0 B dP dQ := by
      have hzp : p - z * p = B := by linarith
      have hU : dP.supp ∪ dQ.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      have hU' : dQ.supp ∪ dP.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      constructor
      · unfold hockeyStick; rw [hU]
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp [dP, dQ, FinDist.threePoint, hzp, le_of_lt hB0]
      · unfold hockeyStick; rw [hU']
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [dP, dQ, FinDist.threePoint, Real.exp_zero, one_mul, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          sub_self, sub_zero, max_self, add_zero]
        rw [max_eq_right (by linarith), max_eq_left (le_of_lt hB0), zero_add]
        linarith
    let Adv : AdaptiveAdversary :=
      { param := fun _ => Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)
        p := fun _ => dP
        q := fun _ => dQ
        isDP := fun _ => hdp }
    have h1 := hD1 Adv 1
    -- History `[0]` lies in the bad set and has `transP Adv [0] = p > δ_g`!
    have hmem_supp : [0] ∈ histSupp Adv 1 := by
      simp [histSupp, Adv, dP, FinDist.threePoint]
    have hP0 : transP Adv [0] = p := by simp [transP, Adv, dP, FinDist.threePoint]
    have hQ0 : transQ Adv [0] = z * p := by simp [transQ, Adv, dQ, FinDist.threePoint]
    have hbad0 : [0] ∈ (histSupp Adv 1).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 1, privLoss Adv (h.drop (1 - t)) > (U (sched Adv (h.drop (1 - t))) : EReal)) := by
      simp only [Finset.mem_filter]
      refine ⟨hmem_supp, 1, by simp, ?_⟩
      simp only [Nat.sub_self, List.drop_zero]
      have hpos0 : 0 < transP Adv [0] := by rw [hP0]; linarith
      rw [privLoss_gt_iff hpos0]
      have hsched : sched Adv [0] = [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] := by
        simp [sched, Adv]
      rw [hsched]
      refine ⟨htop, ?_⟩
      rw [hP0, hQ0]
      have hexp : Real.exp u * z < 1 := by
        rw [show z = Real.exp (-b) from rfl, ← Real.exp_add, Real.exp_lt_one_iff]
        linarith
      nlinarith
    have hle : transP Adv [0] ≤ δ_g :=
      le_trans (Finset.single_le_sum (fun h _ => transP_nonneg Adv h) hbad0) h1
    linarith

/-- **Theorem 1(b): Single-round lower bound under one-sided `(D1)`.**
For `ε₁ ≥ 0` and `0 < δ₁ < δ_g < (1 + e^{-ε₁} δ₁) / (1 + e^{-ε₁})`, every valid one-sided
`(D1)` odometer satisfies `U_{δ_g}([(ε₁, δ₁)]) ≥ ε₁ + log(1 / (1 - δ₁ / δ_g))`. -/
theorem single_round_d1_lower_bound {δ_g ε₁ δ₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hδ₁0 : 0 < δ₁) (hδ₁g : δ₁ < δ_g) (hδg1 : δ_g < 1)
    (hδg_ub : δ_g < (1 + Real.exp (-ε₁) * δ₁) / (1 + Real.exp (-ε₁)))
    {U : Odometer} (hD1 : D1ValidOneSided δ_g U) :
    ENNReal.ofReal (ε₁ + Real.log (1 / (1 - δ₁ / δ_g))) ≤
      U [⟨ε₁, δ₁, hε₁, le_of_lt hδ₁0, lt_trans hδ₁g hδg1⟩] := by
  let p₁ : Param := ⟨ε₁, δ₁, hε₁, le_of_lt hδ₁0, lt_trans hδ₁g hδg1⟩
  by_cases htop : U [p₁] = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    -- For every sufficiently small `η > 0`, the symmetric 3-point pair proves `(U [p₁]).toReal ≥ ε₁ + log(1 / (1 - δ₁ / (δ_g + η)))`
    have hstep : ∀ η : ℝ, 0 < η →
        δ_g + η + Real.exp (-ε₁) * (δ_g + η - δ₁) ≤ 1 →
        ε₁ + Real.log (1 / (1 - δ₁ / (δ_g + η))) ≤ (U [p₁]).toReal := by
      intro η hη hfeas
      let p := δ_g + η
      have hp_pos : 0 < p := by linarith
      let w1 := Real.exp (-ε₁) * (p - δ₁)
      have hw1_pos : 0 < w1 := mul_pos (Real.exp_pos _) (by linarith)
      let w2 := 1 - p - w1
      have hw2_nn : 0 ≤ w2 := by linarith
      let dP : FinDist := FinDist.threePoint p w1 w2 (le_of_lt hp_pos) (le_of_lt hw1_pos) hw2_nn (by ring)
      let dQ : FinDist := FinDist.threePoint w1 p w2 (le_of_lt hw1_pos) (le_of_lt hp_pos) hw2_nn (by ring)
      have hdp : IsDP ε₁ δ₁ dP dQ := by
        have hew1 : Real.exp ε₁ * w1 = p - δ₁ := by
          simp only [w1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have he1 : 1 ≤ Real.exp ε₁ := Real.one_le_exp hε₁
        have hU : dP.supp ∪ dQ.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
        have hU' : dQ.supp ∪ dP.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
        have h1side : hockeyStick ε₁ dP dQ ≤ δ₁ := by
          unfold hockeyStick; rw [hU]
          have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
          rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [dP, dQ, FinDist.threePoint, ↓reduceIte,
            show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have h0 : max (p - Real.exp ε₁ * w1) 0 = δ₁ := by rw [hew1]; simp [le_of_lt hδ₁0]
          have h1 : max (w1 - Real.exp ε₁ * p) 0 = 0 := max_eq_right (by
            have : w1 ≤ p := by
              have : Real.exp (-ε₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              nlinarith
            nlinarith)
          have h2 : max (w2 - Real.exp ε₁ * w2) 0 = 0 := max_eq_right (by nlinarith)
          rw [h0, h1, h2]; linarith
        have h2side : hockeyStick ε₁ dQ dP ≤ δ₁ := by
          unfold hockeyStick; rw [hU']
          have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
          rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [dP, dQ, FinDist.threePoint, ↓reduceIte,
            show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have h0 : max (w1 - Real.exp ε₁ * p) 0 = 0 := max_eq_right (by
            have : w1 ≤ p := by
              have : Real.exp (-ε₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              nlinarith
            nlinarith)
          have h1 : max (p - Real.exp ε₁ * w1) 0 = δ₁ := by rw [hew1]; simp [le_of_lt hδ₁0]
          have h2 : max (w2 - Real.exp ε₁ * w2) 0 = 0 := max_eq_right (by nlinarith)
          rw [h0, h1, h2]; linarith
        exact ⟨h1side, h2side⟩
      let Adv : AdaptiveAdversary :=
        { param := fun _ => p₁, p := fun _ => dP, q := fun _ => dQ, isDP := fun _ => hdp }
      by_contra hlt
      push_neg at hlt
      have h1 := hD1 Adv 1
      have hmem : [0] ∈ histSupp Adv 1 := by simp [histSupp, Adv, dP, FinDist.threePoint]
      have hP0 : transP Adv [0] = p := by simp [transP, Adv, dP, FinDist.threePoint]
      have hQ0 : transQ Adv [0] = w1 := by simp [transQ, Adv, dQ, FinDist.threePoint]
      have hratio : p / w1 = Real.exp ε₁ * (1 / (1 - δ₁ / p)) := by
        simp only [w1]
        have hpmδ : p - δ₁ ≠ 0 := by linarith
        have hp0 : p ≠ 0 := ne_of_gt hp_pos
        have h1m : 1 - δ₁ / p = (p - δ₁) / p := by field_simp [hp0]
        rw [h1m, Real.exp_neg]
        field_simp [hp0, hpmδ, ne_of_gt (Real.exp_pos ε₁)]
      have hbad : [0] ∈ (histSupp Adv 1).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 1, privLoss Adv (h.drop (1 - t)) > (U (sched Adv (h.drop (1 - t))) : EReal)) := by
        simp only [Finset.mem_filter]
        refine ⟨hmem, 1, by simp, ?_⟩
        simp only [Nat.sub_self, List.drop_zero]
        rw [privLoss_gt_iff (by rw [hP0]; exact hp_pos)]
        have hsched : sched Adv [0] = [p₁] := by simp [sched, Adv]
        rw [hsched]
        refine ⟨htop, ?_⟩
        rw [hP0, hQ0, gt_iff_lt, ← lt_div_iff₀ hw1_pos, hratio]
        have h1mp_pos : 0 < 1 - δ₁ / p := by
          rw [sub_pos, div_lt_one hp_pos]; linarith
        calc Real.exp (U [p₁]).toReal
            < Real.exp (ε₁ + Real.log (1 / (1 - δ₁ / p))) := Real.exp_lt_exp.mpr hlt
          _ = Real.exp ε₁ * (1 / (1 - δ₁ / p)) := by
              rw [Real.exp_add, Real.exp_log (div_pos zero_lt_one h1mp_pos)]
      have hle := le_trans (Finset.single_le_sum (fun h _ => transP_nonneg Adv h) hbad) h1
      linarith
    -- Let `η ↓ 0` using strict feasibility at `η = 0` from `hδg_ub`!
    have hgap : δ_g + Real.exp (-ε₁) * (δ_g - δ₁) < 1 := by
      have hden : 0 < 1 + Real.exp (-ε₁) := by positivity
      have := (lt_div_iff₀ hden).mp hδg_ub
      linarith
    by_contra hlt
    push_neg at hlt
    -- `ε₁ + log(1 / (1 - δ₁ / (δ_g + η)))` is continuous at `η = 0`, so for small `η > 0` it still exceeds `(U [p₁]).toReal`!
    set L0 := ε₁ + Real.log (1 / (1 - δ₁ / δ_g))
    have h1m0 : 0 < 1 - δ₁ / δ_g := by rw [sub_pos, div_lt_one (by linarith)]; exact hδ₁g
    have hdiff : 0 < L0 - (U [p₁]).toReal := by linarith
    -- Pick `η > 0` small enough that both `hfeas` holds and `1 - δ₁/(δ_g + η) < (1 - δ₁/δ_g) * exp(L0 - (U [p₁]).toReal)`
    let M := Real.exp (L0 - (U [p₁]).toReal)
    have hM_gt1 : 1 < M := Real.one_lt_exp_iff.mpr hdiff
    have hη_bound1 : 0 < (1 - (δ_g + Real.exp (-ε₁) * (δ_g - δ₁))) / (1 + Real.exp (-ε₁)) :=
      div_pos (by linarith) (by positivity)
    -- For `η > 0`, `1 - δ₁ / (δ_g + η) - (1 - δ₁ / δ_g) = δ₁ * η / (δ_g * (δ_g + η)) ≤ η / δ_g`
    let η := min ((1 - (δ_g + Real.exp (-ε₁) * (δ_g - δ₁))) / (2 * (1 + Real.exp (-ε₁))))
                 ((M - 1) * (1 - δ₁ / δ_g) * δ_g / 2)
    have hη_pos : 0 < η := lt_min (div_pos (by linarith) (by positivity))
      (div_pos (mul_pos (mul_pos (by linarith) h1m0) (by linarith)) two_pos)
    have hfeas : δ_g + η + Real.exp (-ε₁) * (δ_g + η - δ₁) ≤ 1 := by
      have h1 : η ≤ (1 - (δ_g + Real.exp (-ε₁) * (δ_g - δ₁))) / (2 * (1 + Real.exp (-ε₁))) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + Real.exp (-ε₁)))).mp h1
      nlinarith
    have hbound := hstep η hη_pos hfeas
    have hη2 : η ≤ (M - 1) * (1 - δ₁ / δ_g) * δ_g / 2 := min_le_right _ _
    have h1m_η_lt : 1 - δ₁ / (δ_g + η) < M * (1 - δ₁ / δ_g) := by
      have hδpos : 0 < δ_g := by linarith
      have hδn : 0 < δ_g + η := by linarith
      have hdiff_eq : (1 - δ₁ / (δ_g + η)) - (1 - δ₁ / δ_g) = δ₁ * η / (δ_g * (δ_g + η)) := by
        field_simp [ne_of_gt hδpos, ne_of_gt hδn]; ring
      have hle1 : δ₁ * η / (δ_g * (δ_g + η)) ≤ η / δ_g := by
        rw [div_le_div_iff₀ (mul_pos hδpos hδn) hδpos]
        have h1 : δ₁ * δ_g ≤ δ_g * (δ_g + η) := by nlinarith
        nlinarith
      have hlt2 : η / δ_g < (M - 1) * (1 - δ₁ / δ_g) := by
        rw [div_lt_iff₀ hδpos]
        have : 0 < (M - 1) * (1 - δ₁ / δ_g) * δ_g := mul_pos (mul_pos (by linarith) h1m0) hδpos
        linarith
      linarith
    have h1m_η_pos : 0 < 1 - δ₁ / (δ_g + η) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hlog_gt : (U [p₁]).toReal < ε₁ + Real.log (1 / (1 - δ₁ / (δ_g + η))) := by
      have hdiv_gt : 1 / (M * (1 - δ₁ / δ_g)) < 1 / (1 - δ₁ / (δ_g + η)) :=
        one_div_lt_one_div_of_lt h1m_η_pos h1m_η_lt
      have hlog_lt := Real.log_lt_log (div_pos zero_lt_one (mul_pos (by linarith) h1m0)) hdiv_gt
      have hlog_lhs : Real.log (1 / (M * (1 - δ₁ / δ_g))) =
          Real.log (1 / (1 - δ₁ / δ_g)) - (L0 - (U [p₁]).toReal) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h1m0),
            Real.log_exp, one_div, Real.log_inv]
        ring
      rw [hlog_lhs] at hlog_lt
      simp only [L0] at hlog_lt
      linarith
    linarith

/-! ## Theorem 2: Exact Prefix-Branching Domain Characterization for (D1) -/

/-- A schedule `r` ends at its first positive-`δ` entry if `r = r₀ ++ [p]` with `r₀` pure
and `0 < p.delta`. -/
def EndsAtFirstPosDelta (r : Schedule) : Prop :=
  ∃ (r₀ : Schedule) (p : Param), r = r₀ ++ [p] ∧ r₀.IsPure ∧ 0 < p.delta

/-- Branch supremum `B_r(U) := sup {D(s) : s ⪰ r, U(s) < ∞}` (with `sup ∅ := 0`). -/
noncomputable def branchSup (U : Odometer) (r : Schedule) : ℝ :=
  sSup {x : ℝ | x = 0 ∨ ∃ s : Schedule, r <+: s ∧ U s ≠ ⊤ ∧ x = schedD s}

/-- Branch supremum for a schedule set `S`: `B_r(S) := sup {D(s) : s ∈ S, s ⪰ r}`. -/
noncomputable def branchSupSet (S : Set Schedule) (r : Schedule) : ℝ :=
  sSup {x : ℝ | x = 0 ∨ ∃ s ∈ S, r <+: s ∧ x = schedD s}

/-- Helper: any finite-report schedule under `(D1)` must satisfy `D(s) ≤ δ_g`
(witnessed by independent bit-reveal mechanisms). -/
lemma d1_finite_implies_schedD_le {δ_g : ℝ} {U : Odometer} (hD1 : D1ValidOneSided δ_g U)
    {s : Schedule} (hfin : U s ≠ ⊤) : schedD s ≤ δ_g := by
  -- Non-adaptive bit-reveal adversary matching schedule `s` (padded with nulls after `s.length`)
  let Adv : AdaptiveAdversary :=
    { param := fun h => if hh : h.length < s.length then s[h.length]'hh else Param.zero
      p := fun h => if hh : h.length < s.length then
          bitRevealP (s[h.length]'hh).delta (s[h.length]'hh).delta_nonneg
            (le_of_lt (s[h.length]'hh).delta_lt_one)
        else nullDist
      q := fun h => if hh : h.length < s.length then
          bitRevealQ (s[h.length]'hh).delta (s[h.length]'hh).delta_nonneg
            (le_of_lt (s[h.length]'hh).delta_lt_one)
        else nullDist
      isDP := fun h => by
        split_ifs with hh
        · have hbr := bitReveal_isDP (s[h.length]'hh).delta_nonneg
            (le_of_lt (s[h.length]'hh).delta_lt_one)
          -- `IsDP 0 δ` implies `IsDP ε δ` for `ε ≥ 0`
          have hmono : ∀ p q : FinDist, hockeyStick (s[h.length]'hh).eps p q ≤ hockeyStick 0 p q := by
            intro p q; unfold hockeyStick
            apply Finset.sum_le_sum; intro y _
            have he := Real.one_le_exp (s[h.length]'hh).eps_nonneg
            have hq := q.nonneg y
            simp only [Real.exp_zero, one_mul]
            exact max_le_max_right 0 (by nlinarith)
          exact ⟨le_trans (hmono _ _) hbr.1, le_trans (hmono _ _) hbr.2⟩
        · exact null_isDP 0 0 le_rfl le_rfl }
  -- Every length-`s.length` history has `sched Adv h = s`
  have hsched_eq : ∀ k (h : List ℕ), h.length = k → k ≤ s.length → sched Adv h = s.take k := by
    intro k
    induction k with
    | zero => intro h hlen _; cases h <;> simp_all [sched]
    | succ k ih =>
      intro h hlen hle
      cases h with
      | nil => simp at hlen
      | cons y h' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [sched, ih h' hlen (by omega), Adv, hlen, show k < s.length by omega, ↓reduceDIte]
        exact (List.take_succ_eq_append_getElem (by omega)).symm
  -- The all-`2` history has `transP = schedSurv s`; every OTHER history with `transP > 0` has `transQ = 0`!
  let allTwo : List ℕ := List.replicate s.length 2
  have hallTwo_P : ∀ k ≤ s.length, transP Adv (List.replicate k 2) = schedSurv (s.take k) := by
    intro k hk
    induction k with
    | zero => simp [transP, schedSurv]
    | succ k ih =>
      rw [List.replicate_succ, transP, ih (by omega)]
      simp only [Adv, List.length_replicate, show k < s.length by omega, ↓reduceDIte,
        bitRevealP, FinDist.threePoint, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte]
      rw [List.take_succ_eq_append_getElem (by omega), schedSurv_append]
      simp [schedSurv]
  have hQ_zero_of_ne : ∀ k (h : List ℕ), h.length = k → k ≤ s.length →
      h ≠ List.replicate k 2 → transP Adv h > 0 → transQ Adv h = 0 := by
    intro k
    induction k with
    | zero =>
      intro h hlen _ hne _
      cases h with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro h hlen hk hne hpos
      cases h with
      | nil => simp at hlen
      | cons y h' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [transP] at hpos
        have hh'pos : transP Adv h' > 0 := by
          by_contra hle
          have hz : transP Adv h' = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg Adv h')
          rw [hz, zero_mul] at hpos; exact lt_irrefl _ hpos
        have hypos : (Adv.p h').pmf y > 0 := by
          by_contra hle
          have hz : (Adv.p h').pmf y = 0 := le_antisymm (not_lt.mp hle) ((Adv.p h').nonneg y)
          rw [hz, mul_zero] at hpos; exact lt_irrefl _ hpos
        simp only [transQ]
        by_cases hy2 : y = 2
        · subst hy2
          have hh'ne : h' ≠ List.replicate k 2 := fun heq => hne (by simp [heq, List.replicate_succ])
          rw [ih h' hlen (by omega) hh'ne hh'pos, zero_mul]
        · -- `y ≠ 2` and `(Adv.p h').pmf y > 0` forces `y = 0`, where `bitRevealQ` is `0`!
          simp only [Adv, hlen, show k < s.length by omega, ↓reduceDIte, bitRevealP, bitRevealQ,
            FinDist.threePoint] at hypos ⊢
          by_cases hy0 : y = 0
          · simp [hy0]
          · by_cases hy1 : y = 1
            · simp [hy0, hy1] at hypos
            · simp [hy0, hy1, hy2] at hypos
  by_cases hs0 : s.length = 0
  · have : s = [] := List.eq_nil_of_length_eq_zero hs0
    subst this; rw [schedD_nil]
    have h0 := hD1 Adv 0
    simp only [Finset.Icc_eq_empty (by decide : ¬(1 ≤ 0)), Finset.notMem_empty,
      false_and, exists_false, Finset.filter_false, Finset.sum_empty] at h0
    exact h0
  · have hspos : 1 ≤ s.length := Nat.pos_of_ne_zero hs0
    have h1 := hD1 Adv s.length
    let bad := (histSupp Adv s.length).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 s.length,
        privLoss Adv (h.drop (s.length - t)) > (U (sched Adv (h.drop (s.length - t))) : EReal))
    let nonTwo := (histSupp Adv s.length).filter (fun h => h ≠ allTwo ∧ 0 < transP Adv h)
    have hsub : nonTwo ⊆ bad := by
      intro h hh
      simp only [nonTwo, Finset.mem_filter] at hh
      simp only [bad, Finset.mem_filter]
      refine ⟨hh.1, s.length, Finset.mem_Icc.mpr ⟨hspos, le_rfl⟩, ?_⟩
      simp only [Nat.sub_self, List.drop_zero]
      rw [privLoss_gt_iff hh.2.2, hsched_eq s.length h (mem_histSupp_length hh.1) le_rfl,
          List.take_length]
      refine ⟨hfin, ?_⟩
      rw [hQ_zero_of_ne s.length h (mem_histSupp_length hh.1) le_rfl hh.2.1 hh.2.2, mul_zero]
      exact hh.2.2
    have hsum_nonTwo : ∑ h ∈ nonTwo, transP Adv h = schedD s := by
      have htot := sum_histSupp_transP Adv s.length
      -- Sum over `histSupp \ {allTwo}` equals `1 - transP Adv allTwo = 1 - schedSurv s = schedD s`
      have hall_sum : ∑ h ∈ (histSupp Adv s.length).filter (fun h => h ≠ allTwo), transP Adv h =
          ∑ h ∈ nonTwo, transP Adv h := by
        symm
        apply Finset.sum_subset (by intro h hh; simp only [nonTwo, Finset.mem_filter] at hh ⊢; exact ⟨hh.1, hh.2.1⟩)
        intro h hh hnot
        simp only [Finset.mem_filter] at hh
        simp only [nonTwo, Finset.mem_filter, not_and, not_lt] at hnot
        exact le_antisymm (hnot hh.1 hh.2) (transP_nonneg Adv h)
      rw [← hall_sum]
      have hmem_allTwo : allTwo ∈ histSupp Adv s.length := by
        by_contra hnot
        have hz := transP_zero_of_not_mem_histSupp (by simp [allTwo] : allTwo.length = s.length) hnot
        rw [hallTwo_P s.length le_rfl, List.take_length] at hz
        linarith [schedSurv_pos s]
      rw [← Finset.sum_filter_add_sum_filter_not (histSupp Adv s.length) (fun h => h ≠ allTwo)] at htot
      have hfilt_eq : (histSupp Adv s.length).filter (fun h => ¬ h ≠ allTwo) = {allTwo} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_singleton, not_ne_iff]
        exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ hmem_allTwo, h'⟩⟩
      rw [hfilt_eq, Finset.sum_singleton, hallTwo_P s.length le_rfl, List.take_length] at htot
      unfold schedD; linarith
    calc schedD s = ∑ h ∈ nonTwo, transP Adv h := hsum_nonTwo.symm
      _ ≤ ∑ h ∈ bad, transP Adv h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => transP_nonneg Adv h)
      _ ≤ δ_g := h1

/-- Helper for Theorem 2(a): the 3-point + bit-reveal branching adversary forces
`p + (1 - p) * (D(s) - d) / (1 - d) ≤ δ_g` where `p = d / (1 - e^{-b})`. -/
lemma branch_adversary_ineq {δ_g : ℝ} {U : Odometer} (hD1 : D1ValidOneSided δ_g U)
    {r r₀ : Schedule} {p₀ : Param} (hr : r = r₀ ++ [p₀]) (hr₀ : r₀.IsPure) (hd : 0 < p₀.delta)
    {t : Schedule} (ht_pref : r <+: t) (ht_fin : U t ≠ ⊤)
    {b : ℝ} (hb_u : (U t).toReal < b) (hb_d : -Real.log (1 - p₀.delta) < b)
    {s : Schedule} (hs_pref : r <+: s) (hs_fin : U s ≠ ⊤) :
    let d := p₀.delta
    let p := d / (1 - Real.exp (-b))
    p + (1 - p) * ((schedD s - d) / (1 - d)) ≤ δ_g := by
  intro d p
  have hd1 : d < 1 := p₀.delta_lt_one
  have h1md : 0 < 1 - d := sub_pos.mpr hd1
  have hb_pos : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb_u
  have hz_lt1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mz_pos : 0 < 1 - Real.exp (-b) := by linarith
  have hp_gt_d : d < p := by
    simp only [p]; rw [lt_div_iff₀ h1mz_pos]; nlinarith [Real.exp_pos (-b)]
  have hp_lt_one : p < 1 := by
    simp only [p]; rw [div_lt_one h1mz_pos]
    have : Real.exp (-b) < 1 - d := by
      calc Real.exp (-b) < Real.exp (Real.log (1 - d)) := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 - d := Real.exp_log h1md
    linarith
  rcases ht_pref with ⟨t_rem, ht_eq⟩
  rcases hs_pref with ⟨s_rem, hs_eq⟩
  let dP : FinDist := FinDist.threePoint p (1 - p) 0 (by linarith) (by linarith) le_rfl (by ring)
  have hzp_mul : (1 - Real.exp (-b)) * p = d := by
    simp only [p]; rw [mul_comm]; exact div_mul_cancel₀ d (ne_of_gt h1mz_pos)
  let dQ : FinDist := FinDist.threePoint (Real.exp (-b) * p) (1 - p) d
    (mul_nonneg (Real.exp_nonneg _) (by linarith)) (by linarith) (le_of_lt hd)
    (by linarith)
  have hdp3 : IsDP p₀.eps d dP dQ := by
    have hzp : p - Real.exp (-b) * p = d := by linarith
    have h0 : IsDP 0 d dP dQ := by
      have hU : dP.supp ∪ dQ.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      have hU' : dQ.supp ∪ dP.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      constructor
      · unfold hockeyStick; rw [hU]
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp [dP, dQ, FinDist.threePoint, hzp, le_of_lt hd]
        rw [abs_of_pos hd]
      · unfold hockeyStick; rw [hU']
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [dP, dQ, FinDist.threePoint, Real.exp_zero, one_mul, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          sub_self, sub_zero, max_self, add_zero]
        rw [max_eq_right (by linarith), max_eq_left (le_of_lt hd), zero_add]
        linarith
    have hmono : ∀ p' q' : FinDist, hockeyStick p₀.eps p' q' ≤ hockeyStick 0 p' q' := by
      intro p' q'; unfold hockeyStick
      apply Finset.sum_le_sum; intro y _
      have he := Real.one_le_exp p₀.eps_nonneg
      simp only [Real.exp_zero, one_mul]
      exact max_le_max_right 0 (by nlinarith [q'.nonneg y])
    exact ⟨le_trans (hmono _ _) h0.1, le_trans (hmono _ _) h0.2⟩
  let k0 := r₀.length
  let atomAtK0 (h : List ℕ) : ℕ := (h.drop (h.length - (k0 + 1))).headD 1
  let Adv : AdaptiveAdversary :=
    { param := fun h =>
        if h1 : h.length < k0 then r₀[h.length]'h1
        else if h.length = k0 then p₀
        else if atomAtK0 h = 0 then
          if h2 : h.length - (k0 + 1) < t_rem.length then t_rem[h.length - (k0 + 1)]'h2 else Param.zero
        else
          if h2 : h.length - (k0 + 1) < s_rem.length then s_rem[h.length - (k0 + 1)]'h2 else Param.zero
      p := fun h =>
        if h.length < k0 then nullDist
        else if h.length = k0 then dP
        else if atomAtK0 h = 0 then nullDist
        else if h2 : h.length - (k0 + 1) < s_rem.length then
          bitRevealP (s_rem[h.length - (k0 + 1)]'h2).delta
            (s_rem[h.length - (k0 + 1)]'h2).delta_nonneg
            (le_of_lt (s_rem[h.length - (k0 + 1)]'h2).delta_lt_one)
        else nullDist
      q := fun h =>
        if h.length < k0 then nullDist
        else if h.length = k0 then dQ
        else if atomAtK0 h = 0 then nullDist
        else if h2 : h.length - (k0 + 1) < s_rem.length then
          bitRevealQ (s_rem[h.length - (k0 + 1)]'h2).delta
            (s_rem[h.length - (k0 + 1)]'h2).delta_nonneg
            (le_of_lt (s_rem[h.length - (k0 + 1)]'h2).delta_lt_one)
        else nullDist
      isDP := fun h => by
        by_cases h1 : h.length < k0
        · simp only [h1, ↓reduceDIte, ↓reduceIte]
          exact null_isDP _ _ (r₀[h.length]'h1).eps_nonneg (r₀[h.length]'h1).delta_nonneg
        · by_cases h2 : h.length = k0
          · simp only [h1, h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]; exact hdp3
          · by_cases h3 : atomAtK0 h = 0
            · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
              split_ifs with h4
              · exact null_isDP _ _ (t_rem[h.length - (k0 + 1)]'h4).eps_nonneg
                  (t_rem[h.length - (k0 + 1)]'h4).delta_nonneg
              · exact null_isDP 0 0 le_rfl le_rfl
            · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
              split_ifs with h4
              · have hbr := bitReveal_isDP (s_rem[h.length - (k0 + 1)]'h4).delta_nonneg
                  (le_of_lt (s_rem[h.length - (k0 + 1)]'h4).delta_lt_one)
                have hmono : ∀ p' q' : FinDist,
                    hockeyStick (s_rem[h.length - (k0 + 1)]'h4).eps p' q' ≤ hockeyStick 0 p' q' := by
                  intro p' q'; unfold hockeyStick
                  apply Finset.sum_le_sum; intro y _
                  have he := Real.one_le_exp (s_rem[h.length - (k0 + 1)]'h4).eps_nonneg
                  simp only [Real.exp_zero, one_mul]
                  exact max_le_max_right 0 (by nlinarith [q'.nonneg y])
                exact ⟨le_trans (hmono _ _) hbr.1, le_trans (hmono _ _) hbr.2⟩
              · exact null_isDP 0 0 le_rfl le_rfl }
  let T := max t.length s.length
  have hT_ge_t : t.length ≤ T := le_max_left _ _
  have hT_ge_s : s.length ≤ T := le_max_right _ _
  have hr_len : r.length = k0 + 1 := by simp [hr, k0]
  have ht_len : t.length = k0 + 1 + t_rem.length := by rw [← ht_eq, List.length_append, hr_len]
  have hs_len : s.length = k0 + 1 + s_rem.length := by rw [← hs_eq, List.length_append, hr_len]
  have hsurv_s : schedSurv s = (1 - d) * schedSurv s_rem := by
    rw [← hs_eq, schedSurv_append, hr, schedSurv_append, schedSurv_eq_one_of_pure hr₀, one_mul]
    simp [schedSurv, d]
  have hD_rel : (schedD s - d) / (1 - d) = 1 - schedSurv s_rem := by
    unfold schedD; rw [hsurv_s]; field_simp [ne_of_gt h1md]; ring
  rw [hD_rel]
  let pref0 := List.replicate k0 0
  have hpref0_len : pref0.length = k0 := List.length_replicate
  have hpref0_P : ∀ j ≤ k0, transP Adv (List.replicate j 0) = 1 := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, transP, ih (by omega)]
      simp [Adv, show j < k0 by omega, nullDist, FinDist.dirac]
  have hpref0_Q : ∀ j ≤ k0, transQ Adv (List.replicate j 0) = 1 := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, transQ, ih (by omega)]
      simp [Adv, show j < k0 by omega, nullDist, FinDist.dirac]
  have hpref0_sched : ∀ j ≤ k0, sched Adv (List.replicate j 0) = r₀.take j := by
    intro j hj; induction j with
    | zero => simp [sched]
    | succ j ih =>
      rw [List.replicate_succ, sched, ih (by omega)]
      simp only [Adv, List.length_replicate, show j < k0 by omega, ↓reduceDIte]
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  have hbranch0_P : ∀ m, transP Adv (List.replicate m 0 ++ (0 :: pref0)) = p := by
    intro m; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, transP]
      rw [hpref0_P k0 le_rfl, one_mul]
      simp [Adv, hpref0_len, dP, FinDist.threePoint]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, transP, ih]
      have hlen : (List.replicate m 0 ++ 0 :: pref0).length = m + (k0 + 1) := by
        simp [pref0, Nat.add_assoc]
      have hatom : atomAtK0 (List.replicate m 0 ++ 0 :: pref0) = 0 := by
        simp only [atomAtK0, hlen, show m + (k0 + 1) - (k0 + 1) = m by omega]
        rw [List.drop_append_of_le_length (by simp)]
        simp
      simp [Adv, hlen, hatom, show ¬(m + (k0 + 1) < k0) by omega,
        show m + (k0 + 1) ≠ k0 by omega, nullDist, FinDist.dirac]
  have hbranch0_Q : ∀ m, transQ Adv (List.replicate m 0 ++ (0 :: pref0)) = Real.exp (-b) * p := by
    intro m; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, transQ]
      rw [hpref0_Q k0 le_rfl, one_mul]
      simp [Adv, hpref0_len, dQ, FinDist.threePoint]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, transQ, ih]
      have hlen : (List.replicate m 0 ++ 0 :: pref0).length = m + (k0 + 1) := by
        simp [pref0, Nat.add_assoc]
      have hatom : atomAtK0 (List.replicate m 0 ++ 0 :: pref0) = 0 := by
        simp only [atomAtK0, hlen, show m + (k0 + 1) - (k0 + 1) = m by omega]
        rw [List.drop_append_of_le_length (by simp)]
        simp
      simp [Adv, hlen, hatom, show ¬(m + (k0 + 1) < k0) by omega,
        show m + (k0 + 1) ≠ k0 by omega, nullDist, FinDist.dirac]
  have hbranch0_sched : ∀ m ≤ t_rem.length,
      sched Adv (List.replicate m 0 ++ (0 :: pref0)) = r ++ t_rem.take m := by
    intro m hm; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, sched, List.take_zero, List.append_nil, hr]
      rw [hpref0_sched k0 le_rfl, List.take_length]
      simp [Adv, hpref0_len]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, sched, ih (by omega)]
      have hlen : (List.replicate m 0 ++ 0 :: pref0).length = m + (k0 + 1) := by
        simp [pref0, Nat.add_assoc]
      have hatom : atomAtK0 (List.replicate m 0 ++ 0 :: pref0) = 0 := by
        simp only [atomAtK0, hlen, show m + (k0 + 1) - (k0 + 1) = m by omega]
        rw [List.drop_append_of_le_length (by simp)]
        simp
      simp only [Adv, hlen, hatom, show ¬(m + (k0 + 1) < k0) by omega,
        show m + (k0 + 1) ≠ k0 by omega, show m + (k0 + 1) - (k0 + 1) = m by omega,
        show m < t_rem.length by omega, ↓reduceDIte, ↓reduceIte, List.append_assoc]
      congr 1
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  let h1_safe := List.replicate s_rem.length 2 ++ (1 :: pref0)
  have hh1_safe_P : ∀ m ≤ s_rem.length,
      transP Adv (List.replicate m 2 ++ (1 :: pref0)) = (1 - p) * schedSurv (s_rem.take m) := by
    intro m hm; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.take_zero, schedSurv_nil, mul_one, transP]
      rw [hpref0_P k0 le_rfl, one_mul]
      simp [Adv, hpref0_len, dP, FinDist.threePoint]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, transP, ih (by omega)]
      have hlen : (List.replicate m 2 ++ 1 :: pref0).length = m + (k0 + 1) := by
        simp [pref0, Nat.add_assoc]
      have hatom : atomAtK0 (List.replicate m 2 ++ 1 :: pref0) = 1 := by
        simp only [atomAtK0, hlen, show m + (k0 + 1) - (k0 + 1) = m by omega]
        rw [List.drop_append_of_le_length (by simp)]
        simp
      simp only [Adv, hlen, hatom, show ¬(m + (k0 + 1) < k0) by omega,
        show m + (k0 + 1) ≠ k0 by omega, show (1 : ℕ) ≠ 0 by decide,
        show m + (k0 + 1) - (k0 + 1) = m by omega, show m < s_rem.length by omega,
        ↓reduceDIte, ↓reduceIte, bitRevealP, FinDist.threePoint, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide]
      rw [List.take_succ_eq_append_getElem (by omega), schedSurv_append]
      simp [schedSurv]; ring
  set bad := (histSupp Adv T).filter (fun h =>
    ∃ t' ∈ Finset.Icc 1 T,
      privLoss Adv (h.drop (T - t')) > (U (sched Adv (h.drop (T - t'))) : EReal))
  have hnot_bad_is_safe : ∀ h ∈ histSupp Adv T, 0 < transP Adv h → h ∉ bad →
      h.drop (T - s.length) = h1_safe := by
    intro h hh hpos hnbad
    have hlen_h : h.length = T := mem_histSupp_length hh
    have hdrop_pos : ∀ k, 0 < transP Adv (h.drop k) := by
      intro k
      induction k with
      | zero => simpa using hpos
      | succ k ihk =>
        have hstep : h.drop (k + 1) = (h.drop k).drop 1 := by rw [List.drop_drop]
        rw [hstep]
        cases hdk : h.drop k with
        | nil => simp [transP]
        | cons y tail =>
          rw [hdk] at ihk
          simp only [List.drop_succ_cons, List.drop_zero]
          simp only [transP] at ihk
          by_contra hle
          have hz : transP Adv tail = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg Adv tail)
          rw [hz, zero_mul] at ihk; exact lt_irrefl _ ihk
    have hfirst_k0 : ∀ j ≤ k0, h.drop (T - j) = List.replicate j 0 := by
      intro j hj
      induction j with
      | zero =>
        have : T - 0 = h.length := by omega
        rw [this, List.drop_length]; rfl
      | succ j ihj =>
        have hlen_sub : (h.drop (T - (j + 1))).length = j + 1 := by simp [hlen_h]; omega
        cases hdj : h.drop (T - (j + 1)) with
        | nil => simp [hdj] at hlen_sub
        | cons y tail =>
          have htail : tail = List.replicate j 0 := by
            have : (y :: tail).drop 1 = h.drop (T - j) := by
              rw [← hdj, List.drop_drop]; congr 1; omega
            simpa [ihj (by omega)] using this
          subst htail
          have hpy := hdrop_pos (T - (j + 1))
          rw [hdj, transP] at hpy
          have hy0 : y = 0 := by
            simp only [Adv, List.length_replicate, show j < k0 by omega, ↓reduceIte,
              nullDist, FinDist.dirac] at hpy
            by_contra hne; simp [hne] at hpy
          subst hy0; rw [List.replicate_succ]
    have hlen_k01 : (h.drop (T - (k0 + 1))).length = k0 + 1 := by simp [hlen_h]; omega
    cases hdk : h.drop (T - (k0 + 1)) with
    | nil => simp [hdk] at hlen_k01
    | cons y0 tail0 =>
      have htail0 : tail0 = pref0 := by
        have : (y0 :: tail0).drop 1 = h.drop (T - k0) := by
          rw [← hdk, List.drop_drop]; congr 1; omega
        simpa [hfirst_k0 k0 le_rfl] using this
      subst htail0
      have hy0_pos := hdrop_pos (T - (k0 + 1))
      rw [hdk, transP] at hy0_pos
      have hy0_01 : y0 = 0 ∨ y0 = 1 := by
        simp only [Adv, hpref0_len, lt_self_iff_false, ↓reduceIte, dP, FinDist.threePoint] at hy0_pos
        by_cases h0 : y0 = 0
        · exact Or.inl h0
        · by_cases h1 : y0 = 1
          · exact Or.inr h1
          · simp [h0, h1] at hy0_pos
      rcases hy0_01 with rfl | rfl
      · exfalso; apply hnbad
        have h0_all : ∀ m ≤ t_rem.length,
            h.drop (T - (k0 + 1 + m)) = List.replicate m 0 ++ (0 :: pref0) := by
          intro m hm; induction m with
          | zero => simpa using hdk
          | succ m ihm =>
            have hlen_m : (h.drop (T - (k0 + 1 + (m + 1)))).length = k0 + 1 + (m + 1) := by
              simp [hlen_h]; omega
            cases hdm : h.drop (T - (k0 + 1 + (m + 1))) with
            | nil => simp [hdm] at hlen_m
            | cons ym tailm =>
              have htailm : tailm = List.replicate m 0 ++ (0 :: pref0) := by
                have : (ym :: tailm).drop 1 = h.drop (T - (k0 + 1 + m)) := by
                  rw [← hdm, List.drop_drop]; congr 1; omega
                simpa [ihm (by omega)] using this
              subst htailm
              have hpm := hdrop_pos (T - (k0 + 1 + (m + 1)))
              rw [hdm, transP] at hpm
              have hltail : (List.replicate m 0 ++ 0 :: pref0).length = m + (k0 + 1) := by
                simp [pref0, Nat.add_assoc]
              have hat : atomAtK0 (List.replicate m 0 ++ 0 :: pref0) = 0 := by
                simp only [atomAtK0, hltail, show m + (k0 + 1) - (k0 + 1) = m by omega]
                rw [List.drop_append_of_le_length (by simp)]; simp
              simp only [Adv, hltail, hat, show ¬(m + (k0 + 1) < k0) by omega,
                show m + (k0 + 1) ≠ k0 by omega, ↓reduceIte, nullDist, FinDist.dirac] at hpm
              have hym0 : ym = 0 := by by_contra hne; simp [hne] at hpm
              subst hym0; rw [List.replicate_succ, List.cons_append]
        simp only [bad, Finset.mem_filter]
        refine ⟨hh, t.length, Finset.mem_Icc.mpr ⟨by omega, hT_ge_t⟩, ?_⟩
        have hht : h.drop (T - t.length) = List.replicate t_rem.length 0 ++ (0 :: pref0) := by
          rw [ht_len]; exact h0_all t_rem.length le_rfl
        rw [hht, privLoss_gt_iff (by rw [hbranch0_P]; linarith),
            hbranch0_sched t_rem.length le_rfl, List.take_length, ht_eq]
        refine ⟨ht_fin, ?_⟩
        rw [hbranch0_P, hbranch0_Q]
        have hexp : Real.exp (U t).toReal * Real.exp (-b) < 1 := by
          rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
        nlinarith
      · have h1_sched : ∀ m ≤ s_rem.length,
            ∀ x : List ℕ, x.length = m + (k0 + 1) → x.drop m = 1 :: pref0 →
              sched Adv x = r ++ s_rem.take m := by
          intro m hm
          induction m with
          | zero =>
            intro x _ hxd
            simp only [List.drop_zero] at hxd; subst hxd
            simp only [sched, List.take_zero, List.append_nil, hr]
            rw [hpref0_sched k0 le_rfl, List.take_length]
            simp [Adv, hpref0_len]
          | succ m ihm =>
            intro x hx hxd
            cases x with
            | nil => simp at hx
            | cons ym tailm =>
              have hlen_t : tailm.length = m + (k0 + 1) := by simp at hx; omega
              simp only [List.drop_succ_cons] at hxd
              simp only [sched, ihm (by omega) tailm hlen_t hxd]
              have hat : atomAtK0 tailm = 1 := by
                simp only [atomAtK0, show tailm.length - (k0 + 1) = m by omega, hxd]; rfl
              simp only [Adv, show ¬(tailm.length < k0) by omega,
                show tailm.length ≠ k0 by omega, hat, show (1 : ℕ) ≠ 0 by decide,
                show tailm.length - (k0 + 1) = m by omega, show m < s_rem.length by omega,
                ↓reduceDIte, ↓reduceIte, List.append_assoc]
              congr 1
              exact (List.take_succ_eq_append_getElem (by omega)).symm
        by_contra hne_safe
        apply hnbad
        simp only [bad, Finset.mem_filter]
        refine ⟨hh, s.length, Finset.mem_Icc.mpr ⟨by omega, hT_ge_s⟩, ?_⟩
        have hs_drop_pos := hdrop_pos (T - s.length)
        rw [privLoss_gt_iff hs_drop_pos]
        have hdrop_s_len : (h.drop (T - s.length)).length = s_rem.length + (k0 + 1) := by
          simp [hlen_h]; omega
        have hdrop_s_drop : (h.drop (T - s.length)).drop s_rem.length = 1 :: pref0 := by
          rw [List.drop_drop, ← hdk]; congr 1; omega
        rw [h1_sched s_rem.length le_rfl _ hdrop_s_len hdrop_s_drop, List.take_length, hs_eq]
        refine ⟨hs_fin, ?_⟩
        have hQzero : ∀ m ≤ s_rem.length, ∀ x : List ℕ,
            x.length = m + (k0 + 1) → x.drop m = 1 :: pref0 →
            0 < transP Adv x → x ≠ List.replicate m 2 ++ (1 :: pref0) →
            transQ Adv x = 0 := by
          intro m hm
          induction m with
          | zero =>
            intro x _ hxd _ hne
            simp only [List.drop_zero] at hxd
            simp only [List.replicate_zero, List.nil_append] at hne
            exact absurd hxd hne
          | succ m ihm =>
            intro x hx hxd hxpos hne
            cases x with
            | nil => simp at hx
            | cons ym tailm =>
              have hlen_t : tailm.length = m + (k0 + 1) := by simp at hx; omega
              simp only [List.drop_succ_cons] at hxd
              simp only [transP] at hxpos
              have htpos : 0 < transP Adv tailm := by
                by_contra hle
                have hz : transP Adv tailm = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg Adv tailm)
                rw [hz, zero_mul] at hxpos; exact lt_irrefl _ hxpos
              have hypos : 0 < (Adv.p tailm).pmf ym := by
                by_contra hle
                have hz : (Adv.p tailm).pmf ym = 0 := le_antisymm (not_lt.mp hle) ((Adv.p tailm).nonneg ym)
                rw [hz, mul_zero] at hxpos; exact lt_irrefl _ hxpos
              simp only [transQ]
              by_cases hym2 : ym = 2
              · subst hym2
                have htne : tailm ≠ List.replicate m 2 ++ (1 :: pref0) :=
                  fun heq => hne (by simp [heq, List.replicate_succ])
                rw [ihm (by omega) tailm hlen_t hxd htpos htne, zero_mul]
              · have hat : atomAtK0 tailm = 1 := by
                  simp only [atomAtK0, show tailm.length - (k0 + 1) = m by omega, hxd]; rfl
                simp only [Adv, show ¬(tailm.length < k0) by omega,
                  show tailm.length ≠ k0 by omega, hat, show (1 : ℕ) ≠ 0 by decide,
                  show tailm.length - (k0 + 1) = m by omega, show m < s_rem.length by omega,
                  ↓reduceDIte, ↓reduceIte, bitRevealP, bitRevealQ, FinDist.threePoint] at hypos ⊢
                by_cases hym0 : ym = 0
                · simp [hym0]
                · by_cases hym1 : ym = 1
                  · simp [hym0, hym1] at hypos
                  · simp [hym0, hym1, hym2] at hypos
        rw [hQzero s_rem.length le_rfl _ hdrop_s_len hdrop_s_drop hs_drop_pos hne_safe, mul_zero]
        exact hs_drop_pos
  have hsafe_sub : (histSupp Adv T).filter (fun h => h ∉ bad ∧ 0 < transP Adv h) ⊆
      extHist Adv h1_safe (T - s.length) := by
    have hgen : ∀ k (h : List ℕ), h.drop k = h1_safe → 0 < transP Adv h → h ∈ extHist Adv h1_safe k := by
      intro k
      induction k with
      | zero => intro h hd _; simp only [List.drop_zero] at hd; simp [extHist, hd]
      | succ k ihk =>
        intro h hd hpos
        cases h with
        | nil => simp [h1_safe] at hd
        | cons y tail =>
          simp only [List.drop_succ_cons] at hd
          simp only [transP] at hpos
          have htpos : 0 < transP Adv tail := by
            by_contra hle
            have hz : transP Adv tail = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg Adv tail)
            rw [hz, zero_mul] at hpos; exact lt_irrefl _ hpos
          have hypos : 0 < (Adv.p tail).pmf y := by
            by_contra hle
            have hz : (Adv.p tail).pmf y = 0 := le_antisymm (not_lt.mp hle) ((Adv.p tail).nonneg y)
            rw [hz, mul_zero] at hpos; exact lt_irrefl _ hpos
          have hysupp : y ∈ (Adv.p tail).supp := by
            by_contra hnot; have := (Adv.p tail).zero_of_not_mem y hnot; linarith
          simp only [extHist, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨tail, ihk tail hd htpos, y, Finset.mem_union_left _ hysupp, rfl⟩
    intro h hh
    simp only [Finset.mem_filter] at hh
    exact hgen (T - s.length) h (hnot_bad_is_safe h hh.1 hh.2.2 hh.2.1) hh.2.2
  have hcomp_le : ∑ h ∈ (histSupp Adv T).filter (fun h => h ∉ bad), transP Adv h ≤
      (1 - p) * schedSurv s_rem := by
    have heq : ∑ h ∈ (histSupp Adv T).filter (fun h => h ∉ bad), transP Adv h =
        ∑ h ∈ (histSupp Adv T).filter (fun h => h ∉ bad ∧ 0 < transP Adv h), transP Adv h := by
      symm
      apply Finset.sum_subset (by intro h hh; simp only [Finset.mem_filter] at hh ⊢; exact ⟨hh.1, hh.2.1⟩)
      intro h hh hnot
      simp only [Finset.mem_filter, not_and, not_lt] at hh hnot
      exact le_antisymm (hnot hh.1 hh.2) (transP_nonneg Adv h)
    rw [heq]
    calc ∑ h ∈ (histSupp Adv T).filter (fun h => h ∉ bad ∧ 0 < transP Adv h), transP Adv h
        ≤ ∑ h ∈ extHist Adv h1_safe (T - s.length), transP Adv h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsafe_sub (fun h _ _ => transP_nonneg Adv h)
      _ = transP Adv h1_safe := sum_extHist_transP Adv h1_safe _
      _ = (1 - p) * schedSurv s_rem := by
          have := hh1_safe_P s_rem.length le_rfl
          rw [List.take_length] at this
          exact this
  have htot := sum_histSupp_transP Adv T
  rw [← Finset.sum_filter_add_sum_filter_not (histSupp Adv T) (fun h =>
    ∃ t' ∈ Finset.Icc 1 T,
      privLoss Adv (h.drop (T - t')) > (U (sched Adv (h.drop (T - t'))) : EReal))] at htot
  have hbad_le : ∑ h ∈ bad, transP Adv h ≤ δ_g := hD1 Adv T
  have hfilt_not_eq : (histSupp Adv T).filter (fun h => h ∉ bad) =
      (histSupp Adv T).filter (fun h => ¬∃ t' ∈ Finset.Icc 1 T,
        privLoss Adv (h.drop (T - t')) > (U (sched Adv (h.drop (T - t'))) : EReal)) := by
    ext h
    simp only [bad, Finset.mem_filter, not_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  rw [hfilt_not_eq] at hcomp_le
  linarith

/-- **Theorem 2(a): Necessity of `B_r(U) < δ_g` and blow-up lower bound `eq:branch-blowup`.** -/
theorem branch_necessity {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidOneSided δ_g U)
    {r : Schedule} {r₀ : Schedule} {p₀ : Param}
    (hr : r = r₀ ++ [p₀]) (hr₀ : r₀.IsPure) (hd : 0 < p₀.delta) :
    branchSup U r < δ_g ∧
      ∀ t : Schedule, r <+: t → U t ≠ ⊤ →
        Real.log ((δ_g - branchSup U r + (1 - δ_g) * p₀.delta) /
          ((δ_g - branchSup U r) * (1 - p₀.delta))) ≤ (U t).toReal := by
  let d := p₀.delta
  have hd1 : d < 1 := p₀.delta_lt_one
  have h1md : 0 < 1 - d := sub_pos.mpr hd1
  have hbranch_ineq : ∀ (t : Schedule), r <+: t → U t ≠ ⊤ →
      ∀ (b : ℝ), (U t).toReal < b → -Real.log (1 - d) < b →
      ∀ (s : Schedule), r <+: s → U s ≠ ⊤ →
        let p := d / (1 - Real.exp (-b))
        p + (1 - p) * ((schedD s - d) / (1 - d)) ≤ δ_g :=
    fun _ ht_pref ht_fin _ hb_u hb_d _ hs_pref hs_fin =>
      branch_adversary_ineq hD1 hr hr₀ hd ht_pref ht_fin hb_u hb_d hs_pref hs_fin
  -- Now deduce BOTH `branchSup U r < δ_g` and the blow-up bound from `hbranch_ineq`!
  have hS_ne : ({x : ℝ | x = 0 ∨ ∃ s : Schedule, r <+: s ∧ U s ≠ ⊤ ∧ x = schedD s}).Nonempty :=
    ⟨0, Or.inl rfl⟩
  have hS_bdd : BddAbove {x : ℝ | x = 0 ∨ ∃ s : Schedule, r <+: s ∧ U s ≠ ⊤ ∧ x = schedD s} := by
    refine ⟨1, ?_⟩
    rintro x (rfl | ⟨s, _, _, rfl⟩)
    · exact zero_le_one
    · exact le_of_lt (schedD_lt_one s)
  -- Case split on whether any finite extension `t ⪰ r` exists
  by_cases hex : ∃ t : Schedule, r <+: t ∧ U t ≠ ⊤
  · rcases hex with ⟨t₀, ht₀_pref, ht₀_fin⟩
    -- First show `branchSup U r < δ_g` using `t₀` and any `b₀ > max((U t₀).toReal, -log(1 - d))`
    have hbound_for_b : ∀ (t : Schedule), r <+: t → U t ≠ ⊤ →
        ∀ (b : ℝ), (U t).toReal < b → -Real.log (1 - d) < b →
        let p := d / (1 - Real.exp (-b))
        branchSup U r ≤ δ_g - (1 - δ_g) * (p - d) / (1 - p) := by
      intro t ht_pref ht_fin b hb_u hb_d p
      have hb_pos : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb_u
      have h1mz_pos : 0 < 1 - Real.exp (-b) := by
        have : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
      have hp_gt_d : d < p := by
        simp only [p]; rw [lt_div_iff₀ h1mz_pos]; nlinarith [Real.exp_pos (-b)]
      have hp_lt_one : p < 1 := by
        simp only [p]; rw [div_lt_one h1mz_pos]
        have : Real.exp (-b) < 1 - d := by
          calc Real.exp (-b) < Real.exp (Real.log (1 - d)) := Real.exp_lt_exp.mpr (by linarith)
            _ = 1 - d := Real.exp_log h1md
        linarith
      apply csSup_le hS_ne
      rintro x (rfl | ⟨s, hs_pref, hs_fin, rfl⟩)
      · -- `0 ≤ δ_g - (1 - δ_g) * (p - d) / (1 - p)`: follows from `hbranch_ineq` at `s = t` since `0 ≤ schedD t`!
        have hst := hbranch_ineq t ht_pref ht_fin b hb_u hb_d t ht_pref ht_fin
        have hDt_nn : 0 ≤ schedD t := schedD_nonneg t
        have hle_Dt : schedD t ≤ δ_g - (1 - δ_g) * (p - d) / (1 - p) := by
          have h1mp : 0 < 1 - p := by linarith
          rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h1mp]
          have hmul := mul_le_mul_of_nonneg_left hst (le_of_lt h1md)
          have hcancel : (1 - d) * (p + (1 - p) * ((schedD t - d) / (1 - d))) =
              (1 - d) * p + (1 - p) * (schedD t - d) := by field_simp [ne_of_gt h1md]
          nlinarith
        linarith
      · have hst := hbranch_ineq t ht_pref ht_fin b hb_u hb_d s hs_pref hs_fin
        have h1mp : 0 < 1 - p := by linarith
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h1mp]
        have hmul := mul_le_mul_of_nonneg_left hst (le_of_lt h1md)
        have hcancel : (1 - d) * (p + (1 - p) * ((schedD s - d) / (1 - d))) =
            (1 - d) * p + (1 - p) * (schedD s - d) := by field_simp [ne_of_gt h1md]
        nlinarith
    have hB_lt : branchSup U r < δ_g := by
      let b₀ := max (U t₀).toReal (-Real.log (1 - d)) + 1
      have hb0_u : (U t₀).toReal < b₀ := lt_of_le_of_lt (le_max_left _ _) (by linarith)
      have hb0_d : -Real.log (1 - d) < b₀ := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      have hle := hbound_for_b t₀ ht₀_pref ht₀_fin b₀ hb0_u hb0_d
      let p₀' := d / (1 - Real.exp (-b₀))
      have hb0_pos : 0 < b₀ := lt_of_le_of_lt ENNReal.toReal_nonneg hb0_u
      have h1mz : 0 < 1 - Real.exp (-b₀) := by
        have : Real.exp (-b₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
      have hp_gt : d < p₀' := by
        simp only [p₀']; rw [lt_div_iff₀ h1mz]; nlinarith [Real.exp_pos (-b₀)]
      have hp_lt : p₀' < 1 := by
        simp only [p₀']; rw [div_lt_one h1mz]
        have : Real.exp (-b₀) < 1 - d := by
          calc Real.exp (-b₀) < Real.exp (Real.log (1 - d)) := Real.exp_lt_exp.mpr (by linarith)
            _ = 1 - d := Real.exp_log h1md
        linarith
      have hpos_term : 0 < (1 - δ_g) * (p₀' - d) / (1 - p₀') :=
        div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    refine ⟨hB_lt, fun t ht_pref ht_fin => ?_⟩
    -- Let `L := log((δ_g - B + (1 - δ_g) * d) / ((δ_g - B) * (1 - d)))`.
    -- Show `L > -log(1 - d)` and for every `b > max((U t).toReal, -log(1 - d))`, `L ≤ b`,
    -- which forces `L ≤ (U t).toReal`!
    set B := branchSup U r
    have hδmB : 0 < δ_g - B := sub_pos.mpr hB_lt
    have hnum_pos : 0 < δ_g - B + (1 - δ_g) * d := by nlinarith
    have hden_pos : 0 < (δ_g - B) * (1 - d) := mul_pos hδmB h1md
    let L := Real.log ((δ_g - B + (1 - δ_g) * d) / ((δ_g - B) * (1 - d)))
    have hL_gt_neglog : -Real.log (1 - d) < L := by
      have : -Real.log (1 - d) = Real.log (1 / (1 - d)) := by rw [one_div, Real.log_inv]
      rw [this]
      apply Real.log_lt_log (div_pos zero_lt_one h1md)
      rw [div_lt_div_iff₀ h1md hden_pos]
      have hdiff : (δ_g - B + (1 - δ_g) * d) * (1 - d) - 1 * ((δ_g - B) * (1 - d)) =
          (1 - δ_g) * d * (1 - d) := by ring
      have hpos : 0 < (1 - δ_g) * d * (1 - d) := mul_pos (mul_pos (by linarith) hd) h1md
      linarith
    have hL_le_b : ∀ b, (U t).toReal < b → -Real.log (1 - d) < b → L ≤ b := by
      intro b hb_u hb_d
      have hle := hbound_for_b t ht_pref ht_fin b hb_u hb_d
      let p := d / (1 - Real.exp (-b))
      have hb_pos : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb_u
      have h1mz : 0 < 1 - Real.exp (-b) := by
        have : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
      have hp_lt : p < 1 := by
        simp only [p]; rw [div_lt_one h1mz]
        have : Real.exp (-b) < 1 - d := by
          calc Real.exp (-b) < Real.exp (Real.log (1 - d)) := Real.exp_lt_exp.mpr (by linarith)
            _ = 1 - d := Real.exp_log h1md
        linarith
      -- Rearrange `B ≤ δ_g - (1 - δ_g) * (p - d) / (1 - p)` to `e^b ≥ num / den`
      have h1mp : 0 < 1 - p := by linarith
      have hcross : (1 - δ_g) * (p - d) ≤ (δ_g - B) * (1 - p) := by
        rw [← div_le_iff₀ h1mp]; linarith
      -- Multiply by `1 - e^{-b} > 0` using `p * (1 - e^{-b}) = d`
      have hpmul : p * (1 - Real.exp (-b)) = d := div_mul_cancel₀ d (ne_of_gt h1mz)
      have hmul := mul_le_mul_of_nonneg_right hcross (le_of_lt h1mz)
      -- Simplify: `(1 - δ_g) * (d - d(1 - e^{-b})) ≤ (δ_g - B) * (1 - e^{-b} - d)`
      -- i.e. `(1 - δ_g) * d * e^{-b} ≤ (δ_g - B) * (1 - d - e^{-b})`
      -- i.e. `e^{-b} * (δ_g - B + (1 - δ_g) * d) ≤ (δ_g - B) * (1 - d)`!
      have he_neg : Real.exp (-b) * (δ_g - B + (1 - δ_g) * d) ≤ (δ_g - B) * (1 - d) := by
        nlinarith
      have he_pos : (δ_g - B + (1 - δ_g) * d) / ((δ_g - B) * (1 - d)) ≤ Real.exp b := by
        rw [div_le_iff₀ hden_pos]
        have hmul2 := mul_le_mul_of_nonneg_left he_neg (Real.exp_nonneg b)
        have hcancel : Real.exp b * (Real.exp (-b) * (δ_g - B + (1 - δ_g) * d)) =
            δ_g - B + (1 - δ_g) * d := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      exact (Real.log_le_iff_le_exp (div_pos hnum_pos hden_pos)).mpr he_pos
    by_contra hlt
    push_neg at hlt
    let b := (max (U t).toReal (-Real.log (1 - d)) + L) / 2
    have hb_def : b = (max (U t).toReal (-Real.log (1 - d)) + L) / 2 := rfl
    have hmax_lt : max (U t).toReal (-Real.log (1 - d)) < L := max_lt hlt hL_gt_neglog
    have h1 := hL_le_b b (by have := le_max_left (U t).toReal (-Real.log (1 - d)); linarith)
                         (by have := le_max_right (U t).toReal (-Real.log (1 - d)); linarith)
    linarith
  · -- No finite extension `t ⪰ r`: `branchSup U r = 0 < δ_g` and the second clause is vacuous!
    have hB0 : branchSup U r = 0 := by
      apply le_antisymm
      · apply csSup_le hS_ne
        rintro x (rfl | ⟨s, hs_pref, hs_fin, rfl⟩)
        · exact le_rfl
        · exact absurd ⟨s, hs_pref, hs_fin⟩ hex
      · exact le_csSup hS_bdd (Or.inl rfl)
    refine ⟨by rw [hB0]; exact hδ0, fun t ht_pref ht_fin => absurd ⟨t, ht_pref, ht_fin⟩ hex⟩

/-! ## Corollary 1(b): One-Round Refutation of Whitehouse et al. (2023, Thm. 3) -/

/-- The round-1 report `u₁^M(γ, δ') = √(2 γ log(1 / δ'))` of the mixture odometer
of Whitehouse et al. (2023, Thm. 3) on a single `(0, δ'')` round (`v₁ = 0`). -/
noncomputable def wrrwRound1Report (γ δ' : ℝ) : ℝ :=
  Real.sqrt (2 * γ * Real.log (1 / δ'))

/-- **Corollary 1(b) (Small-`η` refutation):** For every `δ_g ∈ (0, 1)` and every scale
parameter `γ > 0`, there exists `η ∈ (0, δ_g)` such that at `δ' = η`, `δ'' = δ_g - η`,
`u₁^M(γ, δ') < A₁(δ'')`, so any odometer reporting `u₁^M(γ, δ')` on `[(0, δ'')]` violates
`(D1)` under ordinary `(εᵢ, δᵢ)`-DP in one round. -/
theorem wrrw_one_round_refutation_small_eta {δ_g γ : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hγ : 0 < γ) :
    ∃ (η : ℝ) (hη0 : 0 < η) (hηδ : η < δ_g),
      wrrwRound1Report γ η < slackA1 δ_g (δ_g - η) ∧
      ∀ U : Odometer,
        U [Param.zeroEps (δ_g - η) (by linarith) (by linarith)] = ENNReal.ofReal (wrrwRound1Report γ η) →
        ¬ D1ValidOneSided δ_g U := by
  -- Pick `M` large enough that `√(2 γ M) < M - log(1 / δ_g)`, and set `η = e^{-M}`!
  let c := Real.log (1 / δ_g)
  have hc_pos : 0 < c := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let M := max (2 * c + 1) (8 * γ + 1)
  have hM_gt_c : c < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge_2c : 2 * c + 1 ≤ M := le_max_left _ _
  have hM_ge_8γ : 8 * γ + 1 ≤ M := le_max_right _ _
  let η := Real.exp (-M)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt_δ : η < δ_g := by
    calc η = Real.exp (-M) := rfl
      _ < Real.exp (-c) := Real.exp_lt_exp.mpr (by linarith)
      _ = δ_g := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ0), one_div, inv_inv]
  have hlt : wrrwRound1Report γ η < slackA1 δ_g (δ_g - η) := by
    have hlog1 : Real.log (1 / η) = M := by
      rw [one_div, Real.log_inv, Real.log_exp]; ring
    have hlog2 : slackA1 δ_g (δ_g - η) = M - c := by
      unfold slackA1
      have hsub : δ_g - (δ_g - η) = η := by ring
      rw [hsub, Real.log_div (ne_of_gt hδ0) (ne_of_gt hη_pos)]
      have hlogη : Real.log η = -M := Real.log_exp (-M)
      have hlogδ : Real.log δ_g = -c := by
        simp only [c, one_div, Real.log_inv, neg_neg]
      linarith
    rw [wrrwRound1Report, hlog1, hlog2]
    have hMc_pos : 0 < M - c := by linarith
    rw [Real.sqrt_lt' hMc_pos]
    -- Need `2 * γ * M < (M - c)^2`; since `M - c ≥ M / 2` and `M > 8 γ`, `(M - c)^2 ≥ M^2 / 4 > 2 γ M`!
    have hhalf : M / 2 ≤ M - c := by linarith
    have hsq : (M / 2) ^ 2 ≤ (M - c) ^ 2 := by nlinarith
    have h2γ : 2 * γ * M < (M / 2) ^ 2 := by nlinarith
    linarith
  refine ⟨η, hη_pos, hη_lt_δ, hlt, fun U hU hD1 => ?_⟩
  have hsharp := basic_slack_d1_one_sided_sharpness (B := δ_g - η) (by linarith) (by linarith) hδ1 hD1
  rw [hU] at hsharp
  have hnn : 0 ≤ wrrwRound1Report γ η := Real.sqrt_nonneg _
  have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp hsharp
  linarith

/-- **Corollary 1(b) (Fixed-split refutation):** At any fixed split `δ' ∈ (0, δ_g)` with
`δ'' = δ_g - δ'`, for every `0 < γ < (log(δ_g / δ'))² / (2 log(1 / δ'))`, any odometer
reporting `u₁^M(γ, δ')` on `[(0, δ'')]` violates `(D1)` under ordinary `(εᵢ, δᵢ)`-DP in one round. -/
theorem wrrw_one_round_refutation_fixed_split {δ_g δ' γ : ℝ}
    (hδ'0 : 0 < δ') (hδ'g : δ' < δ_g) (hδ1 : δ_g < 1) (hγ0 : 0 < γ)
    (hγ_ub : γ < (Real.log (δ_g / δ')) ^ 2 / (2 * Real.log (1 / δ'))) :
    wrrwRound1Report γ δ' < slackA1 δ_g (δ_g - δ') ∧
      ∀ U : Odometer,
        U [Param.zeroEps (δ_g - δ') (by linarith) (by linarith)] = ENNReal.ofReal (wrrwRound1Report γ δ') →
        ¬ D1ValidOneSided δ_g U := by
  have hlog_inv_pos : 0 < Real.log (1 / δ') :=
    Real.log_pos (one_lt_one_div hδ'0 (lt_trans hδ'g hδ1))
  have hlog_ratio_pos : 0 < Real.log (δ_g / δ') :=
    Real.log_pos ((one_lt_div hδ'0).mpr hδ'g)
  have hlt : wrrwRound1Report γ δ' < slackA1 δ_g (δ_g - δ') := by
    have hsub : δ_g - (δ_g - δ') = δ' := by ring
    unfold wrrwRound1Report slackA1
    rw [hsub, Real.sqrt_lt' hlog_ratio_pos]
    have := (lt_div_iff₀ (by linarith : 0 < 2 * Real.log (1 / δ'))).mp hγ_ub
    linarith
  refine ⟨hlt, fun U hU hD1 => ?_⟩
  have hsharp := basic_slack_d1_one_sided_sharpness (B := δ_g - δ') (by linarith) (by linarith) hδ1 hD1
  rw [hU] at hsharp
  have hle := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hsharp
  unfold wrrwRound1Report at hlt
  linarith

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
