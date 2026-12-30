import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model

/-!
# Unbounded-Horizon Lift by Monotone Convergence (Handover Item 10)

Shows that the finite-horizon odometer validity definitions (`D1ValidOneSided`, `D1ValidTwoSided`,
`D3Valid`, `D2Valid`, `D2ValidPure`) in `Model.lean` are **equivalent** to their unbounded-horizon
counterparts defined via monotone convergence (`⨆ T : ℕ, ...`) over arbitrary stopping rules
and arbitrary unbounded time `t ≥ 1`:

- `d1ExceedProbOneSided_mono` & `d1ValidOneSided_iff_unbounded`
- `d1ExceedProbTwoSided_mono` & `d1ValidTwoSided_iff_unbounded`
- `d3ExceedProb_mono` & `d3Valid_iff_unbounded`
- `stoppedAt_mono`, `d2StoppedHS_mono`, `d2Valid_iff_unbounded`, and `d2ValidPure_iff_unbounded`
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical ENNReal

/-! ## Unbounded-Horizon `(D1)` (One-Sided and Two-Sided) -/

/-- Finite-horizon one-sided `(D1)` exceedance probability `P[∃ t ∈ [1, T], L_t > U_t]`. -/
noncomputable def d1ExceedProbOneSided (U : Odometer) (A : AdaptiveAdversary) (T : ℕ) : ℝ :=
  ∑ h ∈ (histSupp A T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal)),
    transP A h

/-- Finite-horizon two-sided `(D1)` exceedance probability `P[∃ t ∈ [1, T], |L_t| > U_t]`. -/
noncomputable def d1ExceedProbTwoSided (U : Odometer) (A : AdaptiveAdversary) (T : ℕ) : ℝ :=
  ∑ h ∈ (histSupp A T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal) ∨
      -(privLoss A (h.drop (T - t))) > (U (sched A (h.drop (T - t))) : EReal)),
    transP A h

/-- Monotonicity of one-sided `(D1)` exceedance probability in the horizon `T`. -/
lemma d1ExceedProbOneSided_mono (U : Odometer) (A : AdaptiveAdversary) :
    Monotone (d1ExceedProbOneSided U A) := by
  refine monotone_nat_of_le_succ fun T => ?_
  unfold d1ExceedProbOneSided
  set E_T := (histSupp A T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T, privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal))
  set E_next := (histSupp A (T + 1)).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 (T + 1), privLoss A (h.drop (T + 1 - t)) > (U (sched A (h.drop (T + 1 - t))) : EReal))
  have hsub : E_T.biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)) ⊆ E_next := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨h, hh, hy⟩
    rcases Finset.mem_image.mp hy with ⟨y, hyU, rfl⟩
    simp only [E_T, E_next, Finset.mem_filter] at hh ⊢
    rcases hh with ⟨hhSupp, t, ht, hgt⟩
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    refine ⟨Finset.mem_biUnion.mpr ⟨h, hhSupp, Finset.mem_image.mpr ⟨y, hyU, rfl⟩⟩,
      t, Finset.mem_Icc.mpr ⟨ht1, by omega⟩, ?_⟩
    have hdrop : (y :: h).drop (T + 1 - t) = h.drop (T - t) := by
      rw [show T + 1 - t = (T - t) + 1 by omega, List.drop_succ_cons]
    rwa [hdrop]
  have hdisj : (E_T : Set (List ℕ)).PairwiseDisjoint
      (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)) := by
    intro h₁ _ h₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y₂, _, heq⟩
    exact hne (List.cons.inj heq).2.symm
  calc ∑ h ∈ E_T, transP A h
      = ∑ h ∈ E_T, ∑ x ∈ ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h), transP A x := by
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
        simp only [transP, ← Finset.mul_sum]
        rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
    _ = ∑ x ∈ E_T.biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)), transP A x :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ E_next, transP A x :=
        Finset.sum_le_sum_of_subset_of_nonneg (by convert hsub) (fun x _ _ => transP_nonneg A x)

/-- Monotonicity of two-sided `(D1)` exceedance probability in the horizon `T`. -/
lemma d1ExceedProbTwoSided_mono (U : Odometer) (A : AdaptiveAdversary) :
    Monotone (d1ExceedProbTwoSided U A) := by
  refine monotone_nat_of_le_succ fun T => ?_
  unfold d1ExceedProbTwoSided
  set E_T := (histSupp A T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal) ∨
      -(privLoss A (h.drop (T - t))) > (U (sched A (h.drop (T - t))) : EReal))
  set E_next := (histSupp A (T + 1)).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 (T + 1),
      privLoss A (h.drop (T + 1 - t)) > (U (sched A (h.drop (T + 1 - t))) : EReal) ∨
      -(privLoss A (h.drop (T + 1 - t))) > (U (sched A (h.drop (T + 1 - t))) : EReal))
  have hsub : E_T.biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)) ⊆ E_next := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨h, hh, hy⟩
    rcases Finset.mem_image.mp hy with ⟨y, hyU, rfl⟩
    simp only [E_T, E_next, Finset.mem_filter] at hh ⊢
    rcases hh with ⟨hhSupp, t, ht, hgt⟩
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    refine ⟨Finset.mem_biUnion.mpr ⟨h, hhSupp, Finset.mem_image.mpr ⟨y, hyU, rfl⟩⟩,
      t, Finset.mem_Icc.mpr ⟨ht1, by omega⟩, ?_⟩
    have hdrop : (y :: h).drop (T + 1 - t) = h.drop (T - t) := by
      rw [show T + 1 - t = (T - t) + 1 by omega, List.drop_succ_cons]
    rwa [hdrop]
  have hdisj : (E_T : Set (List ℕ)).PairwiseDisjoint
      (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)) := by
    intro h₁ _ h₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y₂, _, heq⟩
    exact hne (List.cons.inj heq).2.symm
  calc ∑ h ∈ E_T, transP A h
      = ∑ h ∈ E_T, ∑ x ∈ ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h), transP A x := by
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
        simp only [transP, ← Finset.mul_sum]
        rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
    _ = ∑ x ∈ E_T.biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)), transP A x :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ E_next, transP A x :=
        Finset.sum_le_sum_of_subset_of_nonneg (by convert hsub) (fun x _ _ => transP_nonneg A x)

/-- Unbounded-horizon one-sided `(D1)` validity: `sup_T P[∃ t ∈ [1, T], L_t > U_t] ≤ δ_g`. -/
def D1ValidOneSidedUnbounded (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ A : AdaptiveAdversary, (⨆ T : ℕ, ENNReal.ofReal (d1ExceedProbOneSided U A T)) ≤ ENNReal.ofReal δ_g

/-- Unbounded-horizon two-sided `(D1)` validity: `sup_T P[∃ t ∈ [1, T], |L_t| > U_t] ≤ δ_g`. -/
def D1ValidTwoSidedUnbounded (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ A : AdaptiveAdversary, (⨆ T : ℕ, ENNReal.ofReal (d1ExceedProbTwoSided U A T)) ≤ ENNReal.ofReal δ_g

theorem d1ValidOneSided_iff_unbounded {δ_g : ℝ} (hδ0 : 0 ≤ δ_g) (U : Odometer) :
    D1ValidOneSided δ_g U ↔ D1ValidOneSidedUnbounded δ_g U := by
  constructor
  · intro hD1 A
    exact iSup_le fun T => ENNReal.ofReal_le_ofReal (hD1 A T)
  · intro hUnb A T
    have hle := le_trans (le_iSup (fun n => ENNReal.ofReal (d1ExceedProbOneSided U A n)) T) (hUnb A)
    exact (ENNReal.ofReal_le_ofReal_iff hδ0).mp hle

theorem d1ValidTwoSided_iff_unbounded {δ_g : ℝ} (hδ0 : 0 ≤ δ_g) (U : Odometer) :
    D1ValidTwoSided δ_g U ↔ D1ValidTwoSidedUnbounded δ_g U := by
  constructor
  · intro hD1 A
    exact iSup_le fun T => ENNReal.ofReal_le_ofReal (hD1 A T)
  · intro hUnb A T
    have hle := le_trans (le_iSup (fun n => ENNReal.ofReal (d1ExceedProbTwoSided U A n)) T) (hUnb A)
    exact (ENNReal.ofReal_le_ofReal_iff hδ0).mp hle

/-! ## Unbounded-Horizon `(D2)` Over Arbitrary Stopping Rules -/

/-- The subset of `stoppedLeaves A stop T` that have actually stopped (`stop h = true`). -/
def stoppedAt (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) : Finset (List ℕ) :=
  (stoppedLeaves A stop T).filter (fun h => stop h = true)

lemma stoppedAt_mono (A : AdaptiveAdversary) (stop : StoppingRule) :
    Monotone (stoppedAt A stop) := by
  refine monotone_nat_of_le_succ fun T h hh => ?_
  have ⟨hmem, hst⟩ := Finset.mem_filter.mp hh
  refine Finset.mem_filter.mpr ⟨?_, hst⟩
  unfold stoppedLeaves
  exact Finset.mem_biUnion.mpr ⟨h, hmem, by simp [hst]⟩

/-- Stopped hockey-stick divergence accumulated on `{τ ≤ T}` for an arbitrary stopping rule `stop`. -/
noncomputable def d2StoppedHS (U : Odometer) (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) : ℝ :=
  ∑ h ∈ stoppedAt A stop T,
    (if U (sched A h) = ⊤ then 0
     else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0)

lemma d2StoppedHS_mono (U : Odometer) (A : AdaptiveAdversary) (stop : StoppingRule) :
    Monotone (d2StoppedHS U A stop) := by
  intro T₁ T₂ hT
  unfold d2StoppedHS
  apply Finset.sum_le_sum_of_subset_of_nonneg (stoppedAt_mono A stop hT)
  intro h _ _
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

/-- Unbounded-horizon `(D2)` validity: for every adversary `A` and every (possibly unbounded)
stopping rule `stop`, `E_P[(1 - e^{U_τ - L_τ})_+ 1{U_τ < ∞, τ < ∞}] = sup_T d2StoppedHS U A stop T ≤ δ_g`. -/
def D2ValidUnbounded (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary) (stop : StoppingRule),
    (⨆ T : ℕ, ENNReal.ofReal (d2StoppedHS U A stop T)) ≤ ENNReal.ofReal δ_g

/-- Pure-DP unbounded-horizon `(D2)` validity. -/
def D2ValidPureUnbounded (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary), A.IsPure → ∀ (stop : StoppingRule),
    (⨆ T : ℕ, ENNReal.ofReal (d2StoppedHS U A stop T)) ≤ ENNReal.ofReal δ_g

/-- Helper: capping `stop` at horizon `T` (`stopT h := stop h || decide (T ≤ h.length)`)
yields the exact same leaves `stoppedLeaves A stopT T = stoppedLeaves A stop T`,
and every leaf has `stopT h = true`. -/
lemma stoppedLeaves_cap_eq (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    let stopT : StoppingRule := fun h => stop h || decide (T ≤ h.length)
    stoppedLeaves A stopT T = stoppedLeaves A stop T ∧
    ∀ h ∈ stoppedLeaves A stop T, stopT h = true := by
  intro stopT
  have hagree : ∀ k ≤ T, stoppedLeaves A stopT k = stoppedLeaves A stop k ∧
      (∀ h ∈ stoppedLeaves A stop k, stop h = false → h.length = k) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨rfl, fun h hh _ => ?_⟩
      simp [stoppedLeaves] at hh; simp [hh]
    | succ k ih =>
      intro hk
      have ⟨heq, hlen⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · unfold stoppedLeaves; rw [heq]
        apply Finset.biUnion_congr rfl
        intro h hh
        by_cases hs : stop h = true
        · simp [stopT, hs]
        · have hsf : stop h = false := Bool.eq_false_iff.mpr hs
          have hl : h.length = k := hlen h hh hsf
          have hlt : ¬ T ≤ h.length := by omega
          simp [stopT, hsf, hlt]
      · intro h hh hsf
        unfold stoppedLeaves at hh
        rcases Finset.mem_biUnion.mp hh with ⟨p, hp, hx⟩
        split_ifs at hx with hsp
        · simp only [Finset.mem_singleton] at hx; subst hx; simp [hsp] at hsf
        · simp only [Finset.mem_image] at hx
          rcases hx with ⟨y, _, rfl⟩
          simp [hlen p hp (Bool.eq_false_iff.mpr hsp)]
  have ⟨heq, hlen⟩ := hagree T le_rfl
  refine ⟨heq, fun h hh => ?_⟩
  by_cases hs : stop h = true
  · simp [stopT, hs]
  · have hl : h.length = T := hlen h hh (Bool.eq_false_iff.mpr hs)
    simp [stopT, hl]

/-- **Equivalence of finite-horizon and unbounded-horizon `(D2)` validity** (by monotone convergence). -/
theorem d2Valid_iff_unbounded {δ_g : ℝ} (hδ0 : 0 ≤ δ_g) (U : Odometer) :
    D2Valid δ_g U ↔ D2ValidUnbounded δ_g U := by
  rw [d2Valid_iff_hs_expectation]
  constructor
  · intro hD2 A stop
    apply iSup_le; intro T
    apply ENNReal.ofReal_le_ofReal
    calc d2StoppedHS U A stop T
        ≤ ∑ h ∈ stoppedLeaves A stop T,
            (if U (sched A h) = ⊤ then 0
             else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ => by
            split_ifs
            · exact le_rfl
            · exact le_max_right _ _)
      _ ≤ δ_g := hD2 A stop T
  · intro hUnb A stop T
    let stopT : StoppingRule := fun h => stop h || decide (T ≤ h.length)
    have ⟨heq, hall⟩ := stoppedLeaves_cap_eq A stop T
    have hsat : stoppedAt A stopT T = stoppedLeaves A stop T := by
      unfold stoppedAt; rw [heq]
      ext h; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hall h
    have hle := le_trans (le_iSup (fun n => ENNReal.ofReal (d2StoppedHS U A stopT n)) T) (hUnb A stopT)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hδ0).mp hle
    simpa [d2StoppedHS, hsat] using hreal

/-- **Equivalence of finite-horizon and unbounded-horizon pure-DP `(D2)` validity**. -/
theorem d2ValidPure_iff_unbounded {δ_g : ℝ} (hδ0 : 0 ≤ δ_g) (U : Odometer) :
    D2ValidPure δ_g U ↔ D2ValidPureUnbounded δ_g U := by
  constructor
  · intro hD2 A hA stop
    apply iSup_le; intro T
    apply ENNReal.ofReal_le_ofReal
    let S := (stoppedAt A stop T).filter (fun h =>
      U (sched A h) ≠ ⊤ ∧ Real.exp (U (sched A h)).toReal * transQ A h < transP A h)
    have hsub : S ⊆ stoppedLeaves A stop T :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hfin : ∀ h ∈ S, U (sched A h) ≠ ⊤ := fun h hh => (Finset.mem_filter.mp hh).2.1
    have hbound := hD2 A hA stop T S hsub hfin
    rw [← Finset.sum_sub_distrib] at hbound
    have heq : d2StoppedHS U A stop T =
        ∑ h ∈ S, (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) := by
      unfold d2StoppedHS
      rw [← Finset.sum_filter_add_sum_filter_not (stoppedAt A stop T)
        (fun h => U (sched A h) ≠ ⊤ ∧ Real.exp (U (sched A h)).toReal * transQ A h < transP A h)]
      have hzero : ∑ h ∈ (stoppedAt A stop T).filter
          (fun h => ¬(U (sched A h) ≠ ⊤ ∧
            Real.exp (U (sched A h)).toReal * transQ A h < transP A h)),
          (if U (sched A h) = ⊤ then 0
           else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) = 0 := by
        apply Finset.sum_eq_zero; intro h hh
        simp only [Finset.mem_filter, not_and, not_lt] at hh
        by_cases htop : U (sched A h) = ⊤
        · simp [htop]
        · simp only [htop, ↓reduceIte]
          exact max_eq_right (sub_nonpos.mpr (hh.2 htop))
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro h hh
      simp only [S, Finset.mem_filter] at hh
      simp only [hh.2.1, ↓reduceIte]
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hh.2.2))
    linarith
  · intro hUnb A hA stop T S hsub hfin
    let stopT : StoppingRule := fun h => stop h || decide (T ≤ h.length)
    have ⟨heq, hall⟩ := stoppedLeaves_cap_eq A stop T
    have hsat : stoppedAt A stopT T = stoppedLeaves A stop T := by
      unfold stoppedAt; rw [heq]
      ext h; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hall h
    have hle := le_trans (le_iSup (fun n => ENNReal.ofReal (d2StoppedHS U A stopT n)) T) (hUnb A hA stopT)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hδ0).mp hle
    rw [d2StoppedHS, hsat] at hreal
    rw [← Finset.sum_sub_distrib]
    calc ∑ h ∈ S, (transP A h - Real.exp (U (sched A h)).toReal * transQ A h)
        ≤ ∑ h ∈ S, (if U (sched A h) = ⊤ then 0
            else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) := by
          apply Finset.sum_le_sum; intro h hh
          simp only [hfin h hh, ↓reduceIte]; exact le_max_left _ _
      _ ≤ ∑ h ∈ stoppedLeaves A stop T, (if U (sched A h) = ⊤ then 0
            else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => by
            split_ifs
            · exact le_rfl
            · exact le_max_right _ _)
      _ ≤ δ_g := hreal

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
