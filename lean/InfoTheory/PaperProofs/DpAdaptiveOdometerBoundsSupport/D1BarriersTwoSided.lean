import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1BarriersExt

/-!
# Section III (Completion): Two-Sided Theorem 2(b) and Full Corollary 1(a)

Closes Handover items 5 and 6:
- **Theorem 2(b) (Two-sided, `j = 2`)**: `branch_sufficiency_two_sided` extends
  `branch_sufficiency_one_sided` to `D1ValidTwoSided` with slack `A₂(B) = log((δ_g + B) / (δ_g - B))`.
- **Corollary 1(a) (One- and two-sided, with `1 ≤ OPT_{δ_g}(s_n) → 1`)**:
  `no_pointwise_smallest_d1_full` works for both `D1ValidOneSided` and `D1ValidTwoSided`,
  constructing schedules `(s_n)` with `max_{p ∈ s_n} {ε, δ} → 0`, `1 ≤ OPT_{δ_g}(s_n) ≤ 1 + h_n → 1`,
  and `W(s_n) < ∞ = U(s_n)` for all `n`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical
open Filter

/-! ## Basic Relationship Between Two-Sided and One-Sided `(D1)` -/

lemma d1ValidTwoSided_imp_oneSided {δ_g : ℝ} {U : Odometer}
    (hD1 : D1ValidTwoSided δ_g U) : D1ValidOneSided δ_g U := by
  intro A T
  have hsub :
      (histSupp A T).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T, privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal)) ⊆
      (histSupp A T).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T,
          privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal) ∨
          -(privLoss A (h.drop (T - t))) > (U (sched A (h.drop (T - t))) : EReal)) := by
    intro h hh
    simp only [Finset.mem_filter] at hh ⊢
    rcases hh with ⟨h1, t, ht, hgt⟩
    exact ⟨h1, t, ht, Or.inl hgt⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => transP_nonneg A h)) (hD1 A T)

/-! ## Theorem 2(b): Two-Sided Sufficiency (`j = 2`) -/

/-- Helper: on a pure-DP history `h`, neither `L(h) > E(s)` nor `-L(h) > E(s)` can hold. -/
lemma pure_prefix_not_cross_two_sided (Adv : AdaptiveAdversary) (h : List ℕ)
    (hpure : (sched Adv h).IsPure) :
    ¬ (privLoss Adv h > (ENNReal.ofReal (schedE (sched Adv h)) : EReal) ∨
       -(privLoss Adv h) > (ENNReal.ofReal (schedE (sched Adv h)) : EReal)) := by
  have hbound := pure_prefix_privLoss_le Adv h hpure
  rintro (hcr | hcr)
  · by_cases hp : transP Adv h = 0
    · unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
      split_ifs at hcr
      · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
      · exact not_lt.mpr bot_le hcr
    · have hppos : 0 < transP Adv h := lt_of_le_of_ne (transP_nonneg Adv h) (Ne.symm hp)
      rw [privLoss_gt_iff hppos, ENNReal.toReal_ofReal (schedE_nonneg _)] at hcr
      linarith [hbound.1]
  · rw [← privLoss_swap] at hcr
    by_cases hq : transQ Adv h = 0
    · unfold privLoss at hcr; simp only [transP_swap, hq, ↓reduceIte] at hcr
      split_ifs at hcr
      · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
      · exact not_lt.mpr bot_le hcr
    · have hqpos : 0 < transP Adv.swap h := by
        rw [transP_swap]; exact lt_of_le_of_ne (transQ_nonneg Adv h) (Ne.symm hq)
      rw [privLoss_gt_iff hqpos, transP_swap, transQ_swap, ENNReal.toReal_ofReal (schedE_nonneg _)] at hcr
      linarith [hbound.2]

/-- **Theorem 2(b) (Two-sided sufficiency, `j = 2`):** Every schedule set `S` with
`B_r(S) < δ_g` for every first-positive-`δ` prefix `r` admits a valid two-sided `(D1)`
odometer finite on `S` with `U(t) ≤ E(t) + A₂(B_r(S))` for all `t ∈ S`, `t ⪰ r`. -/
theorem branch_sufficiency_two_sided {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (S : Set Schedule)
    (hB : ∀ r : Schedule, EndsAtFirstPosDelta r → branchSupSet S r < δ_g) :
    let U := branchAdaptiveOdometer δ_g S true
    D1ValidTwoSided δ_g U ∧
      (∀ t ∈ S, U t ≠ ⊤) ∧
      (∀ r : Schedule, EndsAtFirstPosDelta r → ∀ t ∈ S, r <+: t →
        (U t).toReal ≤ schedE t + slackA2 δ_g (branchSupSet S r)) := by
  intro U
  have hB_nn : ∀ r, 0 ≤ branchSupSet S r := by
    intro r
    apply le_csSup
    · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s, _, _, rfl⟩)
      · exact zero_le_one
      · exact le_of_lt (schedD_lt_one s)
    · exact Or.inl rfl
  have hU_fin : ∀ t ∈ S, U t ≠ ⊤ := by
    intro t ht
    simp only [U, branchAdaptiveOdometer]
    cases firstPosDeltaPrefix t with
    | none => exact ENNReal.ofReal_ne_top
    | some r => simp [ht]
  have hU_ub : ∀ r : Schedule, EndsAtFirstPosDelta r → ∀ t ∈ S, r <+: t →
      (U t).toReal ≤ schedE t + slackA2 δ_g (branchSupSet S r) := by
    rintro r ⟨r₀, p, rfl, hr₀, hp⟩ t ht ⟨rest, rfl⟩
    have hfp : firstPosDeltaPrefix ((r₀ ++ [p]) ++ rest) = some (r₀ ++ [p]) := by
      rw [List.append_assoc, List.singleton_append]
      exact firstPosDeltaPrefix_of_endsAt hr₀ hp
    simp only [U, branchAdaptiveOdometer, hfp, ht, ↓reduceIte]
    have hBr_lt : branchSupSet S (r₀ ++ [p]) < δ_g := hB _ ⟨r₀, p, rfl, hr₀, hp⟩
    have hA2_nn : 0 ≤ slackA2 δ_g (branchSupSet S (r₀ ++ [p])) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [hB_nn (r₀ ++ [p])]))
    rw [ENNReal.toReal_ofReal (by linarith [schedE_nonneg ((r₀ ++ [p]) ++ rest)])]
  refine ⟨?_, hU_fin, hU_ub⟩
  intro Adv T
  let stop0 : StoppingRule := fun h => decide (0 < (Adv.param h).delta)
  have hleaf_pure : ∀ n, ∀ h₀ ∈ stoppedLeaves Adv stop0 n, (sched Adv h₀).IsPure := by
    intro n
    induction n with
    | zero => intro h₀ hh₀; simp [stoppedLeaves] at hh₀; rw [hh₀, sched]; intro p hp; simp at hp
    | succ n ih =>
      intro h₀ hh₀
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh₀
      rcases hh₀ with ⟨h', hh', hh₀⟩
      by_cases hs : stop0 h' = true
      · simp [hs] at hh₀; rw [hh₀]; exact ih h' hh'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh₀
        rcases Finset.mem_image.mp hh₀ with ⟨y, _, rfl⟩
        simp only [stop0, decide_eq_true_eq, not_lt] at hs
        have hd0 : (Adv.param h').delta = 0 := le_antisymm hs (Adv.param h').delta_nonneg
        intro q hq
        simp only [sched, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact ih h' hh' q hq
        · exact hd0
  let cross (h : List ℕ) : Prop :=
    privLoss Adv h > (U (sched Adv h) : EReal) ∨
    -(privLoss Adv h) > (U (sched Adv h) : EReal)
  set bad := (histSupp Adv T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t)))
  have hbad_cover : bad ⊆ (stoppedLeaves Adv stop0 T).biUnion (fun h₀ =>
      (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t)))) := by
    intro h hh
    simp only [bad, Finset.mem_filter] at hh
    rcases histSupp_covered_by_stoppedLeaves Adv stop0 T h hh.1 with ⟨h₀, hh₀, hhin⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨h₀, hh₀, hhin, hh.2⟩
  have hcond_bound : ∀ h₀ ∈ stoppedLeaves Adv stop0 T,
      ∑ h ∈ (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t))),
        transP Adv h ≤ δ_g * transP Adv h₀ := by
    intro h₀ hh₀
    have hpure0 : (sched Adv h₀).IsPure := hleaf_pure T h₀ hh₀
    have hle0 : h₀.length ≤ T := stoppedLeaves_len_le Adv stop0 T h₀ hh₀
    by_cases hlen_eq : h₀.length = T
    · have hsub0 : T - h₀.length = 0 := by omega
      rw [hsub0]
      have hempty : ({h₀} : Finset (List ℕ)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t))) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hh_eq ⟨t, ht, hcr⟩
        rw [hh_eq] at hcr
        have hpure_pref : (sched Adv (h₀.drop (T - t))).IsPure := by
          have h1 : h₀ = h₀.take (T - t) ++ h₀.drop (T - t) := (List.take_append_drop _ _).symm
          intro q hq; apply hpure0 q
          rw [h1, sched_append]; exact List.mem_append_left _ hq
        have hfp : firstPosDeltaPrefix (sched Adv (h₀.drop (T - t))) = none :=
          (firstPosDeltaPrefix_eq_none_iff _).mpr hpure_pref
        have hUeq : U (sched Adv (h₀.drop (T - t))) = ENNReal.ofReal (schedE (sched Adv (h₀.drop (T - t)))) := by
          simp [U, branchAdaptiveOdometer, hfp]
        simp only [cross, hUeq] at hcr
        exact pure_prefix_not_cross_two_sided Adv _ hpure_pref hcr
      simp only [extHist, hempty, Finset.sum_empty]
      exact mul_nonneg (le_of_lt hδ0) (transP_nonneg Adv h₀)
    · have hstop0 : stop0 h₀ = true := by
        have hlen_f : ∀ m, ∀ x ∈ stoppedLeaves Adv stop0 m, stop0 x = false → x.length = m := by
          intro m; induction m with
          | zero => intro x hx _; simp [stoppedLeaves] at hx; simp [hx]
          | succ m ihm =>
            intro x hx hsx
            simp only [stoppedLeaves, Finset.mem_biUnion] at hx
            rcases hx with ⟨p, hp, hx⟩
            split_ifs at hx with hsp
            · simp only [Finset.mem_singleton] at hx; rw [hx] at hsx; simp [hsp] at hsx
            · simp only [Finset.mem_image] at hx
              rcases hx with ⟨z, _, rfl⟩
              simp [ihm p hp (by cases h : stop0 p <;> simp_all)]
        by_contra hsf
        exact hlen_eq (hlen_f T h₀ hh₀ (by cases h : stop0 h₀ <;> simp_all))
      have hd_pos : 0 < (Adv.param h₀).delta := by simpa [stop0] using hstop0
      let r := sched Adv h₀ ++ [Adv.param h₀]
      have hr_ends : EndsAtFirstPosDelta r := ⟨sched Adv h₀, Adv.param h₀, rfl, hpure0, hd_pos⟩
      let B := branchSupSet S r
      have hB_lt : B < δ_g := hB r hr_ends
      by_cases hB0 : B = 0
      · have hempty : (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t))) = ∅ := by
          ext h
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro hhin ⟨t, ht, hcr⟩
          have hd := extHist_drop Adv h₀ (T - h₀.length) h hhin
          have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
          by_cases ht_h0 : t ≤ h₀.length
          · have harith : T - h₀.length + (h₀.length - t) = T - t := by omega
            have hpref : h.drop (T - t) = h₀.drop (h₀.length - t) := by
              conv_rhs => rw [← hd.1]
              rw [List.drop_drop, hd.1, harith]
            have hpure_pref : (sched Adv (h.drop (T - t))).IsPure := by
              rw [hpref]
              have h1 : h₀ = h₀.take (h₀.length - t) ++ h₀.drop (h₀.length - t) :=
                (List.take_append_drop _ _).symm
              intro q hq; apply hpure0 q; rw [h1, sched_append]; exact List.mem_append_left _ hq
            have hfp := (firstPosDeltaPrefix_eq_none_iff _).mpr hpure_pref
            have hUeq : U (sched Adv (h.drop (T - t))) = ENNReal.ofReal (schedE (sched Adv (h.drop (T - t)))) := by
              simp [U, branchAdaptiveOdometer, hfp]
            simp only [cross, hUeq] at hcr
            exact pure_prefix_not_cross_two_sided Adv _ hpure_pref hcr
          · have hstep : ∃ y hrest, h.drop (T - t) = hrest ++ (y :: h₀) := by
              have h1 : (h.drop (T - t)).drop (t - h₀.length - 1) =
                  (h.drop (T - h₀.length - 1)) := by
                rw [List.drop_drop]; congr 1; omega
              have hlen1 : (h.drop (T - h₀.length - 1)).length = h₀.length + 1 := by
                simp [hd.2]; omega
              cases hsub : h.drop (T - h₀.length - 1) with
              | nil => simp [hsub] at hlen1
              | cons y tail =>
                have htail : tail = h₀ := by
                  have h2 : (y :: tail).drop 1 = h₀ := by
                    rw [← hsub, List.drop_drop]
                    have : T - h₀.length - 1 + 1 = T - h₀.length := by omega
                    rw [this, hd.1]
                  simpa using h2
                rw [htail] at hsub
                refine ⟨y, (h.drop (T - t)).take (t - h₀.length - 1), ?_⟩
                rw [← hsub, ← h1, List.take_append_drop]
            rcases hstep with ⟨y, hrest, heq_h⟩
            have hsched_ext : sched Adv (h.drop (T - t)) = r ++ sched (shiftAdv Adv (y :: h₀)) hrest := by
              rw [heq_h, sched_append]; rfl
            have hfp : firstPosDeltaPrefix (sched Adv (h.drop (T - t))) = some r := by
              rw [hsched_ext, show r = sched Adv h₀ ++ [Adv.param h₀] from rfl,
                  List.append_assoc, List.singleton_append]
              exact firstPosDeltaPrefix_of_endsAt hpure0 hd_pos
            have hnotS : sched Adv (h.drop (T - t)) ∉ S := by
              intro hmemS
              have hDpos : 0 < schedD (sched Adv (h.drop (T - t))) := by
                have h1 : schedD r ≤ schedD (sched Adv (h.drop (T - t))) := by
                  rw [hsched_ext]; exact schedD_mono_append r _
                have h2 : schedD r = (Adv.param h₀).delta := by
                  simp only [r, schedD]
                  rw [schedSurv_append, schedSurv_eq_one_of_pure hpure0, one_mul]
                  simp [schedSurv]
                linarith
              have hleB : schedD (sched Adv (h.drop (T - t))) ≤ B := by
                apply le_csSup
                · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s, _, _, rfl⟩)
                  · exact zero_le_one
                  · exact le_of_lt (schedD_lt_one s)
                · exact Or.inr ⟨_, hmemS, ⟨_, hsched_ext.symm⟩, rfl⟩
              linarith
            have hUtop : U (sched Adv (h.drop (T - t))) = ⊤ := by
              simp [U, branchAdaptiveOdometer, hfp, hnotS]
            rcases hcr with h1 | h2 <;> rw [hUtop, EReal.coe_ennreal_top] at * <;> exact not_lt.mpr le_top ‹_›
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (le_of_lt hδ0) (transP_nonneg Adv h₀)
      · have hB_pos : 0 < B := lt_of_le_of_ne (hB_nn r) (Ne.symm hB0)
        let K := T - h₀.length
        have hshift := basic_slack_d1_two_sided_achievability hB_pos hB_lt hδ1 le_rfl (shiftAdv Adv h₀) K
        have hext_eq : extHist Adv h₀ K = (histSupp (shiftAdv Adv h₀) K).image (fun h₁ => h₁ ++ h₀) := by
          clear hshift
          induction K with
          | zero => simp [extHist, histSupp]
          | succ k ihk =>
            simp only [extHist, histSupp, ihk, Finset.biUnion_image, Finset.image_biUnion]
            congr 1; funext h₁
            ext x
            simp only [Finset.mem_image, shiftAdv]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact ⟨y :: h₁, ⟨y, hy, rfl⟩, rfl⟩
            · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        rw [hext_eq]
        let badShift := (histSupp (shiftAdv Adv h₀) K).filter (fun h₁ =>
          ∃ t' ∈ Finset.Icc 1 K,
            privLoss (shiftAdv Adv h₀) (h₁.drop (K - t')) >
              (shiftedBasicOdometer B (slackA2 δ_g B) (sched (shiftAdv Adv h₀) (h₁.drop (K - t'))) : EReal) ∨
            -(privLoss (shiftAdv Adv h₀) (h₁.drop (K - t'))) >
              (shiftedBasicOdometer B (slackA2 δ_g B) (sched (shiftAdv Adv h₀) (h₁.drop (K - t'))) : EReal))
        let badExt := ((histSupp (shiftAdv Adv h₀) K).image (fun h₁ => h₁ ++ h₀)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t)))
        have hsub_img : badExt ⊆ badShift.image (fun h₁ => h₁ ++ h₀) := by
          intro h hh
          simp only [badExt, Finset.mem_filter, Finset.mem_image] at hh
          rcases hh with ⟨⟨h₁, hh₁Supp, rfl⟩, t, ht, hcr⟩
          have hlen1 : h₁.length = K := mem_histSupp_length hh₁Supp
          have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
          have ht_gt : h₀.length < t := by
            by_contra hle_t
            push Not at hle_t
            have hdrop_eq : (h₁ ++ h₀).drop (T - t) = h₀.drop (h₀.length - t) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
              congr 1; omega
            have hpure_pref : (sched Adv ((h₁ ++ h₀).drop (T - t))).IsPure := by
              rw [hdrop_eq]
              have h1 : h₀ = h₀.take (h₀.length - t) ++ h₀.drop (h₀.length - t) :=
                (List.take_append_drop _ _).symm
              intro q hq; apply hpure0 q; rw [h1, sched_append]; exact List.mem_append_left _ hq
            have hfp := (firstPosDeltaPrefix_eq_none_iff _).mpr hpure_pref
            have hUeq : U (sched Adv ((h₁ ++ h₀).drop (T - t))) =
                ENNReal.ofReal (schedE (sched Adv ((h₁ ++ h₀).drop (T - t)))) := by
              simp [U, branchAdaptiveOdometer, hfp]
            simp only [cross, hUeq] at hcr
            exact pure_prefix_not_cross_two_sided Adv _ hpure_pref hcr
          simp only [Finset.mem_image]
          refine ⟨h₁, ?_, rfl⟩
          simp only [badShift, Finset.mem_filter]
          refine ⟨hh₁Supp, t - h₀.length, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          have hdrop_split : (h₁ ++ h₀).drop (T - t) = h₁.drop (K - (t - h₀.length)) ++ h₀ := by
            have harith : T - t = K - (t - h₀.length) := by omega
            rw [harith, List.drop_append_of_le_length (by omega)]
          simp only [cross, hdrop_split] at hcr
          set h₁' := h₁.drop (K - (t - h₀.length))
          have hh₁'_ne : h₁' ≠ [] := by
            intro hnil
            have : h₁'.length = t - h₀.length := by simp [h₁', hlen1]; omega
            rw [hnil] at this; simp at this; omega
          have hsched_r : ∃ rest, sched Adv (h₁' ++ h₀) = r ++ rest := by
            have hne : h₁' ≠ [] := hh₁'_ne
            have hlast : h₁' = h₁'.dropLast ++ [h₁'.getLast hne] := (List.dropLast_append_getLast hne).symm
            rw [hlast, List.append_assoc, List.singleton_append, sched_append]
            exact ⟨sched (shiftAdv Adv (h₁'.getLast hne :: h₀)) h₁'.dropLast, rfl⟩
          rcases hsched_r with ⟨rest, hsched_eq⟩
          have hfp : firstPosDeltaPrefix (sched Adv (h₁' ++ h₀)) = some r := by
            rw [hsched_eq, show r = sched Adv h₀ ++ [Adv.param h₀] from rfl,
                List.append_assoc, List.singleton_append]
            exact firstPosDeltaPrefix_of_endsAt hpure0 hd_pos
          have hmemS : sched Adv (h₁' ++ h₀) ∈ S := by
            by_contra hnotS
            have htop : U (sched Adv (h₁' ++ h₀)) = ⊤ := by
              simp [U, branchAdaptiveOdometer, hfp, hnotS]
            rcases hcr with h1 | h2 <;> rw [htop, EReal.coe_ennreal_top] at * <;> exact not_lt.mpr le_top ‹_›
          have hD_le_B : schedD (sched (shiftAdv Adv h₀) h₁') ≤ B := by
            have hD_eq : schedD (sched (shiftAdv Adv h₀) h₁') = schedD (sched Adv (h₁' ++ h₀)) := by
              rw [sched_append]; unfold schedD; rw [schedSurv_append, schedSurv_eq_one_of_pure hpure0, one_mul]
            rw [hD_eq]
            apply le_csSup
            · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s, _, _, rfl⟩)
              · exact zero_le_one
              · exact le_of_lt (schedD_lt_one s)
            · exact Or.inr ⟨_, hmemS, ⟨rest, hsched_eq.symm⟩, rfl⟩
          have hA2_nn : 0 ≤ slackA2 δ_g B :=
            Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
          have hU_val : (U (sched Adv (h₁' ++ h₀))).toReal =
              schedE (sched Adv h₀) + schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B := by
            simp only [U, branchAdaptiveOdometer, hfp, hmemS, ↓reduceIte]
            rw [sched_append, schedE_append]
            exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched Adv h₀), schedE_nonneg (sched (shiftAdv Adv h₀) h₁')])
          have hUshift_val : (shiftedBasicOdometer B (slackA2 δ_g B) (sched (shiftAdv Adv h₀) h₁')).toReal =
              schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B := by
            simp only [shiftedBasicOdometer, hD_le_B, ↓reduceIte]
            exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched (shiftAdv Adv h₀) h₁')])
          have hexp_eq : Real.exp (schedE (sched Adv h₀) + schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B) =
              Real.exp (schedE (sched Adv h₀)) * Real.exp (schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B) := by
            rw [← Real.exp_add]; ring_nf
          rcases hcr with hcr | hcr
          · left
            by_cases hp : transP Adv (h₁' ++ h₀) = 0
            · exfalso; unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
              split_ifs at hcr
              · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
              · exact not_lt.mpr bot_le hcr
            · have hppos : 0 < transP Adv (h₁' ++ h₀) := lt_of_le_of_ne (transP_nonneg Adv _) (Ne.symm hp)
              rw [transP_append] at hppos
              have hp0pos : 0 < transP Adv h₀ := by
                by_contra hle; have hz : transP Adv h₀ = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg Adv h₀)
                rw [hz, zero_mul] at hppos; exact lt_irrefl _ hppos
              have hp1pos : 0 < transP (shiftAdv Adv h₀) h₁' := by
                by_contra hle; have hz : transP (shiftAdv Adv h₀) h₁' = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg _ _)
                rw [hz, mul_zero] at hppos; exact lt_irrefl _ hppos
              rw [privLoss_gt_iff (by rw [transP_append]; exact hppos)] at hcr
              rw [privLoss_gt_iff hp1pos]
              refine ⟨by simp [shiftedBasicOdometer, hD_le_B], ?_⟩
              rw [hU_val, transP_append, transQ_append, hexp_eq] at hcr
              rw [hUshift_val]
              have hpure_le := (pure_prefix_privLoss_le Adv h₀ hpure0).1
              have hmul_gt : Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ *
                  (Real.exp (schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B) * transQ (shiftAdv Adv h₀) h₁') <
                  Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ * transP (shiftAdv Adv h₀) h₁' := by
                have h1 : transP Adv h₀ * transP (shiftAdv Adv h₀) h₁' ≤
                    Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ * transP (shiftAdv Adv h₀) h₁' :=
                  mul_le_mul_of_nonneg_right hpure_le (le_of_lt hp1pos)
                linarith
              have hq0_pos : 0 < Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ := lt_of_lt_of_le hp0pos hpure_le
              exact lt_of_mul_lt_mul_left hmul_gt (le_of_lt hq0_pos)
          · right
            rw [← privLoss_swap] at hcr ⊢
            by_cases hq : transQ Adv (h₁' ++ h₀) = 0
            · exfalso; unfold privLoss at hcr; simp only [transP_swap, hq, ↓reduceIte] at hcr
              split_ifs at hcr
              · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
              · exact not_lt.mpr bot_le hcr
            · have hqpos : 0 < transQ Adv (h₁' ++ h₀) := lt_of_le_of_ne (transQ_nonneg Adv _) (Ne.symm hq)
              rw [transQ_append] at hqpos
              have hq0pos : 0 < transQ Adv h₀ := by
                by_contra hle; have hz : transQ Adv h₀ = 0 := le_antisymm (not_lt.mp hle) (transQ_nonneg Adv h₀)
                rw [hz, zero_mul] at hqpos; exact lt_irrefl _ hqpos
              have hq1pos : 0 < transQ (shiftAdv Adv h₀) h₁' := by
                by_contra hle; have hz : transQ (shiftAdv Adv h₀) h₁' = 0 := le_antisymm (not_lt.mp hle) (transQ_nonneg _ _)
                rw [hz, mul_zero] at hqpos; exact lt_irrefl _ hqpos
              rw [privLoss_gt_iff (by rw [transP_swap, transQ_append]; exact hqpos)] at hcr
              rw [privLoss_gt_iff (by rw [transP_swap]; exact hq1pos)]
              refine ⟨by simp [shiftedBasicOdometer, hD_le_B], ?_⟩
              rw [transP_swap, transQ_swap, hU_val, transP_append, transQ_append, hexp_eq] at hcr
              rw [transP_swap, transQ_swap, hUshift_val]
              have hpure_le := (pure_prefix_privLoss_le Adv h₀ hpure0).2
              have hmul_gt : Real.exp (schedE (sched Adv h₀)) * transP Adv h₀ *
                  (Real.exp (schedE (sched (shiftAdv Adv h₀) h₁') + slackA2 δ_g B) * transP (shiftAdv Adv h₀) h₁') <
                  Real.exp (schedE (sched Adv h₀)) * transP Adv h₀ * transQ (shiftAdv Adv h₀) h₁' := by
                have h1 : transQ Adv h₀ * transQ (shiftAdv Adv h₀) h₁' ≤
                    Real.exp (schedE (sched Adv h₀)) * transP Adv h₀ * transQ (shiftAdv Adv h₀) h₁' :=
                  mul_le_mul_of_nonneg_right hpure_le (le_of_lt hq1pos)
                linarith
              have hp0_pos : 0 < Real.exp (schedE (sched Adv h₀)) * transP Adv h₀ := lt_of_lt_of_le hq0pos hpure_le
              exact lt_of_mul_lt_mul_left hmul_gt (le_of_lt hp0_pos)
        calc ∑ h ∈ badExt, transP Adv h
            ≤ ∑ h ∈ badShift.image (fun h₁ => h₁ ++ h₀), transP Adv h :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun h _ _ => transP_nonneg Adv h)
          _ = ∑ h₁ ∈ badShift, transP Adv (h₁ ++ h₀) :=
              Finset.sum_image (fun a _ b _ hab => List.append_cancel_right hab)
          _ = transP Adv h₀ * ∑ h₁ ∈ badShift, transP (shiftAdv Adv h₀) h₁ := by
              simp_rw [transP_append]; rw [← Finset.mul_sum]
          _ ≤ transP Adv h₀ * δ_g :=
              mul_le_mul_of_nonneg_left hshift (transP_nonneg Adv h₀)
          _ = δ_g * transP Adv h₀ := mul_comm _ _
  calc ∑ h ∈ bad, transP Adv h
      ≤ ∑ h ∈ (stoppedLeaves Adv stop0 T).biUnion (fun h₀ =>
          (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t)))),
          transP Adv h :=
        Finset.sum_le_sum_of_subset_of_nonneg (by convert hbad_cover) (fun h _ _ => transP_nonneg Adv h)
    _ ≤ ∑ h₀ ∈ stoppedLeaves Adv stop0 T,
          ∑ h ∈ (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t))),
          transP Adv h :=
        sum_biUnion_le_of_nonneg (fun h => transP_nonneg Adv h)
    _ ≤ ∑ h₀ ∈ stoppedLeaves Adv stop0 T, δ_g * transP Adv h₀ :=
        Finset.sum_le_sum hcond_bound
    _ = δ_g * ∑ h₀ ∈ stoppedLeaves Adv stop0 T, transP Adv h₀ := (Finset.mul_sum _ _ _).symm
    _ = δ_g := by rw [sum_stoppedLeaves_transP, mul_one]

/-! ## Helper Lemmas for `OPT` Along Pure Extensions -/

/-- For any non-adaptive adversary with schedule `s`, every history `h` of length `k ≤ s.length`
has realized schedule `s.take k`. -/
lemma nonAdaptive_sched_eq {A : AdaptiveAdversary} {s : Schedule}
    (hNA : NonAdaptiveWithSchedule A s) :
    ∀ h : List ℕ, h.length ≤ s.length → sched A h = s.take h.length := by
  intro h
  induction h with
  | nil => intro _; simp [sched]
  | cons y h ih =>
    intro hlen
    have hlt : h.length < s.length := by simp at hlen; omega
    have h1 := ih (le_of_lt hlt)
    have h2 := (hNA h hlt).1
    simp only [sched, h1, h2, List.length_cons]
    exact (List.take_succ_eq_append_getElem hlt).symm

/-- When `stop := fun _ => false`, `stoppedLeaves A stop T = histSupp A T`. -/
lemma stoppedLeaves_false (A : AdaptiveAdversary) (T : ℕ) :
    stoppedLeaves A (fun _ => false) T = histSupp A T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [stoppedLeaves, histSupp, ih]

/-- If `schedD s ≤ δ_g` (`0 < δ_g < 1`), then `OPT δ_g s ≤ schedE s`. -/
lemma opt_le_schedE_of_schedD_le {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {s : Schedule} (hD : schedD s ≤ δ_g) :
    OPT δ_g s ≤ schedE s := by
  unfold OPT
  apply csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
  refine ⟨schedE_nonneg s, fun A hNA S hS => ?_⟩
  have hD2 := basic_slack_d2_zero hδ0 hδ1 A (fun _ => false) s.length S
    (by rwa [stoppedLeaves_false])
    (fun h hh => by
      have hlen : h.length = s.length := mem_histSupp_length (hS hh)
      have hsc : sched A h = s := by
        rw [nonAdaptive_sched_eq hNA h (le_of_eq hlen), hlen, List.take_length]
      simp [shiftedBasicOdometer, hsc, hD])
  have hQeq : ∑ h ∈ S, Real.exp (shiftedBasicOdometer δ_g 0 (sched A h)).toReal * transQ A h =
      Real.exp (schedE s) * ∑ h ∈ S, transQ A h := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have hlen : h.length = s.length := mem_histSupp_length (hS hh)
    have hsc : sched A h = s := by
      rw [nonAdaptive_sched_eq hNA h (le_of_eq hlen), hlen, List.take_length]
    simp [shiftedBasicOdometer, hsc, hD, ENNReal.toReal_ofReal (schedE_nonneg s)]
  linarith

/-- Appending a pure `(ε, 0)` round increases `OPT δ_g` by at most `ε`. -/
lemma opt_append_pure_le {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {s : Schedule} (hD : schedD s ≤ δ_g) {ε : ℝ} (hε : 0 ≤ ε) :
    OPT δ_g (s ++ [Param.pure ε hε]) ≤ OPT δ_g s + ε := by
  have hne : {u : ℝ | 0 ≤ u ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
      ∀ S : Finset (List ℕ), S ⊆ histSupp A s.length →
        ∑ h ∈ S, transP A h ≤ Real.exp u * ∑ h ∈ S, transQ A h + δ_g}.Nonempty := by
    refine ⟨schedE s, schedE_nonneg s, fun A hNA S hS => ?_⟩
    have hD2 := basic_slack_d2_zero hδ0 hδ1 A (fun _ => false) s.length S
      (by rwa [stoppedLeaves_false])
      (fun h hh => by
        have hlen : h.length = s.length := mem_histSupp_length (hS hh)
        have hsc : sched A h = s := by
          rw [nonAdaptive_sched_eq hNA h (le_of_eq hlen), hlen, List.take_length]
        simp [shiftedBasicOdometer, hsc, hD])
    have hQeq : ∑ h ∈ S, Real.exp (shiftedBasicOdometer δ_g 0 (sched A h)).toReal * transQ A h =
        Real.exp (schedE s) * ∑ h ∈ S, transQ A h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hlen : h.length = s.length := mem_histSupp_length (hS hh)
      have hsc : sched A h = s := by
        rw [nonAdaptive_sched_eq hNA h (le_of_eq hlen), hlen, List.take_length]
      simp [shiftedBasicOdometer, hsc, hD, ENNReal.toReal_ofReal (schedE_nonneg s)]
    linarith
  have hle_all : ∀ u ∈ {u : ℝ | 0 ≤ u ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
      ∀ S : Finset (List ℕ), S ⊆ histSupp A s.length →
        ∑ h ∈ S, transP A h ≤ Real.exp u * ∑ h ∈ S, transQ A h + δ_g},
      OPT δ_g (s ++ [Param.pure ε hε]) ≤ u + ε := by
    intro u ⟨hu0, hu_dp⟩
    unfold OPT
    apply csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
    refine ⟨by linarith, fun A hNA S hS => ?_⟩
    have hslen : (s ++ [Param.pure ε hε]).length = s.length + 1 := by simp
    rw [hslen] at hS
    -- Pick a canonical length-`s.length` history `h₀` to extract the round-`s.length` mechanism `(p₀, q₀)`
    let h₀ : List ℕ := List.replicate s.length 0
    have hh₀_len : h₀.length = s.length := List.length_replicate
    have hh₀_lt : h₀.length < (s ++ [Param.pure ε hε]).length := by omega
    have hparam0 : A.param h₀ = Param.pure ε hε := by
      have := (hNA h₀ hh₀_lt).1
      simpa [hh₀_len] using this
    let p₀ := A.p h₀
    let q₀ := A.q h₀
    have hpq_eq : ∀ h : List ℕ, h.length = s.length → A.p h = p₀ ∧ A.q h = q₀ := by
      intro h hl
      exact (hNA h₀ hh₀_lt).2 h (by omega)
    have hdp0 : IsDP ε 0 p₀ q₀ := by
      have := A.isDP h₀
      rwa [hparam0] at this
    have hpt0 := (isDP_zero_iff ε p₀ q₀).mp hdp0
    have hNA_s : NonAdaptiveWithSchedule A s := by
      intro h hh
      have hh' : h.length < (s ++ [Param.pure ε hε]).length := by simp; omega
      have ⟨hp1, hp2⟩ := hNA h hh'
      rw [List.getElem_append_left hh] at hp1
      exact ⟨hp1, hp2⟩
    let U := p₀.supp ∪ q₀.supp
    -- Partition `S` by head `y ∈ U`: `S_y := (histSupp A s.length).filter (fun h => y :: h ∈ S)`
    let Sy (y : ℕ) : Finset (List ℕ) := (histSupp A s.length).filter (fun h => y :: h ∈ S)
    have hS_decomp : S = U.biUnion (fun y => (Sy y).image (fun h => y :: h)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Sy, Finset.mem_filter]
      constructor
      · intro hx
        have hx' := hS hx
        unfold histSupp at hx'
        rcases Finset.mem_biUnion.mp hx' with ⟨h, hh, hy⟩
        rcases Finset.mem_image.mp hy with ⟨y, hyU, rfl⟩
        have hl : h.length = s.length := mem_histSupp_length hh
        have ⟨hp, hq⟩ := hpq_eq h hl
        rw [hp, hq] at hyU
        exact ⟨y, hyU, h, ⟨hh, hx⟩, rfl⟩
      · rintro ⟨y, _, h, ⟨_, hx⟩, rfl⟩
        exact hx
    have hdisj : (U : Set ℕ).PairwiseDisjoint (fun y => (Sy y).image (fun h => y :: h)) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨h₁, _, rfl⟩
      rcases hx2 with ⟨h₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm
    have hP_sum : ∑ x ∈ S, transP A x = ∑ y ∈ U, p₀.pmf y * ∑ h ∈ Sy y, transP A h := by
      conv_lhs => rw [hS_decomp]
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).2), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hl : h.length = s.length := mem_histSupp_length (Finset.mem_filter.mp hh).1
      rw [transP, (hpq_eq h hl).1, mul_comm]
    have hQ_sum : ∑ x ∈ S, transQ A x = ∑ y ∈ U, q₀.pmf y * ∑ h ∈ Sy y, transQ A h := by
      conv_lhs => rw [hS_decomp]
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).2), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hl : h.length = s.length := mem_histSupp_length (Finset.mem_filter.mp hh).1
      rw [transQ, (hpq_eq h hl).2, mul_comm]
    rw [hP_sum, hQ_sum, Finset.mul_sum]
    have hstep : ∀ y ∈ U, p₀.pmf y * ∑ h ∈ Sy y, transP A h ≤
        Real.exp (u + ε) * (q₀.pmf y * ∑ h ∈ Sy y, transQ A h) + p₀.pmf y * δ_g := by
      intro y _
      have hy_dp := hu_dp A hNA_s (Sy y) (Finset.filter_subset _ _)
      have h1 := mul_le_mul_of_nonneg_left hy_dp (p₀.nonneg y)
      have h2 : p₀.pmf y * (Real.exp u * ∑ h ∈ Sy y, transQ A h) ≤
          Real.exp (u + ε) * (q₀.pmf y * ∑ h ∈ Sy y, transQ A h) := by
        rw [Real.exp_add]
        have hqnn : 0 ≤ ∑ h ∈ Sy y, transQ A h := Finset.sum_nonneg (fun h _ => transQ_nonneg A h)
        have h3 := mul_le_mul_of_nonneg_right (hpt0 y).1 (mul_nonneg (Real.exp_nonneg u) hqnn)
        linarith
      linarith
    calc ∑ y ∈ U, p₀.pmf y * ∑ h ∈ Sy y, transP A h
        ≤ ∑ y ∈ U, (Real.exp (u + ε) * (q₀.pmf y * ∑ h ∈ Sy y, transQ A h) + p₀.pmf y * δ_g) :=
          Finset.sum_le_sum hstep
      _ = ∑ y ∈ U, Real.exp (u + ε) * (q₀.pmf y * ∑ h ∈ Sy y, transQ A h) +
          (∑ y ∈ U, p₀.pmf y) * δ_g := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ y ∈ U, Real.exp (u + ε) * (q₀.pmf y * ∑ h ∈ Sy y, transQ A h) + δ_g := by
          rw [p₀.sum_of_subset Finset.subset_union_left, one_mul]
  have h1 : OPT δ_g (s ++ [Param.pure ε hε]) - ε ≤ OPT δ_g s :=
    le_csInf hne (fun u hu => by linarith [hle_all u hu])
  linarith

/-- Hellinger affinity of `RR(ε)`: `∑_{y ∈ {0, 1}} √(rrP(y) * rrQ(y)) = 1 / cosh(ε / 2)`. -/
lemma rr_hellinger_affinity {ε : ℝ} (hε : 0 < ε) :
    ∑ y ∈ (rrP ε).supp ∪ (rrQ ε).supp, Real.sqrt ((rrP ε).pmf y * (rrQ ε).pmf y) =
      (Real.cosh (ε / 2))⁻¹ := by
  have hU : (rrP ε).supp ∪ (rrQ ε).supp = {0, 1} := by simp [rrP, rrQ, FinDist.binary]
  rw [hU, Finset.sum_pair (by decide)]
  have hpos : 0 < 1 + Real.exp ε := by positivity
  have h1 : 1 - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) := by
    field_simp [ne_of_gt hpos]; ring
  have h2 : 1 - 1 / (1 + Real.exp ε) = Real.exp ε / (1 + Real.exp ε) := by
    field_simp [ne_of_gt hpos]; ring
  simp only [rrP, rrQ, FinDist.binary, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, h1, h2]
  have hprod : Real.exp ε / (1 + Real.exp ε) * (1 / (1 + Real.exp ε)) =
      (Real.exp (ε / 2) / (1 + Real.exp ε)) ^ 2 := by
    rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (ε / 2) = ε by push_cast; ring]
    field_simp [ne_of_gt hpos]
  rw [mul_comm (1 / (1 + Real.exp ε)), hprod,
      Real.sqrt_sq (div_nonneg (Real.exp_nonneg _) (le_of_lt hpos))]
  rw [Real.cosh_eq]
  have he1 : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
    rw [← Real.exp_add, add_halves]
  have he2 : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcosh_pos : 0 < Real.exp (ε / 2) + Real.exp (-(ε / 2)) := by positivity
  field_simp [ne_of_gt hpos, ne_of_gt hcosh_pos]
  nlinarith [he1, he2]

/-- Appending sufficiently many `(h, 0)` rounds (`h > 0`) to a schedule with `schedD s ≤ δ_g`
drives `OPT δ_g` strictly above `1`. -/
lemma opt_append_pure_gt_one {δ_g h : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1) (hh : 0 < h)
    {s : Schedule} (hD : schedD s ≤ δ_g) :
    ∃ k : ℕ, 1 < OPT δ_g (s ++ List.replicate k (Param.pure h (le_of_lt hh))) := by
  have hcosh_gt1 : 1 < Real.cosh (h / 2) := by
    rw [Real.cosh_eq]
    have he : 1 < Real.exp (h / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hprod : Real.exp (h / 2) * Real.exp (-(h / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp (h / 2) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hrho_pos : 0 < (Real.cosh (h / 2))⁻¹ := inv_pos.mpr (by linarith)
  have hrho_lt1 : (Real.cosh (h / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh_gt1
  have hgap : 0 < (1 - δ_g) / 2 := by linarith
  set M : ℝ := max 2 (1 - Real.log ((1 - δ_g) / 2))
  have h1mM : (1 + δ_g) / 2 ≤ 1 - Real.exp (1 - M) := by
    have hle : 1 - M ≤ Real.log ((1 - δ_g) / 2) := by
      have := le_max_right (2 : ℝ) (1 - Real.log ((1 - δ_g) / 2)); linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log hgap] at hexp
    linarith
  have htarget_pos : 0 < (1 - δ_g) / (4 * Real.exp (M / 2)) := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one htarget_pos hrho_lt1
  refine ⟨k, ?_⟩
  let s_full := s ++ List.replicate k (Param.pure h (le_of_lt hh))
  let A' : AdaptiveAdversary :=
    { param := fun w => if hw : w.length < s_full.length then s_full[w.length]'hw else Param.zero
      p := fun w => if w.length < s.length then nullDist else if w.length < s_full.length then rrP h else nullDist
      q := fun w => if w.length < s.length then nullDist else if w.length < s_full.length then rrQ h else nullDist
      isDP := fun w => by
        by_cases h1 : w.length < s_full.length
        · by_cases h2 : w.length < s.length
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            exact null_isDP _ _ (s_full[w.length]'h1).eps_nonneg (s_full[w.length]'h1).delta_nonneg
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            have hget : s_full[w.length]'h1 = Param.pure h (le_of_lt hh) := by
              simp only [s_full, List.getElem_append_right (not_lt.mp h2), List.getElem_replicate]
            rw [hget]; exact rr_isDP (le_of_lt hh)
        · have h2 : ¬ w.length < s.length := by simp [s_full] at h1; omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          exact null_isDP 0 0 le_rfl le_rfl }
  have hNA : NonAdaptiveWithSchedule A' s_full := by
    intro w hw
    refine ⟨by simp [A', hw], fun w' hl => ?_⟩
    simp [A', hl]
  have hH_le : ∀ m : ℕ, m ≤ k →
      ∑ w ∈ histSupp A' (s.length + m), Real.sqrt (transP A' w * transQ A' w) ≤
        (Real.cosh (h / 2))⁻¹ ^ m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, pow_zero]
      have hPQ : ∀ w ∈ histSupp A' s.length, transP A' w = transQ A' w := by
        have hgen : ∀ n ≤ s.length, ∀ w ∈ histSupp A' n, transP A' w = transQ A' w := by
          intro n
          induction n with
          | zero => intro _ w hw; simp [histSupp] at hw; simp [hw, transP, transQ]
          | succ n ihn =>
            intro hn w hw
            unfold histSupp at hw
            rcases Finset.mem_biUnion.mp hw with ⟨w', hw', hy⟩
            rcases Finset.mem_image.mp hy with ⟨y, _, rfl⟩
            have hl : w'.length = n := mem_histSupp_length hw'
            have hlt : w'.length < s.length := by omega
            simp only [transP, transQ, ihn (by omega) w' hw', A', hlt, ↓reduceIte]
        exact hgen s.length le_rfl
      exact le_of_eq (by
        calc ∑ w ∈ histSupp A' s.length, Real.sqrt (transP A' w * transQ A' w)
            = ∑ w ∈ histSupp A' s.length, transP A' w := by
              apply Finset.sum_congr rfl
              intro w hw; rw [hPQ w hw, Real.sqrt_mul_self (transQ_nonneg A' w)]
          _ = 1 := sum_histSupp_transP A' s.length)
    | succ m ihm =>
      intro hm
      rw [show s.length + (m + 1) = (s.length + m) + 1 by omega]
      unfold histSupp
      have hdisj : (histSupp A' (s.length + m) : Set (List ℕ)).PairwiseDisjoint
          (fun w => ((A'.p w).supp ∪ (A'.q w).supp).image (fun y => y :: w)) := by
        intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨y₁, _, rfl⟩
        rcases hx2 with ⟨y₂, _, heq⟩
        exact hne (List.cons.inj heq).2.symm
      rw [Finset.sum_biUnion hdisj]
      calc ∑ w ∈ histSupp A' (s.length + m),
              ∑ x ∈ ((A'.p w).supp ∪ (A'.q w).supp).image (fun y => y :: w),
                Real.sqrt (transP A' x * transQ A' x)
          = ∑ w ∈ histSupp A' (s.length + m),
              Real.sqrt (transP A' w * transQ A' w) * (Real.cosh (h / 2))⁻¹ := by
            apply Finset.sum_congr rfl
            intro w hw
            rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
            have hl : w.length = s.length + m := mem_histSupp_length hw
            have hlt1 : ¬ w.length < s.length := by omega
            have hlt2 : w.length < s_full.length := by simp [s_full]; omega
            have hp_eq : A'.p w = rrP h := by simp [A', hlt1, hlt2]
            have hq_eq : A'.q w = rrQ h := by simp [A', hlt1, hlt2]
            rw [hp_eq, hq_eq, ← rr_hellinger_affinity hh, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            simp only [transP, transQ, hp_eq, hq_eq]
            rw [show transP A' w * (rrP h).pmf y * (transQ A' w * (rrQ h).pmf y) =
                (transP A' w * transQ A' w) * ((rrP h).pmf y * (rrQ h).pmf y) by ring,
              Real.sqrt_mul (mul_nonneg (transP_nonneg A' w) (transQ_nonneg A' w))]
        _ = (∑ w ∈ histSupp A' (s.length + m), Real.sqrt (transP A' w * transQ A' w)) *
              (Real.cosh (h / 2))⁻¹ := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.cosh (h / 2))⁻¹ ^ m * (Real.cosh (h / 2))⁻¹ :=
            mul_le_mul_of_nonneg_right (ihm (by omega)) (le_of_lt hrho_pos)
        _ = (Real.cosh (h / 2))⁻¹ ^ (m + 1) := (pow_succ _ _).symm
  have hslen : s_full.length = s.length + k := by simp [s_full]
  let S_M := (histSupp A' s_full.length).filter (fun w => Real.exp M * transQ A' w < transP A' w)
  have hcompl : ∑ w ∈ (histSupp A' s_full.length).filter (fun w => ¬ Real.exp M * transQ A' w < transP A' w),
      transP A' w ≤ Real.exp (M / 2) * (Real.cosh (h / 2))⁻¹ ^ k := by
    calc ∑ w ∈ (histSupp A' s_full.length).filter (fun w => ¬ Real.exp M * transQ A' w < transP A' w), transP A' w
        ≤ ∑ w ∈ (histSupp A' s_full.length).filter (fun w => ¬ Real.exp M * transQ A' w < transP A' w),
            Real.exp (M / 2) * Real.sqrt (transP A' w * transQ A' w) := by
          apply Finset.sum_le_sum
          intro w hw
          have hle : transP A' w ≤ Real.exp M * transQ A' w := not_lt.mp (Finset.mem_filter.mp hw).2
          have hsq : (transP A' w) ^ 2 ≤ (Real.exp (M / 2) * Real.sqrt (transP A' w * transQ A' w)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (transP_nonneg A' w) (transQ_nonneg A' w)),
              ← Real.exp_nat_mul, show (2 : ℕ) * (M / 2) = M by push_cast; ring]
            nlinarith [transP_nonneg A' w]
          nlinarith [transP_nonneg A' w, mul_nonneg (Real.exp_nonneg (M / 2)) (Real.sqrt_nonneg (transP A' w * transQ A' w))]
      _ = Real.exp (M / 2) * ∑ w ∈ (histSupp A' s_full.length).filter (fun w => ¬ Real.exp M * transQ A' w < transP A' w),
            Real.sqrt (transP A' w * transQ A' w) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (M / 2) * ∑ w ∈ histSupp A' s_full.length, Real.sqrt (transP A' w * transQ A' w) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (M / 2) * (Real.cosh (h / 2))⁻¹ ^ k := by
          rw [hslen]; exact mul_le_mul_of_nonneg_left (hH_le k le_rfl) (Real.exp_nonneg _)
  have hP_SM : 1 - (1 - δ_g) / 4 < ∑ w ∈ S_M, transP A' w := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (histSupp A' s_full.length)
      (fun w => Real.exp M * transQ A' w < transP A' w) (transP A')
    rw [sum_histSupp_transP] at hsplit
    have h1 : Real.exp (M / 2) * (Real.cosh (h / 2))⁻¹ ^ k < (1 - δ_g) / 4 := by
      have hmul := mul_lt_mul_of_pos_left hk (Real.exp_pos (M / 2))
      have hcancel : Real.exp (M / 2) * ((1 - δ_g) / (4 * Real.exp (M / 2))) = (1 - δ_g) / 4 := by
        field_simp [ne_of_gt (Real.exp_pos (M / 2))]
      linarith
    linarith
  have hQ_SM : Real.exp 1 * ∑ w ∈ S_M, transQ A' w ≤ Real.exp (1 - M) * ∑ w ∈ S_M, transP A' w := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    have hlt := (Finset.mem_filter.mp hw).2
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlt) (Real.exp_nonneg (1 - M))
    have hcancel : Real.exp (1 - M) * (Real.exp M * transQ A' w) = Real.exp 1 * transQ A' w := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have hdiff : δ_g < ∑ w ∈ S_M, transP A' w - Real.exp 1 * ∑ w ∈ S_M, transQ A' w := by
    have h1 : (1 - Real.exp (1 - M)) * ∑ w ∈ S_M, transP A' w ≤
        ∑ w ∈ S_M, transP A' w - Real.exp 1 * ∑ w ∈ S_M, transQ A' w := by linarith
    have h2 : (1 + δ_g) / 2 * (1 - (1 - δ_g) / 4) < (1 - Real.exp (1 - M)) * ∑ w ∈ S_M, transP A' w := by
      nlinarith
    have h3 : δ_g < (1 + δ_g) / 2 * (1 - (1 - δ_g) / 4) := by nlinarith
    linarith
  set gap := ∑ w ∈ S_M, transP A' w - Real.exp 1 * ∑ w ∈ S_M, transQ A' w - δ_g
  have hgap_pos : 0 < gap := by linarith
  have hQ_le1 : ∑ w ∈ S_M, transQ A' w ≤ 1 := by
    calc ∑ w ∈ S_M, transQ A' w ≤ ∑ w ∈ histSupp A' s_full.length, transQ A' w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => transQ_nonneg A' _)
      _ = 1 := sum_histSupp_transQ A' s_full.length
  set c : ℝ := Real.log (1 + gap / (2 * Real.exp 1))
  have hc_pos : 0 < c := Real.log_pos (by linarith [div_pos hgap_pos (mul_pos two_pos (Real.exp_pos 1))])
  have hD_full : schedD s_full ≤ δ_g := by
    have hpure : Schedule.IsPure (List.replicate k (Param.pure h (le_of_lt hh))) := by
      intro p hp; simp only [List.mem_replicate] at hp; rw [hp.2]; rfl
    simp only [s_full, schedD, schedSurv_append, schedSurv_eq_one_of_pure hpure, mul_one]
    exact hD
  have hne : {u : ℝ | 0 ≤ u ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s_full →
      ∀ S : Finset (List ℕ), S ⊆ histSupp A s_full.length →
        ∑ w ∈ S, transP A w ≤ Real.exp u * ∑ w ∈ S, transQ A w + δ_g}.Nonempty := by
    refine ⟨schedE s_full, schedE_nonneg s_full, fun A hNA' S hS => ?_⟩
    have hD2 := basic_slack_d2_zero hδ0 hδ1 A (fun _ => false) s_full.length S
      (by rwa [stoppedLeaves_false])
      (fun w hw => by
        have hlen : w.length = s_full.length := mem_histSupp_length (hS hw)
        have hsc : sched A w = s_full := by
          rw [nonAdaptive_sched_eq hNA' w (le_of_eq hlen), hlen, List.take_length]
        simp [shiftedBasicOdometer, hsc, hD_full])
    have hQeq : ∑ w ∈ S, Real.exp (shiftedBasicOdometer δ_g 0 (sched A w)).toReal * transQ A w =
        Real.exp (schedE s_full) * ∑ w ∈ S, transQ A w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      have hlen : w.length = s_full.length := mem_histSupp_length (hS hw)
      have hsc : sched A w = s_full := by
        rw [nonAdaptive_sched_eq hNA' w (le_of_eq hlen), hlen, List.take_length]
      simp [shiftedBasicOdometer, hsc, hD_full, ENNReal.toReal_ofReal (schedE_nonneg s_full)]
    linarith
  have hOPT_ge : 1 + c ≤ OPT δ_g s_full := by
    unfold OPT
    apply le_csInf hne
    intro u ⟨_, hu_dp⟩
    by_contra hlt; push Not at hlt
    have hbound := hu_dp A' hNA S_M (Finset.filter_subset _ _)
    have hexp_lt : Real.exp u ≤ Real.exp (1 + c) := Real.exp_le_exp.mpr (le_of_lt hlt)
    have hexp1c : Real.exp (1 + c) = Real.exp 1 + gap / 2 := by
      rw [Real.exp_add]
      have harg : 0 < 1 + gap / (2 * Real.exp 1) := by positivity
      rw [Real.exp_log harg]
      field_simp [ne_of_gt (Real.exp_pos 1)]
    have hQnn : 0 ≤ ∑ w ∈ S_M, transQ A' w := Finset.sum_nonneg (fun w _ => transQ_nonneg A' w)
    have hmul : Real.exp u * ∑ w ∈ S_M, transQ A' w ≤
        (Real.exp 1 + gap / 2) * ∑ w ∈ S_M, transQ A' w :=
      mul_le_mul_of_nonneg_right (by linarith only [hexp_lt, hexp1c]) hQnn
    have hgap_def : gap = ∑ w ∈ S_M, transP A' w - Real.exp 1 * ∑ w ∈ S_M, transQ A' w - δ_g := rfl
    nlinarith only [hbound, hmul, hQ_le1, hgap_pos, hQnn, hgap_def]
  linarith

/-! ## Corollary 1(a) (Full): One- and Two-Sided, with `1 ≤ OPT_{δ_g}(s_n) → 1` -/

/-- **Corollary 1(a) (Full, one-sided and two-sided):**
For every valid `(D1)` odometer `U` (one-sided if `twoSided = false`, two-sided if `twoSided = true`),
there exist a competing valid `(D1)` odometer `W` (of the same kind) and schedules `(s_n)_{n ≥ 1}` with:
- `W(s_n) < ∞ = U(s_n)` for all `n`,
- `max_{p ∈ s_n} {p.eps, p.delta} → 0`,
- `1 ≤ OPT_{δ_g}(s_n)` for all `n` and `OPT_{δ_g}(s_n) → 1` as `n → ∞`. -/
theorem no_pointwise_smallest_d1_full {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (twoSided : Bool) {U : Odometer}
    (hD1 : if twoSided then D1ValidTwoSided δ_g U else D1ValidOneSided δ_g U) :
    ∃ (W : Odometer) (s : ℕ → Schedule),
      (if twoSided then D1ValidTwoSided δ_g W else D1ValidOneSided δ_g W) ∧
      (∀ n, W (s n) ≠ ⊤ ∧ U (s n) = ⊤) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ s n, p.eps < ε ∧ p.delta < ε) ∧
      (∀ n, 1 ≤ OPT δ_g (s n)) ∧
      Tendsto (fun n => OPT δ_g (s n)) atTop (nhds 1) := by
  have hD1_one : D1ValidOneSided δ_g U := by
    cases twoSided
    · exact hD1
    · exact d1ValidTwoSided_imp_oneSided hD1
  let h : ℕ → ℝ := fun n => δ_g / (n + 2 : ℝ)
  have hh_pos : ∀ n, 0 < h n := fun n => div_pos hδ0 (by positivity)
  have hh_lt_δ : ∀ n, h n < δ_g := fun n => by
    simp only [h]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
    have : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hh_lt_one : ∀ n, h n < 1 := fun n => lt_trans (hh_lt_δ n) hδ1
  have hh_inj : Function.Injective h := by
    intro m n hmn
    simp only [h] at hmn
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have h1 := (div_eq_div_iff hm hn).mp hmn
      have hδne : δ_g ≠ 0 := ne_of_gt hδ0
      nlinarith
    exact Nat.cast_injective (show (m : ℝ) = (n : ℝ) by linarith)
  let p0 : ℕ → Param := fun n => ⟨h n, h n, le_of_lt (hh_pos n), le_of_lt (hh_pos n), hh_lt_one n⟩
  let r : ℕ → Schedule := fun n => [p0 n]
  have hBr_lt : ∀ n, branchSup U (r n) < δ_g := fun n =>
    (branch_necessity hδ0 hδ1 hD1_one (r₀ := []) (p₀ := p0 n) rfl (fun q hq => by simp at hq) (hh_pos n)).1
  let B : ℕ → ℝ := fun n => (max (h n) (branchSup U (r n)) + δ_g) / 2
  have hB_gt_h : ∀ n, h n < B n := fun n => by
    have hmax : max (h n) (branchSup U (r n)) < δ_g := max_lt (hh_lt_δ n) (hBr_lt n)
    have h1 := le_max_left (h n) (branchSup U (r n))
    simp only [B]; linarith
  have hB_gt_Br : ∀ n, branchSup U (r n) < B n := fun n => by
    have hmax : max (h n) (branchSup U (r n)) < δ_g := max_lt (hh_lt_δ n) (hBr_lt n)
    have h1 := le_max_right (h n) (branchSup U (r n))
    simp only [B]; linarith
  have hB_lt_δ : ∀ n, B n < δ_g := fun n => by
    have hmax : max (h n) (branchSup U (r n)) < δ_g := max_lt (hh_lt_δ n) (hBr_lt n)
    simp only [B]; linarith
  have hex_step : ∀ n, ∃ (m : ℕ) (δs : ℝ) (h0 : 0 ≤ δs) (h1 : δs < 1),
      δs ≤ h n ∧ (1 - h n) * (1 - δs) ^ m = 1 - B n := by
    intro n
    have h1mh_pos : 0 < 1 - h n := sub_pos.mpr (hh_lt_one n)
    have h1mh_lt1 : 1 - h n < 1 := by linarith [hh_pos n]
    have h1mB_pos : 0 < 1 - B n := sub_pos.mpr (lt_trans (hB_lt_δ n) hδ1)
    have hratio_pos : 0 < (1 - B n) / (1 - h n) := div_pos h1mB_pos h1mh_pos
    have hratio_lt1 : (1 - B n) / (1 - h n) < 1 := (div_lt_one h1mh_pos).mpr (by linarith [hB_gt_h n])
    obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one hratio_pos h1mh_lt1
    let m := m0 + 1
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hpow_le : (1 - h n) ^ m ≤ (1 - B n) / (1 - h n) := by
      calc (1 - h n) ^ (m0 + 1) = (1 - h n) ^ m0 * (1 - h n) := pow_succ _ _
        _ ≤ (1 - h n) ^ m0 * 1 := mul_le_mul_of_nonneg_left (le_of_lt h1mh_lt1) (pow_nonneg (le_of_lt h1mh_pos) _)
        _ ≤ (1 - B n) / (1 - h n) := by linarith
    let q := ((1 - B n) / (1 - h n)) ^ (1 / (m : ℝ))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hratio_pos _
    have hq_lt1 : q < 1 := Real.rpow_lt_one (le_of_lt hratio_pos) hratio_lt1 (div_pos zero_lt_one hm_pos)
    have hq_ge : 1 - h n ≤ q := by
      have h1 : ((1 - h n) ^ m) ^ (1 / (m : ℝ)) ≤ q :=
        Real.rpow_le_rpow (pow_nonneg (le_of_lt h1mh_pos) _) hpow_le (le_of_lt (div_pos zero_lt_one hm_pos))
      have h2 : ((1 - h n) ^ m) ^ (1 / (m : ℝ)) = 1 - h n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1mh_pos), mul_one_div_cancel (ne_of_gt hm_pos),
            Real.rpow_one]
      linarith
    have hq_pow : q ^ m = (1 - B n) / (1 - h n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hratio_pos),
          one_div_mul_cancel (ne_of_gt hm_pos), Real.rpow_one]
    refine ⟨m, 1 - q, by linarith, by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel, hq_pow, mul_div_cancel₀ _ (ne_of_gt h1mh_pos)]
  choose m δs hδs0 hδs1 hδs_le hprod using hex_step
  let s0 : ℕ → Schedule := fun n =>
    r n ++ List.replicate (m n) (Param.zeroEps (δs n) (hδs0 n) (hδs1 n))
  have hs0_D : ∀ n, schedD (s0 n) = B n := by
    intro n
    simp only [s0, r, schedD]
    rw [schedSurv_append]
    simp only [schedSurv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.map_replicate, List.prod_replicate, p0, Param.zeroEps]
    rw [hprod n]; ring
  have hs0_E : ∀ n, schedE (s0 n) = h n := by
    intro n
    simp only [s0, r, schedE, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.map_replicate, List.sum_replicate,
      Param.zeroEps, smul_zero, p0]
  -- For each `n`, pick the minimal `k_n` such that `1 ≤ OPT δ_g (s0 n ++ (h n, 0)^{k_n})`.
  have hex_k : ∀ n, ∃ k : ℕ, 1 ≤ OPT δ_g (s0 n ++ List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n)))) ∧
      OPT δ_g (s0 n ++ List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n)))) ≤ 1 + h n := by
    intro n
    have hD0 : schedD (s0 n) ≤ δ_g := by rw [hs0_D n]; exact le_of_lt (hB_lt_δ n)
    obtain ⟨kmax, hkmax⟩ := opt_append_pure_gt_one hδ0 hδ1 (hh_pos n) hD0
    have hex_ge1 : ∃ k : ℕ, 1 ≤ OPT δ_g (s0 n ++ List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n)))) :=
      ⟨kmax, le_of_lt hkmax⟩
    let k := Nat.find hex_ge1
    have hk_ge1 : 1 ≤ OPT δ_g (s0 n ++ List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n)))) :=
      Nat.find_spec hex_ge1
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have h0 : OPT δ_g (s0 n) ≤ h n := by
        rw [← hs0_E n]; exact opt_le_schedE_of_schedD_le hδ0 hδ1 hD0
      rw [hk0, List.replicate_zero, List.append_nil] at hk_ge1
      linarith [hh_lt_one n]
    have hk_prev : OPT δ_g (s0 n ++ List.replicate (k - 1) (Param.pure (h n) (le_of_lt (hh_pos n)))) < 1 :=
      not_le.mp (Nat.find_min hex_ge1 (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne0) Nat.zero_lt_one))
    have hD_prev : schedD (s0 n ++ List.replicate (k - 1) (Param.pure (h n) (le_of_lt (hh_pos n)))) ≤ δ_g := by
      have hpure : Schedule.IsPure (List.replicate (k - 1) (Param.pure (h n) (le_of_lt (hh_pos n)))) := by
        intro p hp; simp only [List.mem_replicate] at hp; rw [hp.2]; rfl
      simp only [schedD, schedSurv_append, schedSurv_eq_one_of_pure hpure, mul_one]
      exact hD0
    have hstep_le := opt_append_pure_le hδ0 hδ1 hD_prev (le_of_lt (hh_pos n))
    have hrepl : s0 n ++ List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n))) =
        (s0 n ++ List.replicate (k - 1) (Param.pure (h n) (le_of_lt (hh_pos n)))) ++
          [Param.pure (h n) (le_of_lt (hh_pos n))] := by
      have hkr : List.replicate k (Param.pure (h n) (le_of_lt (hh_pos n))) =
          List.replicate (k - 1) (Param.pure (h n) (le_of_lt (hh_pos n))) ++
            [Param.pure (h n) (le_of_lt (hh_pos n))] := by
        set m' := k - 1
        have hkeq : k = m' + 1 := by omega
        rw [hkeq, List.replicate_succ']
      rw [hkr, ← List.append_assoc]
    rw [← hrepl] at hstep_le
    exact ⟨k, hk_ge1, by linarith⟩
  choose k hk_ge1 hk_le using hex_k
  let s : ℕ → Schedule := fun n =>
    s0 n ++ List.replicate (k n) (Param.pure (h n) (le_of_lt (hh_pos n)))
  have hs_D : ∀ n, schedD (s n) = B n := by
    intro n
    have hpure : Schedule.IsPure (List.replicate (k n) (Param.pure (h n) (le_of_lt (hh_pos n)))) := by
      intro p hp; simp only [List.mem_replicate] at hp; rw [hp.2]; rfl
    simp only [s, schedD, schedSurv_append, schedSurv_eq_one_of_pure hpure, mul_one]
    exact hs0_D n
  have hs_U_top : ∀ n, U (s n) = ⊤ := by
    intro n
    by_contra hfin
    have hpref : r n <+: s n := ⟨List.replicate (m n) (Param.zeroEps (δs n) (hδs0 n) (hδs1 n)) ++
        List.replicate (k n) (Param.pure (h n) (le_of_lt (hh_pos n))), by simp [s, s0, List.append_assoc]⟩
    have hle : schedD (s n) ≤ branchSup U (r n) := by
      apply le_csSup
      · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s', _, _, rfl⟩)
        · exact zero_le_one
        · exact le_of_lt (schedD_lt_one s')
      · exact Or.inr ⟨s n, hpref, hfin, rfl⟩
    rw [hs_D n] at hle
    linarith [hB_gt_Br n]
  let S : Set Schedule := Set.range s
  have hS_B : ∀ r' : Schedule, EndsAtFirstPosDelta r' → branchSupSet S r' < δ_g := by
    intro r' hr'
    by_cases hex : ∃ n, r' <+: s n
    · rcases hex with ⟨n, hn⟩
      have huniq : ∀ j, r' <+: s j → j = n := by
        intro j hj
        cases r' with
        | nil => rcases hr' with ⟨r₀, p, heq, _, _⟩; simp at heq
        | cons q qs =>
          rcases hn with ⟨t1, ht1⟩
          rcases hj with ⟨t2, ht2⟩
          simp only [s, s0, r, List.append_assoc, List.cons_append] at ht1 ht2
          have h1 : q = p0 n := (List.cons.inj ht1).1
          have h2 : q = p0 j := (List.cons.inj ht2).1
          have h3 : h j = h n := congrArg Param.eps (h2.symm.trans h1)
          exact hh_inj h3
      have hle : branchSupSet S r' ≤ B n := by
        apply csSup_le ⟨0, Or.inl rfl⟩
        rintro x (rfl | ⟨s', ⟨j, rfl⟩, hj, rfl⟩)
        · linarith [hB_gt_h n, hh_pos n]
        · rw [huniq j hj, hs_D n]
      exact lt_of_le_of_lt hle (hB_lt_δ n)
    · have h0 : branchSupSet S r' = 0 := by
        apply le_antisymm
        · apply csSup_le ⟨0, Or.inl rfl⟩
          rintro x (rfl | ⟨s', ⟨j, rfl⟩, hj, rfl⟩)
          · exact le_rfl
          · exact absurd ⟨j, hj⟩ hex
        · apply le_csSup
          · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s', _, _, rfl⟩)
            · exact zero_le_one
            · exact le_of_lt (schedD_lt_one s')
          · exact Or.inl rfl
      rw [h0]; exact hδ0
  have hW_valid : (if twoSided then D1ValidTwoSided δ_g (branchAdaptiveOdometer δ_g S twoSided)
      else D1ValidOneSided δ_g (branchAdaptiveOdometer δ_g S twoSided)) ∧
      (∀ t ∈ S, branchAdaptiveOdometer δ_g S twoSided t ≠ ⊤) := by
    cases twoSided
    · have hW := branch_sufficiency_one_sided hδ0 hδ1 S hS_B
      exact ⟨hW.1, hW.2.1⟩
    · have hW := branch_sufficiency_two_sided hδ0 hδ1 S hS_B
      exact ⟨hW.1, hW.2.1⟩
  have htend : Tendsto (fun n => OPT δ_g (s n)) atTop (nhds 1) := by
    have hh_zero : Tendsto h atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have := h0.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using this
      have h2 := h1.const_mul δ_g
      simpa [h, div_eq_mul_inv] using h2
    have hupper : Tendsto (fun n => 1 + h n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hh_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hk_ge1 hk_le
  refine ⟨branchAdaptiveOdometer δ_g S twoSided, s, hW_valid.1,
    fun n => ⟨hW_valid.2 (s n) ⟨n, rfl⟩, hs_U_top n⟩, ?_, hk_ge1, htend⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (δ_g / ε)
  refine ⟨N, fun n hn p hp => ?_⟩
  have hhn_lt : h n < ε := by
    simp only [h]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
    have h1 : δ_g / ε < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  simp only [s, s0, r, List.mem_append, List.mem_singleton, List.mem_replicate] at hp
  rcases hp with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact ⟨hhn_lt, hhn_lt⟩
  · exact ⟨hε, lt_of_le_of_lt (hδs_le n) hhn_lt⟩
  · exact ⟨hhn_lt, hε⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
