import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1Barriers

/-!
# Section III (Continued): Two-Sided Basic-Composition Slacks,
Theorem 2(b) Sufficiency, and Corollary 1(a) (No Pointwise-Smallest (D1) Odometer)

Completes Section III of `main.tex`:
- **Theorem 1(a) (Two-sided)**: `basic_slack_d1_two_sided_achievability` and
  `basic_slack_d1_two_sided_sharpness` for `A₂(B) = log((δ_g + B) / (δ_g - B))`.
- **Theorem 2(b)**: `branch_sufficiency_one_sided` and `branch_sufficiency_two_sided`.
- **Corollary 1(a)**: `no_pointwise_smallest_d1`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Theorem 1(a): Two-Sided `(D1)` Achievability and Sharpness -/

/-- Helper: `∑ h ∈ F.biUnion f, g h ≤ ∑ a ∈ F, ∑ h ∈ f a, g h` when `g ≥ 0`. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {F : Finset α} {f : α → Finset β} {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ F.biUnion f, g b ≤ ∑ a ∈ F, ∑ b ∈ f a, g b := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hle : ∑ b ∈ f a ∪ s.biUnion f, g b ≤ ∑ b ∈ f a, g b + ∑ b ∈ s.biUnion f, g b := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg (fun b _ => hg b)
      linarith
    linarith

/-- **Theorem 1(a) (Two-sided `(D1)` achievability):** `U(s) = E(s) + A` on `D(s) ≤ B` is
two-sided `(D1)`-valid whenever `A ≥ A₂(B) = log((δ_g + B) / (δ_g - B))`. -/
theorem basic_slack_d1_two_sided_achievability {δ_g B A : ℝ}
    (hB0 : 0 < B) (hBδ : B < δ_g) (hδ1 : δ_g < 1) (hA : slackA2 δ_g B ≤ A) :
    D1ValidTwoSided δ_g (shiftedBasicOdometer B A) := by
  have hA_pos : 0 < A := by
    have h1 : 1 < (δ_g + B) / (δ_g - B) := (one_lt_div (by linarith)).mpr (by linarith)
    exact lt_of_lt_of_le (Real.log_pos h1) hA
  intro Adv T
  let cross (h : List ℕ) : Prop :=
    privLoss Adv h > (shiftedBasicOdometer B A (sched Adv h) : EReal) ∨
    -(privLoss Adv h) > (shiftedBasicOdometer B A (sched Adv h) : EReal)
  let stop : StoppingRule := fun h =>
    decide (cross h) || decide (schedD (sched Adv h ++ [Adv.param h]) > B)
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
  let Fminus := (stoppedLeaves Adv stop T).filter (fun h =>
    -(privLoss Adv h) > (shiftedBasicOdometer B A (sched Adv h) : EReal))
  let Fboth := (stoppedLeaves Adv stop T).filter (fun h => cross h)
  set bad := (histSupp Adv T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T, cross (h.drop (T - t)))
  have hbad_sub : bad ⊆ Fboth.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)) := by
    intro h hh
    simp only [bad, Finset.mem_filter] at hh
    rcases hh with ⟨hhSupp, t, ht, hcross⟩
    rcases histSupp_covered_by_stoppedLeaves Adv stop T h hhSupp with ⟨h₀, hh₀, hhin⟩
    have hdrop := (extHist_drop Adv h₀ (T - h₀.length) h hhin).1
    have hle := stoppedLeaves_len_le Adv stop T h₀ hh₀
    have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hUfin : shiftedBasicOdometer B A (sched Adv (h.drop (T - t))) ≠ ⊤ := by
      intro htop
      rcases hcross with hc | hc <;> rw [htop, EReal.coe_ennreal_top] at hc <;>
        exact not_lt.mpr le_top hc
    have hDt_le : schedD (sched Adv (h.drop (T - t))) ≤ B := by
      simp only [shiftedBasicOdometer, ne_eq, ite_eq_right_iff, ENNReal.ofReal_ne_top,
        imp_false, not_not] at hUfin
      exact hUfin
    have hh₀_in : h₀ ∈ Fboth := by
      simp only [Fboth, Finset.mem_filter]
      refine ⟨hh₀, ?_⟩
      by_cases hcr0 : cross h₀
      · exact hcr0
      · exfalso
        have hlen_h : h.length = T := mem_histSupp_length hhSupp
        rcases lt_trichotomy t h₀.length with hlt | heq | hgt
        · have hstrict_false : ∀ m, ∀ x ∈ stoppedLeaves Adv stop m, ∀ k, 0 < k → k ≤ x.length →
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
        · rw [heq, hdrop] at hcross; exact hcr0 hcross
        · have hs0 : stop h₀ = true := by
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
  have hP_bad : ∑ h ∈ bad, transP Adv h ≤ ∑ h ∈ Fplus, transP Adv h + ∑ h ∈ Fminus, transP Adv h := by
    have hFboth_sub : Fboth ⊆ Fplus ∪ Fminus := by
      intro h hh
      simp only [Fboth, Fplus, Fminus, cross, Finset.mem_filter, Finset.mem_union] at hh ⊢
      rcases hh.2 with h1 | h2
      · exact Or.inl ⟨hh.1, h1⟩
      · exact Or.inr ⟨hh.1, h2⟩
    calc ∑ h ∈ bad, transP Adv h
        ≤ ∑ h ∈ Fboth.biUnion (fun h₀ => extHist Adv h₀ (T - h₀.length)), transP Adv h :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun h _ _ => transP_nonneg Adv h)
      _ ≤ ∑ h₀ ∈ Fboth, ∑ h ∈ extHist Adv h₀ (T - h₀.length), transP Adv h :=
          sum_biUnion_le_of_nonneg (fun h => transP_nonneg Adv h)
      _ = ∑ h₀ ∈ Fboth, transP Adv h₀ := by
          apply Finset.sum_congr rfl; intro h₀ _; exact sum_extHist_transP Adv h₀ _
      _ ≤ ∑ h ∈ Fplus ∪ Fminus, transP Adv h :=
          Finset.sum_le_sum_of_subset_of_nonneg hFboth_sub (fun h _ _ => transP_nonneg Adv h)
      _ ≤ ∑ h ∈ Fplus, transP Adv h + ∑ h ∈ Fminus, transP Adv h := by
          rw [← Finset.sum_union_inter]
          linarith [Finset.sum_nonneg (s := Fplus ∩ Fminus) (fun h _ => transP_nonneg Adv h)]
  -- Bound `∑ Fplus ≤ B / (1 - e^{-A})` using `submeasure_stopped_hs` on `Adv`
  have h1m_pos : 0 < 1 - Real.exp (-A) := by
    have : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hFplus_le : (1 - Real.exp (-A)) * ∑ h ∈ Fplus, transP Adv h ≤ B := by
    have hhs := submeasure_stopped_hs (lt_trans hBδ hδ1) (hcap T) (Finset.filter_subset _ _ : Fplus ⊆ _)
    have hQ_le : ∑ h ∈ Fplus, Real.exp (schedE (sched Adv h)) * transQ Adv h ≤
        Real.exp (-A) * ∑ h ∈ Fplus, transP Adv h := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h hh
      have hcr := (Finset.mem_filter.mp hh).2
      have hD : schedD (sched Adv h) ≤ B := hcap T h (Finset.mem_filter.mp hh).1
      by_cases hp : transP Adv h = 0
      · exfalso; unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
        split_ifs at hcr
        · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
        · exact not_lt.mpr bot_le hcr
      · have hppos : 0 < transP Adv h := lt_of_le_of_ne (transP_nonneg Adv h) (Ne.symm hp)
        rw [privLoss_gt_iff hppos] at hcr
        have hUeq : (shiftedBasicOdometer B A (sched Adv h)).toReal = schedE (sched Adv h) + A := by
          simp only [shiftedBasicOdometer, hD, ↓reduceIte]
          exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched Adv h)])
        rw [hUeq, Real.exp_add] at hcr
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hcr.2) (Real.exp_nonneg (-A))
        have hcancel : Real.exp (-A) * (Real.exp (schedE (sched Adv h)) * Real.exp A * transQ Adv h) =
            Real.exp (schedE (sched Adv h)) * transQ Adv h := by
          calc Real.exp (-A) * (Real.exp (schedE (sched Adv h)) * Real.exp A * transQ Adv h)
              = (Real.exp (-A) * Real.exp A) * (Real.exp (schedE (sched Adv h)) * transQ Adv h) := by ring
            _ = Real.exp (schedE (sched Adv h)) * transQ Adv h := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
    linarith
  -- Bound `∑ Fminus ≤ B / (e^A - 1)` using `submeasure_stopped_hs` on `Adv.swap`!
  have heAm1_pos : 0 < Real.exp A - 1 := by
    have : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA_pos; linarith
  have hFminus_le : (Real.exp A - 1) * ∑ h ∈ Fminus, transP Adv h ≤ B := by
    have hcap_swap : ∀ h ∈ stoppedLeaves Adv.swap stop T, schedD (sched Adv.swap h) ≤ B := by
      intro h hh; rw [stoppedLeaves_swap] at hh; rw [sched_swap]; exact hcap T h hh
    have hsub_swap : Fminus ⊆ stoppedLeaves Adv.swap stop T := by
      rw [stoppedLeaves_swap]; exact Finset.filter_subset _ _
    have hhs := submeasure_stopped_hs (lt_trans hBδ hδ1) hcap_swap hsub_swap
    simp only [transP_swap, transQ_swap, sched_swap] at hhs
    -- On `Fminus`, `transQ Adv h - e^{E} transP Adv h ≥ (e^A - 1) transP Adv h`!
    have hpt : ∀ h ∈ Fminus,
        (Real.exp A - 1) * transP Adv h ≤
          transQ Adv h - Real.exp (schedE (sched Adv h)) * transP Adv h := by
      intro h hh
      have hcr := (Finset.mem_filter.mp hh).2
      have hD : schedD (sched Adv h) ≤ B := hcap T h (Finset.mem_filter.mp hh).1
      by_cases hp : transP Adv h = 0
      · simp [hp, transQ_nonneg Adv h]
      · have hppos : 0 < transP Adv h := lt_of_le_of_ne (transP_nonneg Adv h) (Ne.symm hp)
        -- `-(privLoss Adv h) > U` means `privLoss Adv.swap h > U`, so `transQ Adv h > e^{E + A} transP Adv h`!
        have hcr' : privLoss Adv.swap h > (shiftedBasicOdometer B A (sched Adv h) : EReal) := by
          rw [privLoss_swap]; exact hcr
        by_cases hq : transQ Adv h = 0
        · exfalso; unfold privLoss at hcr'; simp only [transP_swap, hq, ↓reduceIte] at hcr'
          split_ifs at hcr'
          · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr'
          · exact not_lt.mpr bot_le hcr'
        · have hqpos : 0 < transP Adv.swap h := by
            rw [transP_swap]; exact lt_of_le_of_ne (transQ_nonneg Adv h) (Ne.symm hq)
          rw [privLoss_gt_iff hqpos, transP_swap, transQ_swap] at hcr'
          have hUeq : (shiftedBasicOdometer B A (sched Adv h)).toReal = schedE (sched Adv h) + A := by
            simp only [shiftedBasicOdometer, hD, ↓reduceIte]
            exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched Adv h)])
          rw [hUeq, Real.exp_add] at hcr'
          have heE : 1 ≤ Real.exp (schedE (sched Adv h)) := Real.one_le_exp (schedE_nonneg _)
          have h1 : Real.exp (schedE (sched Adv h)) * (Real.exp A - 1) * transP Adv h ≥
              (Real.exp A - 1) * transP Adv h := by
            have hnn : 0 ≤ (Real.exp A - 1) * transP Adv h := mul_nonneg (le_of_lt heAm1_pos) (le_of_lt hppos)
            nlinarith
          linarith
    have hsum_le : (Real.exp A - 1) * ∑ h ∈ Fminus, transP Adv h ≤
        ∑ h ∈ Fminus, transQ Adv h - ∑ h ∈ Fminus, Real.exp (schedE (sched Adv h)) * transP Adv h := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hpt
    linarith
  -- Combine: `B / (1 - e^{-A}) + B / (e^A - 1) = B * (1 + e^{-A}) / (1 - e^{-A}) ≤ δ_g`!
  have hsum_comb : B / (1 - Real.exp (-A)) + B / (Real.exp A - 1) ≤ δ_g := by
    have hrel : 1 / (Real.exp A - 1) = Real.exp (-A) / (1 - Real.exp (-A)) := by
      have heA : Real.exp A ≠ 0 := ne_of_gt (Real.exp_pos A)
      rw [Real.exp_neg]
      field_simp [ne_of_gt heAm1_pos, ne_of_gt h1m_pos, heA]
    have hcomb : B / (1 - Real.exp (-A)) + B / (Real.exp A - 1) =
        B * (1 + Real.exp (-A)) / (1 - Real.exp (-A)) := by
      have : B / (Real.exp A - 1) = B * (1 / (Real.exp A - 1)) := by ring
      rw [this, hrel]; ring
    rw [hcomb, div_le_iff₀ h1m_pos]
    have hA2 : Real.exp (-A) ≤ (δ_g - B) / (δ_g + B) := by
      calc Real.exp (-A) ≤ Real.exp (-(slackA2 δ_g B)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((δ_g + B) / (δ_g - B))⁻¹ := by
            rw [Real.exp_neg, slackA2, Real.exp_log (div_pos (by linarith) (by linarith))]
        _ = (δ_g - B) / (δ_g + B) := inv_div _ _
    have hden_pos : 0 < δ_g + B := by linarith
    have hid : (δ_g + B) * ((δ_g - B) / (δ_g + B)) = δ_g - B :=
      mul_div_cancel₀ (δ_g - B) (ne_of_gt hden_pos)
    nlinarith
  have h1 : ∑ h ∈ Fplus, transP Adv h ≤ B / (1 - Real.exp (-A)) :=
    (le_div_iff₀' h1m_pos).mpr hFplus_le
  have h2 : ∑ h ∈ Fminus, transP Adv h ≤ B / (Real.exp A - 1) :=
    (le_div_iff₀' heAm1_pos).mpr hFminus_le
  linarith

/-- **Theorem 1(a) (Two-sided `(D1)` sharpness):** for any valid two-sided `(D1)` odometer `U`,
`U([(0, B)]) ≥ A₂(B) = log((δ_g + B) / (δ_g - B))`. -/
theorem basic_slack_d1_two_sided_sharpness {δ_g B : ℝ} (hB0 : 0 < B) (hBδ : B < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidTwoSided δ_g U) :
    ENNReal.ofReal (slackA2 δ_g B) ≤ U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] := by
  by_cases htop : U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push Not at hlt
    set u := (U [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)]).toReal
    have hlow_lt : max u (Real.log ((1 + B) / (1 - B))) < slackA2 δ_g B := by
      refine max_lt hlt ?_
      unfold slackA2
      apply Real.log_lt_log (div_pos (by linarith) (by linarith))
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    let b := (max u (Real.log ((1 + B) / (1 - B))) + slackA2 δ_g B) / 2
    have hb_def : b = (max u (Real.log ((1 + B) / (1 - B))) + slackA2 δ_g B) / 2 := rfl
    have hb_gt_u : u < b := by
      have := le_max_left u (Real.log ((1 + B) / (1 - B))); linarith
    have hb_gt_log : Real.log ((1 + B) / (1 - B)) < b := by
      have := le_max_right u (Real.log ((1 + B) / (1 - B))); linarith
    have hb_lt_A2 : b < slackA2 δ_g B := by linarith
    have hb_pos : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb_gt_u
    let z := Real.exp (-b)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_lt_one : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mz_pos : 0 < 1 - z := by linarith
    let p := B / (1 - z)
    have hp_mul : (1 - z) * p = B := by
      simp only [p]; rw [mul_comm]; exact div_mul_cancel₀ B (ne_of_gt h1mz_pos)
    have hp_pos : 0 < p := div_pos hB0 h1mz_pos
    -- `p * (1 + z) > δ_g` since `b < A₂(B)`
    have hp1z_gt_δ : δ_g < p * (1 + z) := by
      have hz_gt : (δ_g - B) / (δ_g + B) < z := by
        calc (δ_g - B) / (δ_g + B) = Real.exp (-(slackA2 δ_g B)) := by
              rw [Real.exp_neg, slackA2, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
          _ < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
      have hden_pos : 0 < δ_g + B := by linarith
      have h1 : δ_g - B < z * (δ_g + B) := (div_lt_iff₀ hden_pos).mp hz_gt
      have h2 : δ_g * (1 - z) < B * (1 + z) := by nlinarith
      have h3 : p * (1 + z) * (1 - z) = B * (1 + z) := by
        calc p * (1 + z) * (1 - z) = (1 - z) * p * (1 + z) := by ring
          _ = B * (1 + z) := by rw [hp_mul]
      nlinarith
    -- `p * (1 + z) < 1` since `b > log((1 + B) / (1 - B))`
    have hp1z_lt_one : p * (1 + z) < 1 := by
      have hz_lt : z < (1 - B) / (1 + B) := by
        calc z = Real.exp (-b) := rfl
          _ < Real.exp (-Real.log ((1 + B) / (1 - B))) := Real.exp_lt_exp.mpr (by linarith)
          _ = (1 - B) / (1 + B) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
      have h1 : z * (1 + B) < 1 - B := (lt_div_iff₀ (by linarith)).mp hz_lt
      have h2 : B * (1 + z) < 1 - z := by nlinarith
      have h3 : p * (1 + z) * (1 - z) = B * (1 + z) := by
        calc p * (1 + z) * (1 - z) = (1 - z) * p * (1 + z) := by ring
          _ = B * (1 + z) := by rw [hp_mul]
      nlinarith
    -- Symmetric 3-point `(0, B)`-DP pair: `P = (p, zp, 1 - p - zp)`, `Q = (zp, p, 1 - p - zp)`
    let dP : FinDist := FinDist.threePoint p (z * p) (1 - p - z * p)
      (le_of_lt hp_pos) (mul_nonneg (le_of_lt hz_pos) (le_of_lt hp_pos)) (by linarith) (by ring)
    let dQ : FinDist := FinDist.threePoint (z * p) p (1 - p - z * p)
      (mul_nonneg (le_of_lt hz_pos) (le_of_lt hp_pos)) (le_of_lt hp_pos) (by linarith) (by ring)
    have hdp : IsDP 0 B dP dQ := by
      have hzp : p - z * p = B := by linarith
      have hzp2 : z * p - p = -B := by linarith
      have hU : dP.supp ∪ dQ.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      have hU' : dQ.supp ∪ dP.supp = {0, 1, 2} := by simp [dP, dQ, FinDist.threePoint]
      constructor
      · unfold hockeyStick; rw [hU]
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [dP, dQ, FinDist.threePoint, Real.exp_zero, one_mul, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          sub_self, max_self, add_zero]
        rw [hzp, hzp2, max_eq_left (le_of_lt hB0), max_eq_right (by linarith)]; linarith
      · unfold hockeyStick; rw [hU']
        have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
        rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [dP, dQ, FinDist.threePoint, Real.exp_zero, one_mul, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          sub_self, max_self, add_zero]
        rw [hzp, hzp2, max_eq_left (le_of_lt hB0), max_eq_right (by linarith)]; linarith
    let Adv : AdaptiveAdversary :=
      { param := fun _ => Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)
        p := fun _ => dP, q := fun _ => dQ, isDP := fun _ => hdp }
    have h1 := hD1 Adv 1
    let bad := (histSupp Adv 1).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 1,
        privLoss Adv (h.drop (1 - t)) > (U (sched Adv (h.drop (1 - t))) : EReal) ∨
        -(privLoss Adv (h.drop (1 - t))) > (U (sched Adv (h.drop (1 - t))) : EReal))
    have hexp_lt : Real.exp u * z < 1 := by
      rw [show z = Real.exp (-b) from rfl, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
    have hbad0 : [0] ∈ bad := by
      simp only [bad, Finset.mem_filter]
      refine ⟨by simp [histSupp, Adv, dP, FinDist.threePoint], 1, by simp, Or.inl ?_⟩
      simp only [Nat.sub_self, List.drop_zero]
      have hP0 : transP Adv [0] = p := by simp [transP, Adv, dP, FinDist.threePoint]
      have hQ0 : transQ Adv [0] = z * p := by simp [transQ, Adv, dQ, FinDist.threePoint]
      rw [privLoss_gt_iff (by rw [hP0]; exact hp_pos)]
      have hsched : sched Adv [0] = [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] := by
        simp [sched, Adv]
      rw [hsched]; refine ⟨htop, ?_⟩; rw [hP0, hQ0]; nlinarith
    have hbad1 : [1] ∈ bad := by
      simp only [bad, Finset.mem_filter]
      refine ⟨by simp [histSupp, Adv, dP, FinDist.threePoint], 1, by simp, Or.inr ?_⟩
      simp only [Nat.sub_self, List.drop_zero, ← privLoss_swap]
      have hP1 : transP Adv.swap [1] = p := by
        rw [transP_swap]; simp [transQ, Adv, dQ, FinDist.threePoint]
      have hQ1 : transQ Adv.swap [1] = z * p := by
        rw [transQ_swap]; simp [transP, Adv, dP, FinDist.threePoint]
      rw [privLoss_gt_iff (by rw [hP1]; exact hp_pos)]
      have hsched : sched Adv [1] = [Param.zeroEps B (le_of_lt hB0) (lt_trans hBδ hδ1)] := by
        simp [sched, Adv]
      rw [hsched]; refine ⟨htop, ?_⟩; rw [hP1, hQ1]; nlinarith
    have hsub : ({[0], [1]} : Finset (List ℕ)) ⊆ bad := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => transP_nonneg Adv h)
    rw [Finset.sum_pair (by decide)] at hsum_le
    have hP0 : transP Adv [0] = p := by simp [transP, Adv, dP, FinDist.threePoint]
    have hP1 : transP Adv [1] = z * p := by simp [transP, Adv, dP, FinDist.threePoint]
    linarith

/-! ## Theorem 2(b): Sufficiency of `B_r(S) < δ_g` -/

/-- Extract the unique prefix of `s` ending at its first positive-`δ` entry, if any. -/
noncomputable def firstPosDeltaPrefix : Schedule → Option Schedule
  | [] => none
  | p :: ps =>
    if 0 < p.delta then some [p]
    else (firstPosDeltaPrefix ps).map (p :: ·)

lemma firstPosDeltaPrefix_eq_none_iff (s : Schedule) :
    firstPosDeltaPrefix s = none ↔ s.IsPure := by
  induction s with
  | nil => simp [firstPosDeltaPrefix, Schedule.IsPure]
  | cons p ps ih =>
    simp only [firstPosDeltaPrefix]
    split_ifs with h
    · simp only [reduceCtorEq, false_iff]
      intro hpure; have := hpure p (by simp); linarith
    · simp only [Option.map_eq_none_iff, ih, Schedule.IsPure, List.mem_cons, forall_eq_or_imp]
      have h0 : p.delta = 0 := le_antisymm (not_lt.mp h) p.delta_nonneg
      simp [h0]

lemma firstPosDeltaPrefix_append_of_pure {r₀ s : Schedule} (hr₀ : r₀.IsPure) :
    firstPosDeltaPrefix (r₀ ++ s) = (firstPosDeltaPrefix s).map (r₀ ++ ·) := by
  induction r₀ with
  | nil => simp
  | cons p ps ih =>
    have hp0 : p.delta = 0 := hr₀ p (by simp)
    have hps : Schedule.IsPure ps := fun q hq => hr₀ q (by simp [hq])
    simp only [List.cons_append, firstPosDeltaPrefix, hp0, lt_self_iff_false, ↓reduceIte,
      ih hps, Option.map_map]
    congr 1

lemma firstPosDeltaPrefix_of_endsAt {r₀ s : Schedule} {p : Param}
    (hr₀ : r₀.IsPure) (hp : 0 < p.delta) :
    firstPosDeltaPrefix (r₀ ++ p :: s) = some (r₀ ++ [p]) := by
  rw [firstPosDeltaPrefix_append_of_pure hr₀]
  simp [firstPosDeltaPrefix, hp]

/-- The branch-adaptive odometer of Theorem 2(b):
- `E(s)` on pure prefixes (`firstPosDeltaPrefix s = none`),
- `E(s) + A_j(B_r(S))` on `s ∈ S` with first-positive-`δ` prefix `r` (where `j = 1` if `twoSided = false`, `j = 2` if `twoSided = true`),
- `∞` otherwise. -/
noncomputable def branchAdaptiveOdometer (δ_g : ℝ) (S : Set Schedule) (twoSided : Bool) : Odometer :=
  fun s =>
    match firstPosDeltaPrefix s with
    | none => ENNReal.ofReal (schedE s)
    | some r =>
      if s ∈ S then
        let B := branchSupSet S r
        ENNReal.ofReal (schedE s + if twoSided then slackA2 δ_g B else slackA1 δ_g B)
      else ⊤

/-- Pure-DP prefix privacy loss is bounded deterministically by `E(s)`. -/
lemma pure_prefix_privLoss_le (Adv : AdaptiveAdversary) (h : List ℕ)
    (hpure : (sched Adv h).IsPure) :
    transP Adv h ≤ Real.exp (schedE (sched Adv h)) * transQ Adv h ∧
    transQ Adv h ≤ Real.exp (schedE (sched Adv h)) * transP Adv h := by
  induction h with
  | nil => simp [transP, transQ, sched, schedE]
  | cons y h ih =>
    have hpure_h : (sched Adv h).IsPure := fun q hq => hpure q (by simp [sched, hq])
    have hd0 : (Adv.param h).delta = 0 := hpure (Adv.param h) (by simp [sched])
    have hdp0 : IsDP (Adv.param h).eps 0 (Adv.p h) (Adv.q h) := hd0 ▸ Adv.isDP h
    have hpt := (isDP_zero_iff _ _ _).mp hdp0 y
    have ih' := ih hpure_h
    simp only [transP, transQ, sched, schedE_append, Real.exp_add]
    have hE1 : schedE [Adv.param h] = (Adv.param h).eps := by simp [schedE]
    rw [hE1]
    constructor
    · calc transP Adv h * (Adv.p h).pmf y
          ≤ (Real.exp (schedE (sched Adv h)) * transQ Adv h) * (Real.exp (Adv.param h).eps * (Adv.q h).pmf y) :=
            mul_le_mul ih'.1 hpt.1 ((Adv.p h).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg Adv h))
        _ = Real.exp (schedE (sched Adv h)) * Real.exp (Adv.param h).eps * (transQ Adv h * (Adv.q h).pmf y) := by ring
    · calc transQ Adv h * (Adv.q h).pmf y
          ≤ (Real.exp (schedE (sched Adv h)) * transP Adv h) * (Real.exp (Adv.param h).eps * (Adv.p h).pmf y) :=
            mul_le_mul ih'.2 hpt.2 ((Adv.q h).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transP_nonneg Adv h))
        _ = Real.exp (schedE (sched Adv h)) * Real.exp (Adv.param h).eps * (transP Adv h * (Adv.p h).pmf y) := by ring

/-- **Theorem 2(b) (One-sided sufficiency):** Every schedule set `S` with `B_r(S) < δ_g`
for every first-positive-`δ` prefix `r` admits a valid one-sided `(D1)` odometer finite
on `S` with `U(t) ≤ E(t) + A₁(B_r(S))` for all `t ∈ S`, `t ⪰ r`. -/
theorem branch_sufficiency_one_sided {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (S : Set Schedule)
    (hB : ∀ r : Schedule, EndsAtFirstPosDelta r → branchSupSet S r < δ_g) :
    let U := branchAdaptiveOdometer δ_g S false
    D1ValidOneSided δ_g U ∧
      (∀ t ∈ S, U t ≠ ⊤) ∧
      (∀ r : Schedule, EndsAtFirstPosDelta r → ∀ t ∈ S, r <+: t →
        (U t).toReal ≤ schedE t + slackA1 δ_g (branchSupSet S r)) := by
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
      (U t).toReal ≤ schedE t + slackA1 δ_g (branchSupSet S r) := by
    rintro r ⟨r₀, p, rfl, hr₀, hp⟩ t ht ⟨rest, rfl⟩
    have hfp : firstPosDeltaPrefix ((r₀ ++ [p]) ++ rest) = some (r₀ ++ [p]) := by
      rw [List.append_assoc, List.singleton_append]
      exact firstPosDeltaPrefix_of_endsAt hr₀ hp
    simp only [U, branchAdaptiveOdometer, hfp, ht, ↓reduceIte, Bool.false_eq_true]
    have hBr_lt : branchSupSet S (r₀ ++ [p]) < δ_g := hB _ ⟨r₀, p, rfl, hr₀, hp⟩
    have hA1_nn : 0 ≤ slackA1 δ_g (branchSupSet S (r₀ ++ [p])) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [hB_nn (r₀ ++ [p])]))
    rw [ENNReal.toReal_ofReal (by linarith [schedE_nonneg ((r₀ ++ [p]) ++ rest)])]
  refine ⟨?_, hU_fin, hU_ub⟩
  -- Prove `D1ValidOneSided δ_g U` by conditioning on `stop0 h := decide (0 < (Adv.param h).delta)`!
  intro Adv T
  let stop0 : StoppingRule := fun h => decide (0 < (Adv.param h).delta)
  -- Every leaf `h₀ ∈ stoppedLeaves Adv stop0 T` has pure schedule `(sched Adv h₀).IsPure`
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
  -- For each leaf `h₀ ∈ stoppedLeaves Adv stop0 T`, bound the bad extensions in `extHist Adv h₀ (T - h₀.length)` by `δ_g * transP Adv h₀`!
  set bad := (histSupp Adv T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal))
  have hbad_cover : bad ⊆ (stoppedLeaves Adv stop0 T).biUnion (fun h₀ =>
      (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal))) := by
    intro h hh
    simp only [bad, Finset.mem_filter] at hh
    rcases histSupp_covered_by_stoppedLeaves Adv stop0 T h hh.1 with ⟨h₀, hh₀, hhin⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨h₀, hh₀, hhin, hh.2⟩
  have hcond_bound : ∀ h₀ ∈ stoppedLeaves Adv stop0 T,
      ∑ h ∈ (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal)),
        transP Adv h ≤ δ_g * transP Adv h₀ := by
    intro h₀ hh₀
    have hpure0 : (sched Adv h₀).IsPure := hleaf_pure T h₀ hh₀
    have hle0 : h₀.length ≤ T := stoppedLeaves_len_le Adv stop0 T h₀ hh₀
    by_cases hlen_eq : h₀.length = T
    · -- `extHist` is `{h₀}`, and `h₀` is pure so no prefix of `h₀` can cross `E`!
      have hsub0 : T - h₀.length = 0 := by omega
      rw [hsub0]
      have hempty : ({h₀} : Finset (List ℕ)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal)) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hh_eq ⟨t, ht, hcr⟩
        rw [hh_eq] at hcr
        have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
        -- `h₀.drop (T - t)` is a prefix of `h₀`, hence pure!
        have hpure_pref : (sched Adv (h₀.drop (T - t))).IsPure := by
          have h1 : h₀ = h₀.take (T - t) ++ h₀.drop (T - t) := (List.take_append_drop _ _).symm
          intro q hq; apply hpure0 q
          rw [h1, sched_append]; exact List.mem_append_left _ hq
        have hfp : firstPosDeltaPrefix (sched Adv (h₀.drop (T - t))) = none :=
          (firstPosDeltaPrefix_eq_none_iff _).mpr hpure_pref
        have hUeq : U (sched Adv (h₀.drop (T - t))) = ENNReal.ofReal (schedE (sched Adv (h₀.drop (T - t)))) := by
          simp [U, branchAdaptiveOdometer, hfp]
        rw [hUeq] at hcr
        by_cases hp : transP Adv (h₀.drop (T - t)) = 0
        · unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
          split_ifs at hcr
          · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
          · exact not_lt.mpr bot_le hcr
        · have hppos : 0 < transP Adv (h₀.drop (T - t)) :=
            lt_of_le_of_ne (transP_nonneg Adv _) (Ne.symm hp)
          rw [privLoss_gt_iff hppos, ENNReal.toReal_ofReal (schedE_nonneg _)] at hcr
          linarith [(pure_prefix_privLoss_le Adv _ hpure_pref).1]
      simp only [extHist, hempty, Finset.sum_empty]
      exact mul_nonneg (le_of_lt hδ0) (transP_nonneg Adv h₀)
    · -- `h₀.length < T`, so `stop0 h₀ = true`, i.e., `0 < (Adv.param h₀).delta`!
      have hstop0 : stop0 h₀ = true := by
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
      · -- If `B = 0`, no extension `s ⪰ r` lies in `S` (since `0 < d ≤ schedD s`), so `U = ⊤` on every strict extension of `h₀`!
        have hempty : (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal)) = ∅ := by
          ext h
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro hhin ⟨t, ht, hcr⟩
          have hd := extHist_drop Adv h₀ (T - h₀.length) h hhin
          have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
          by_cases ht_h0 : t ≤ h₀.length
          · -- Pure prefix of `h₀`: cannot cross `E`!
            have harith : T - h₀.length + (h₀.length - t) = T - t := by omega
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
            rw [hUeq] at hcr
            by_cases hp : transP Adv (h.drop (T - t)) = 0
            · unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
              split_ifs at hcr
              · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
              · exact not_lt.mpr bot_le hcr
            · have hppos : 0 < transP Adv (h.drop (T - t)) :=
                lt_of_le_of_ne (transP_nonneg Adv _) (Ne.symm hp)
              rw [privLoss_gt_iff hppos, ENNReal.toReal_ofReal (schedE_nonneg _)] at hcr
              linarith [(pure_prefix_privLoss_le Adv _ hpure_pref).1]
          · -- `h₀.length < t`, so `sched Adv (h.drop (T - t))` extends `r`!
            have hstep : ∃ y hrest, h.drop (T - t) = hrest ++ (y :: h₀) := by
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
            rw [hUtop, EReal.coe_ennreal_top] at hcr
            exact not_lt.mpr le_top hcr
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (le_of_lt hδ0) (transP_nonneg Adv h₀)
      · -- `0 < B < δ_g`: reduce to `basic_slack_d1_one_sided_achievability` on `shiftAdv Adv h₀`!
        have hB_pos : 0 < B := lt_of_le_of_ne (hB_nn r) (Ne.symm hB0)
        let K := T - h₀.length
        have hshift := basic_slack_d1_one_sided_achievability hB_pos hB_lt hδ1 le_rfl (shiftAdv Adv h₀) K
        -- Map each bad `h ∈ extHist Adv h₀ K` to `h₁ := h.take K ∈ histSupp (shiftAdv Adv h₀) K`!
        -- Actually, `h ↦ h ++ h₀` maps `histSupp (shiftAdv Adv h₀) K` bijectively onto `extHist Adv h₀ K`!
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
        -- Filter on image is image of filter!
        let badShift := (histSupp (shiftAdv Adv h₀) K).filter (fun h₁ =>
          ∃ t' ∈ Finset.Icc 1 K,
            privLoss (shiftAdv Adv h₀) (h₁.drop (K - t')) >
              (shiftedBasicOdometer B (slackA1 δ_g B) (sched (shiftAdv Adv h₀) (h₁.drop (K - t'))) : EReal))
        let badExt := ((histSupp (shiftAdv Adv h₀) K).image (fun h₁ => h₁ ++ h₀)).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal))
        have hsub_img : badExt ⊆ badShift.image (fun h₁ => h₁ ++ h₀) := by
          intro h hh
          simp only [badExt, Finset.mem_filter, Finset.mem_image] at hh
          rcases hh with ⟨⟨h₁, hh₁Supp, rfl⟩, t, ht, hcr⟩
          have hlen1 : h₁.length = K := mem_histSupp_length hh₁Supp
          have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
          -- `t` must be `> h₀.length` (otherwise pure prefix of `h₀` cannot cross `E`!)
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
            rw [hUeq] at hcr
            by_cases hp : transP Adv ((h₁ ++ h₀).drop (T - t)) = 0
            · unfold privLoss at hcr; simp only [hp, ↓reduceIte] at hcr
              split_ifs at hcr
              · exact not_lt.mpr (EReal.coe_ennreal_nonneg _) hcr
              · exact not_lt.mpr bot_le hcr
            · have hppos : 0 < transP Adv ((h₁ ++ h₀).drop (T - t)) :=
                lt_of_le_of_ne (transP_nonneg Adv _) (Ne.symm hp)
              rw [privLoss_gt_iff hppos, ENNReal.toReal_ofReal (schedE_nonneg _)] at hcr
              linarith [(pure_prefix_privLoss_le Adv _ hpure_pref).1]
          -- Set `t' := t - h₀.length ∈ [1, K]`: show `h₁ ∈ badShift`!
          simp only [Finset.mem_image]
          refine ⟨h₁, ?_, rfl⟩
          simp only [badShift, Finset.mem_filter]
          refine ⟨hh₁Supp, t - h₀.length, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          have hdrop_split : (h₁ ++ h₀).drop (T - t) = h₁.drop (K - (t - h₀.length)) ++ h₀ := by
            have harith : T - t = K - (t - h₀.length) := by omega
            rw [harith, List.drop_append_of_le_length (by omega)]
          rw [hdrop_split] at hcr
          set h₁' := h₁.drop (K - (t - h₀.length))
          have hh₁'_ne : h₁' ≠ [] := by
            intro hnil
            have : h₁'.length = t - h₀.length := by simp [h₁', hlen1]; omega
            rw [hnil] at this; simp at this; omega
          -- `sched Adv (h₁' ++ h₀)` has first-positive-`δ` prefix `r`!
          have hsched_r : ∃ rest, sched Adv (h₁' ++ h₀) = r ++ rest := by
            -- Since `h₁' ≠ []`, `h₁' = h₁''.init ++ [y]`
            have hne : h₁' ≠ [] := hh₁'_ne
            have hlast : h₁' = h₁'.dropLast ++ [h₁'.getLast hne] := (List.dropLast_append_getLast hne).symm
            rw [hlast, List.append_assoc, List.singleton_append, sched_append]
            exact ⟨sched (shiftAdv Adv (h₁'.getLast hne :: h₀)) h₁'.dropLast, rfl⟩
          rcases hsched_r with ⟨rest, hsched_eq⟩
          have hfp : firstPosDeltaPrefix (sched Adv (h₁' ++ h₀)) = some r := by
            rw [hsched_eq, show r = sched Adv h₀ ++ [Adv.param h₀] from rfl,
                List.append_assoc, List.singleton_append]
            exact firstPosDeltaPrefix_of_endsAt hpure0 hd_pos
          -- Since `hcr` holds, `U ≠ ⊤`, so `sched Adv (h₁' ++ h₀) ∈ S`, hence `schedD ≤ B`!
          have hmemS : sched Adv (h₁' ++ h₀) ∈ S := by
            by_contra hnotS
            have htop : U (sched Adv (h₁' ++ h₀)) = ⊤ := by
              simp [U, branchAdaptiveOdometer, hfp, hnotS]
            rw [htop, EReal.coe_ennreal_top] at hcr
            exact not_lt.mpr le_top hcr
          have hD_le_B : schedD (sched (shiftAdv Adv h₀) h₁') ≤ B := by
            have hD_eq : schedD (sched (shiftAdv Adv h₀) h₁') = schedD (sched Adv (h₁' ++ h₀)) := by
              rw [sched_append]; unfold schedD; rw [schedSurv_append, schedSurv_eq_one_of_pure hpure0, one_mul]
            rw [hD_eq]
            apply le_csSup
            · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s, _, _, rfl⟩)
              · exact zero_le_one
              · exact le_of_lt (schedD_lt_one s)
            · exact Or.inr ⟨_, hmemS, ⟨rest, hsched_eq.symm⟩, rfl⟩
          -- Now compare `privLoss (shiftAdv Adv h₀) h₁'` with `shiftedBasicOdometer B (slackA1 δ_g B)`!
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
            have hU_val : (U (sched Adv (h₁' ++ h₀))).toReal =
                schedE (sched Adv h₀) + schedE (sched (shiftAdv Adv h₀) h₁') + slackA1 δ_g B := by
              simp only [U, branchAdaptiveOdometer, hfp, hmemS, ↓reduceIte, Bool.false_eq_true]
              rw [sched_append, schedE_append]
              have hA1_nn : 0 ≤ slackA1 δ_g B :=
                Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
              exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched Adv h₀), schedE_nonneg (sched (shiftAdv Adv h₀) h₁')])
            have hUshift_val : (shiftedBasicOdometer B (slackA1 δ_g B) (sched (shiftAdv Adv h₀) h₁')).toReal =
                schedE (sched (shiftAdv Adv h₀) h₁') + slackA1 δ_g B := by
              simp only [shiftedBasicOdometer, hD_le_B, ↓reduceIte]
              have hA1_nn : 0 ≤ slackA1 δ_g B :=
                Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
              exact ENNReal.toReal_ofReal (by linarith [schedE_nonneg (sched (shiftAdv Adv h₀) h₁')])
            refine ⟨by simp [shiftedBasicOdometer, hD_le_B], ?_⟩
            rw [hU_val, transP_append, transQ_append] at hcr
            rw [hUshift_val]
            have hpure_le := (pure_prefix_privLoss_le Adv h₀ hpure0).1
            have hexp_eq : Real.exp (schedE (sched Adv h₀) + schedE (sched (shiftAdv Adv h₀) h₁') + slackA1 δ_g B) =
                Real.exp (schedE (sched Adv h₀)) * Real.exp (schedE (sched (shiftAdv Adv h₀) h₁') + slackA1 δ_g B) := by
              rw [← Real.exp_add]; ring_nf
            rw [hexp_eq] at hcr
            -- From `transP h₀ * transP' h₁' > e^{E(h₀)} e^{E'+A₁} * (transQ h₀ * transQ' h₁')`
            -- and `transP h₀ ≤ e^{E(h₀)} transQ h₀`:
            -- `e^{E(h₀)} transQ h₀ * transP' h₁' ≥ transP h₀ * transP' h₁' > e^{E(h₀)} transQ h₀ * (e^{E'+A₁} transQ' h₁')`!
            have hmul_gt : Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ *
                (Real.exp (schedE (sched (shiftAdv Adv h₀) h₁') + slackA1 δ_g B) * transQ (shiftAdv Adv h₀) h₁') <
                Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ * transP (shiftAdv Adv h₀) h₁' := by
              have h1 : transP Adv h₀ * transP (shiftAdv Adv h₀) h₁' ≤
                  Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ * transP (shiftAdv Adv h₀) h₁' :=
                mul_le_mul_of_nonneg_right hpure_le (le_of_lt hp1pos)
              linarith
            have hq0_pos : 0 < Real.exp (schedE (sched Adv h₀)) * transQ Adv h₀ := lt_of_lt_of_le hp0pos hpure_le
            exact lt_of_mul_lt_mul_left hmul_gt (le_of_lt hq0_pos)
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
            ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal))),
          transP Adv h :=
        Finset.sum_le_sum_of_subset_of_nonneg hbad_cover (fun h _ _ => transP_nonneg Adv h)
    _ ≤ ∑ h₀ ∈ stoppedLeaves Adv stop0 T,
          ∑ h ∈ (extHist Adv h₀ (T - h₀.length)).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, privLoss Adv (h.drop (T - t)) > (U (sched Adv (h.drop (T - t))) : EReal)),
          transP Adv h :=
        sum_biUnion_le_of_nonneg (fun h => transP_nonneg Adv h)
    _ ≤ ∑ h₀ ∈ stoppedLeaves Adv stop0 T, δ_g * transP Adv h₀ :=
        Finset.sum_le_sum hcond_bound
    _ = δ_g * ∑ h₀ ∈ stoppedLeaves Adv stop0 T, transP Adv h₀ := (Finset.mul_sum _ _ _).symm
    _ = δ_g := by rw [sum_stoppedLeaves_transP, mul_one]

/-! ## Corollary 1(a): No Pointwise-Smallest `(D1)` Odometer -/

/-- **Corollary 1(a):** For every valid one-sided `(D1)` odometer `U`, there exist a competing
valid one-sided `(D1)` odometer `W` and schedules `(sₙ)_{n ≥ 1}` with
`max_{p ∈ sₙ} {p.eps, p.delta} → 0` and `W(sₙ) < ∞ = U(sₙ)` for all `n`.
(Thus no pointwise-smallest `(D1)` odometer exists even up to any finite factor.) -/
theorem no_pointwise_smallest_d1 {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidOneSided δ_g U) :
    ∃ (W : Odometer) (s : ℕ → Schedule),
      D1ValidOneSided δ_g W ∧
      (∀ n, W (s n) ≠ ⊤ ∧ U (s n) = ⊤) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ s n, p.eps < ε ∧ p.delta < ε) := by
  -- Choose distinct `h_n = min (δ_g / 2) (1 / (n + 2))` strictly decreasing to `0`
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
  -- By Theorem 2(a), `branchSup U (r n) < δ_g` for every `n`
  have hBr_lt : ∀ n, branchSup U (r n) < δ_g := fun n =>
    (branch_necessity hδ0 hδ1 hD1 (r₀ := []) (p₀ := p0 n) rfl (fun q hq => by simp at hq) (hh_pos n)).1
  -- Pick `B_n := (max (h n) (branchSup U (r n)) + δ_g) / 2 ∈ (max (h n) (branchSup U (r n)), δ_g)`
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
  -- For each `n`, append `m_n` identical `(0, δ_step)` rounds with `δ_step ≤ h n` to reach `D = B n`!
  -- Choose `m_n ≥ 1` large enough that `1 - ((1 - B n) / (1 - h n))^(1/m_n) ≤ h n`,
  -- i.e. `(1 - h n)^{m_n} ≤ (1 - B n) / (1 - h n)`.
  have hex_step : ∀ n, ∃ (m : ℕ) (δs : ℝ) (h0 : 0 ≤ δs) (h1 : δs < 1),
      δs ≤ h n ∧ (1 - h n) * (1 - δs) ^ m = 1 - B n := by
    intro n
    have h1mh_pos : 0 < 1 - h n := sub_pos.mpr (hh_lt_one n)
    have h1mh_lt1 : 1 - h n < 1 := by linarith [hh_pos n]
    have h1mB_pos : 0 < 1 - B n := sub_pos.mpr (lt_trans (hB_lt_δ n) hδ1)
    have hratio_pos : 0 < (1 - B n) / (1 - h n) := div_pos h1mB_pos h1mh_pos
    have hratio_lt1 : (1 - B n) / (1 - h n) < 1 := (div_lt_one h1mh_pos).mpr (by linarith [hB_gt_h n])
    -- Since `0 < 1 - h n < 1`, `(1 - h n)^m → 0`, so pick `m ≥ 1` with `(1 - h n)^m ≤ (1 - B n) / (1 - h n)`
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
  let s : ℕ → Schedule := fun n =>
    r n ++ List.replicate (m n) (Param.zeroEps (δs n) (hδs0 n) (hδs1 n))
  have hs_D : ∀ n, schedD (s n) = B n := by
    intro n
    simp only [s, r, schedD]
    rw [schedSurv_append]
    simp only [schedSurv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.map_replicate, List.prod_replicate, p0, Param.zeroEps]
    rw [hprod n]; ring
  have hs_U_top : ∀ n, U (s n) = ⊤ := by
    intro n
    by_contra hfin
    have hle : schedD (s n) ≤ branchSup U (r n) := by
      apply le_csSup
      · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s', _, _, rfl⟩)
        · exact zero_le_one
        · exact le_of_lt (schedD_lt_one s')
      · exact Or.inr ⟨s n, ⟨_, rfl⟩, hfin, rfl⟩
    rw [hs_D n] at hle
    linarith [hB_gt_Br n]
  let S : Set Schedule := Set.range s
  have hS_B : ∀ r' : Schedule, EndsAtFirstPosDelta r' → branchSupSet S r' < δ_g := by
    intro r' _
    by_cases hex : ∃ n, r' <+: s n
    · rcases hex with ⟨n, hn⟩
      -- Every `s k` with `r' <+: s k` must have `k = n` because `r'` is nonempty (ends at a positive `δ`)
      -- and the first element of `s k` is `p0 k` with distinct `h k`!
      have huniq : ∀ k, r' <+: s k → k = n := by
        intro k hk
        cases r' with
        | nil => rcases ‹EndsAtFirstPosDelta []› with ⟨r₀, p, heq, _, _⟩; simp at heq
        | cons q qs =>
          rcases hn with ⟨t1, ht1⟩
          rcases hk with ⟨t2, ht2⟩
          simp only [s, r, List.cons_append] at ht1 ht2
          have h1 : q = p0 n := (List.cons.inj ht1).1
          have h2 : q = p0 k := (List.cons.inj ht2).1
          have h3 : h k = h n := congrArg Param.eps (h2.symm.trans h1)
          exact hh_inj h3
      have hle : branchSupSet S r' ≤ B n := by
        apply csSup_le ⟨0, Or.inl rfl⟩
        rintro x (rfl | ⟨s', ⟨k, rfl⟩, hk, rfl⟩)
        · linarith [hB_gt_h n, hh_pos n]
        · rw [huniq k hk, hs_D n]
      exact lt_of_le_of_lt hle (hB_lt_δ n)
    · have h0 : branchSupSet S r' = 0 := by
        apply le_antisymm
        · apply csSup_le ⟨0, Or.inl rfl⟩
          rintro x (rfl | ⟨s', ⟨k, rfl⟩, hk, rfl⟩)
          · exact le_rfl
          · exact absurd ⟨k, hk⟩ hex
        · apply le_csSup
          · refine ⟨1, ?_⟩; rintro x (rfl | ⟨s', _, _, rfl⟩)
            · exact zero_le_one
            · exact le_of_lt (schedD_lt_one s')
          · exact Or.inl rfl
      rw [h0]; exact hδ0
  have hW := branch_sufficiency_one_sided hδ0 hδ1 S hS_B
  refine ⟨branchAdaptiveOdometer δ_g S false, s, hW.1, fun n => ⟨hW.2.1 (s n) ⟨n, rfl⟩, hs_U_top n⟩, ?_⟩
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
  simp only [s, r, List.mem_append, List.mem_singleton, List.mem_replicate] at hp
  rcases hp with rfl | ⟨_, rfl⟩
  · exact ⟨hhn_lt, hhn_lt⟩
  · exact ⟨hε, lt_of_le_of_lt (hδs_le n) hhn_lt⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
