import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPrefixSplit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelEndpointPowerGrowth

/-! Finite uniform word probabilities and their concatenation law. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def kernelWordFraction {l n : ℕ} (p : (Fin n → Fin l) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter p).card : ℝ) / (l : ℝ) ^ n

theorem kernelWordFraction_indicator {l n : ℕ} (p : (Fin n → Fin l) → Prop) :
    letI := Classical.decPred p
    kernelWordFraction p = (∑ w : Fin n → Fin l, if p w then (1 : ℝ) else 0) / (l : ℝ) ^ n := by
  classical
  unfold kernelWordFraction
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

theorem kernelWordFraction_le_one {l n : ℕ} (hl : 0 < l) (p : (Fin n → Fin l) → Prop) :
    kernelWordFraction p ≤ 1 := by
  classical
  unfold kernelWordFraction
  have hCard := Finset.card_le_card (Finset.filter_subset p (Finset.univ : Finset (Fin n → Fin l)))
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  apply (div_le_iff₀ (pow_pos hlR n)).mpr
  simp only [one_mul]
  exact_mod_cast (by simpa [Fintype.card_fun] using hCard : (Finset.univ.filter p).card ≤ l ^ n)

theorem kernelWordFraction_mono {l n : ℕ} {p q : (Fin n → Fin l) → Prop} (h : ∀ w, p w → q w) :
    kernelWordFraction p ≤ kernelWordFraction q := by
  classical
  unfold kernelWordFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w (Finset.mem_filter.mp hw).2⟩)

theorem kernelWordFraction_split {l s t : ℕ} (event : (Fin (s + t) → Fin l) → Prop) :
    kernelWordFraction event =
      (∑ u : Fin s → Fin l, kernelWordFraction (fun v => event (kernelJoinWords l s t (u, v)))) /
        (l : ℝ) ^ s := by
  classical
  simp only [kernelWordFraction_indicator, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← (kernelJoinWords l s t).sum_comp, Fintype.sum_prod_type, pow_add, mul_inv_rev, mul_assoc]

theorem kernelWordFraction_equiv {l n : ℕ} (e : (Fin n → Fin l) ≃ (Fin n → Fin l))
    (p : (Fin n → Fin l) → Prop) : kernelWordFraction (fun w => p (e w)) = kernelWordFraction p := by
  classical
  rw [kernelWordFraction_indicator, kernelWordFraction_indicator]
  exact congrArg (fun x : ℝ => x / (l : ℝ) ^ n) (e.sum_comp (fun w => if p w then (1 : ℝ) else 0))

theorem kernelWordFraction_complement {l n : ℕ} (hl : 0 < l) (p : (Fin n → Fin l) → Prop) :
    kernelWordFraction (fun w => ¬p w) = 1 - kernelWordFraction p := by
  classical
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  rw [kernelWordFraction_indicator, kernelWordFraction_indicator]
  let indicator (q : (Fin n → Fin l) → Prop) (w : Fin n → Fin l) :=
    @ite ℝ (q w) (Classical.decPred q w) 1 0
  have h (w : Fin n → Fin l) : indicator (fun w => ¬p w) w = 1 - indicator p w := by
    by_cases hw : p w <;> simp [indicator, hw]
  have hSum : (∑ w, indicator (fun w => ¬p w) w) = ∑ w, (1 - indicator p w) :=
    Finset.sum_congr rfl (fun w _ => h w)
  change (∑ w, indicator (fun w => ¬p w) w) / (l : ℝ) ^ n =
    1 - (∑ w, indicator p w) / (l : ℝ) ^ n
  rw [hSum]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one]
  rw [sub_div, div_self (pow_ne_zero _ hL.ne')]

theorem kernelWordFraction_union_le {l n : ℕ} (p q : (Fin n → Fin l) → Prop) :
    kernelWordFraction (fun w => p w ∨ q w) ≤ kernelWordFraction p + kernelWordFraction q := by
  classical
  rw [kernelWordFraction_indicator, kernelWordFraction_indicator, kernelWordFraction_indicator,
    ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun w _ => by by_cases hp : p w <;> by_cases hq : q w <;> simp [hp, hq]

theorem kernelWordFraction_after_warmup {l s t : ℕ} (warm : (Fin s → Fin l) → Prop)
    (event : (Fin (s + t) → Fin l) → Prop) (q : ℝ)
    (h : ∀ w, warm w → q ≤ kernelWordFraction (fun v => event (kernelJoinWords l s t (w, v)))) :
    q * kernelWordFraction warm ≤ kernelWordFraction event := by
  classical
  rw [kernelWordFraction_split, kernelWordFraction_indicator]
  have hp (w : Fin s → Fin l) : q * (if warm w then (1 : ℝ) else 0) ≤
      kernelWordFraction (fun v => event (kernelJoinWords l s t (w, v))) := by
    by_cases hw : warm w
    · simpa only [hw, ite_true, mul_one] using h w hw
    · simp only [hw, ite_false, mul_zero]
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => hp w)) (by positivity)

theorem kernelWordFraction_cylinder {l s t : ℕ} (hl : 0 < l) (p : (Fin s → Fin l) → Prop) :
    kernelWordFraction (fun u => p ((kernelJoinWords l s t).symm u).1) = kernelWordFraction p := by
  classical
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  rw [kernelWordFraction_split, kernelWordFraction_indicator]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have he : (fun v => p ((kernelJoinWords l s t).symm (kernelJoinWords l s t (u, v))).1) =
      fun _ => p u := funext fun v => by simp
  rw [he, kernelWordFraction_indicator]
  by_cases hu : p u
  · simp [hu, div_self (pow_ne_zero t hL.ne')]
  · simp [hu]

theorem kernelWordFraction_twoStage {l s t : ℕ} (hl : 0 < l)
    (middle : (Fin s → Fin l) → Prop) (failure : (Fin (s + t) → Fin l) → Prop)
    {δ ε : ℝ} (hε : 0 ≤ ε) (hmid : kernelWordFraction middle ≤ δ)
    (hsuffix : ∀ u, ¬middle u → kernelWordFraction (fun v => failure (kernelJoinWords l s t (u, v))) ≤ ε) :
    kernelWordFraction failure ≤ δ + ε := by
  classical
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  rw [kernelWordFraction_split]
  have hPoint (u : Fin s → Fin l) : kernelWordFraction (fun v => failure (kernelJoinWords l s t (u, v))) ≤
      (if middle u then (1 : ℝ) else 0) + ε := by
    by_cases hu : middle u
    · rw [ite_eq_left hu]
      exact (kernelWordFraction_le_one hl _).trans (le_add_of_nonneg_right hε)
    · simpa [hu] using hsuffix u hu
  calc
    _ ≤ (∑ u : Fin s → Fin l, ((if middle u then (1 : ℝ) else 0) + ε)) / (l : ℝ) ^ s :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hPoint u) (pow_nonneg hlR.le _)
    _ = kernelWordFraction middle + ε := by
      rw [Finset.sum_add_distrib, add_div, ← kernelWordFraction_indicator, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun]
      simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hlR.ne']
    _ ≤ _ := add_le_add hmid le_rfl

/-- The Markov bound for the normalized mean of any nonnegative path statistic. -/
theorem kernelWordFraction_markov {l n : ℕ} (hl : 0 < l)
    (p : (Fin n → Fin l) → Prop) (g : (Fin n → Fin l) → ℝ) {a : ℝ} (ha : 0 < a)
    (hg : ∀ w, 0 ≤ g w) (hp : ∀ w, p w → a ≤ g w) :
    kernelWordFraction p ≤ ((∑ w, g w) / (l : ℝ) ^ n) / a := by
  classical
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  rw [kernelWordFraction_indicator, div_right_comm (∑ w, g w) ((l : ℝ) ^ n) a]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hlR.le _)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : p w
  · rw [ite_eq_left hw, le_div_iff₀ ha, one_mul]
    exact hp w hw
  · simpa [hw] using div_nonneg (hg w) ha.le

/-- The average of a nonnegative potential contracts at each independent
    step when its arithmetic mean over the immediate successors contracts. -/
theorem kernelScalarPath_mean_le {l n : ℕ} (hl : 0 < l) (T : Fin l → ℝ → ℝ)
    (g : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ∈ Set.Icc (0 : ℝ) 1)
    (hStep : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑ i, g (T i x)) ≤ (l : ℝ) * ρ * g x)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : Fin n → Fin l, g (kernelScalarPath T z w)) ≤ (l : ℝ) ^ n * ρ ^ n * g z := by
  classical
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  induction n generalizing z with
  | zero => simp [kernelScalarPath]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin l)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, kernelScalarPath, List.ofFn_cons, List.foldl_cons]
    calc
      _ ≤ ∑ i, (l : ℝ) ^ n * ρ ^ n * g (T i z) := Finset.sum_le_sum fun i _ => ih (hT i z hz)
      _ ≤ ((l : ℝ) ^ n * ρ ^ n) * ((l : ℝ) * ρ * g z) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hStep z hz) (by positivity)
      _ = _ := by rw [pow_succ, pow_succ]; ring

/-- Exact conservation of a scalar mean along uniform finite paths. -/
theorem kernelScalarPath_mean_eq {l n : ℕ} (T : Fin l → ℝ → ℝ) (g : ℝ → ℝ)
    (hT : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ∈ Set.Icc (0 : ℝ) 1)
    (hStep : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑ i, g (T i x)) = (l : ℝ) * g x)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : Fin n → Fin l, g (kernelScalarPath T z w)) = (l : ℝ) ^ n * g z := by
  classical
  induction n generalizing z with
  | zero => simp [kernelScalarPath]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin l)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, kernelScalarPath, List.ofFn_cons, List.foldl_cons]
    have he (i : Fin l) : (∑ u : Fin n → Fin l, g ((List.ofFn u).foldl (fun x i => T i x) (T i z))) =
        (l : ℝ) ^ n * g (T i z) := ih (hT i z hz)
    simp only [he, ← Finset.mul_sum, hStep z hz, pow_succ]
    ring

/-- If little mass remains in the middle of the unit interval, the lower
    endpoint mass is close to one minus the conserved mean. -/
theorem kernelWordFraction_lower_endpoint {l n : ℕ} (hl : 0 < l) (f : (Fin n → Fin l) → ℝ)
    {z δ η : ℝ} (hδ : 0 ≤ δ) (hRange : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∑ w, f w = (l : ℝ) ^ n * z)
    (hMiddle : kernelWordFraction (fun w => δ < f w ∧ δ < 1 - f w) ≤ η) :
    1 - z - δ - η ≤ kernelWordFraction (fun w => f w ≤ δ) := by
  classical
  let middle (w : Fin n → Fin l) := δ < f w ∧ δ < 1 - f w
  let lower (w : Fin n → Fin l) := f w ≤ δ
  let N := (l : ℝ) ^ n
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  have hN : 0 < N := pow_pos hL _
  have hp (w : Fin n → Fin l) : 1 - f w ≤
      (if lower w then (1 : ℝ) else 0) + δ + (if middle w then 1 else 0) := by
    by_cases hg : lower w
    · rw [ite_eq_left hg]
      have h : 0 ≤ (if middle w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith only [(hRange w).1, hδ, h]
    · rw [ite_eq_right hg, zero_add]
      by_cases hb : 1 - f w ≤ δ
      · have h : 0 ≤ (if middle w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith only [hb, h]
      · have h : middle w := ⟨lt_of_not_ge hg, lt_of_not_ge hb⟩
        rw [ite_eq_left h]
        linarith only [(hRange w).1, hδ]
  have hSum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hp w)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one, hMean] at hSum
  have hScaled := div_le_div_of_nonneg_right hSum hN.le
  change _ / N ≤ _ / N at hScaled
  rw [sub_div, div_self hN.ne', mul_div_cancel_left₀ _ hN.ne', add_div, add_div,
    mul_div_cancel_left₀ _ hN.ne', ← kernelWordFraction_indicator] at hScaled
  have hMidEq : (∑ w : Fin n → Fin l, if middle w then (1 : ℝ) else 0) / N =
      kernelWordFraction middle := by
    rw [kernelWordFraction_indicator]
    apply congrArg (fun x : ℝ => x / N)
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : middle w <;> simp [hw]
  rw [hMidEq] at hScaled
  change kernelWordFraction middle ≤ η at hMiddle
  change 1 - z - δ - η ≤ kernelWordFraction lower
  linarith only [hScaled, hMiddle]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
