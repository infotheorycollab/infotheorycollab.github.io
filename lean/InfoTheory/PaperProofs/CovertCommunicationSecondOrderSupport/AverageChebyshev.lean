import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageCodePruning

/-! Average-error converse. The truncation event is closed to include
constant likelihoods, even for the empty active projection. -/
open InfoTheory InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section
variable {Y : Type*} [Fintype Y]

theorem average_score_chebyshev (P : ProbDist Y) (f : Y → ℝ) {η : ℝ} (hη : 0 < η) :
    1 - η + η/2 ≤ ∑ y, P.pmf y *
      (if f y ≤ finiteMean P f + Real.sqrt (2 * finiteVariance P f / η) then 1 else 0) := by
  let r := Real.sqrt (2 * finiteVariance P f / η)
  let A (y : Y) : ℝ := if f y ≤ finiteMean P f + r then 1 else 0
  have hv := finiteVariance_nonneg P f
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r^2 = 2 * finiteVariance P f / η := Real.sq_sqrt (by positivity)
  change 1 - η + η/2 ≤ ∑ y, P.pmf y * A y
  rcases hv.eq_or_lt with hz | hp
  · have he (y : Y) : P.pmf y * A y = P.pmf y := by
      unfold A
      split
      · exact mul_one _
      · rename_i h
        have ht : 0 < f y - finiteMean P f := by linarith
        have hy : P.pmf y * (f y - finiteMean P f)^2 ≤ finiteVariance P f :=
          single_le_sum (f := fun z => P.pmf z * (f z - finiteMean P f)^2)
            (fun z _ => mul_nonneg (P.nonneg z) (sq_nonneg _)) (mem_univ y)
        rcases (P.nonneg y).eq_or_lt with hzero | hpos
        · simp [← hzero]
        · exact False.elim ((mul_pos hpos (pow_pos ht 2)).not_ge (hy.trans hz.ge))
    simp_rw [he, P.sum_one]
    linarith
  have hpoint (y : Y) : (P.pmf y - P.pmf y * A y) * r^2 ≤
      P.pmf y * (f y - finiteMean P f)^2 := by
    unfold A
    split
    · rw [mul_one, sub_self, zero_mul]
      exact mul_nonneg (P.nonneg _) (sq_nonneg _)
    · rename_i h
      rw [mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by linarith) 2) (P.nonneg _)
  have hs := sum_le_sum (s := univ) (fun y _ => hpoint y)
  rw [← sum_mul, sum_sub_distrib, P.sum_one] at hs
  change (1 - ∑ y, P.pmf y * A y) * r^2 ≤ finiteVariance P f at hs
  have hrp : 0 < r^2 := by rw [hrs]; positivity
  have he : η/2 * r^2 = finiteVariance P f := by rw [hrs]; field_simp
  have := le_of_mul_le_mul_right (hs.trans he.ge) hrp
  linarith

-- Private measure-change utilities adapted from WeightShortfall.
namespace AverageCell
private def nullCell (B : DMC Bool Y) {n M : ℕ}
    (dec : (Fin n → Y) → Fin M) (m : Fin M) :=
  ∑ y, if dec y = m then (B.power n).trans (fun _ => false) y else 0

private theorem score_mean (B : DMC Bool Y) :
    finiteMean (dmcRow B true) (activeScore B) =
      klNats (dmcRow B true) (dmcRow B false) := by
  rw [klNats_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  change B.trans true y * Real.log (B.trans true y / B.trans false y) =
    if B.trans true y ≤ 0 then 0 else _
  split
  · rename_i h
    rw [le_antisymm h (B.nonneg _ _), zero_mul]
  · rfl

private def activeOutputs {n : ℕ} (a : Fin n → Bool) (y : Fin n → Y) :
    Fin (binaryWeight a) → Y :=
  fun j => y ((Fintype.equivFin {i // a i = true}).symm j).val

private theorem block_dominated (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (g : Y → ℝ) (hg : ∀ y, 0 < B.trans true y → activeScore B y ≤ g y)
    {n : ℕ} (a : Fin n → Bool) (y : Fin n → Y) :
    (B.power n).trans a y ≤ Real.exp (∑ j, g (activeOutputs a y j)) *
      (B.power n).trans (fun _ => false) y := by
  let t (i : Fin n) := if a i then g (y i) else 0
  have he : ∑ j, g (activeOutputs a y j) = ∑ i, t i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i = true) t]
    have hz : ∑ i : {i // ¬ a i = true}, t i.val = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [t, i.property]
    rw [hz, add_zero]
    exact Fintype.sum_equiv (Fintype.equivFin {i // a i = true}).symm _ _
      (fun j => (ite_eq_left ((Fintype.equivFin {i // a i = true}).symm j).property).symm)
  change (∏ i, B.trans (a i) (y i)) ≤ _ * ∏ i, B.trans false (y i)
  rw [he, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => B.nonneg _ _) fun i _ => ?_
  cases ha : a i with
  | false => simp [t, ha]
  | true =>
    simp only [t, ha, ite_true]
    rcases (B.nonneg true (y i)).eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg (Real.exp_nonneg _) (B.nonneg _ _)
    rw [← div_le_iff₀ (hB _)]
    exact (Real.exp_log (div_pos hp (hB _))).symm.le.trans (Real.exp_le_exp.mpr (hg _ hp))

private theorem cell_by_truncation (B : DMC Bool Y) {n M : ℕ}
    (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M)
    {ε γ δ : ℝ} (herr : (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ ε)
    (p : (Fin n → Y) → ℝ) (hp : ε + δ ≤ ∑ y, p y)
    (hp₁ : ∀ y, p y ≤ (B.power n).trans a y)
    (hp₀ : ∀ y, p y ≤ Real.exp γ * (B.power n).trans (fun _ => false) y) :
    δ * Real.exp (-γ) ≤ nullCell B dec m := by
  have hs : ∑ y, p y ≤ (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) +
      Real.exp γ * nullCell B dec m := by
    rw [nullCell, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : dec y = m
    · simpa [h] using hp₀ y
    · simpa [h] using hp₁ y
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp, hs, herr]

private theorem active_projection (B : DMC Bool Y) {n : ℕ} (a : Fin n → Bool)
    (F : (Fin (binaryWeight a) → Y) → ℝ) :
    (∑ y, (B.power n).trans a y * F (activeOutputs a y)) =
      ∑ z, (iidDist (dmcRow B true) (binaryWeight a)).pmf z * F z := by
  classical
  let p (i : Fin n) := a i = true
  let e : (Fin n → Y) ≃ ((Fin (binaryWeight a) → Y) × ({i // ¬p i} → Y)) :=
    (Equiv.piEquivPiSubtypeProd p (fun _ => Y)).trans
      (Equiv.prodCongr ((Fintype.equivFin {i // p i}).arrowCongr (Equiv.refl Y)) (Equiv.refl _))
  let q (v : {i // ¬p i} → Y) := ∏ i, B.trans false (v i)
  let P := iidDist (dmcRow B true) (binaryWeight a)
  have hq : ∑ v, q v = 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun (_ : {i // ¬p i}) z => B.trans false z)]
    simp [B.sum_one]
  have he (y : Fin n → Y) : (B.power n).trans a y = P.pmf (e y).1 * q (e y).2 := by
    change (∏ i, B.trans (a i) (y i)) =
      (∏ j, B.trans true (activeOutputs a y j)) * ∏ i : {i // ¬p i}, B.trans false (y i)
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · symm
      exact Fintype.prod_equiv (Fintype.equivFin {i // p i}).symm _ _
        (fun j => by
          rw [show a ((Fintype.equivFin {i // p i}).symm j).val = true from
            ((Fintype.equivFin {i // p i}).symm j).property]
          rfl)
    · apply Finset.prod_congr rfl
      intro i _
      rw [Bool.eq_false_iff.mpr i.property]
  calc
    _ = ∑ z : (Fin (binaryWeight a) → Y) × ({i // ¬p i} → Y), P.pmf z.1 * q z.2 * F z.1 :=
      Fintype.sum_equiv e _ _ (fun y => by rw [he]; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq, mul_one]

theorem good_cell (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    {n M : ℕ} (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M)
    {η : ℝ} (hη : 0 < η)
    (herr : (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ 1 - η) :
    η/2 * Real.exp (-(binaryWeight a * klNats (dmcRow B true) (dmcRow B false) +
      Real.sqrt (2 * (binaryWeight a * binaryVariance B) / η))) ≤
      ∑ y, if dec y = m then (B.power n).trans (fun _ => false) y else 0 := by
  let γ := binaryWeight a * klNats (dmcRow B true) (dmcRow B false) +
      Real.sqrt (2 * (binaryWeight a * binaryVariance B) / η)
  let F (z : Fin (binaryWeight a) → Y) : ℝ :=
    if (∑ j, activeScore B (z j)) ≤ γ then 1 else 0
  refine cell_by_truncation B a dec m (γ := γ) (δ := η/2) herr
    (fun y => (B.power n).trans a y * F (activeOutputs a y)) ?_ ?_ ?_
  · rw [active_projection]
    have hc := average_score_chebyshev (iidDist (dmcRow B true) (binaryWeight a))
      (fun z => ∑ j, activeScore B (z j)) hη
    rw [finiteMean_iid_sum, finiteVariance_iid_sum, score_mean] at hc
    exact hc
  · intro y
    unfold F
    split <;> simp [(B.power n).nonneg]
  · intro y
    unfold F
    split
    · rename_i ht
      rw [mul_one]
      exact (block_dominated B hB (activeScore B) (fun _ _ => le_rfl) a y).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) ((B.power n).nonneg _ _))
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) ((B.power n).nonneg _ _)
end AverageCell
end

section
/-! Counting the successful messages in one weight class of one key. -/
variable {Y : Type*} [Fintype Y] [DecidableEq Y] {n M K : ℕ}

/-- No positive-variance, positive-weight or positive-cardinality assumption. -/
theorem average_good_class_size (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M)
    {η : ℝ} (hη : 0 < η) (s : Fin K) (w : Fin (n+1)) (J : Finset (Fin K × Fin M))
    (hj : ∀ a ∈ J, pairError B enc dec a ≤ 1-η ∧ (a.1, pairWeight enc a) = (s,w)) :
    (J.card : ℝ) ≤ (2/η) * Real.exp (w.val * klNats (dmcRow B true) (dmcRow B false) +
      Real.sqrt (2 * (w.val * binaryVariance B) / η)) := by
  let γ := w.val * klNats (dmcRow B true) (dmcRow B false) +
      Real.sqrt (2 * (w.val * binaryVariance B) / η)
  let C (m : Fin M) := ∑ y, if dec s y = m then (B.power n).trans (fun _ => false) y else 0
  have hsum : ∑ m, C m = 1 := by
    unfold C
    rw [sum_comm]
    simp [(B.power n).sum_one]
  have hi : Set.InjOn Prod.snd (↑J : Set (Fin K × Fin M)) := by
    intro a ha b hb hab
    exact Prod.ext ((congrArg Prod.fst (hj a ha).2).trans
      (congrArg Prod.fst (hj b hb).2).symm) hab
  have hc (a : Fin K × Fin M) (ha : a ∈ J) : η/2 * Real.exp (-γ) ≤ C a.2 := by
    obtain ⟨he,hl⟩ := hj a ha
    have hs : a.1 = s := congrArg Prod.fst hl
    have hw : binaryWeight (enc a.1 a.2) = w.val :=
      congrArg Fin.val (show pairWeight enc a = w from congrArg Prod.snd hl)
    have ht := AverageCell.good_cell B hB (enc a.1 a.2) (dec a.1) a.2 hη he
    rw [hw, hs] at ht
    exact ht
  have h : (J.card : ℝ) * (η/2 * Real.exp (-γ)) ≤ 1 := by
    calc
      _ = ∑ _a ∈ J, η/2 * Real.exp (-γ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ J, C a.2 := sum_le_sum hc
      _ = ∑ m ∈ J.image Prod.snd, C m := (sum_image (f := C) hi).symm
      _ ≤ ∑ m, C m := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro m _ _
        exact sum_nonneg fun y _ => by split <;> [exact (B.power n).nonneg _ _; exact le_rfl])
      _ = 1 := hsum
  change _ ≤ (2/η) * Real.exp γ
  rw [Real.exp_neg] at h
  apply le_of_mul_le_mul_right _ (show 0 < η/2 * (Real.exp γ)⁻¹ by positivity)
  exact h.trans (le_of_eq (by field_simp))

/-- The threshold in the actual pruning lemma implies this deterministic
rate bound for every retained pair. -/
theorem average_retained_log_bound (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M)
    {η : ℝ} (hη : 0 < η) (a : Fin K × Fin M) :
    let good := univ.filter (fun x => pairError B enc dec x ≤ 1-η)
    let label := fun x : Fin K × Fin M => (x.1,pairWeight enc x)
    let w : ℝ := (pairWeight enc a).val
    (M : ℝ)/((n : ℝ)+1)^3 ≤ ((good.filter (fun x => label x = label a)).card : ℝ) →
      Real.log M ≤ w * klNats (dmcRow B true) (dmcRow B false) +
        Real.sqrt (2 * (w * binaryVariance B) / η) + Real.log (2/η) +
        3 * Real.log ((n : ℝ)+1) := by
  intro good label w h
  have hm : 0 < M := Nat.zero_le a.2.val |>.trans_lt a.2.isLt
  have hj := average_good_class_size B hB enc dec hη a.1 (pairWeight enc a)
    (good.filter (fun x => label x = label a)) (by
      intro x hx
      obtain ⟨hg,hl⟩ := mem_filter.mp hx
      exact ⟨(mem_filter.mp hg).2, hl⟩)
  have hu := (div_le_iff₀ (by positivity : 0 < ((n : ℝ)+1)^3)).mp (h.trans hj)
  have hb := Real.log_le_log (Nat.cast_pos.mpr hm) hu
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hb
  rw [add_comm (Real.log (2/η))] at hb
  simpa only [w, Nat.cast_ofNat] using hb

end

/-! The retained-message lower weight is uniform in the code, key and message. -/
open Filter

/-- Uniform inversion of the finite class bound. The two lower-order losses
are dominated by a constant times the fourth root. -/
theorem average_weight_inversion {D V L c η : ℝ} (hD : 0 < D) (hV : 0 ≤ V)
    (hc : 0 < c) (hgap : c * D < L) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ,
      L * Real.sqrt n ≤ w * D + Real.sqrt (2 * (w * V) / η) + Real.log (2/η) +
        3 * Real.log ((n : ℝ)+1) → c * Real.sqrt n ≤ w := by
  let A := Real.sqrt (2 * (c * V) / η)
  let C := |Real.log (2/η) + 3 * Real.log 2|
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop ((A + 12 + C)/(L - c * D)))] with n hn h1 h2
  intro w hw
  by_contra! h
  let t := Real.sqrt (Real.sqrt n)
  change 1 ≤ t at h1
  change (A + 12 + C)/(L - c * D) < t at h2
  have ht0 : 0 < t := by linarith
  have hs : t^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr : Real.sqrt (2 * (w * V) / η) ≤ A * t := by
    calc
      _ ≤ Real.sqrt (2 * (c * Real.sqrt n * V) / η) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h.le hV) (by norm_num)) hη.le)
      _ = Real.sqrt (2 * (c * V) / η * Real.sqrt n) := by congr 1; ring
      _ = _ := Real.sqrt_mul (by positivity) _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : Real.log ((n : ℝ)+1) ≤ Real.log 2 + 4*t := by
    have hl1 := Real.log_le_log (by positivity : (0 : ℝ) < n+1)
      (show (n : ℝ)+1 ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num) hn0.ne'] at hl1
    have hlt := Real.log_le_sub_one_of_pos ht0
    have hlg : Real.log t = Real.log n / 2 / 2 := by
      unfold t
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn0.le]
    linarith
  have hC : Real.log (2/η) + 3 * Real.log 2 ≤ C*t :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have ht2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sub_pos.mpr hgap)).mp h2) ht0
  rw [show t * (L - c * D) * t = (L - c * D) * t^2 by ring, hs] at ht2
  linarith only [hw, mul_lt_mul_of_pos_right h hD, hr, hl, hC, ht2]

/-- Every retained pair clears any fixed test shift a below the nominal shift.
There is no assumption on the growth of the key alphabet. -/
theorem average_retained_shift {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {L χ a η : ℝ} (hχ : 0 < χ) (ha : 0 < a) (hη : 0 < η)
    (hgap : a < Real.sqrt χ * L / klNats (dmcRow B true) (dmcRow B false)) :
    ∀ᶠ n : ℕ in atTop, ∀ {M K : ℕ} (enc : Fin K → Fin M → Fin n → Bool)
      (dec : Fin K → (Fin n → Y) → Fin M) (p : Fin K × Fin M),
      let good := univ.filter (fun x => pairError B enc dec x ≤ 1-η)
      let label := fun x : Fin K × Fin M => (x.1,pairWeight enc x)
      L * Real.sqrt n ≤ Real.log M →
      (M : ℝ)/((n : ℝ)+1)^3 ≤ ((good.filter (fun x => label x = label p)).card : ℝ) →
      a ≤ (pairWeight enc p).val * Real.sqrt (χ / n) := by
  have hs := Real.sqrt_pos.mpr hχ
  have hg : a / Real.sqrt χ * klNats (dmcRow B true) (dmcRow B false) < L := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, mul_comm L]
    exact (lt_div_iff₀ hD).mp hgap
  have hv : 0 ≤ binaryVariance B := finiteVariance_nonneg _ _
  filter_upwards [eventually_gt_atTop 0, average_weight_inversion hD hv (div_pos ha hs) hg hη]
    with n hn hinv
  intro M K enc dec p good label hL hp
  have hw := hinv _ (hL.trans (average_retained_log_bound B hB enc dec hη p hp))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div hχ.le, ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hn0)]
  rwa [div_mul_eq_mul_div, div_le_iff₀ hs] at hw

/-- Average-error codes at rate L√n put at least the prescribed fraction
of all pairs above the shift a. The same pairs also decode with success ≥ η. -/
theorem average_many_shifted_pairs {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {L χ a η ε κ : ℝ} (hχ : 0 < χ) (ha : 0 < a) (hη : 0 < η) (hη1 : η < 1)
    (hκ : 0 < κ)
    (hgap : a < Real.sqrt χ * L / klNats (dmcRow B true) (dmcRow B false)) :
    ∀ᶠ n : ℕ in atTop, ∀ {M K : ℕ}, 0 < M → 0 < K →
      ∀ (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
      (∑ k, dmcAvgError B n M (enc k) (dec k)) / K ≤ ε →
      L * Real.sqrt n ≤ Real.log M →
      ((K : ℝ)*M) * (1 - ε/(1-η) - κ) ≤
        ((univ.filter (fun p => pairError B enc dec p ≤ 1-η ∧
          a ≤ (pairWeight enc p).val * Real.sqrt (χ / n))).card : ℝ) := by
  filter_upwards [average_retained_shift B hB hD hχ ha hη hgap,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/κ))]
    with n hshift hn
  intro M K hM hK enc dec herr hL
  have hb : 1/((n : ℝ)+1)^2 ≤ κ := by
    rw [div_le_iff₀ (by positivity), mul_comm κ, ← div_le_iff₀ hκ]
    change 1/κ ≤ (n : ℝ) at hn
    exact hn.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hpr := average_code_key_weight_retained B hM hK enc dec η ε hη1 herr
  dsimp only at hpr
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hb (1 - ε/(1-η)))
    (by positivity : 0 ≤ (K : ℝ)*M)).trans (hpr.trans ?_)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hg,hsize⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hg).2, hshift enc dec p hL hsize⟩

open Lean in
run_cmd do
  for decl in #[``average_score_chebyshev, ``AverageCell.good_cell, ``average_good_class_size,
      ``average_retained_log_bound, ``average_weight_inversion, ``average_retained_shift, ``average_many_shifted_pairs] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
