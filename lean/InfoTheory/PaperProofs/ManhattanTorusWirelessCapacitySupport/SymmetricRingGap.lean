import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.ReversalSymmetry
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Topology
open Filter
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {m : ℕ} [NeZero m]

/-- The demand from each node to its clockwise neighbour on the ring. -/
def clockwiseDemand (m : ℕ) [NeZero m] (rate : ℝ) (s t : ZMod m) : ℝ :=
  if t = s + 1 then rate else 0

private theorem ring_one_ne_zero (hm : 3 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have hval : (1 : ZMod m).val = 1 :=
    ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
  intro h
  rw [h, ZMod.val_zero] at hval
  omega

private theorem ring_minus_ne_plus (hm : 3 ≤ m) (v : ZMod m) : v - 1 ≠ v + 1 := by
  intro heq
  have htwo : (2 : ZMod m) = 0 := by
    have h : (v + 1) - (v - 1) = 0 := by rw [heq, sub_self]
    ring_nf at h
    exact h
  have hval : (2 : ZMod m).val = 2 := by
    change ((2 : ℕ) : ZMod m).val = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [htwo, ZMod.val_zero] at hval
  omega

private theorem ring_val_neg_one (hm : 3 ≤ m) : (-1 : ZMod m).val = m - 1 := by
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    have h : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ m), ZMod.natCast_self]
    rw [Nat.cast_one] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem ringLinks_sum (hm : 3 ≤ m) (f : ZMod m × ZMod m → ℝ) :
    ∑ l ∈ ringLinks m, f l =
      (∑ v : ZMod m, f (v, v + 1)) + ∑ v : ZMod m, f (v, v - 1) := by
  unfold ringLinks
  have hdisj : Disjoint (Finset.univ.image fun v : ZMod m => (v, v + 1))
      (Finset.univ.image fun v : ZMod m => (v, v - 1)) := by
    rw [Finset.disjoint_left]
    intro l hl hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hr
    have huv : u = v := (Prod.mk.inj heq).1
    subst u
    exact ring_minus_ne_plus hm v (Prod.mk.inj heq).2
  rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  all_goals intro u _ v _ h; exact (Prod.mk.inj h).1

private theorem ring_plus_mem (v : ZMod m) : (v, v + 1) ∈ ringLinks m :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)

private theorem ring_minus_mem (v : ZMod m) : (v, v - 1) ∈ ringLinks m :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)

private theorem ringLinks_cases {l : ZMod m × ZMod m} (hl : l ∈ ringLinks m) :
    l.2 = l.1 + 1 ∨ l.2 = l.1 - 1 := by
  unfold ringLinks at hl
  rcases Finset.mem_union.mp hl with h | h
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl rfl
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr rfl

private theorem clockwiseDemand_work (rate : ℝ) (d : DirectedQuasimetric (ZMod m)) :
    quasimetricWork (clockwiseDemand m rate) d = rate * ∑ v : ZMod m, d.dist v (v + 1) := by
  unfold quasimetricWork
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [clockwiseDemand, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem clockwiseRing_service (hm : 3 ≤ m) (d : DirectedQuasimetric (ZMod m)) :
    quasimetricService (ringLinks m) d (ringCap m 1 1) =
      (∑ v : ZMod m, d.dist v (v + 1)) + ∑ v : ZMod m, d.dist v (v - 1) := by
  unfold quasimetricService
  rw [ringLinks_sum hm]
  simp [ringCap, ring_minus_ne_plus hm]

private theorem ring_weighted_dist (hm : 3 ≤ m) (v : ZMod m) :
    let d := ringQuasimetric m
      (wp := (m : ℝ) - 1) (wm := 1) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))) (by norm_num)
    d.dist v (v + 1) = (m : ℝ) - 1 ∧ d.dist v (v - 1) = 1 := by
  have h1 : (1 : ZMod m).val = 1 :=
    ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  dsimp [ringQuasimetric]
  have hp : v - (v + 1) = -1 := by ring
  have hn : v - 1 - v = -1 := by ring
  rw [add_sub_cancel_left, sub_sub_cancel, hp, hn, ring_val_neg_one hm, h1, hm']
  simp only [Nat.cast_one, mul_one, one_mul, min_self, true_and]
  exact min_eq_right (by nlinarith)

private noncomputable def cwRouted (m : ℕ) [NeZero m] (rate : ℝ) (s t : ZMod m)
    (l : ZMod m × ZMod m) : ℝ :=
  if t = s + 1 then ringThetaFlowFn m (((m : ℝ) - 1) * rate)
    (fun _ => ((m : ℝ) - 1) / (m : ℝ)) s t l else 0

private theorem cwRouted_plus (hm : 3 ≤ m) (rate : ℝ) (v s : ZMod m) :
    cwRouted m rate s (s + 1) (v, v + 1) =
      if v = s then ((m : ℝ) - 1) / (m : ℝ) * rate else 0 := by
  have h1 : (1 : ZMod m).val = 1 :=
    ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
  have hne : s ≠ s + 1 := fun h => ring_one_ne_zero hm (by linear_combination -h)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (1 : ℝ) < m := by linarith
  have hrate : (((m : ℝ) - 1) * rate) / ((m : ℝ) - 1) = rate := by field_simp
  simp [cwRouted, ringThetaFlowFn, hne, add_sub_cancel_left, h1, hrate, Nat.lt_one_iff,
    ZMod.val_eq_zero, sub_eq_zero]

private theorem cwRouted_minus (hm : 3 ≤ m) (rate : ℝ) (v s : ZMod m) :
    cwRouted m rate s (s + 1) (v, v - 1) =
      if v = s + 1 then 0 else (1 - ((m : ℝ) - 1) / (m : ℝ)) * rate := by
  have hne : s ≠ s + 1 := fun h => ring_one_ne_zero hm (by linear_combination -h)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (1 : ℝ) < m := by linarith
  have hrate : (((m : ℝ) - 1) * rate) / ((m : ℝ) - 1) = rate := by field_simp
  have hsub : s - (s + 1) = -1 := by ring
  have hmax : (s - v).val = m - 1 ↔ v = s + 1 := by
    rw [← ring_val_neg_one hm, (ZMod.val_injective m).eq_iff]
    constructor <;> intro h
    · linear_combination -h
    · rw [h, hsub]
  have hlt : (s - v).val < m - 1 ↔ v ≠ s + 1 := by
    have hv := (s - v).val_lt
    constructor
    · intro h he
      have hh := hmax.mpr he
      omega
    · intro h
      have hne : (s - v).val ≠ m - 1 := fun he => h (hmax.mp he)
      omega
  simp [cwRouted, ringThetaFlowFn, hne, ring_minus_ne_plus hm, hsub, ring_val_neg_one hm,
    hlt, hrate]

/-- The clockwise one-hop traffic has exact capacity `m / (m - 1)` on a unit ring. -/
theorem clockwiseRing_feasible_iff (hm : 3 ≤ m) (rate : ℝ) (hrate : 0 ≤ rate) :
    Nonempty (MultiCommodityFlow (ringLinks m) (ringCap m 1 1) (clockwiseDemand m rate)) ↔
      rate ≤ (m : ℝ) / ((m : ℝ) - 1) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  constructor
  · rintro ⟨F⟩
    let d := ringQuasimetric m (wp := (m : ℝ) - 1) (wm := 1) hm1.le (by norm_num)
    have hwork := quasimetric_necessity F d
    change quasimetricWork _ d ≤ quasimetricService _ d _ at hwork
    rw [clockwiseDemand_work, clockwiseRing_service hm] at hwork
    have hplus (v : ZMod m) : d.dist v (v + 1) = (m : ℝ) - 1 := (ring_weighted_dist hm v).1
    have hminus (v : ZMod m) : d.dist v (v - 1) = 1 := (ring_weighted_dist hm v).2
    simp_rw [hplus, hminus, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hwork
    apply (le_div_iff₀ hm1).2
    by_contra! h
    have := mul_lt_mul_of_pos_left h hm0
    nlinarith
  · intro hbound
    have hbudget : rate * ((m : ℝ) - 1) ≤ m := (le_div_iff₀ hm1).1 hbound
    have hdiv (x : ℝ) (hx : 0 ≤ x) (h : x ≤ m) : x / (m : ℝ) ≤ 1 :=
      (div_le_iff₀ hm0).2 (by simpa using h)
    let x := ((m : ℝ) - 1) / (m : ℝ)
    have hx0 : 0 ≤ x := div_nonneg hm1.le hm0.le
    have hx1 : x ≤ 1 := hdiv _ hm1.le (by linarith)
    have hplus : x * rate ≤ 1 := by
      convert hdiv _ (mul_nonneg hrate hm1.le) hbudget using 1
      dsimp [x]
      ring
    have hminus : ((m : ℝ) - 1) * ((1 - x) * rate) ≤ 1 := by
      have h := hdiv _ (mul_nonneg hrate hm1.le) hbudget
      convert h using 1
      dsimp [x]
      field_simp
      ring
    have hconservation (s t v : ZMod m) :=
      ringThetaFlowFn_conservation hm (((m : ℝ) - 1) * rate) (fun _ => x) s t v
    refine ⟨⟨cwRouted m rate, ?_, ?_, ?_, ?_⟩⟩
    · intro s t l
      by_cases ht : t = s + 1
      · subst t
        unfold cwRouted ringThetaFlowFn
        simp only [↓reduceIte]
        split_ifs <;> first | exact le_rfl | positivity
      · simp [cwRouted, ht]
    · rintro s t ⟨u, v⟩ hl
      have hp : v ≠ u + 1 := fun h => hl (h ▸ ring_plus_mem u)
      have hn : v ≠ u - 1 := fun h => hl (h ▸ ring_minus_mem u)
      simp [cwRouted, ringThetaFlowFn, hp, hn]
    · intro s t v
      by_cases ht : t = s + 1
      · subst t
        have hs : s ≠ s + 1 := fun h => ring_one_ne_zero hm (by linear_combination -h)
        have hr : (((m : ℝ) - 1) * rate) / ((m : ℝ) - 1) = rate := by field_simp
        simpa [cwRouted, clockwiseDemand, ringUniformDemand, hs, hr, x] using hconservation s (s + 1) v
      · simp [cwRouted, clockwiseDemand, ht]
    · rintro ⟨v, u⟩ hlu
      rcases ringLinks_cases hlu with hu | hu
      · change u = v + 1 at hu
        subst u
        have hi (s : ZMod m) :
            ∑ t : ZMod m, cwRouted m rate s t (v, v + 1) =
              cwRouted m rate s (s + 1) (v, v + 1) := by
          simp only [cwRouted, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simpa [hi, cwRouted_plus hm, ringCap, x] using hplus
      · change u = v - 1 at hu
        subst u
        have hi (s : ZMod m) :
            ∑ t : ZMod m, cwRouted m rate s t (v, v - 1) =
              cwRouted m rate s (s + 1) (v, v - 1) := by
          simp only [cwRouted, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hi, cwRouted_minus hm]
        simp only [ringCap, ring_minus_ne_plus hm, if_false, ↓reduceIte]
        have hh : (∑ s : ZMod m, if v = s + 1 then 0 else (1 - x) * rate) =
            ((m : ℝ) - 1) * ((1 - x) * rate) := by
          let a := (1 - x) * rate
          have he (s : ZMod m) : (if v = s + 1 then 0 else a) =
              a - (if s = v - 1 then a else 0) := by
            have : v = s + 1 ↔ s = v - 1 := by constructor <;> intro h <;> linear_combination -h
            by_cases h : s = v - 1 <;> simp [this, h]
          change (∑ s : ZMod m, if v = s + 1 then 0 else a) = ((m : ℝ) - 1) * a
          simp_rw [he]
          simp [Finset.sum_sub_distrib, ZMod.card, sub_mul]
        exact hh.le.trans hminus

/-- Every symmetric pseudometric test of the unit ring permits clockwise rate `2`. -/
theorem clockwiseRing_symmetric_two (hm : 3 ≤ m) :
    PassesSymmetricMetricTests (ringLinks m) {ringCap m 1 1} (clockwiseDemand m 2) := by
  intro d hd
  have hs : quasimetricSupport (ringLinks m) {ringCap m 1 1} d =
      quasimetricService (ringLinks m) d (ringCap m 1 1) := by
    simp [quasimetricSupport]
  rw [clockwiseDemand_work, hs, clockwiseRing_service hm]
  have hsum : (∑ v : ZMod m, d.dist v (v - 1)) = ∑ v : ZMod m, d.dist v (v + 1) := by
    refine Fintype.sum_equiv (Equiv.addRight (-1)) _ _ fun v => ?_
    simpa [sub_eq_add_neg] using hd v (v - 1)
  rw [hsum, two_mul]

theorem clockwiseRing_gap (hm : 3 ≤ m) :
    Nonempty (MultiCommodityFlow (ringLinks m) (ringCap m 1 1)
      (clockwiseDemand m ((m : ℝ) / ((m : ℝ) - 1)))) ∧
    PassesSymmetricMetricTests (ringLinks m) {ringCap m 1 1} (clockwiseDemand m 2) ∧
    (m : ℝ) / ((m : ℝ) - 1) < 2 ∧
    2 / ((m : ℝ) / ((m : ℝ) - 1)) = 2 * ((m : ℝ) - 1) / (m : ℝ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  refine ⟨(clockwiseRing_feasible_iff hm _ (div_nonneg hm0.le hm1.le)).2 le_rfl,
    clockwiseRing_symmetric_two hm, (div_lt_iff₀ hm1).2 (by linarith), ?_⟩
  field_simp

theorem clockwiseRing_gap_tendsto :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2)
  have he : ∀ᶠ n : ℕ in atTop, (2 : ℝ) - 2 / (n : ℝ) = 2 * ((n : ℝ) - 1) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  simpa only [sub_zero] using h.congr' he

open Lean Elab Command in
run_cmd do
  for n in [``clockwiseRing_feasible_iff, ``clockwiseRing_symmetric_two,
      ``clockwiseRing_gap, ``clockwiseRing_gap_tendsto] do
    let axioms ← Lean.collectAxioms n
    let bad := axioms.filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      throwError "{n} depends on disallowed axioms {bad.toList}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
