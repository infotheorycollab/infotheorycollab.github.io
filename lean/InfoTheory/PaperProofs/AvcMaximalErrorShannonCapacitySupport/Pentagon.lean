import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Main
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphCap
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InfoBounds
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Count

/-!
# The pentagon with erasures

Inputs are the vertices of the 5-cycle; the jammer picks one of the two incident edges, which is
delivered with probability `1 - ε` and erased otherwise.
-/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

/-- Edge `e` stands for `{e, e + 1}`.  State `false` reveals edge `x`, state `true` edge `x - 1`;
`none` is the erasure. -/
noncomputable def pentagonErasure (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    AVC Bool (ZMod 5) (Option (ZMod 5)) := fun s =>
  { trans := fun x y => match y with
      | none => ε
      | some e => if e = (if s then x - 1 else x) then 1 - ε else 0
    nonneg := fun x y => by
      cases y with
      | none => exact h0
      | some e =>
        try dsimp only
        split_ifs <;> linarith
    sum_one := fun x => by
      rw [Fintype.sum_option]
      simp }

variable {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)

lemma pent_hull {x : ZMod 5} {v : Option (ZMod 5) → ℝ}
    (hv : v ∈ rowHull (pentagonErasure ε h0 h1.le) x) :
    v none = ε ∧ ∀ e, e ≠ x → e ≠ x - 1 → v (some e) = 0 := by
  obtain ⟨q, _, hq1, hq⟩ := mem_rowHull_iff hv
  constructor
  · rw [hq]
    change ∑ s, q s * ε = ε
    rw [← Finset.sum_mul, hq1, one_mul]
  · intro e he he'
    rw [hq]
    refine Finset.sum_eq_zero fun s _ => ?_
    change q s * (if e = (if s then x - 1 else x) then 1 - ε else 0) = 0
    cases s <;> simp [he, he']

lemma pent_graph : hullGraph (pentagonErasure ε h0 h1.le) = cycleGraph 5 := by
  ext x x'
  change (x ≠ x' ∧ _) ↔ (x ≠ x' ∧ (x - x' = 1 ∨ x' - x = 1))
  refine and_congr_right fun hne => ⟨?_, ?_⟩
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨a1, a2⟩ := pent_hull h0 h1 hv
    obtain ⟨_, b2⟩ := pent_hull h0 h1 hv'
    by_contra hcon
    push Not at hcon
    have hall : ∀ e, v (some e) = 0 := by
      intro e
      by_cases c1 : e = x
      · subst c1
        exact b2 _ hne fun h => hcon.2 (by rw [h]; ring)
      · by_cases c2 : e = x - 1
        · refine b2 _ (fun h => hcon.1 (by rw [← h, c2]; ring)) fun h => hne ?_
          have := c2.symm.trans h
          exact sub_left_injective this
        · exact a2 e c1 c2
    have hsum := (rowHull_prob hv).2
    rw [Fintype.sum_option, a1] at hsum
    simp [hall] at hsum
    linarith
  · have hrow : ∀ z : ZMod 5, (pentagonErasure ε h0 h1.le true).trans z =
        (pentagonErasure ε h0 h1.le false).trans (z - 1) := by
      intro z; funext y; cases y <;> simp [pentagonErasure]
    rintro (h | h)
    · refine ⟨_, row_mem_rowHull _ true x, ?_⟩
      rw [hrow, show x - 1 = x' by rw [← h]; ring]
      exact row_mem_rowHull _ false x'
    · refine ⟨_, ?_, row_mem_rowHull _ true x'⟩
      rw [hrow, show x' - 1 = x by rw [← h]; ring]
      exact row_mem_rowHull _ false x

lemma pent_info_upper (P : ProbDist (ZMod 5)) :
    rowConvexInfo (pentagonErasure ε h0 h1.le) P ≤ (1 - ε) * log2 (5 / 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set W := pentagonErasure ε h0 h1.le
  let V : ZMod 5 → Option (ZMod 5) → ℝ := fun x y =>
    1 / 2 * (W false).trans x y + 1 / 2 * (W true).trans x y
  have hV : ∀ x, V x ∈ rowHull W x := fun x => by
    have := (convex_rowHull W x) (row_mem_rowHull W false x) (row_mem_rowHull W true x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact this
  let q : Option (ZMod 5) → ℝ := fun y => match y with
    | none => ε
    | some _ => (1 - ε) / 5
  have hq5 : 0 < (1 - ε) / 5 := by linarith
  have h := infoNat_le_ref P (q := q) (fun x => (rowHull_prob (hV x)).1)
    (fun x => (rowHull_prob (hV x)).2)
    (fun y => by cases y; exacts [h0, hq5.le])
    (by rw [Fintype.sum_option]; simp [q, ZMod.card]; ring)
    (fun y hy x => by
      cases y with
      | none =>
        have : ε = 0 := hy
        change 1 / 2 * ε + 1 / 2 * ε = 0
        rw [this]; ring
      | some e => exact absurd hy hq5.ne')
  have hrow : ∀ x, ∑ y, V x y * (Real.log (V x y) - Real.log (q y)) =
      (1 - ε) * Real.log (5 / 2) := by
    intro x
    have hne : x ≠ x - 1 := by
      intro h; have : (1 : ZMod 5) = 0 := by linear_combination h
      exact absurd this (by decide)
    have hVs : ∀ e, V x (some e) = if e = x ∨ e = x - 1 then (1 - ε) / 2 else 0 := by
      intro e
      change 1 / 2 * (if e = x then 1 - ε else 0) + 1 / 2 * (if e = x - 1 then 1 - ε else 0) = _
      by_cases c1 : e = x
      · subst c1; simp [hne]; ring
      · by_cases c2 : e = x - 1
        · rw [if_neg c1, if_pos c2, if_pos (Or.inr c2)]; ring
        · rw [if_neg c1, if_neg c2, if_neg fun h => h.elim c1 c2]; ring
    have hlog : Real.log ((1 - ε) / 2) - Real.log ((1 - ε) / 5) = Real.log (5 / 2) := by
      rw [← Real.log_div (by linarith) hq5.ne']
      congr 1
      have : 1 - ε ≠ 0 := by linarith
      field_simp
    rw [Fintype.sum_option]
    have e1 : V x none * (Real.log (V x none) - Real.log (q none)) = 0 := by
      have : V x none = ε := by change 1 / 2 * ε + 1 / 2 * ε = ε; ring
      rw [this]; simp [q]
    have e2 : ∀ e, V x (some e) * (Real.log (V x (some e)) - Real.log (q (some e))) =
        if e = x ∨ e = x - 1 then (1 - ε) / 2 * Real.log (5 / 2) else 0 := by
      intro e
      rw [hVs]
      split_ifs
      · rw [← hlog]
      · simp
    rw [e1, Finset.sum_congr rfl fun e _ => e2 e, ← Finset.sum_filter, Finset.sum_const, zero_add,
      Finset.filter_or, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_filter]; intro e _ he he'; exact hne (he.symm.trans he'))]
    rw [card_filter_eq, card_filter_eq, nsmul_eq_mul]
    push_cast
    ring
  have hJ := rowConvexInfo_le_infoNat P hV
  simp only [hrow] at h
  rw [← Finset.sum_mul, P.sum_one, one_mul] at h
  have h2 : rowConvexInfo W P * Real.log 2 ≤ (1 - ε) * log2 (5 / 2) * Real.log 2 := by
    refine (hJ.trans h).trans (le_of_eq ?_)
    unfold log2; field_simp
  exact le_of_mul_le_mul_right h2 hl

lemma pent_info_lower :
    (1 - ε) * log2 (5 / 2) ≤ rowConvexInfo (pentagonErasure ε h0 h1.le) ProbDist.uniform := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set W := pentagonErasure ε h0 h1.le
  have hUx : ∀ x : ZMod 5, (ProbDist.uniform (α := ZMod 5)).pmf x = 1 / 5 := by
    intro x; simp [ProbDist.uniform, ZMod.card]
  refine le_csInf ⟨_, W false, fun x => row_mem_rowHull W _ x, rfl⟩ ?_
  rintro _ ⟨V, hV, rfl⟩
  let b : ZMod 5 → Option (ZMod 5) → ℝ := fun x y => match y with
    | none => 1
    | some e => if e = x ∨ e = x - 1 then 5 / 2 else 0
  have h := score_le_infoNat ProbDist.uniform (V := V.trans) (b := b) V.nonneg V.sum_one
    (fun x y => by
      cases y with
      | none => exact zero_le_one
      | some e => simp only [b]; split_ifs <;> norm_num)
    (fun x y _ hy => by
      cases y with
      | none => exact one_ne_zero
      | some e =>
        simp only [b]
        rw [if_pos]
        · norm_num
        · by_contra hc
          push Not at hc
          exact hy ((pent_hull h0 h1 (hV x)).2 e hc.1 hc.2))
    (fun y => by
      cases y with
      | none => simp only [b, mul_one]; exact (ProbDist.uniform.sum_one).le
      | some e =>
        have hiff : ∀ x : ZMod 5, (e = x ∨ e = x - 1) ↔ (x = e ∨ x = e + 1) := by
          intro x; revert x; revert e; decide
        simp only [b, hUx, hiff]
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
          Finset.filter_or, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_filter]; intro x _ h h'
            exact absurd (h.symm.trans h')
              ((by decide : ∀ e : ZMod 5, ¬ e = e + 1) e))]
        rw [card_filter_eq, card_filter_eq, nsmul_eq_mul]
        norm_num)
  have hscore : ∑ x, ∑ y, (ProbDist.uniform (α := ZMod 5)).pmf x * V.trans x y * Real.log (b x y) =
      (1 - ε) * Real.log (5 / 2) := by
    have hx : ∀ x, ∑ y, V.trans x y * Real.log (b x y) = (1 - ε) * Real.log (5 / 2) := by
      intro x
      obtain ⟨a1, a2⟩ := pent_hull h0 h1 (hV x)
      have hs := V.sum_one x
      rw [Fintype.sum_option, a1] at hs
      rw [Fintype.sum_option]
      have e1 : ∀ e, V.trans x (some e) * Real.log (b x (some e)) =
          V.trans x (some e) * Real.log (5 / 2) := by
        intro e
        by_cases hc : e = x ∨ e = x - 1
        · simp only [b, if_pos hc]
        · push Not at hc
          rw [a2 e hc.1 hc.2]; simp
      rw [Finset.sum_congr rfl fun e _ => e1 e, ← Finset.sum_mul]
      simp only [b, Real.log_one, mul_zero, zero_add]
      congr 1; linarith
    simp only [mul_assoc, ← Finset.mul_sum, hx]
    rw [← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
  rw [hscore, ← mutualInfo_joint_mul_log] at h
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) hl
  unfold log2; field_simp

lemma pent_cycle_dist : ∀ u u' : ZMod 5, u ≠ u' →
    ¬ (u - u' = 1 ∨ u' - u = 1) ∨
      (2 * u ≠ 2 * u' ∧ ¬ (2 * u - 2 * u' = 1 ∨ 2 * u' - 2 * u = 1)) := by decide

lemma pent_two_mul : ∀ u a : ZMod 5, 2 * u = a ↔ u = 3 * a := by decide

/-- Balanced repetitions of the code `{(x, 2x)}`. -/
lemma pent_typeCapacity_lower :
    log2 5 / 2 ≤ typeCapacity (cycleGraph 5) (ProbDist.uniform (α := ZMod 5)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set U := ProbDist.uniform (α := ZMod 5) with hU
  have hUx : ∀ x : ZMod 5, U.pmf x = 1 / 5 := by
    intro x; simp [hU, ProbDist.uniform, ZMod.card]
  have hent : shannonEntropy U = log2 5 := by
    have := Known.shannonEntropy_uniform (α := ZMod 5)
    simpa [ZMod.card] using this
  have hr : ∀ r : ℕ, 0 < r → log2 5 / 2 - 5 * log2 ((r * 5 : ℕ) + 1 : ℝ) / ((r * 5 * 2 : ℕ) : ℝ) ≤
      typeCapacity (cycleGraph 5) U := by
    intro r hr
    have hn : 0 < r * 5 := by omega
    have hn2 : 0 < r * 5 * 2 := by omega
    let e5 : Fin 5 → ZMod 5 := id
    have hbase : empiricalType (by norm_num : 0 < 5) e5 = U := by
      refine type_eq_of_count _ fun a => ?_
      rw [hUx, typeCount_filter e5 a fun _ => inferInstance]
      have : (Finset.univ.filter fun i : Fin 5 => e5 i = a).card = 1 := by
        revert a; decide
      rw [this]; norm_num
    have hmem : U ∈ typesSet (ZMod 5) hn := by
      have := empiricalType_concat (by norm_num : 0 < 5) hn (fun _ : Fin r => e5) fun _ => hbase
      simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨_, this⟩
    let w : typeClass hn U → Fin (r * 5 * 2) → ZMod 5 := fun z =>
      concat fun j => ![(z : Fin (r * 5) → ZMod 5) j, 2 * (z : Fin (r * 5) → ZMod 5) j]
    have hsep : ∀ z z', z ≠ z' → ∃ i, w z i ≠ w z' i ∧ ¬ (cycleGraph 5).Adj (w z i) (w z' i) := by
      intro z z' hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h => hne (Subtype.ext h)
      rcases pent_cycle_dist _ _ hj with h | ⟨h2, h⟩
      · exact ⟨finProdFinEquiv (j, 0), by simpa [w, concat] using hj, fun hadj => h (by
          simpa [w, concat] using hadj.2)⟩
      · exact ⟨finProdFinEquiv (j, 1), by simpa [w, concat] using h2, fun hadj => h (by
          simpa [w, concat] using hadj.2)⟩
    obtain ⟨Cw, hCw, g1, g2⟩ := exists_image_indep w hsep
    have hcard : Cw.card = (typeClass hn U).card := by rw [g2]; simp
    have hge := typeClass_card_ge hn hmem
    have hpos : (0 : ℝ) < (typeClass hn U).card := lt_of_lt_of_le (by positivity) hge
    have hcode := le_typeCapacity_of_code (cycleGraph 5) (P := U) hn2 g1
      (by rw [← Finset.card_pos, hcard]; exact_mod_cast hpos) (by
        intro x hx
        obtain ⟨z, rfl⟩ := hCw x hx
        refine type_eq_of_count _ fun a => ?_
        rw [typeCount_concat]
        have hz : empiricalType hn (z : Fin (r * 5) → ZMod 5) = U := by
          simpa [typeClass] using z.2
        have hblock : ∀ j, (typeCount ![(z : Fin (r * 5) → ZMod 5) j,
            2 * (z : Fin (r * 5) → ZMod 5) j] a : ℝ) =
            (if (z : Fin (r * 5) → ZMod 5) j = a then (1 : ℝ) else 0) +
            (if (z : Fin (r * 5) → ZMod 5) j = 3 * a then (1 : ℝ) else 0) := by
          intro j
          rw [typeCount_sum _ _ fun _ => inferInstance, Fin.sum_univ_two]
          simp [pent_two_mul]
          congr
        have hc : ∀ c, ∑ j, (if (z : Fin (r * 5) → ZMod 5) j = c then (1 : ℝ) else 0) = r := by
          intro c
          have := count_eq_of_type hn hz c
          rw [typeCount_sum _ _ fun _ => inferInstance, hUx] at this
          push_cast at this
          rw [this]; ring
        rw [Finset.sum_congr rfl fun j _ => hblock j, Finset.sum_add_distrib, hc, hc, hUx]
        push_cast; ring)
    refine le_trans ?_ hcode
    rw [hcard]
    have h3 := log2_le_log2 (by positivity) hge
    have h4 : log2 ((((r * 5 : ℕ) : ℝ) + 1) ^ Fintype.card (ZMod 5))⁻¹ =
        -(5 * log2 (((r * 5 : ℕ) : ℝ) + 1)) := by
      unfold log2; rw [Real.log_inv, Real.log_pow, ZMod.card]; push_cast; ring
    have h5 : log2 ((((r * 5 : ℕ) : ℝ) + 1) ^ Fintype.card (ZMod 5))⁻¹ +
        ((r * 5 : ℕ) : ℝ) * shannonEntropy U ≤ log2 ((typeClass hn U).card : ℝ) := by
      refine le_trans (le_of_eq ?_) h3
      unfold log2
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]
      field_simp
    rw [h4, hent] at h5
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    push_cast at h5 ⊢
    linarith
  -- let the length grow
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  obtain ⟨n, hn, hn0⟩ := ((eventually_poly_le_exp 6 1
    (κ := γ * Real.log 2) (mul_pos hγ hl)).and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h := hr n hn0
  have h2 : 5 * log2 (((n * 5 : ℕ) : ℝ) + 1) / ((n * 5 * 2 : ℕ) : ℝ) ≤ γ := by
    have h3 : Real.log (((n * 5 : ℕ) : ℝ) + 1) ≤ γ * Real.log 2 * n := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ hn
      push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 : log2 (((n * 5 : ℕ) : ℝ) + 1) ≤ γ * n := by
      unfold log2; rw [div_le_iff₀ hl]; linarith
    push_cast at h4 ⊢
    nlinarith
  linarith

/-- **Pentagon with erasures.** The row-hull graph is the 5-cycle and the capacity is
`min{(1-ε) log₂(5/2), (1/2) log₂ 5}`. -/
theorem pentagon_capacity :
    hullGraph (pentagonErasure ε h0 h1.le) = cycleGraph 5 ∧
    avcDetMaxCapacity (pentagonErasure ε h0 h1.le) =
      min ((1 - ε) * log2 (5 / 2)) (log2 5 / 2) := by
  refine ⟨pent_graph h0 h1, ?_⟩
  have hΘ : log2 (shannonCapacity (cycleGraph 5)) = log2 5 / 2 := by
    rw [Known.shannonCapacity_cycle5]
    unfold log2; rw [Real.log_sqrt (by norm_num)]; ring
  obtain ⟨⟨P, hP⟩, hmax⟩ := capacity_isGreatest (pentagonErasure ε h0 h1.le)
  apply le_antisymm
  · rw [← hP]
    refine min_le_min (pent_info_upper h0 h1 P) ?_
    rw [pent_graph h0 h1, ← hΘ]
    exact typeCapacity_le_log_shannon _ P
  · refine le_trans ?_ (hmax ⟨ProbDist.uniform, rfl⟩)
    refine min_le_min (pent_info_lower h0 h1) ?_
    rw [pent_graph h0 h1]
    exact pent_typeCapacity_lower

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
