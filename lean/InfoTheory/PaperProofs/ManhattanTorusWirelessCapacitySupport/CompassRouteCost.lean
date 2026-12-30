import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationCollapse

/-! The exact minimum cost of a compass route on the Manhattan torus. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric)

/-- The displacement of a sequence of one-hop compass steps. -/
def compassRouteDisplacement (m : ℕ) (route : List (Fin 4)) : ZMod m × ZMod m :=
  (route.map (manhattanStep m)).sum

/-- The endpoint of a compass route starting at the specified node. -/
def compassRouteEnd (m : ℕ) (s : ZMod m × ZMod m) (route : List (Fin 4)) :
    ZMod m × ZMod m :=
  s + compassRouteDisplacement m route

/-- Additive directional edge costs along a route. -/
noncomputable def compassRouteCost (w : Fin 4 → ℝ) (route : List (Fin 4)) : ℝ :=
  (route.map w).sum

/-- The cheaper of the forward and backward runs around a circular axis. -/
noncomputable def compassAxisCost {m : ℕ} (wp wn : ℝ) (x : ZMod m) : ℝ :=
  min (wp * (x.val : ℝ)) (wn * ((m - x.val : ℕ) : ℝ))

/-- The explicit directional distance for the modular displacement from s to t. -/
noncomputable def compassWrapCost (m : ℕ) (w : Fin 4 → ℝ) (s t : ZMod m × ZMod m) : ℝ :=
  compassAxisCost (w 0) (w 1) (t.1 - s.1) +
    compassAxisCost (w 2) (w 3) (t.2 - s.2)

theorem compassRoute_step_link (m : ℕ) [NeZero m] (s : ZMod m × ZMod m) (d : Fin 4) :
    (s, s + manhattanStep m d) ∈ directionLinks (manhattanStep m) :=
  (mem_directionLinks (manhattanStep m) _).mpr ⟨d, rfl⟩

private theorem compassRouteDisplacement_append (m : ℕ) (p q : List (Fin 4)) :
    compassRouteDisplacement m (p ++ q) =
      compassRouteDisplacement m p + compassRouteDisplacement m q := by
  simp only [compassRouteDisplacement, List.map_append, List.sum_append]

private theorem compassRouteCost_append (w : Fin 4 → ℝ) (p q : List (Fin 4)) :
    compassRouteCost w (p ++ q) = compassRouteCost w p + compassRouteCost w q := by
  simp only [compassRouteCost, List.map_append, List.sum_append]

theorem compassRouteEnd_append (m : ℕ) (s : ZMod m × ZMod m) (p q : List (Fin 4)) :
    compassRouteEnd m s (p ++ q) = compassRouteEnd m (compassRouteEnd m s p) q := by
  simp only [compassRouteEnd, compassRouteDisplacement_append, add_assoc]

private theorem compassRouteDisplacement_counts (m : ℕ) (p : List (Fin 4)) :
    compassRouteDisplacement m p =
      ((p.count 0 : ZMod m) - (p.count 1 : ZMod m),
        (p.count 2 : ZMod m) - (p.count 3 : ZMod m)) := by
  induction p with
  | nil => simp [compassRouteDisplacement]; rfl
  | cons d p ih =>
    change manhattanStep m d + compassRouteDisplacement m p = _
    rw [ih]
    fin_cases d <;> apply Prod.ext <;>
      norm_num [List.count_cons, manhattanStep, Nat.cast_add] <;> abel

private theorem compassRouteCost_counts (w : Fin 4 → ℝ) (p : List (Fin 4)) :
    compassRouteCost w p =
      (w 0 * (p.count 0 : ℝ) + w 1 * (p.count 1 : ℝ)) +
        (w 2 * (p.count 2 : ℝ) + w 3 * (p.count 3 : ℝ)) := by
  induction p with
  | nil => simp [compassRouteCost]
  | cons d p ih =>
    change w d + compassRouteCost w p = _
    rw [ih]
    fin_cases d <;> norm_num [List.count_cons, Nat.cast_add] <;> ring

private theorem axisCost_le_counts {m : ℕ} [NeZero m] {wp wn : ℝ}
    (hp : 0 ≤ wp) (hn : 0 ≤ wn) (x : ZMod m) (p n : ℕ)
    (h : (p : ZMod m) - (n : ZMod m) = x) :
    compassAxisCost wp wn x ≤ wp * (p : ℝ) + wn * (n : ℝ) := by
  unfold compassAxisCost
  by_cases hx : x = 0
  · calc
      _ ≤ wp * (x.val : ℝ) := min_le_left _ _
      _ = 0 := by simp [hx]
      _ ≤ _ := add_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (mul_nonneg hn (Nat.cast_nonneg _))
  by_cases hpn : n ≤ p
  · have hcast : ((p - n : ℕ) : ZMod m) = x := by
      rwa [Nat.cast_sub hpn]
    have hval : x.val = (p - n) % m := by rw [← hcast, ZMod.val_natCast]
    have hle : x.val ≤ p := by
      rw [hval]
      exact (Nat.mod_le _ _).trans (Nat.sub_le _ _)
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hp).trans
        (le_add_of_nonneg_right (mul_nonneg hn (Nat.cast_nonneg _))))
  · have hnp : p ≤ n := by omega
    have hcast : ((n - p : ℕ) : ZMod m) = -x := by
      rw [Nat.cast_sub hnp, ← h]
      abel
    have hneg : (-x).val = m - x.val := by simp only [ZMod.neg_val, if_neg hx]
    have hval : m - x.val = (n - p) % m :=
      hneg.symm.trans (by rw [← hcast, ZMod.val_natCast])
    have hle : m - x.val ≤ n := by
      rw [hval]
      exact (Nat.mod_le _ _).trans (Nat.sub_le _ _)
    exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hn).trans
        (le_add_of_nonneg_left (mul_nonneg hp (Nat.cast_nonneg _))))

/-- Every compass walk has cost at least the explicit two-axis wraparound
formula. Each axis is bounded using the net signed number of its own steps. -/
theorem compassWrapCost_le_routeCost (m : ℕ) [NeZero m] (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (s t : ZMod m × ZMod m) (p : List (Fin 4)) (hp : compassRouteEnd m s p = t) :
    compassWrapCost m w s t ≤ compassRouteCost w p := by
  have hd : compassRouteDisplacement m p = t - s := by
    change s + compassRouteDisplacement m p = t at hp
    rw [← hp]
    abel
  rw [compassRouteDisplacement_counts] at hd
  rw [compassRouteCost_counts]
  exact add_le_add
    (axisCost_le_counts (hw 0) (hw 1) _ _ _ (congrArg Prod.fst hd))
    (axisCost_le_counts (hw 2) (hw 3) _ _ _ (congrArg Prod.snd hd))

private noncomputable def cheapestAxisRun {m : ℕ} (w : Fin 4 → ℝ) (forward backward : Fin 4)
    (x : ZMod m) : List (Fin 4) :=
  if w forward * (x.val : ℝ) ≤ w backward * ((m - x.val : ℕ) : ℝ)
  then List.replicate x.val forward else List.replicate (m - x.val) backward

private theorem cheapestAxisRun_cost {m : ℕ} (w : Fin 4 → ℝ) (forward backward : Fin 4)
    (x : ZMod m) :
    compassRouteCost w (cheapestAxisRun w forward backward x) =
      compassAxisCost (w forward) (w backward) x := by
  unfold cheapestAxisRun compassAxisCost
  split
  next h => simp [compassRouteCost, min_eq_left h, mul_comm]
  next h => simp [compassRouteCost, min_eq_right (le_of_not_ge h), mul_comm]

private theorem backward_axis_displacement {m : ℕ} [NeZero m] (x : ZMod m) :
    -((m - x.val : ℕ) : ZMod m) = x := by
  rw [Nat.cast_sub x.val_le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

private theorem compassRouteDisplacement_replicate (m : ℕ) (n : ℕ) (d : Fin 4) :
    compassRouteDisplacement m (List.replicate n d) = n • manhattanStep m d := by
  simp only [compassRouteDisplacement, List.map_replicate, List.sum_replicate]

private theorem cheapestHorizontalRun_displacement {m : ℕ} [NeZero m] (w : Fin 4 → ℝ)
    (x : ZMod m) :
    compassRouteDisplacement m (cheapestAxisRun w 0 1 x) = (x, 0) := by
  unfold cheapestAxisRun
  split
  · rw [compassRouteDisplacement_replicate]
    apply Prod.ext
    · change x.val • (1 : ZMod m) = x
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change x.val • (0 : ZMod m) = 0
      exact nsmul_zero _
  · rw [compassRouteDisplacement_replicate]
    apply Prod.ext
    · change (m - x.val) • (-1 : ZMod m) = x
      simpa only [nsmul_eq_mul, mul_neg, mul_one] using backward_axis_displacement x
    · change (m - x.val) • (0 : ZMod m) = 0
      exact nsmul_zero _

private theorem cheapestVerticalRun_displacement {m : ℕ} [NeZero m] (w : Fin 4 → ℝ)
    (y : ZMod m) :
    compassRouteDisplacement m (cheapestAxisRun w 2 3 y) = (0, y) := by
  unfold cheapestAxisRun
  split
  · rw [compassRouteDisplacement_replicate]
    apply Prod.ext
    · change y.val • (0 : ZMod m) = 0
      exact nsmul_zero _
    · change y.val • (1 : ZMod m) = y
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · rw [compassRouteDisplacement_replicate]
    apply Prod.ext
    · change (m - y.val) • (0 : ZMod m) = 0
      exact nsmul_zero _
    · change (m - y.val) • (-1 : ZMod m) = y
      simpa only [nsmul_eq_mul, mul_neg, mul_one] using backward_axis_displacement y

/-- The route taking a least-cost direction separately on each axis. -/
noncomputable def shortestCompassRoute (m : ℕ) (w : Fin 4 → ℝ)
    (s t : ZMod m × ZMod m) : List (Fin 4) :=
  cheapestAxisRun w 0 1 (t.1 - s.1) ++ cheapestAxisRun w 2 3 (t.2 - s.2)

theorem shortestCompassRoute_attains (m : ℕ) [NeZero m] (w : Fin 4 → ℝ)
    (s t : ZMod m × ZMod m) :
    compassRouteEnd m s (shortestCompassRoute m w s t) = t ∧
      compassRouteCost w (shortestCompassRoute m w s t) = compassWrapCost m w s t := by
  constructor
  · rw [compassRouteEnd, shortestCompassRoute, compassRouteDisplacement_append,
      cheapestHorizontalRun_displacement, cheapestVerticalRun_displacement]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add] <;> abel
  · simp only [shortestCompassRoute, compassRouteCost_append,
      cheapestAxisRun_cost, compassWrapCost]

/-- The wraparound formula is the minimum cost among all routes between the
specified endpoints, with the two-run witness attaining it. -/
theorem compassWrapCost_isLeast (m : ℕ) [NeZero m] (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (s t : ZMod m × ZMod m) :
    IsLeast {z : ℝ | ∃ p : List (Fin 4), compassRouteEnd m s p = t ∧ compassRouteCost w p = z}
      (compassWrapCost m w s t) := by
  refine ⟨⟨shortestCompassRoute m w s t, shortestCompassRoute_attains m w s t⟩, ?_⟩
  rintro z ⟨p, hp, rfl⟩
  exact compassWrapCost_le_routeCost m w hw s t p hp

/-- The minimum route cost is a directed quasimetric for nonnegative edge
costs. Concatenation supplies its triangle inequality. -/
noncomputable def manhattanCompassQuasimetric (m : ℕ) [NeZero m]
    (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) : DirectedQuasimetric (ZMod m × ZMod m) where
  dist := compassWrapCost m w
  dist_self s := by
    have hzero (a b : ℝ) (hb : 0 ≤ b) : compassAxisCost a b (0 : ZMod m) = 0 := by
      simp only [compassAxisCost, ZMod.val_zero, Nat.cast_zero, mul_zero, Nat.sub_zero]
      exact min_eq_left (mul_nonneg hb (Nat.cast_nonneg _))
    simp only [compassWrapCost, sub_self, hzero _ _ (hw 1), hzero _ _ (hw 3), add_zero]
  dist_nonneg s t := add_nonneg
    (le_min (mul_nonneg (hw 0) (Nat.cast_nonneg _)) (mul_nonneg (hw 1) (Nat.cast_nonneg _)))
    (le_min (mul_nonneg (hw 2) (Nat.cast_nonneg _)) (mul_nonneg (hw 3) (Nat.cast_nonneg _)))
  dist_triangle s t u := by
    have hp := shortestCompassRoute_attains m w s t
    have hq := shortestCompassRoute_attains m w t u
    have h := compassWrapCost_le_routeCost m w hw s u
      (shortestCompassRoute m w s t ++ shortestCompassRoute m w t u) (by
        rw [compassRouteEnd_append, hp.1, hq.1])
    simpa only [compassRouteCost_append, hp.2, hq.2] using h

theorem compassWrapCost_le_step (m : ℕ) [NeZero m] (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (s : ZMod m × ZMod m) (d : Fin 4) :
    compassWrapCost m w s (s + manhattanStep m d) ≤ w d := by
  have h := compassWrapCost_le_routeCost m w hw s (s + manhattanStep m d) [d] (by
    simp [compassRouteEnd, compassRouteDisplacement])
  simpa [compassRouteCost] using h

open Lean Elab Command in
run_cmd do
  for n in [``compassRoute_step_link, ``compassRouteEnd_append, ``compassWrapCost_le_routeCost,
      ``shortestCompassRoute_attains, ``compassWrapCost_isLeast, ``manhattanCompassQuasimetric,
      ``compassWrapCost_le_step] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
