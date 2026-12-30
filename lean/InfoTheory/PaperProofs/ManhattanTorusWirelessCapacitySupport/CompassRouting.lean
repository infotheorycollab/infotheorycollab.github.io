import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeparation

/-! Routing the canonical compass loads on the Manhattan torus, and the
converse for arbitrary feasible multicommodity flows. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (MultiCommodityFlow quasimetric_necessity)

/-- The four compass links have distinct endpoints on tori of side at least three. -/
theorem manhattanStep_injective (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (manhattanStep m) := by
  have hone : (1 : ZMod m).val = 1 :=
    ZMod.val_one'' (by omega : m ≠ 1)
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hone, ZMod.val_zero] at hv
    omega
  have h1n : (1 : ZMod m) ≠ -1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hone, ZMod.neg_val, if_neg h10, hone] at hv
    omega
  have hn0 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h10
  intro d e h
  fin_cases d <;> fin_cases e <;>
    simp [manhattanStep, Prod.mk.injEq, h10, h10.symm, h1n, h1n.symm, hn0, hn0.symm] at h ⊢

section Count

variable {V D : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [DecidableEq D]

/-- The number of traversals of a given directed link in a compass walk. -/
def routeLinkCount (step : D → V) : V → List D → V × V → ℕ
  | _, [], _ => 0
  | s, d :: p, l =>
      (if l = (s, s + step d) then 1 else 0) + routeLinkCount step (s + step d) p l

theorem routeLinkCount_eq_zero {step : D → V} {l : V × V}
    (hl : ∀ d, l.2 ≠ l.1 + step d) (s : V) (p : List D) :
    routeLinkCount step s p l = 0 := by
  induction p generalizing s with
  | nil => rfl
  | cons d p ih =>
    have hne : l ≠ (s, s + step d) := by
      rintro rfl
      exact hl d rfl
    simp [routeLinkCount, hne, ih]

private theorem linkIndicator_row (s t v : V) :
    (∑ u : V, if (v, u) = (s, t) then (1 : ℝ) else 0) = if v = s then 1 else 0 := by
  by_cases h : v = s <;> simp [Prod.mk.injEq, h]

private theorem linkIndicator_column (s t v : V) :
    (∑ u : V, if (u, v) = (s, t) then (1 : ℝ) else 0) = if v = t then 1 else 0 := by
  by_cases h : v = t <;> simp [Prod.mk.injEq, h]

theorem routeLinkCount_balance (step : D → V) (s : V) (p : List D) (v : V) :
    (∑ u, (routeLinkCount step s p (v, u) : ℝ)) -
      (∑ u, (routeLinkCount step s p (u, v) : ℝ)) =
      (if v = s then 1 else 0) - (if v = s + (p.map step).sum then 1 else 0) := by
  induction p generalizing s with
  | nil => simp [routeLinkCount]
  | cons d p ih =>
    simp only [routeLinkCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, linkIndicator_row, linkIndicator_column, List.map_cons,
      List.sum_cons, ← add_assoc]
    linarith [ih (s + step d)]

private theorem linkIndicator_sum_sources (step : D → V) (hinj : Function.Injective step)
    (v : V) (d e : D) :
    (∑ s : V, if (v, v + step d) = (s, s + step e) then (1 : ℝ) else 0) =
      if e = d then 1 else 0 := by
  rw [Finset.sum_eq_single v]
  · by_cases h : e = d
    · subst e
      simp
    · have he : step d ≠ step e := fun hh => h (hinj hh).symm
      simp [Prod.mk.injEq, he, h]
  · intro s _ hs
    simp [Prod.mk.injEq, Ne.symm hs]
  · simp

theorem routeLinkCount_sum_sources (step : D → V) (hinj : Function.Injective step)
    (v : V) (d : D) (p : List D) :
    (∑ s : V, (routeLinkCount step s p (v, v + step d) : ℝ)) = (p.count d : ℝ) := by
  induction p with
  | nil => simp [routeLinkCount]
  | cons e p ih =>
    have hs :
        (∑ s : V, (routeLinkCount step (s + step e) p (v, v + step d) : ℝ)) =
          ∑ s : V, (routeLinkCount step s p (v, v + step d) : ℝ) :=
      Fintype.sum_equiv (Equiv.addRight (step e)) _ _ (fun _ => rfl)
    simp only [routeLinkCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, linkIndicator_sum_sources step hinj, hs, ih,
      List.count_cons, beq_iff_eq, add_comm]

end Count

private def axisPolicyRun {m : ℕ} (x : ZMod m) (forward backward : Fin 4) (b : Bool) :
    List (Fin 4) :=
  if b || decide (x.val = 0) then List.replicate x.val forward
  else List.replicate (m - x.val) backward

private def policySteps (m : ℕ) (δ : ZMod m × ZMod m) (b : Bool × Bool) : List (Fin 4) :=
  axisPolicyRun δ.1 0 1 b.1 ++ axisPolicyRun δ.2 2 3 b.2

private theorem policySteps_count (m : ℕ) (δ : ZMod m × ZMod m)
    (b : Bool × Bool) (d : Fin 4) :
    ((policySteps m δ b).count d : ℝ) = offsetLoad m δ b d := by
  unfold policySteps axisPolicyRun offsetLoad
  generalize (b.1 || decide (δ.1.val = 0)) = x
  generalize (b.2 || decide (δ.2.val = 0)) = y
  cases x <;> cases y <;> fin_cases d <;>
    norm_num [List.count_append, List.count_replicate]

private theorem backwardDisplacement {m : ℕ} [NeZero m] (x : ZMod m) :
    -((m - x.val : ℕ) : ZMod m) = x := by
  rw [Nat.cast_sub x.val_le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

private theorem policy_horizontal_displacement (m : ℕ) [NeZero m] (x : ZMod m) (b : Bool) :
    ((axisPolicyRun x 0 1 b).map (manhattanStep m)).sum = (x, 0) := by
  unfold axisPolicyRun
  split
  · simp only [List.map_replicate, List.sum_replicate]
    apply Prod.ext
    · change x.val • (1 : ZMod m) = x
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · exact nsmul_zero _
  · simp only [List.map_replicate, List.sum_replicate]
    apply Prod.ext
    · change (m - x.val) • (-1 : ZMod m) = x
      simpa only [nsmul_eq_mul, mul_neg, mul_one] using backwardDisplacement x
    · exact nsmul_zero _

private theorem policy_vertical_displacement (m : ℕ) [NeZero m] (y : ZMod m) (b : Bool) :
    ((axisPolicyRun y 2 3 b).map (manhattanStep m)).sum = (0, y) := by
  unfold axisPolicyRun
  split
  · simp only [List.map_replicate, List.sum_replicate]
    apply Prod.ext
    · exact nsmul_zero _
    · change y.val • (1 : ZMod m) = y
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · simp only [List.map_replicate, List.sum_replicate]
    apply Prod.ext
    · exact nsmul_zero _
    · change (m - y.val) • (-1 : ZMod m) = y
      simpa only [nsmul_eq_mul, mul_neg, mul_one] using backwardDisplacement y

private theorem policySteps_displacement (m : ℕ) [NeZero m] (δ : ZMod m × ZMod m)
    (b : Bool × Bool) :
    ((policySteps m δ b).map (manhattanStep m)).sum = δ := by
  rw [policySteps, List.map_append, List.sum_append,
    policy_horizontal_displacement, policy_vertical_displacement]
  apply Prod.ext <;> simp

section DirectionFlow

variable {V D : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The uniform load in each direction when every source of the same
displacement uses the same walk. -/
noncomputable def directionWalkLoad (rate : V → ℝ) (route : V → List D) (d : D) : ℝ :=
  ∑ δ, rate δ * (route δ).count d

private noncomputable def directionWalkFlow (step : D → V) (rate : V → ℝ)
    (route : V → List D) (s t : V) (l : V × V) : ℝ :=
  rate (t - s) * (routeLinkCount step s (route (t - s)) l : ℝ)

/-- Linkwise realization of a directional load bound by a multicommodity flow.
Capacities may be arbitrary outside the directed link set. -/
def RealizesDirectionLoad (step : D → V) (rate : V → ℝ) (load : D → ℝ) : Prop :=
  ∃ c : (V × V) → ℝ,
    (∀ v d, c (v, v + step d) ≤ load d) ∧
    Nonempty (MultiCommodityFlow (directionLinks step) c (fun s t => rate (t - s)))

/-- Walk counts yield a feasible directional load whenever each walk reaches
its specified relative destination. -/
theorem directionWalkLoad_realized (step : D → V) (hinj : Function.Injective step)
    (rate : V → ℝ) (hrate : ∀ δ, 0 ≤ rate δ) (route : V → List D)
    (hend : ∀ δ, ((route δ).map step).sum = δ) :
    RealizesDirectionLoad step rate (directionWalkLoad rate route) := by
  let c := fun l => ∑ s, ∑ t, directionWalkFlow step rate route s t l
  have hcap (v : V) (d : D) : c (v, v + step d) = directionWalkLoad rate route d := by
    let l := (v, v + step d)
    have hs (s : V) :
        (∑ t, directionWalkFlow step rate route s t l) =
          ∑ δ, rate δ * (routeLinkCount step s (route δ) l : ℝ) :=
      Fintype.sum_equiv (Equiv.subRight s) _ _ (fun _ => rfl)
    change (∑ s, ∑ t, directionWalkFlow step rate route s t l) = _
    simp_rw [hs]
    rw [Finset.sum_comm]
    simp only [directionWalkLoad, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by rw [routeLinkCount_sum_sources step hinj]
  refine ⟨c, fun v d => (hcap v d).le, ⟨{
    flow := directionWalkFlow step rate route
    flow_nonneg := ?_
    flow_support := ?_
    conservation := ?_
    cap_bound := fun _ _ => le_rfl }⟩⟩
  · intro s t l
    exact mul_nonneg (hrate _) (Nat.cast_nonneg _)
  · intro s t l hl
    have hnot (d : D) : l.2 ≠ l.1 + step d :=
      fun h => hl ((mem_directionLinks step l).mpr ⟨d, h⟩)
    simp [directionWalkFlow, routeLinkCount_eq_zero hnot]
  · intro s t v
    simp only [directionWalkFlow, ← Finset.mul_sum, ← mul_sub, routeLinkCount_balance, hend]
    have ht : s + (t - s) = t := by abel
    rw [ht]
    simp only [mul_sub, mul_ite, mul_one, mul_zero]

theorem realizesDirectionLoad_convex (step : D → V) (rate : V → ℝ) :
    Convex ℝ {load | RealizesDirectionLoad step rate load} := by
  rintro x ⟨c₁, hc₁, ⟨F₁⟩⟩ y ⟨c₂, hc₂, ⟨F₂⟩⟩ a b ha hb hab
  refine ⟨fun l => a*c₁ l + b*c₂ l, fun v d =>
    add_le_add (mul_le_mul_of_nonneg_left (hc₁ v d) ha) (mul_le_mul_of_nonneg_left (hc₂ v d) hb),
    ⟨{
      flow := fun s t l => a*F₁.flow s t l + b*F₂.flow s t l
      flow_nonneg := ?_
      flow_support := ?_
      conservation := ?_
      cap_bound := ?_ }⟩⟩
  · intro s t l
    exact add_nonneg (mul_nonneg ha (F₁.flow_nonneg s t l)) (mul_nonneg hb (F₂.flow_nonneg s t l))
  · intro s t l hl
    simp only [F₁.flow_support s t l hl, F₂.flow_support s t l hl, mul_zero, add_zero]
  · intro s t v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination a * F₁.conservation s t v + b * F₂.conservation s t v +
      ((if v = s then rate (t - s) else 0) - (if v = t then rate (t - s) else 0)) * hab
  · intro l hl
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (F₁.cap_bound l hl) ha)
      (mul_le_mul_of_nonneg_left (F₂.cap_bound l hl) hb)

end DirectionFlow

abbrev RealizesCompassLoad (m : ℕ) [NeZero m] (rate : ZMod m × ZMod m → ℝ)
    (load : Fin 4 → ℝ) : Prop :=
  RealizesDirectionLoad (manhattanStep m) rate load

/-- Routing each commodity along its selected two runs yields its compass load. -/
theorem compassPolicyLoad_realized (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (rate : ZMod m × ZMod m → ℝ) (hrate : ∀ δ, 0 ≤ rate δ)
    (p : ZMod m × ZMod m → Bool × Bool) :
    RealizesCompassLoad m rate (compassPolicyLoad m rate p) := by
  have hload : directionWalkLoad rate (fun δ => policySteps m δ (p δ)) = compassPolicyLoad m rate p := by
    funext d
    simp only [directionWalkLoad, compassPolicyLoad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      policySteps_count]
  rw [← hload]
  exact directionWalkLoad_realized (manhattanStep m) (manhattanStep_injective m hm) rate hrate
    (fun δ => policySteps m δ (p δ)) (fun δ => policySteps_displacement m δ (p δ))

/-- Convex combinations of the canonical loads are realized by splitting
each commodity between the corresponding normalized routes. -/
theorem compassLoadRegion_realized (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (rate : ZMod m × ZMod m → ℝ) (hrate : ∀ δ, 0 ≤ rate δ)
    {load : Fin 4 → ℝ} (hload : load ∈ compassLoadRegion m rate) :
    RealizesCompassLoad m rate load := by
  have hsubset : Set.range (compassPolicyLoad m rate) ⊆
      {load | RealizesCompassLoad m rate load} := by
    rintro _ ⟨p, rfl⟩
    exact compassPolicyLoad_realized m hm rate hrate p
  exact convexHull_min hsubset (realizesDirectionLoad_convex (manhattanStep m) rate) hload

private def compassLinkEmbedding (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    ((ZMod m × ZMod m) × Fin 4) ↪ ((ZMod m × ZMod m) × (ZMod m × ZMod m)) where
  toFun p := (p.1, p.1 + manhattanStep m p.2)
  inj' := by
    rintro ⟨u, d⟩ ⟨v, e⟩ h
    have h₁ : u = v := congrArg Prod.fst h
    subst v
    have h₂ : u + manhattanStep m d = u + manhattanStep m e := congrArg Prod.snd h
    exact Prod.ext rfl (manhattanStep_injective m hm (add_left_cancel h₂))

private theorem compassLinks_eq_map (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    directionLinks (manhattanStep m) = Finset.univ.map (compassLinkEmbedding m hm) := by
  ext l
  rw [mem_directionLinks, Finset.mem_map]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨(l.1, d), Finset.mem_univ _, Prod.ext rfl hd.symm⟩
  · rintro ⟨⟨v, d⟩, _, rfl⟩
    exact ⟨d, rfl⟩

/-- The min-cost quasimetric gives the normalized compass inequality for
any feasible flow with constant service in each compass direction. -/
theorem compassDemandCost_le_of_flow (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (rate : ZMod m × ZMod m → ℝ) (w r : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ)
    (hc : ∀ v d, c (v, v + manhattanStep m d) = r d)
    (F : MultiCommodityFlow (directionLinks (manhattanStep m)) c (fun s t => rate (t - s))) :
    compassDemandCost m rate w ≤ compassDot w r := by
  let V := ZMod m × ZMod m
  let q := manhattanCompassQuasimetric m w hw
  have h := quasimetric_necessity F q
  have hdist (s t : V) : q.dist s t = compassWrapCost m w 0 (t - s) := by
    simp [q, manhattanCompassQuasimetric, compassWrapCost] <;> rfl
  have hL (s : V) : (∑ t : V, rate (t - s) * q.dist s t) = compassDemandCost m rate w := by
    simp_rw [hdist]
    exact Fintype.sum_equiv (Equiv.subRight s) _ _ (fun _ => rfl)
  have hcap (v : V) (d : Fin 4) : 0 ≤ c (v, v + manhattanStep m d) := by
    have hs : 0 ≤ ∑ s : V, ∑ t : V, F.flow s t (v, v + manhattanStep m d) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => F.flow_nonneg s t _
    exact hs.trans (F.cap_bound _ ((mem_directionLinks (manhattanStep m) _).mpr ⟨d, rfl⟩))
  have hR : (∑ l ∈ directionLinks (manhattanStep m), q.dist l.1 l.2 * c l) ≤
      ∑ v : V, compassDot w r := by
    rw [compassLinks_eq_map m hm, Finset.sum_map, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro d _
    change q.dist v (v + manhattanStep m d) * c (v, v + manhattanStep m d) ≤ w d * r d
    conv_rhs => rw [← hc v d]
    exact mul_le_mul_of_nonneg_right (compassWrapCost_le_step m w hw v d) (hcap v d)
  have htot : (∑ s : V, ∑ t : V, rate (t - s) * q.dist s t) ≤
      ∑ v : V, compassDot w r := h.trans hR
  simp_rw [hL] at htot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : V)⟩)
  exact le_of_mul_le_mul_left htot hp

/-- Proposition on translation-invariant demand, in node-arc flow form.
For the C_M Manhattan schedule family, feasible routing exists exactly when
each nonnegative compass weight satisfies the wraparound-cost inequality. -/
theorem manhattan_collision_feasible_iff_weighted_compass (m : ℕ) [NeZero m]
    (hm : 3 ≤ m) (M : ℕ) (rate : ZMod m × ZMod m → ℝ) (hrate : ∀ δ, 0 ≤ rate δ) :
    let step := manhattanStep m
    let L := directionLinks step
    let S := collisionScheduleServices step M
    let R := convexHull ℝ (compassService step '' S)
    (∃ c ∈ convexHull ℝ S, Nonempty (MultiCommodityFlow L c (fun s t => rate (t - s)))) ↔
      ∀ w : Fin 4 → ℝ, (∀ d, 0 ≤ w d) → compassDemandCost m rate w ≤ sSup (compassDot w '' R) := by
  dsimp only
  let step := manhattanStep m
  let S := collisionScheduleServices step M
  let R := convexHull ℝ (compassService step '' S)
  constructor
  · intro hf w hw
    obtain ⟨r, hr, c, hc, ⟨F⟩⟩ := (manhattan_collision_compass_flow_feasible_iff m M rate).mp hf
    have hSfinite : S.Finite := Set.finite_range _
    have hR : IsCompact R := (hSfinite.image _).isCompact_convexHull ℝ
    have hcont : Continuous (compassDot w) :=
      continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_apply d)
    have hbounded : BddAbove (compassDot w '' R) := (hR.image hcont).bddAbove
    exact (compassDemandCost_le_of_flow m hm rate w r hw c hc F).trans
      (le_csSup hbounded ⟨r, hr, rfl⟩)
  · intro h
    obtain ⟨load, hload, r, hr, hle⟩ := (manhattan_compass_compatible_iff m M rate hrate).mpr h
    obtain ⟨c, hc, ⟨F⟩⟩ := compassLoadRegion_realized m hm rate hrate hload
    have hr' : r ∈ compassServiceRegion step S := by
      rwa [compassServiceRegion_eq_convexHull]
    obtain ⟨c₀, hc₀, rfl⟩ := hr'
    refine ⟨averageLinkService c₀,
      averageLinkService_mem_convexHull S (collisionScheduleServices_translate step M) hc₀,
      ⟨{
        flow := F.flow
        flow_nonneg := F.flow_nonneg
        flow_support := F.flow_support
        conservation := F.conservation
        cap_bound := ?_ }⟩⟩
    intro l hl
    obtain ⟨d, hd⟩ := (mem_directionLinks step l).mp hl
    obtain ⟨u, v⟩ := l
    change v = u + step d at hd
    subst v
    rw [averageLinkService_at_direction]
    exact (F.cap_bound _ hl).trans ((hc u d).trans (hle d))

open Lean Elab Command in
run_cmd do
  for n in [``manhattanStep_injective, ``compassPolicyLoad_realized, ``compassLoadRegion_realized,
      ``compassDemandCost_le_of_flow, ``routeLinkCount_eq_zero, ``routeLinkCount_balance,
      ``routeLinkCount_sum_sources, ``directionWalkLoad_realized, ``realizesDirectionLoad_convex,
      ``manhattan_collision_feasible_iff_weighted_compass] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
