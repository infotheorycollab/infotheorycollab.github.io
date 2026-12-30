import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassRouteCost
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! Separation by nonnegative compass weights, and the exact minimum of
the weighted load over independent shortest-route choices. -/

open scoped Pointwise

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- Weighted load or service over the compass coordinates. -/
noncomputable def compassDot {D : Type*} [Fintype D] (w x : D → ℝ) : ℝ :=
  ∑ d, w d * x d

private noncomputable def compassDotLinear {D : Type*} [Fintype D] (w : D → ℝ) :
    (D → ℝ) →ₗ[ℝ] ℝ where
  toFun := compassDot w
  map_add' x y := by simp only [compassDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [compassDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_compassDot {D : Type*} [Fintype D] (w : D → ℝ) :
    Continuous (compassDot w) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

private theorem compassDot_mono {D : Type*} [Fintype D] {w k r : D → ℝ}
    (hw : ∀ d, 0 ≤ w d) (hkr : k ≤ r) : compassDot w k ≤ compassDot w r :=
  Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hkr d) (hw d)

private theorem continuousLinearMap_eq_compassDot {D : Type*} [Fintype D] [DecidableEq D]
    (f : (D → ℝ) →L[ℝ] ℝ) (x : D → ℝ) :
    f x = compassDot (fun d => f (Pi.single d 1)) x := by
  classical
  have hx : (∑ d, x d • Pi.single d (1 : ℝ)) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  conv_lhs => rw [← hx]
  simp only [compassDot, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- If the load and service regions have no componentwise compatible pair,
a nonnegative weight vector strictly separates every load from every service. -/
theorem compass_strict_separator {D : Type*} [Fintype D] [DecidableEq D] {K R : Set (D → ℝ)}
    (hKc : Convex ℝ K) (hRc : Convex ℝ R) (hK : IsCompact K) (hR : IsCompact R)
    (hno : ¬ ∃ k ∈ K, ∃ r ∈ R, k ≤ r) :
    ∃ w : D → ℝ, (∀ d, 0 ≤ w d) ∧ ∀ k ∈ K, ∀ r ∈ R, compassDot w r < compassDot w k := by
  let N : Set (D → ℝ) := Set.Iic 0
  have hNclosed : IsClosed N := isClosed_le continuous_id continuous_const
  have hNconvex : Convex ℝ N := convex_Iic 0
  have hcompact : IsCompact (K - R) := by
    rw [← Set.sub_image_prod]
    exact (hK.prod hR).image continuous_sub
  have hdisj : Disjoint N (K - R) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, r, hr, rfl⟩ := Set.mem_sub.mp hx'
    change k - r ≤ 0 at hx
    exact hno ⟨k, hk, r, hr, fun d => sub_nonpos.mp (hx d)⟩
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    geometric_hahn_banach_closed_compact hNconvex hNclosed (hKc.sub hRc) hcompact hdisj
  have hzero : (0 : D → ℝ) ∈ N := by
    change (0 : D → ℝ) ≤ 0
    exact le_rfl
  have ha : 0 < a := by simpa using hfa 0 hzero
  let w : D → ℝ := fun d => f (Pi.single d 1)
  have hw (d : D) : 0 ≤ w d := by
    by_contra! hneg
    let z : D → ℝ := ((a + 1) / w d) • Pi.single d 1
    have hz : z ∈ N := by
      intro i
      by_cases hi : i = d
      · subst i
        have hdiv : (a + 1) / w d ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
        simpa [z] using hdiv
      · simp [z, hi]
    have hfz : f z = a + 1 := by
      change f (((a + 1) / w d) • Pi.single d 1) = _
      rw [map_smul]
      change (a + 1) / w d * w d = _
      field_simp [hneg.ne]
    have hh := hfa z hz
    linarith
  refine ⟨w, hw, fun k hk r hr => ?_⟩
  have hf := hfb (k - r) (Set.sub_mem_sub hk hr)
  rw [map_sub, continuousLinearMap_eq_compassDot f k, continuousLinearMap_eq_compassDot f r] at hf
  change b < compassDot w k - compassDot w r at hf
  linarith

/-- The componentwise load-versus-service test is equivalent to comparing
the least weighted load with the greatest weighted service, for every
nonnegative compass weight vector. -/
theorem compass_compatible_iff_support {D : Type*} [Fintype D] [DecidableEq D]
    {K R : Set (D → ℝ)} (hKc : Convex ℝ K) (hRc : Convex ℝ R)
    (hK : IsCompact K) (hR : IsCompact R) (hKne : K.Nonempty) (hRne : R.Nonempty) :
    (∃ k ∈ K, ∃ r ∈ R, k ≤ r) ↔
      ∀ w : D → ℝ, (∀ d, 0 ≤ w d) → sInf (compassDot w '' K) ≤ sSup (compassDot w '' R) := by
  have hext (w : D → ℝ) :
      ∃ k ∈ K, ∃ r ∈ R, IsLeast (compassDot w '' K) (compassDot w k) ∧
        IsGreatest (compassDot w '' R) (compassDot w r) := by
    obtain ⟨k, hk, hkm⟩ := hK.exists_isMinOn hKne (continuous_compassDot w).continuousOn
    obtain ⟨r, hr, hrm⟩ := hR.exists_isMaxOn hRne (continuous_compassDot w).continuousOn
    refine ⟨k, hk, r, hr, ⟨⟨k, hk, rfl⟩, ?_⟩, ⟨⟨r, hr, rfl⟩, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hkm hx
    · rintro _ ⟨x, hx, rfl⟩
      exact hrm hx
  constructor
  · rintro ⟨k, hk, r, hr, hkr⟩ w hw
    obtain ⟨k', _, r', _, hmin, hmax⟩ := hext w
    rw [hmin.csInf_eq, hmax.csSup_eq]
    exact (hmin.2 ⟨k, hk, rfl⟩).trans ((compassDot_mono hw hkr).trans (hmax.2 ⟨r, hr, rfl⟩))
  · intro hs
    by_contra hn
    obtain ⟨w, hw, hstrict⟩ := compass_strict_separator hKc hRc hK hR hn
    obtain ⟨k, hk, r, hr, hmin, hmax⟩ := hext w
    have h := hs w hw
    rw [hmin.csInf_eq, hmax.csSup_eq] at h
    exact (not_lt_of_ge h) (hstrict k hk r hr)

noncomputable def offsetLoad (m : ℕ) (δ : ZMod m × ZMod m)
    (p : Bool × Bool) : Fin 4 → ℝ :=
  let x := p.1 || decide (δ.1.val = 0)
  let y := p.2 || decide (δ.2.val = 0)
  ![if x then (δ.1.val : ℝ) else 0,
    if x then 0 else ((m - δ.1.val : ℕ) : ℝ),
    if y then (δ.2.val : ℝ) else 0,
    if y then 0 else ((m - δ.2.val : ℕ) : ℝ)]

/-- Directions used per node when each displacement chooses one direction
on each axis and the same choices are used at every source. -/
noncomputable def compassPolicyLoad (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m → Bool × Bool) : Fin 4 → ℝ :=
  ∑ δ, demand δ • offsetLoad m δ (p δ)

/-- Time sharing over pure per-displacement choices on the two axes. -/
noncomputable def compassLoadRegion (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ) :
    Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range (compassPolicyLoad m demand))

/-- The left side of the compass inequality. The zero displacement can be
included since its wraparound cost vanishes for nonnegative weights. -/
noncomputable def compassDemandCost (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (w : Fin 4 → ℝ) : ℝ :=
  ∑ δ, demand δ * compassWrapCost m w 0 δ

private theorem compassPolicyLoad_dot (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (w : Fin 4 → ℝ) (p : ZMod m × ZMod m → Bool × Bool) :
    compassDot w (compassPolicyLoad m demand p) =
      ∑ δ, demand δ * compassDot w (offsetLoad m δ (p δ)) := by
  simp only [compassDot, compassPolicyLoad, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun d _ => by ring

private theorem offsetLoad_dot (m : ℕ) (w : Fin 4 → ℝ)
    (δ : ZMod m × ZMod m) (p : Bool × Bool) :
    compassDot w (offsetLoad m δ p) =
      (if p.1 || decide (δ.1.val = 0) then w 0 * (δ.1.val : ℝ)
        else w 1 * ((m - δ.1.val : ℕ) : ℝ)) +
      (if p.2 || decide (δ.2.val = 0) then w 2 * (δ.2.val : ℝ)
        else w 3 * ((m - δ.2.val : ℕ) : ℝ)) := by
  unfold offsetLoad
  dsimp only
  generalize (p.1 || decide (δ.1.val = 0)) = x
  generalize (p.2 || decide (δ.2.val = 0)) = y
  cases x <;> cases y <;> simp [compassDot, Fin.sum_univ_four]

private theorem min_le_bool_choice (a b : ℝ) (x : Bool) : min a b ≤ if x then a else b := by
  cases x <;> simp

private theorem bool_choice_eq_min (a b : ℝ) : (if decide (a ≤ b) then a else b) = min a b := by
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

private theorem normalized_choice_eq_min (a b : ℝ) (n k : ℕ) (hb : 0 ≤ b) :
    (if decide (a * (n : ℝ) ≤ b * (k : ℝ)) || decide (n = 0)
      then a * (n : ℝ) else b * (k : ℝ)) = min (a * (n : ℝ)) (b * (k : ℝ)) := by
  by_cases h : n = 0
  · subst n
    have hpos : 0 ≤ b * (k : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
    simp [min_eq_left hpos]
  · simpa [h] using
      bool_choice_eq_min (a * (n : ℝ)) (b * (k : ℝ))

private noncomputable def minimumCostPolicy (m : ℕ) (w : Fin 4 → ℝ)
    (δ : ZMod m × ZMod m) : Bool × Bool :=
  (decide (w 0 * (δ.1.val : ℝ) ≤ w 1 * ((m - δ.1.val : ℕ) : ℝ)),
    decide (w 2 * (δ.2.val : ℝ) ≤ w 3 * ((m - δ.2.val : ℕ) : ℝ)))

private theorem demandCost_le_policyDot (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (hdemand : ∀ δ, 0 ≤ demand δ) (w : Fin 4 → ℝ) (p : ZMod m × ZMod m → Bool × Bool) :
    compassDemandCost m demand w ≤ compassDot w (compassPolicyLoad m demand p) := by
  rw [compassDemandCost, compassPolicyLoad_dot]
  apply Finset.sum_le_sum
  intro δ _
  apply mul_le_mul_of_nonneg_left _ (hdemand δ)
  rw [offsetLoad_dot]
  simp only [compassWrapCost, Prod.fst_zero, Prod.snd_zero, sub_zero, compassAxisCost]
  exact add_le_add (min_le_bool_choice _ _ ((p δ).1 || decide (δ.1.val = 0)))
    (min_le_bool_choice _ _ ((p δ).2 || decide (δ.2.val = 0)))

private theorem minimumCostPolicy_dot (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) :
    compassDot w (compassPolicyLoad m demand (minimumCostPolicy m w)) = compassDemandCost m demand w := by
  rw [compassPolicyLoad_dot, compassDemandCost]
  apply Finset.sum_congr rfl
  intro δ _
  simp only [offsetLoad_dot, minimumCostPolicy, normalized_choice_eq_min _ _ _ _ (hw 1),
    normalized_choice_eq_min _ _ _ _ (hw 3),
    compassWrapCost, Prod.fst_zero, Prod.snd_zero, sub_zero, compassAxisCost]

/-- The wraparound-cost expression is precisely the minimum weighted load
over the compact convex hull of axis-choice policies. -/
theorem compassDemandCost_isLeast (m : ℕ) [NeZero m] (demand : ZMod m × ZMod m → ℝ)
    (hdemand : ∀ δ, 0 ≤ demand δ) (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) :
    IsLeast (compassDot w '' compassLoadRegion m demand) (compassDemandCost m demand w) := by
  refine ⟨⟨compassPolicyLoad m demand (minimumCostPolicy m w),
      subset_convexHull ℝ _ ⟨minimumCostPolicy m w, rfl⟩, minimumCostPolicy_dot m demand w hw⟩, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  have hhalf : Convex ℝ {x : Fin 4 → ℝ | compassDemandCost m demand w ≤ compassDot w x} :=
    convex_halfSpace_ge (compassDotLinear w).isLinear _
  have hsubset : Set.range (compassPolicyLoad m demand) ⊆
      {x : Fin 4 → ℝ | compassDemandCost m demand w ≤ compassDot w x} := by
    rintro _ ⟨p, rfl⟩
    exact demandCost_le_policyDot m demand hdemand w p
  exact convexHull_min hsubset hhalf hL

/-- The exact nonnegative-weight compass inequalities characterize whether
one of the axis-choice loads fits a time-shared C_M schedule service. -/
theorem manhattan_compass_compatible_iff (m : ℕ) [NeZero m] (M : ℕ)
    (demand : ZMod m × ZMod m → ℝ) (hdemand : ∀ δ, 0 ≤ demand δ) :
    let R := convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)
    (∃ L ∈ compassLoadRegion m demand, ∃ r ∈ R, L ≤ r) ↔
      ∀ w : Fin 4 → ℝ, (∀ d, 0 ≤ w d) → compassDemandCost m demand w ≤ sSup (compassDot w '' R) := by
  dsimp only
  let step := manhattanStep m
  let S := collisionScheduleServices step M
  let R := convexHull ℝ (compassService step '' S)
  let K := compassLoadRegion m demand
  have hSfinite : S.Finite := Set.finite_range _
  have hR : IsCompact R := (hSfinite.image _).isCompact_convexHull ℝ
  have hK : IsCompact K := (Set.finite_range (compassPolicyLoad m demand)).isCompact_convexHull ℝ
  have hSnonempty : S.Nonempty := ⟨collisionLinkService step M (fun _ => none), ⟨fun _ => none, rfl⟩⟩
  have hRnonempty : R.Nonempty := (hSnonempty.image _).mono (subset_convexHull ℝ _)
  have hKnonempty : K.Nonempty :=
    ⟨compassPolicyLoad m demand (fun _ => (true, true)),
      subset_convexHull ℝ _ ⟨fun _ => (true, true), rfl⟩⟩
  refine (compass_compatible_iff_support (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    hK hR hKnonempty hRnonempty).trans ?_
  constructor
  · intro h w hw
    have h' := h w hw
    change sInf (compassDot w '' compassLoadRegion m demand) ≤ _ at h'
    rw [(compassDemandCost_isLeast m demand hdemand w hw).csInf_eq] at h'
    exact h'
  · intro h w hw
    change sInf (compassDot w '' compassLoadRegion m demand) ≤ _
    rw [(compassDemandCost_isLeast m demand hdemand w hw).csInf_eq]
    exact h w hw

open Lean Elab Command in
run_cmd do
  for n in [``compass_strict_separator, ``compass_compatible_iff_support,
      ``compassDemandCost_isLeast, ``manhattan_compass_compatible_iff] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
