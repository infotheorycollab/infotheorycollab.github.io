import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules
import Mathlib.Analysis.Convex.Topology

/-! The symmetric hot-spot gap on the one-hop C₄ Manhattan torus. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow quasimetric_necessity)

abbrev HotTorus (m : ℕ) := ZMod m × ZMod m

private def oppositeCompass (d : Fin 4) : Fin 4 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

private theorem opposite_step (m : ℕ) (d : Fin 4) :
    manhattanStep m (oppositeCompass d) = -manhattanStep m d := by
  fin_cases d <;> simp [oppositeCompass, manhattanStep]

private theorem hotSteps (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (manhattanStep m) ∧ ∀ d, manhattanStep m d ≠ 0 := by
  have hone : (1 : ZMod m).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (by omega : 1 < m))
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
  constructor
  · intro d e h
    fin_cases d <;> fin_cases e <;>
      simp [manhattanStep, Prod.mk.injEq, h10, h10.symm, h1n, h1n.symm, hn0, hn0.symm] at h ⊢
  · intro d
    fin_cases d <;> simp [manhattanStep, Prod.mk.injEq, h10, hn0]

private def hotOut (m : ℕ) [NeZero m] : Finset (HotTorus m × HotTorus m) :=
  Finset.univ.image (fun d => (0, manhattanStep m d))

private def hotIn (m : ℕ) [NeZero m] : Finset (HotTorus m × HotTorus m) :=
  Finset.univ.image (fun d => (manhattanStep m d, 0))

/-- Both directed links on each of the four spokes at the origin. -/
def torusHotLinks (m : ℕ) [NeZero m] : Finset (HotTorus m × HotTorus m) :=
  hotOut m ∪ hotIn m

private theorem hot_out_mem (m : ℕ) [NeZero m] (d : Fin 4) :
    (0, manhattanStep m d) ∈ torusHotLinks m :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))

private theorem hot_in_mem (m : ℕ) [NeZero m] (d : Fin 4) :
    (manhattanStep m d, 0) ∈ torusHotLinks m :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))

private theorem hotLinks_subset (m : ℕ) [NeZero m] :
    torusHotLinks m ⊆ directionLinks (manhattanStep m) := by
  intro l hl
  rcases Finset.mem_union.mp hl with hl | hl
  · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
    exact (mem_directionLinks _ _).mpr ⟨d, by simp⟩
  · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
    exact (mem_directionLinks _ _).mpr ⟨oppositeCompass d, by simp [opposite_step]⟩

private theorem hotLinks_of_center (m : ℕ) [NeZero m] {l : HotTorus m × HotTorus m}
    (hl : l ∈ directionLinks (manhattanStep m)) (h : l.1 = 0 ∨ l.2 = 0) :
    l ∈ torusHotLinks m := by
  obtain ⟨u, v⟩ := l
  obtain ⟨d, hd⟩ := (mem_directionLinks _ _).mp hl
  change v = u + manhattanStep m d at hd
  rcases h with (hu : u = 0) | (hv : v = 0)
  · subst u
    simp only [zero_add] at hd
    subst v
    exact hot_out_mem m d
  · rw [hv] at hd ⊢
    have hu : u = manhattanStep m (oppositeCompass d) := by
      rw [opposite_step]
      linear_combination -hd
    simpa only [hu] using hot_in_mem m (oppositeCompass d)

private theorem hotLinks_sum (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (f : HotTorus m × HotTorus m → ℝ) :
    (∑ l ∈ torusHotLinks m, f l) =
      (∑ d, f (0, manhattanStep m d)) + ∑ d, f (manhattanStep m d, 0) := by
  have hn := (hotSteps m hm).2
  have hd : Disjoint (hotOut m) (hotIn m) := by
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h₂
    exact hn e (congrArg Prod.fst he)
  rw [torusHotLinks, Finset.sum_union hd, hotOut, hotIn, Finset.sum_image, Finset.sum_image]
  · intro d _ e _ he
    exact (hotSteps m hm).1 (congrArg Prod.fst he)
  · intro d _ e _ he
    exact (hotSteps m hm).1 (congrArg Prod.snd he)

/-- Symmetric common rate on the four spokes, with zero other demands. -/
noncomputable def torusHotDemand (m : ℕ) [NeZero m] (rate : ℝ) (s t : HotTorus m) : ℝ :=
  if (s,t) ∈ torusHotLinks m then rate else 0

theorem torusHotDemand_symmetric (m : ℕ) [NeZero m] (rate : ℝ) (s t : HotTorus m) :
    torusHotDemand m rate s t = torusHotDemand m rate t s := by
  have hswap (l : HotTorus m × HotTorus m) (hl : l ∈ torusHotLinks m) :
      (l.2, l.1) ∈ torusHotLinks m := by
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
      exact hot_in_mem m d
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
      exact hot_out_mem m d
  have h : (s,t) ∈ torusHotLinks m ↔ (t,s) ∈ torusHotLinks m :=
    Iff.intro (hswap (s,t)) (hswap (t,s))
  simp only [torusHotDemand, h]

private theorem torusHotDemand_sum (m : ℕ) [NeZero m] (hm : 3 ≤ m) (rate : ℝ)
    (d : HotTorus m → HotTorus m → ℝ) :
    (∑ s, ∑ t, torusHotDemand m rate s t * d s t) =
      rate * ((∑ i, d 0 (manhattanStep m i)) + ∑ i, d (manhattanStep m i) 0) := by
  rw [← Fintype.sum_prod_type']
  calc
    _ = ∑ l ∈ torusHotLinks m, torusHotDemand m rate l.1 l.2 * d l.1 l.2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      simp [torusHotDemand, hl]
    _ = ∑ l ∈ torusHotLinks m, rate * d l.1 l.2 := by
      exact Finset.sum_congr rfl fun l hl => by
        rcases l with ⟨s,t⟩
        simp [torusHotDemand, hl]
    _ = _ := by rw [← Finset.mul_sum, hotLinks_sum m hm]

private noncomputable def torusAllIn (m : ℕ) : CompassSlot (HotTorus m) (Fin 4) := by
  classical
  exact fun u => if h : ∃ d, manhattanStep m d = u then some (oppositeCompass h.choose) else none

private def torusSingleOut (m : ℕ) (d : Fin 4) : CompassSlot (HotTorus m) (Fin 4) :=
  fun u => if u = 0 then some d else none

private theorem torusAllIn_at_step (m : ℕ) [NeZero m] (hm : 3 ≤ m) (d : Fin 4) :
    torusAllIn m (manhattanStep m d) = some (oppositeCompass d) := by
  unfold torusAllIn
  have he : ∃ e, manhattanStep m e = manhattanStep m d := ⟨d, rfl⟩
  rw [dif_pos he, (hotSteps m hm).1 he.choose_spec]

private theorem heard_some {V D : Type*} [Fintype V] [AddCommGroup V]
    (step : D → V) (A : CompassSlot V D) {u v : V}
    (hu : u ∈ heardTransmitters step A v) : (A u).isSome := by
  classical
  unfold heardTransmitters at hu
  exact (Finset.mem_filter.mp hu).2.1

private theorem torusAllIn_service (m : ℕ) [NeZero m] (hm : 3 ≤ m) (d : Fin 4) :
    collisionLinkService (manhattanStep m) 4 (torusAllIn m) (manhattanStep m d, 0) = 1 := by
  classical
  have hcenter : torusAllIn m 0 = none := by
    unfold torusAllIn
    rw [dif_neg (fun ⟨e, he⟩ => (hotSteps m hm).2 e he)]
  have hsub : heardTransmitters (manhattanStep m) (torusAllIn m) 0 ⊆
      Finset.univ.image (manhattanStep m) := by
    intro u hu
    have hu' := heard_some _ _ hu
    by_contra hn
    have hnone : torusAllIn m u = none := by
      unfold torusAllIn
      rw [dif_neg (fun ⟨e, he⟩ => hn (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩))]
    simp [hnone] at hu'
  have hcap : (heardTransmitters (manhattanStep m) (torusAllIn m) 0).card ≤ 4 :=
    (Finset.card_mono hsub).trans (Finset.card_image_le.trans (by simp))
  unfold collisionLinkService
  rw [if_pos]
  exact ⟨⟨oppositeCompass d, torusAllIn_at_step m hm d, by simp [opposite_step]⟩, hcenter, hcap⟩

private theorem torusSingleOut_service (m : ℕ) [NeZero m] (hm : 3 ≤ m) (d : Fin 4) :
    collisionLinkService (manhattanStep m) 4 (torusSingleOut m d) (0, manhattanStep m d) = 1 := by
  classical
  have hsub : heardTransmitters (manhattanStep m) (torusSingleOut m d) (manhattanStep m d) ⊆ {0} := by
    intro u hu
    have hu' := heard_some _ _ hu
    by_cases hz : u = 0
    · simpa [hz]
    · simp [torusSingleOut, hz] at hu'
  have hcap : (heardTransmitters (manhattanStep m) (torusSingleOut m d) (manhattanStep m d)).card ≤ 4 :=
    (Finset.card_mono hsub).trans (by simp)
  unfold collisionLinkService
  rw [if_pos]
  exact ⟨⟨d, by simp [torusSingleOut], by simp⟩,
    by simp [torusSingleOut, (hotSteps m hm).2 d], hcap⟩

private theorem torusLinkService_nonneg (m : ℕ) [NeZero m]
    (A : CompassSlot (HotTorus m) (Fin 4)) (l : HotTorus m × HotTorus m) :
    0 ≤ collisionLinkService (manhattanStep m) 4 A l := by
  unfold collisionLinkService
  split <;> norm_num

private theorem torusLinkService_le_one (m : ℕ) [NeZero m]
    (A : CompassSlot (HotTorus m) (Fin 4)) (l : HotTorus m × HotTorus m) :
    collisionLinkService (manhattanStep m) 4 A l ≤ 1 := by
  unfold collisionLinkService
  split <;> norm_num

private noncomputable def hotWeighted (m : ℕ) (a b : ℝ)
    (c : HotTorus m × HotTorus m → ℝ) : ℝ :=
  a * (∑ d, c (0, manhattanStep m d)) + b * ∑ d, c (manhattanStep m d, 0)

private noncomputable def hotWeightedLinear (m : ℕ) (a b : ℝ) :
    (HotTorus m × HotTorus m → ℝ) →ₗ[ℝ] ℝ where
  toFun := hotWeighted m a b
  map_add' x y := by
    simp only [hotWeighted, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' r x := by
    simp only [hotWeighted, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

private theorem hotWeighted_slot_le (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (a b B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haB : a ≤ B) (hbB : b*4 ≤ B)
    (A : CompassSlot (HotTorus m) (Fin 4)) :
    hotWeighted m a b (collisionLinkService (manhattanStep m) 4 A) ≤ B := by
  classical
  cases hA : A 0 with
  | none =>
    have hout (d : Fin 4) : collisionLinkService (manhattanStep m) 4 A (0, manhattanStep m d) = 0 := by
      unfold collisionLinkService
      rw [if_neg]
      rintro ⟨⟨e, he, _⟩, _, _⟩
      simp [hA] at he
    have hin : (∑ d, collisionLinkService (manhattanStep m) 4 A (manhattanStep m d, 0)) ≤ 4 := by
      calc
        _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun d _ => torusLinkService_le_one m A _
        _ = _ := by simp
    simp only [hotWeighted, hout, Finset.sum_const_zero, mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left hin hb).trans hbB
  | some j =>
    have hin (d : Fin 4) : collisionLinkService (manhattanStep m) 4 A (manhattanStep m d, 0) = 0 := by
      unfold collisionLinkService
      rw [if_neg]
      rintro ⟨_, he, _⟩
      simp [hA] at he
    have hout : (∑ d, collisionLinkService (manhattanStep m) 4 A (0, manhattanStep m d)) ≤ 1 := by
      rw [Finset.sum_eq_single j]
      · exact torusLinkService_le_one m A _
      · intro d _ hd
        unfold collisionLinkService
        rw [if_neg]
        rintro ⟨⟨e, he, hd'⟩, _, _⟩
        have hej : j = e := Option.some.inj (hA.symm.trans he)
        have hde : d = e := (hotSteps m hm).1 (by simpa using hd')
        exact hd (hde.trans hej.symm)
      · simp
    simp only [hotWeighted, hin, Finset.sum_const_zero, mul_zero, add_zero]
    exact ((mul_le_mul_of_nonneg_left hout ha).trans_eq (mul_one a)).trans haB

private noncomputable def torusC4Region (m : ℕ) [NeZero m] : Set (HotTorus m × HotTorus m → ℝ) :=
  convexHull ℝ (collisionScheduleServices (manhattanStep m) 4)

private theorem hotWeighted_le (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (a b B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haB : a ≤ B) (hbB : b*4 ≤ B)
    {c : HotTorus m × HotTorus m → ℝ} (hc : c ∈ torusC4Region m) :
    hotWeighted m a b c ≤ B := by
  apply convexHull_min (t := {z | hotWeightedLinear m a b z ≤ B}) _
    (convex_halfSpace_le (hotWeightedLinear m a b).isLinear B) hc
  rintro _ ⟨A, rfl⟩
  exact hotWeighted_slot_le m hm a b B ha hb haB hbB A

private noncomputable def torusHotCut (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DirectedQuasimetric (HotTorus m) where
  dist s t := if s = 0 then (if t = 0 then 0 else a) else (if t = 0 then b else 0)
  dist_self s := by by_cases h : s = 0 <;> simp [h]
  dist_nonneg s t := by by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, ha, hb]
  dist_triangle s t u := by
    by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> by_cases hu : u = 0 <;>
      simp [hs, ht, hu, ha, hb] <;> linarith

private theorem torusHotCut_symmetric (m : ℕ) (a : ℝ) (ha : 0 ≤ a) (s t : HotTorus m) :
    (torusHotCut m a a ha ha).dist s t = (torusHotCut m a a ha ha).dist t s := by
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [torusHotCut, hs, ht]

private theorem torusHotCut_value (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : HotTorus m × HotTorus m → ℝ) :
    (∑ l ∈ directionLinks (manhattanStep m), (torusHotCut m a b ha hb).dist l.1 l.2 * c l) =
      hotWeighted m a b c := by
  calc
    _ = ∑ l ∈ torusHotLinks m, (torusHotCut m a b ha hb).dist l.1 l.2 * c l := by
      symm
      apply Finset.sum_subset (hotLinks_subset m)
      intro l hl hnot
      have hs : l.1 ≠ 0 := fun h => hnot (hotLinks_of_center m hl (Or.inl h))
      have ht : l.2 ≠ 0 := fun h => hnot (hotLinks_of_center m hl (Or.inr h))
      simp [torusHotCut, hs, ht]
    _ = _ := by
      rw [hotLinks_sum m hm]
      simp [hotWeighted, torusHotCut, (hotSteps m hm).2, Finset.mul_sum]

private noncomputable def torusStarSlot (m : ℕ) : Option (Fin 4) → CompassSlot (HotTorus m) (Fin 4)
  | none => torusAllIn m
  | some d => torusSingleOut m d

private noncomputable def torusStarMixture (m : ℕ) [NeZero m] : HotTorus m × HotTorus m → ℝ :=
  ∑ z : Option (Fin 4), (1 / 5 : ℝ) • collisionLinkService (manhattanStep m) 4 (torusStarSlot m z)

private theorem torusStarMixture_mem (m : ℕ) [NeZero m] :
    torusStarMixture m ∈ torusC4Region m := by
  change (∑ z : Option (Fin 4), (1 / 5 : ℝ) •
    collisionLinkService (manhattanStep m) 4 (torusStarSlot m z)) ∈
      convexHull ℝ (collisionScheduleServices (manhattanStep m) 4)
  apply (convex_convexHull ℝ (collisionScheduleServices (manhattanStep m) 4)).sum_mem
    (t := Finset.univ) (w := fun _ : Option (Fin 4) => (1 / 5 : ℝ))
    (z := fun z => collisionLinkService (manhattanStep m) 4 (torusStarSlot m z))
  · intro _ _
    norm_num
  · norm_num [Fintype.card_option]
  · intro z _
    exact subset_convexHull ℝ _ ⟨torusStarSlot m z, rfl⟩

private theorem torusStarMixture_nonneg (m : ℕ) [NeZero m] (l : HotTorus m × HotTorus m) :
    0 ≤ torusStarMixture m l := by
  simp only [torusStarMixture, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (by norm_num) (torusLinkService_nonneg m _ l)

private theorem torusStarMixture_ge (m : ℕ) [NeZero m] (hm : 3 ≤ m) {l : HotTorus m × HotTorus m}
    (hl : l ∈ torusHotLinks m) :
    1 / 5 ≤ torusStarMixture m l := by
  obtain ⟨z, hz⟩ : ∃ z, collisionLinkService (manhattanStep m) 4 (torusStarSlot m z) l = 1 := by
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨some d, torusSingleOut_service m hm d⟩
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨none, torusAllIn_service m hm d⟩
  have h := Finset.single_le_sum
    (f := fun z => (1 / 5 : ℝ) * collisionLinkService (manhattanStep m) 4 (torusStarSlot m z) l)
    (fun z _ => mul_nonneg (by norm_num) (torusLinkService_nonneg m _ l)) (Finset.mem_univ z)
  simpa only [hz, mul_one, torusStarMixture, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Feasibility of symmetric origin-to-neighbor traffic in the actual
one-hop C₄ schedule hull. -/
def TorusHotFeasible (m : ℕ) [NeZero m] (rate : ℝ) : Prop :=
  ∃ c ∈ torusC4Region m, Nonempty (MultiCommodityFlow (directionLinks (manhattanStep m))
    c (torusHotDemand m rate))

private noncomputable def hotDirectEntry (m : ℕ) [NeZero m] (rate : ℝ)
    (s t : HotTorus m) (l : HotTorus m × HotTorus m) : ℝ :=
  if l = (s,t) then torusHotDemand m rate s t else 0

private theorem hotDirectEntry_sum (m : ℕ) [NeZero m] (rate : ℝ) (u v : HotTorus m) :
    (∑ s, ∑ t, hotDirectEntry m rate s t (u,v)) = torusHotDemand m rate u v := by
  have h (s : HotTorus m) :
      (∑ t, hotDirectEntry m rate s t (u,v)) = if u = s then torusHotDemand m rate s v else 0 := by
    by_cases h : u = s <;> simp [hotDirectEntry, Prod.mk.injEq, h]
  simp [h]

/-- The all-in and single-out mixture achieves the exact one-fifth threshold
for the one-hop C₄ Manhattan hot-spot traffic. -/
theorem torusHotFeasible_iff (m : ℕ) [NeZero m] (hm : 3 ≤ m) (rate : ℝ) (hrate : 0 ≤ rate) :
    TorusHotFeasible m rate ↔ rate ≤ 1 / 5 := by
  constructor
  · rintro ⟨c, hc, ⟨F⟩⟩
    let q := torusHotCut m 1 (1 / 4) (by norm_num) (by norm_num)
    have h := quasimetric_necessity F q
    rw [torusHotDemand_sum m hm, torusHotCut_value m hm] at h
    have hcap := hotWeighted_le m hm 1 (1 / 4) 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc
    have h := h.trans hcap
    norm_num [q, torusHotCut, (hotSteps m hm).2] at h
    linarith
  · intro hrateq
    refine ⟨torusStarMixture m, torusStarMixture_mem m, ⟨{
      flow := hotDirectEntry m rate
      flow_nonneg := ?_
      flow_support := ?_
      conservation := ?_
      cap_bound := ?_ }⟩⟩
    · intro s t l
      unfold hotDirectEntry torusHotDemand
      split <;> first | exact le_rfl | split <;> first | exact hrate | exact le_rfl
    · intro s t l hl
      by_cases h : l = (s,t)
      · subst l
        have hhot : (s,t) ∉ torusHotLinks m := fun h => hl (hotLinks_subset m h)
        simp [hotDirectEntry, torusHotDemand, hhot]
      · simp [hotDirectEntry, h]
    · intro s t v
      have hrow : (∑ u, hotDirectEntry m rate s t (v,u)) =
          if v = s then torusHotDemand m rate s t else 0 := by
        by_cases h : v = s <;> simp [hotDirectEntry, Prod.mk.injEq, h]
      have hcol : (∑ u, hotDirectEntry m rate s t (u,v)) =
          if v = t then torusHotDemand m rate s t else 0 := by
        by_cases h : v = t <;> simp [hotDirectEntry, Prod.mk.injEq, h]
      rw [hrow, hcol]
    · rintro ⟨u,v⟩ _
      rw [hotDirectEntry_sum]
      unfold torusHotDemand
      split
      next hhot => exact hrateq.trans (torusStarMixture_ge m hm hhot)
      next => exact torusStarMixture_nonneg m _

/-- The support of the full one-hop C₄ schedule region for the given link
weights, including all links away from the origin. -/
noncomputable def torusHotMetricSupport (m : ℕ) [NeZero m]
    (d : DirectedQuasimetric (HotTorus m)) : ℝ :=
  sSup ((fun c => ∑ l ∈ directionLinks (manhattanStep m), d.dist l.1 l.2 * c l) '' torusC4Region m)

private theorem allIn_le_torus_support (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (d : DirectedQuasimetric (HotTorus m)) :
    (∑ i, d.dist (manhattanStep m i) 0) ≤ torusHotMetricSupport m d := by
  let c := collisionLinkService (manhattanStep m) 4 (torusAllIn m)
  have hc : c ∈ torusC4Region m := subset_convexHull ℝ _ ⟨torusAllIn m, rfl⟩
  have hfin : (collisionScheduleServices (manhattanStep m) 4).Finite := Set.finite_range _
  have hcompact : IsCompact (torusC4Region m) := hfin.isCompact_convexHull ℝ
  have hcont : Continuous (fun c : HotTorus m × HotTorus m → ℝ =>
      ∑ l ∈ directionLinks (manhattanStep m), d.dist l.1 l.2 * c l) :=
    continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  have hscore : (∑ i, d.dist (manhattanStep m i) 0) ≤
      ∑ l ∈ directionLinks (manhattanStep m), d.dist l.1 l.2 * c l := by
    calc
      _ = ∑ l ∈ hotIn m, d.dist l.1 l.2 * c l := by
        rw [hotIn, Finset.sum_image]
        · symm
          exact Finset.sum_congr rfl fun i _ => by
            change d.dist (manhattanStep m i) 0 *
              collisionLinkService (manhattanStep m) 4 (torusAllIn m) (manhattanStep m i, 0) = _
            rw [torusAllIn_service m hm i, mul_one]
        · intro i _ j _ h
          exact (hotSteps m hm).1 (congrArg Prod.fst h)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => hotLinks_subset m (Finset.mem_union_right _ hl))
        (fun l _ _ => mul_nonneg (d.dist_nonneg l.1 l.2) (torusLinkService_nonneg m _ l))
  exact hscore.trans (le_csSup (hcompact.image hcont).bddAbove ⟨c, hc, rfl⟩)

private theorem torus_symmetricCut_support (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    torusHotMetricSupport m (torusHotCut m 1 1 zero_le_one zero_le_one) = 4 := by
  let d := torusHotCut m 1 1 zero_le_one zero_le_one
  have hin := allIn_le_torus_support m hm d
  have hfour : (∑ i : Fin 4, d.dist (manhattanStep m i) 0) = 4 := by
    norm_num [d, torusHotCut, (hotSteps m hm).2]
  rw [hfour] at hin
  refine le_antisymm ?_ hin
  apply csSup_le
  · exact ⟨_, _, torusStarMixture_mem m, rfl⟩
  · rintro x ⟨c, hc, rfl⟩
    change (∑ l ∈ directionLinks (manhattanStep m), d.dist l.1 l.2 * c l) ≤ 4
    change (∑ l ∈ directionLinks (manhattanStep m),
      (torusHotCut m 1 1 zero_le_one zero_le_one).dist l.1 l.2 * c l) ≤ 4
    rw [torusHotCut_value m hm]
    exact hotWeighted_le m hm 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc

/-- The outer-region test for the hot-spot traffic using every symmetric
pseudometric and the full torus schedule support. -/
def TorusHotSymmetricOuter (m : ℕ) [NeZero m] (rate : ℝ) : Prop :=
  ∀ d : DirectedQuasimetric (HotTorus m), (∀ s t, d.dist s t = d.dist t s) →
    (∑ s, ∑ t, torusHotDemand m rate s t * d.dist s t) ≤ torusHotMetricSupport m d

/-- The symmetric pseudometric test permits exactly one half per spoke. -/
theorem torusHotSymmetricOuter_iff (m : ℕ) [NeZero m] (hm : 3 ≤ m) (rate : ℝ) :
    TorusHotSymmetricOuter m rate ↔ rate ≤ 1 / 2 := by
  constructor
  · intro h
    let d := torusHotCut m 1 1 zero_le_one zero_le_one
    have hcut := h d (torusHotCut_symmetric m 1 zero_le_one)
    rw [torusHotDemand_sum m hm, torus_symmetricCut_support m hm] at hcut
    norm_num [d, torusHotCut, (hotSteps m hm).2] at hcut
    linarith
  · intro hrate d hsym
    rw [torusHotDemand_sum m hm]
    have hin := allIn_le_torus_support m hm d
    have heq : (∑ i, d.dist 0 (manhattanStep m i)) = ∑ i, d.dist (manhattanStep m i) 0 :=
      Finset.sum_congr rfl fun i _ => hsym 0 (manhattanStep m i)
    rw [heq]
    have hS : 0 ≤ ∑ i, d.dist (manhattanStep m i) 0 :=
      Finset.sum_nonneg fun i _ => d.dist_nonneg (manhattanStep m i) 0
    have h := mul_le_mul_of_nonneg_right hrate hS
    nlinarith

/-- The actual torus rate is positive and the ratio of the symmetric outer
threshold to that rate is 5/2. -/
theorem symmetricTorus_gap (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    TorusHotFeasible m (1 / 5) ∧ TorusHotSymmetricOuter m (1 / 2) ∧
      0 < (1 / 5 : ℝ) ∧ (1 / 2 : ℝ) / (1 / 5) = 5 / 2 := by
  refine ⟨(torusHotFeasible_iff m hm _ (by norm_num)).mpr le_rfl,
    (torusHotSymmetricOuter_iff m hm _).mpr le_rfl, ?_, ?_⟩ <;> norm_num

open Lean Elab Command in
run_cmd do
  for n in [``torusHotDemand_symmetric, ``torusHotFeasible_iff, ``torusHotSymmetricOuter_iff,
      ``symmetricTorus_gap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
