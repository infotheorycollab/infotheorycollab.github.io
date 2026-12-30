import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval peeling for a finitely supported noise law

Subtracting the smallest mass on an entire positive run leaves a nonnegative law
with smaller support. The positive variation drops by exactly the amount
subtracted, because only the two boundary differences change.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

/-- The consecutive `r`-step sites starting at `a` and of length `L`. -/
def carryRun (r a : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.range L).image (fun j : ℕ => a + r * (j : ℤ))

private theorem mem_carryRun_start (r a : ℤ) {L : ℕ} (hL : 0 < L) :
    a ∈ carryRun r a L :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, by simp⟩

private theorem carryRun_entry {r a z : ℤ} {L : ℕ}
    (hz : z ∈ carryRun r a L) (hbefore : z - r ∉ carryRun r a L) : z = a := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  by_cases hj₀ : j = 0
  · simp [hj₀]
  have hj₁ : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj₀
  exfalso
  apply hbefore
  refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr ?_, ?_⟩
  · have := Finset.mem_range.mp hj
    omega
  · rw [Nat.cast_sub hj₁]
    push_cast
    ring

private theorem carryRun_exit {r a z : ℤ} {L : ℕ}
    (hz : z ∉ carryRun r a L) (hbefore : z - r ∈ carryRun r a L) :
    z = a + r * (L : ℤ) := by
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hbefore
  have hstep : a + r * ((j + 1 : ℕ) : ℤ) = z := by
    push_cast
    calc
      a + r * ((j : ℤ) + 1) = (a + r * (j : ℤ)) + r := by ring
      _ = z := by rw [he, sub_add_cancel]
  have hj₁ : ¬ j + 1 < L := fun hlt =>
    hz (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hlt, hstep⟩)
  have hjL : j + 1 = L := by have := Finset.mem_range.mp hj; omega
  rw [hjL] at hstep
  exact hstep.symm

/-- Positive part of the first difference at step `r`. -/
noncomputable def carryPositiveVariation (p : ℤ → ℝ) (r : ℤ) : ℝ :=
  ∑' z : ℤ, max (p z - p (z - r)) 0

/-- Subtract a constant layer from one carry run. -/
noncomputable def carryPeel (p : ℤ → ℝ) (r a : ℤ) (L : ℕ) (d : ℝ) (z : ℤ) : ℝ :=
  p z - if z ∈ carryRun r a L then d else 0

theorem carryPeel_nonneg (p : ℤ → ℝ) (r a : ℤ) (L : ℕ) (d : ℝ)
    (hn : ∀ z, 0 ≤ p z) (hmin : ∀ z ∈ carryRun r a L, d ≤ p z) (z : ℤ) :
    0 ≤ carryPeel p r a L d z := by
  unfold carryPeel
  split_ifs with hz
  · exact sub_nonneg.mpr (hmin _ hz)
  · rw [sub_zero]
    exact hn z

private theorem carryPositiveVariation_summable (p : ℤ → ℝ) (r : ℤ) (S : Finset ℤ)
    (hS : ∀ z ∉ S, p z = 0) :
    Summable (fun z : ℤ => max (p z - p (z - r)) 0) := by
  refine summable_of_ne_finset_zero (s := S ∪ S.image (· + r)) fun z hz => ?_
  have hzS : z ∉ S := fun h => hz (Finset.mem_union.mpr (Or.inl h))
  have hz' : z - r ∉ S := fun h => hz
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z - r, h, by ring⟩)))
  rw [hS z hzS, hS (z - r) hz', sub_self, max_self]

private theorem carryPeel_variation_pointwise (p : ℤ → ℝ) (r a : ℤ) {L : ℕ} {d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hmin : ∀ z ∈ carryRun r a L, d ≤ p z)
    (hbefore : p (a - r) = 0) (hafter : p (a + r * (L : ℤ)) = 0) (z : ℤ) :
    max (p z - p (z - r)) 0 =
      (if z = a then d else 0) +
        max (carryPeel p r a L d z - carryPeel p r a L d (z - r)) 0 := by
  by_cases hz : z ∈ carryRun r a L
  · by_cases hz' : z - r ∈ carryRun r a L
    · have hza : z ≠ a := by
        intro h
        subst z
        have hcontra := hmin _ hz'
        rw [hbefore] at hcontra
        exact (not_le.mpr hd) hcontra
      rw [ite_eq_right hza]
      simp only [carryPeel, hz, hz', ite_true, zero_add]
      congr 1
      ring
    · have hza := carryRun_entry hz hz'
      subst z
      simp only [carryPeel, hz, hz', ite_true, ite_false, hbefore, sub_zero]
      rw [max_eq_left (hd.le.trans (hmin _ hz)), max_eq_left (sub_nonneg.mpr (hmin _ hz))]
      ring
  have hza : z ≠ a := by
    intro h
    subst z
    exact hz (mem_carryRun_start r a hL)
  rw [ite_eq_right hza, zero_add]
  by_cases hz' : z - r ∈ carryRun r a L
  · have hz₀ : p z = 0 := (congrArg p (carryRun_exit hz hz')).trans hafter
    simp only [carryPeel, hz, hz', ite_false, ite_true, hz₀, sub_zero, zero_sub]
    rw [max_eq_right (neg_nonpos.mpr (hd.le.trans (hmin _ hz'))),
      max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr (hmin _ hz')))]
  · simp [carryPeel, hz, hz']

/-- Removing a positive layer of height `d` from a maximal positive run drops
the positive variation by exactly `d`. -/
theorem carryPeel_variation (p : ℤ → ℝ) (r a : ℤ) {L : ℕ} {d : ℝ} (S : Finset ℤ)
    (hS : ∀ z ∉ S, p z = 0) (hL : 0 < L) (hd : 0 < d)
    (hmin : ∀ z ∈ carryRun r a L, d ≤ p z)
    (hbefore : p (a - r) = 0) (hafter : p (a + r * (L : ℤ)) = 0) :
    carryPositiveVariation p r = d + carryPositiveVariation (carryPeel p r a L d) r := by
  let p' := carryPeel p r a L d
  have hS' (z : ℤ) (hz : z ∉ S) : p' z = 0 := by
    have hrun : z ∉ carryRun r a L := fun h => (not_le.mpr hd) ((hS z hz) ▸ hmin _ h)
    simp [p', carryPeel, hrun, hS z hz]
  have hh : Summable (fun z : ℤ => if z = a then d else 0) :=
    summable_of_ne_finset_zero (s := {a}) fun z hz => by
      simp only [Finset.mem_singleton] at hz
      exact ite_eq_right hz
  calc
    carryPositiveVariation p r =
        ∑' z : ℤ, ((if z = a then d else 0) + max (p' z - p' (z - r)) 0) :=
      tsum_congr (carryPeel_variation_pointwise p r a hL hd hmin hbefore hafter)
    _ = (∑' z : ℤ, if z = a then d else 0) + carryPositiveVariation p' r :=
      hh.tsum_add (carryPositiveVariation_summable p' r S hS')
    _ = _ := by rw [tsum_ite_eq]

/-- A positive layer supported on a finite consecutive run. -/
structure CarryRunLayer where
  start : ℤ
  length : ℕ
  length_pos : 0 < length
  height : ℝ
  height_pos : 0 < height

/-- A layer contributes a constant mass on each site of its run. -/
noncomputable def CarryRunLayer.contribution (r : ℤ) (l : CarryRunLayer) (z : ℤ) : ℝ :=
  if z ∈ carryRun r l.start l.length then l.height else 0

private theorem exists_positive_carryRun (p : ℤ → ℝ) {r : ℤ} (hr : 0 < r)
    {S : Finset ℤ} (hS : S.Nonempty) (hzero : ∀ z ∉ S, p z = 0)
    (hpos : ∀ z ∈ S, 0 < p z) :
    ∃ l : CarryRunLayer,
      (∀ z ∈ carryRun r l.start l.length, z ∈ S) ∧
      (∀ z ∈ carryRun r l.start l.length, l.height ≤ p z) ∧
      (∃ z ∈ carryRun r l.start l.length, p z = l.height) ∧
      p (l.start - r) = 0 ∧ p (l.start + r * (l.length : ℤ)) = 0 := by
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := Finset.min'_mem S hS
  have hb : b ∈ S := Finset.max'_mem S hS
  have hab : a ≤ b := S.min'_le _ hb
  have hpred : a - r ∉ S := by
    intro hp
    have h := S.min'_le _ hp
    omega
  have hend : ∃ n : ℕ, a + r * (n : ℤ) ∉ S := by
    let n := (b - a).toNat + 1
    have hn : (n : ℤ) = b - a + 1 := by
      dsimp only [n]
      rw [Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.mpr hab), Nat.cast_one]
    refine ⟨n, ?_⟩
    intro h
    have hle : a + r * (n : ℤ) ≤ b := S.le_max' _ h
    have hr' : (1 : ℤ) ≤ r := by omega
    have hm := mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg n)
    rw [one_mul] at hm
    omega
  let L := Nat.find hend
  have hL : 0 < L := by
    by_contra h
    have hL₀ : L = 0 := by omega
    have he := Nat.find_spec hend
    change a + r * (L : ℤ) ∉ S at he
    rw [hL₀, Nat.cast_zero, mul_zero, add_zero] at he
    exact he ha
  have hI (z : ℤ) (hz : z ∈ carryRun r a L) : z ∈ S := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    by_contra hjS
    exact (Nat.find_min hend (Finset.mem_range.mp hj)) hjS
  let D := (carryRun r a L).image p
  have hD : D.Nonempty := ⟨p a, Finset.mem_image.mpr ⟨a, mem_carryRun_start r a hL, rfl⟩⟩
  let d := D.min' hD
  obtain ⟨z, hz, hzd⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  have hd_eq : p z = d := hzd
  have hd : 0 < d := hd_eq ▸ hpos z (hI z hz)
  refine ⟨⟨a, L, hL, d, hd⟩, hI, ?_, ⟨z, hz, hzd⟩, hzero _ hpred, hzero _ (Nat.find_spec hend)⟩
  intro x hx
  exact D.min'_le _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Every finitely supported nonnegative law is a sum of positive interval
layers. The positive variation is the sum of their heights. -/
theorem carryRunLayer_decomposition {r : ℤ} (hr : 0 < r) (S : Finset ℤ) :
    ∀ p : ℤ → ℝ, (∀ z ∉ S, p z = 0) → (∀ z ∈ S, 0 < p z) →
      ∃ layers : List CarryRunLayer,
        (∀ z, p z = (layers.map (fun l => l.contribution r z)).sum) ∧
        carryPositiveVariation p r = (layers.map CarryRunLayer.height).sum := by
  classical
  refine Finset.strongInductionOn S ?_
  intro T ih p hzero hpos
  by_cases hT : T.Nonempty
  · have hnonneg : ∀ z, 0 ≤ p z := by
      intro z
      by_cases hz : z ∈ T
      · exact (hpos z hz).le
      · rw [hzero z hz]
    obtain ⟨l, hI, hmin, ⟨z, hz, hzd⟩, hbefore, hafter⟩ :=
      exists_positive_carryRun p hr hT hzero hpos
    let p' := carryPeel p r l.start l.length l.height
    let U := T.filter (fun z => 0 < p' z)
    have hnot : z ∉ U := by
      simp [U, p', carryPeel, hz, hzd]
    have hproper : U ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      exact hnot (he.symm ▸ hI z hz)
    have hup (x : ℤ) (hx : x ∈ U) : 0 < p' x := (Finset.mem_filter.mp hx).2
    have huz (x : ℤ) (hx : x ∉ U) : p' x = 0 := by
      by_cases hxT : x ∈ T
      · exact le_antisymm (not_lt.mp (fun hp => hx (Finset.mem_filter.mpr ⟨hxT, hp⟩)))
          (carryPeel_nonneg p r l.start l.length l.height hnonneg hmin x)
      · have hxI : x ∉ carryRun r l.start l.length := fun h => hxT (hI x h)
        simp [p', carryPeel, hxI, hzero x hxT]
    obtain ⟨layers, hdecomp, hvar⟩ := ih U hproper p' huz hup
    refine ⟨l :: layers, ?_, ?_⟩
    · intro x
      simp only [List.map_cons, List.sum_cons]
      rw [← hdecomp x]
      unfold CarryRunLayer.contribution
      dsimp only [p', carryPeel]
      ring
    · simp only [List.map_cons, List.sum_cons]
      rw [← hvar]
      exact carryPeel_variation p r l.start T hzero l.length_pos l.height_pos hmin hbefore hafter
  · have hzero' (z : ℤ) : p z = 0 := hzero z (fun h => hT ⟨z, h⟩)
    refine ⟨[], ?_, ?_⟩
    · simpa using hzero'
    · simp [carryPositiveVariation, hzero']

run_cmd do
  for result in #[``carryRun, ``CarryRunLayer.contribution, ``carryPositiveVariation, ``carryPeel,
      ``carryPeel_nonneg, ``carryPeel_variation, ``carryRunLayer_decomposition] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
