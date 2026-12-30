import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBarrierChart

/-! # From a certified center cone to a perturbed local bound -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- The actual center secant on the two-by-three chart, throughout an open
base neighborhood, with all possible laws on the new auxiliary column. -/
structure TwoByThreeBarrierCertificate {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (f : Fin 2 → Fin 3 → X) where
  base : Set (Fin 2 × Fin 2 → ℝ)
  base_open : IsOpen base
  height : ℝ
  height_pos : 0 < height
  height_lt_one : height < 1
  gap : ℝ
  gap_pos : 0 < gap
  upper : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ base → ∀ a : Set.Icc (0 : ℝ) 1,
    weightedBarrierSlope T α b (barrierEncodedLaw f (barrierFaceLaw p))
      (barrierEncodedLaw f (barrierAddedColumnLaw a.val a.property.1 a.property.2))
      height height_pos.le height_lt_one.le ≤ -gap

theorem TwoByThreeBarrierCertificate.strict {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {T : BroadcastChannel X Y Z} {α : ℝ} {b : X → ℝ} {f : Fin 2 → Fin 3 → X}
    (cert : TwoByThreeBarrierCertificate T α b f) (p : ProbDist (Fin 2 × Fin 2))
    (hp : p.pmf ∈ cert.base) (a : Set.Icc (0 : ℝ) 1) :
    weightedBarrierSlope T α b (barrierEncodedLaw f (barrierFaceLaw p))
      (barrierEncodedLaw f (barrierAddedColumnLaw a.val a.property.1 a.property.2))
      cert.height cert.height_pos.le cert.height_lt_one.le < 0 :=
  (cert.upper p hp a).trans_lt (neg_neg_of_pos cert.gap_pos)


set_option maxHeartbeats 1500000 in
/-- Strict center decay forces a law reaching the comparison bound to
have zero new-column mass, even at the outer secant height. -/
private theorem barrier_center_contact_on_base {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (b : X → ℝ) (bound : ℝ) (f : Fin 2 → Fin 3 → X)
    (cert : TwoByThreeBarrierCertificate T α b f)
    (hY : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ cert.base → ∀ y,
      0 < ((bcDualJoint T (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ cert.base → ∀ z,
      0 < ((bcDualJoint T (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.2)).pmf z)
    (hAtCenter : ∀ p : ProbDist (Fin 2 × Fin 2),
      dualFuncG T α b (barrierEncodedLaw f (barrierFaceLaw p)) ≤ bound)
    (q : ProbDist (Fin 2 × Fin 3)) (hq : barrierColumnMass q.pmf ≤ cert.height)
    (hqBase : normalizedBarrierFace q.pmf ∈ cert.base)
    (hContact : bound ≤ dualFuncG T α b (barrierEncodedLaw f q)) :
    ∃ p : ProbDist (Fin 2 × Fin 2), p.pmf = normalizedBarrierFace q.pmf ∧
      barrierColumnMass q.pmf = 0 ∧ bound ≤ dualFuncG T α b (barrierEncodedLaw f (barrierFaceLaw p)) := by
  let δ := barrierColumnMass q.pmf
  obtain ⟨p, a, ha₀, ha₁, hp, hδ, hMix⟩ := barrierChart_decompose q (hq.trans_lt cert.height_lt_one)
  have hpBase : p.pmf ∈ cert.base := by rwa [hp]
  let P := barrierEncodedLaw f (barrierFaceLaw p)
  let Q := barrierEncodedLaw f (barrierAddedColumnLaw a ha₀ ha₁)
  have hEncoded : barrierEncodedLaw f q =
      Bridge.probMix (1 - δ) (sub_nonneg.mpr (hq.trans cert.height_lt_one.le)) (sub_le_self _ hδ) P Q := by
    conv_lhs => rw [hMix]
    exact map_probMix _ _ _ _ _
  have hCmp := dualFuncG_le_weightedBarrier T hα.1 hα.2 b P Q
    (barrier_encoded_disjoint f p ha₀ ha₁) (hY p hpBase) (hZ p hpBase) hδ hq cert.height_pos cert.height_lt_one.le
  have hSlope := cert.strict p hpBase ⟨a, ha₀, ha₁⟩
  rw [hEncoded] at hContact
  have hOnBase : δ = 0 := by
    rcases hδ.eq_or_lt with hZero | hPos
    · exact hZero.symm
    · have hStrict := (hCmp.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hPos hSlope))).trans_le
        (hAtCenter p)
      exact ((not_lt_of_ge hContact) hStrict).elim
  have hPContact : bound ≤ dualFuncG T α b P :=
    hContact.trans (hCmp.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hδ hSlope.le)))
  exact ⟨p, hp, hOnBase, hPContact⟩

set_option maxHeartbeats 1100000 in
/-- Every center contact in a certified cone, including at the full
secant height, lies on its base. Shrinking the base to a compact
neighborhood of that law yields the perturbed chart bound. -/
theorem eventually_barrier_chart_contact_le {Θ X Y Z : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ) (bound : Θ → ℝ) (center : Θ)
    (f : Fin 2 → Fin 3 → X) (cert : TwoByThreeBarrierCertificate (T center) (α center) (b center) f)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y))
    (hα : Continuous α) (hUnit : ∀ t, α t ∈ Set.Icc 0 1)
    (hb : ∀ x, Continuous (fun t => b t x))
    (hY : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ cert.base → ∀ y,
      0 < ((bcDualJoint (T center) (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ cert.base → ∀ z,
      0 < ((bcDualJoint (T center) (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.2)).pmf z)
    (hAtCenter : ∀ p : ProbDist (Fin 2 × Fin 2),
      dualFuncG (T center) (α center) (b center) (barrierEncodedLaw f (barrierFaceLaw p)) ≤ bound center)
    (hLocalBase : ∀ p : ProbDist (Fin 2 × Fin 2),
      bound center ≤ dualFuncG (T center) (α center) (b center) (barrierEncodedLaw f (barrierFaceLaw p)) →
      ∃ B : Set (Fin 2 × Fin 2 → ℝ), IsOpen B ∧ p.pmf ∈ B ∧
        ∀ᶠ t in 𝓝 center, ∀ p' : ProbDist (Fin 2 × Fin 2), p'.pmf ∈ B →
          dualFuncG (T t) (α t) (b t) (barrierEncodedLaw f (barrierFaceLaw p')) ≤ bound t)
    (q : ChartLaw (Fin 2 × Fin 3)) (hq : barrierColumnMass q.val ≤ cert.height)
    (hqBase : normalizedBarrierFace q.val ∈ cert.base)
    (hContact : bound center ≤ deterministicChartValue (T center) (α center) (b center) f q) :
    ∃ W : Set (ChartLaw (Fin 2 × Fin 3)), IsOpen W ∧ q ∈ W ∧
      ∀ᶠ t in 𝓝 center, ∀ q' ∈ W, deterministicChartValue (T t) (α t) (b t) f q' ≤ bound t := by
  let Q := ChartLaw.toProbDist q
  change bound center ≤ dualFuncG (T center) (α center) (b center) (barrierEncodedLaw f Q) at hContact
  obtain ⟨p, hp, hOnBase, hPContact⟩ := barrier_center_contact_on_base (T center) (hUnit center)
    (b center) (bound center) f cert hY hZ hAtCenter Q hq hqBase hContact
  have hpBase : p.pmf ∈ cert.base := by rwa [hp]
  have hqStrict : barrierColumnMass q.val < cert.height := by
    change barrierColumnMass Q.pmf < cert.height
    rw [hOnBase]
    exact cert.height_pos
  obtain ⟨B₁, hB₁, hpB₁, hLocal⟩ := hLocalBase p hPContact
  obtain ⟨S, hS, hSclosed, hSsub⟩ := exists_mem_nhds_isClosed_subset
    ((hB₁.inter cert.base_open).mem_nhds ⟨hpB₁, hpBase⟩)
  let B := interior S
  let K : Set (ChartLaw (Fin 2 × Fin 2)) := Subtype.val ⁻¹' S
  have hKclosed : IsClosed K := hSclosed.preimage continuous_subtype_val
  have hK : IsCompact K := hKclosed.isCompact
  have hInK (r : ChartLaw (Fin 2 × Fin 2)) (hr : r.val ∈ B) : r ∈ K := by
    change r.val ∈ S
    exact interior_subset hr
  have hKB (r : ChartLaw (Fin 2 × Fin 2)) (hr : r ∈ K) : r.val ∈ B₁ ∩ cert.base :=
    hSsub hr
  have hBase : ∀ᶠ t in 𝓝 center, ∀ r : ChartLaw (Fin 2 × Fin 2), r.val ∈ B →
      dualFuncG (T t) (α t) (b t) (barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist r))) ≤ bound t := by
    filter_upwards [hLocal] with t ht r hr
    exact ht (ChartLaw.toProbDist r) (hKB r (hInK r hr)).1
  have hNear := eventually_twoByThree_barrier_chart_le T α b bound center f cert.height_pos cert.height_lt_one
    hK B hInK hT hα hUnit hb
    (fun r hr => hY (ChartLaw.toProbDist r) (hKB r hr).2)
    (fun r hr => hZ (ChartLaw.toProbDist r) (hKB r hr).2)
    (fun r hr => cert.strict (ChartLaw.toProbDist r) (hKB r hr).2) hBase
  let W : Set (ChartLaw (Fin 2 × Fin 3)) :=
    {r | barrierColumnMass r.val < cert.height ∧ normalizedBarrierFace r.val ∈ B}
  have hW : IsOpen W := isOpen_barrierChart (isOpen_interior : IsOpen B) cert.height_lt_one.le
  refine ⟨W, hW, ?_, ?_⟩
  · refine ⟨hqStrict, ?_⟩
    change normalizedBarrierFace Q.pmf ∈ interior S
    rw [← hp]
    exact mem_interior_iff_mem_nhds.mpr hS
  · filter_upwards [hNear] with t ht r hr
    have hr' : barrierColumnMass r.val < cert.height ∧ normalizedBarrierFace r.val ∈ B := hr
    change dualFuncG (T t) (α t) (b t) (barrierEncodedLaw f (ChartLaw.toProbDist r)) ≤ bound t
    exact ht (ChartLaw.toProbDist r) hr'.1 hr'.2

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_barrier_chart_contact_le
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
