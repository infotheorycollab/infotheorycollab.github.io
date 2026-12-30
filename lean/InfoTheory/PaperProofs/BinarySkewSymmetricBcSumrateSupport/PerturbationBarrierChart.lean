import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationConeChart

/-! # Passing a strict BSSC barrier to a relatively open chart neighborhood -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

lemma barrier_encoded_disjoint {X : Type*} [Fintype X] (f : Fin 2 → Fin 3 → X)
    (P : ProbDist (Fin 2 × Fin 2)) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∀ v : Fin 3,
      ((barrierEncodedLaw f (barrierFaceLaw P)).map (fun t => t.2.1)).pmf v = 0 ∨
      ((barrierEncodedLaw f (barrierAddedColumnLaw a ha₀ ha₁)).map (fun t => t.2.1)).pmf v = 0 := by
  obtain ⟨_, hFace, hColumn⟩ := bssc_productFace_barrier_weights P a ha₀ ha₁
  have hProj (p : ProbDist (Fin 2 × Fin 3)) :
      (barrierEncodedLaw f p).map (fun t => t.2.1) = p.snd := by
    rw [barrierEncodedLaw, Bridge.map_comp_eq]
    refine probDist_eq_of_pmf_eq fun v => ?_
    classical
    simp only [ProbDist.map, ProbDist.snd, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  intro v
  rw [hProj, hProj]
  by_cases hv : v = 2
  · left
    subst v
    change ∑ u : Fin 2, (barrierFaceLaw P).pmf (u, 2) = 0
    exact Finset.sum_eq_zero fun u _ => hFace u
  · right
    change ∑ u : Fin 2, (barrierAddedColumnLaw a ha₀ ha₁).pmf (u, v) = 0
    exact Finset.sum_eq_zero fun u _ => by
      simpa only [barrierThirdColumn, ite_eq_right hv] using congrFun hColumn (u, v)

/-- A strict finite-secant center certificate controls the actual encoder
throughout the relatively open two-by-three projective cone. -/
theorem eventually_twoByThree_barrier_chart_le {Θ X Y Z : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ) (bound : Θ → ℝ) (center : Θ)
    (f : Fin 2 → Fin 3 → X) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ < 1)
    {K : Set (ChartLaw (Fin 2 × Fin 2))} (hK : IsCompact K) (B : Set (Fin 2 × Fin 2 → ℝ))
    (hKB : ∀ p : ChartLaw (Fin 2 × Fin 2), p.val ∈ B → p ∈ K)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y))
    (hα : Continuous α) (hUnit : ∀ t, α t ∈ Set.Icc 0 1)
    (hb : ∀ x, Continuous (fun t => b t x))
    (hY : ∀ p ∈ K, ∀ y, 0 < ((bcDualJoint (T center)
      (barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist p)))).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ p ∈ K, ∀ z, 0 < ((bcDualJoint (T center)
      (barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist p)))).map (fun j => j.2.2)).pmf z)
    (hStrict : ∀ p ∈ K, ∀ a : Set.Icc (0 : ℝ) 1,
      weightedBarrierSlope (T center) (α center) (b center)
        (barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist p)))
        (barrierEncodedLaw f (barrierAddedColumnLaw a.val a.property.1 a.property.2))
        δ₀ hδ₀.le hδ₁.le < 0)
    (hBase : ∀ᶠ t in 𝓝 center, ∀ p : ChartLaw (Fin 2 × Fin 2), p.val ∈ B →
      dualFuncG (T t) (α t) (b t) (barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist p))) ≤ bound t) :
    ∀ᶠ t in 𝓝 center, ∀ q : ProbDist (Fin 2 × Fin 3), barrierColumnMass q.pmf < δ₀ →
      normalizedBarrierFace q.pmf ∈ B → dualFuncG (T t) (α t) (b t) (barrierEncodedLaw f q) ≤ bound t := by
  let A := ChartLaw (Fin 2 × Fin 2) × Set.Icc (0 : ℝ) 1
  let P (r : A) := barrierEncodedLaw f (barrierFaceLaw (ChartLaw.toProbDist r.1))
  let Q (r : A) := barrierEncodedLaw f (barrierAddedColumnLaw r.2.val r.2.property.1 r.2.property.2)
  have hP : ∀ q, Continuous (fun r => (P r).pmf q) := by
    unfold P barrierEncodedLaw barrierFaceLaw
    apply continuous_mapped_pmf
    apply continuous_mapped_pmf
    intro x
    exact (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have hQ : ∀ q, Continuous (fun r => (Q r).pmf q) := by
    unfold Q barrierEncodedLaw
    apply continuous_mapped_pmf
    intro x
    have hRw (r : A) : (barrierAddedColumnLaw r.2.val r.2.property.1 r.2.property.2).pmf x =
        barrierThirdColumn r.2.val x :=
      congrFun (bssc_productFace_barrier_weights (ProbDist.uniform : ProbDist (Fin 2 × Fin 2))
        r.2.val r.2.property.1 r.2.property.2).2.2 x
    simp_rw [hRw]
    unfold barrierThirdColumn
    split_ifs
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const
  have hComp : IsCompact (K ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) := hK.prod isCompact_univ
  have hBound := eventually_dualFuncG_strict_barrier_on_compact T α b P Q center hComp hδ₀ hδ₁.le hT hα
    hUnit hb hP hQ
    (fun a _ => barrier_encoded_disjoint f (ChartLaw.toProbDist a.1) a.2.property.1 a.2.property.2)
    (fun a ha => hY a.1 ha.1) (fun a ha => hZ a.1 ha.1) (fun a ha => hStrict a.1 ha.1 a.2)
  filter_upwards [hBound, hBase] with t ht hbnd q hδ hq
  obtain ⟨p, a, ha₀, ha₁, hp, hδ₀', hMix⟩ := barrierChart_decompose q (hδ.trans hδ₁)
  let r : A := (ProbDist.toChartLaw p, ⟨a, ha₀, ha₁⟩)
  have hPB : r.1.val ∈ B := by change p.pmf ∈ B; rwa [hp]
  have hr : r ∈ K ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := ⟨hKB r.1 hPB, Set.mem_univ _⟩
  have hf : dualFuncG (T t) (α t) (b t) (P r) ≤ bound t := hbnd r.1 hPB
  have hEncoded : barrierEncodedLaw f q =
      Bridge.probMix (1 - barrierColumnMass q.pmf) (by linarith) (by linarith) (P r) (Q r) := by
    conv_lhs => rw [hMix]
    unfold P Q barrierEncodedLaw
    rw [map_probMix]
    rfl
  rcases hδ₀'.eq_or_lt with hz | hz
  · rw [hEncoded]
    have hZero : Bridge.probMix (1 - barrierColumnMass q.pmf) (by linarith) (by linarith) (P r) (Q r) =
        P r := by
      refine probDist_eq_of_pmf_eq fun x => ?_
      simp [Bridge.probMix, ← hz]
    rwa [hZero]
  · rw [hEncoded]
    exact (ht r hr (barrierColumnMass q.pmf) hz hδ.le).le.trans hf

/-- Every receiver output reachable with positive probability from any
input word has positive marginal probability on a surjective face with
full support. This also applies when the receivers are exchanged. -/
theorem barrier_face_output_pos {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (f : Fin 2 → Fin 3 → X) (P : ProbDist (Fin 2 × Fin 2))
    (hP : ∀ uv, 0 < P.pmf uv) (hF : ∀ x, ∃ u v : Fin 2, f u v.castSucc = x)
    (hY : ∀ y, ∃ x z, 0 < T.trans x (y, z))
    (hZ : ∀ z, ∃ x y, 0 < T.trans x (y, z)) :
    let Q := barrierEncodedLaw f (barrierFaceLaw P)
    let J := bcDualJoint T Q
    (∀ y, 0 < (J.map (fun t => t.2.1)).pmf y) ∧
      (∀ z, 0 < (J.map (fun t => t.2.2)).pmf z) := by
  intro Q J
  have hFace := (bssc_productFace_barrier_weights P 0 le_rfl zero_le_one).1
  have hWord (x : X) : ∃ u v : Fin 2, 0 < Q.pmf (u, v.castSucc, x) := by
    obtain ⟨u, v, hf⟩ := hF x
    refine ⟨u, v, barrier_map_positive_of_atom (barrierFaceLaw P)
      (fun uv => (uv.1, uv.2, f uv.1 uv.2)) (u, v.castSucc) (u, v.castSucc, x) (by rw [hf]) ?_⟩
    rw [hFace]
    exact hP (u, v)
  constructor
  · intro y
    obtain ⟨x, z, ht⟩ := hY y
    obtain ⟨u, v, hp⟩ := hWord x
    exact barrier_map_positive_of_atom J (fun t => t.2.1) ((u, v.castSucc, x), y, z) y rfl
      (mul_pos hp ht)
  · intro z
    obtain ⟨x, y, ht⟩ := hZ z
    obtain ⟨u, v, hp⟩ := hWord x
    exact barrier_map_positive_of_atom J (fun t => t.2.2) ((u, v.castSucc, x), y, z) z rfl
      (mul_pos hp ht)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_twoByThree_barrier_chart_le,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_face_output_pos] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
