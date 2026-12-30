import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BarrierDecomposition
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity

/-! # Continuity of the actual finite-secanted Marton barrier -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private theorem continuous_condEntropy_of_pmf {Θ A B : Type*} [TopologicalSpace Θ]
    [Fintype A] [Fintype B] (P : Θ → ProbDist (A × B))
    (h : ∀ a, Continuous (fun t => (P t).pmf a)) :
    Continuous (fun t => condEntropy (P t)) := by
  have h₂ := continuous_entropy_of_pmf (fun t => (P t).snd) (fun b =>
    continuous_finsetSum Finset.univ (fun a _ => h (a, b)))
  exact (continuous_entropy_of_pmf P h).sub h₂

private theorem continuousAt_barrierEntropySlope {Θ A : Type*} [TopologicalSpace Θ] [Fintype A]
    (P Q : Θ → ProbDist A) (z : Θ)
    (hP : ∀ a, Continuous (fun t => (P t).pmf a)) (hQ : ∀ a, Continuous (fun t => (Q t).pmf a))
    (hPos : ∀ a, 0 < (P z).pmf a) :
    ContinuousAt (fun t => barrierEntropySlope (P t) (Q t)) z := by
  unfold barrierEntropySlope ContinuousAt
  apply tendsto_finsetSum _
  intro a _
  have hDiff : ContinuousAt (fun t => (Q t).pmf a - (P t).pmf a) z :=
    (hQ a).continuousAt.sub (hP a).continuousAt
  have hLog : ContinuousAt (fun u => log2 ((P u).pmf a)) z := by
    unfold log2
    have hLogAt : ContinuousAt Real.log ((P z).pmf a) := Real.continuousAt_log (hPos a).ne'
    have hPA : ContinuousAt (fun u => (P u).pmf a) z := (hP a).continuousAt
    have hComp : ContinuousAt (fun u : Θ => Real.log ((P u).pmf a)) z :=
      ContinuousAt.comp' (f := fun u : Θ => (P u).pmf a) hLogAt hPA
    exact hComp.div_const _
  exact ((hDiff.mul hLog).add (hDiff.div_const _)).neg

set_option maxHeartbeats 900000 in
/-- Positive base receiver-output marginals suffice for continuity of the
weighted barrier. The auxiliary-output term is the finite secant itself,
so it needs no positive-mass assumption. -/
theorem continuousAt_weightedBarrierSlope {Θ X Y Z U V : Type*}
    [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ)
    (P Q : Θ → ProbDist (U × V × X)) (z : Θ)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hb : ∀ x, Continuous (fun t => b t x))
    (hP : ∀ q, Continuous (fun t => (P t).pmf q)) (hQ : ∀ q, Continuous (fun t => (Q t).pmf q))
    (hY : ∀ y, 0 < ((bcDualJoint (T z) (P z)).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ y, 0 < ((bcDualJoint (T z) (P z)).map (fun j => j.2.2)).pmf y) :
    ContinuousAt (fun t => weightedBarrierSlope (T t) (α t) (b t) (P t) (Q t) δ₀ hδ₀ hδ₁) z := by
  let J (R : Θ → ProbDist (U × V × X)) (t : Θ) := bcDualJoint (T t) (R t)
  have hJ (R : Θ → ProbDist (U × V × X)) (hR : ∀ q, Continuous (fun t => (R t).pmf q))
      (q : (U × V × X) × (Y × Z)) : Continuous (fun t => (J R t).pmf q) :=
    (hR q.1).mul (hT q.1.2.2 q.2)
  have hPhi (R : Θ → ProbDist (U × V × X)) (hR : ∀ q, Continuous (fun t => (R t).pmf q)) :
      Continuous (fun t => barrierPhi (T t) (R t)) := by
    have hUV := continuous_condEntropy_of_pmf (fun t => (J R t).map (fun j => (j.1.1, j.1.2.1)))
      (continuous_mapped_pmf (J R) (hJ R hR) (fun j => (j.1.1, j.1.2.1)))
    have hZV := continuous_condEntropy_of_pmf (fun t => (J R t).map (fun j => (j.2.2, j.1.2.1)))
      (continuous_mapped_pmf (J R) (hJ R hR) (fun j => (j.2.2, j.1.2.1)))
    exact hUV.sub hZV
  have hK (R : Θ → ProbDist (U × V × X)) (hR : ∀ q, Continuous (fun t => (R t).pmf q)) :
      Continuous (fun t => dualFuncG_kNew (T t) (R t)) := by
    let A (t : Θ) : ProbDist (U × Y) := (J R t).map (fun j => (j.1.1, j.2.1))
    have hA (a : U × Y) : Continuous (fun t => (A t).pmf a) :=
      continuous_mapped_pmf (J R) (hJ R hR) (fun j => (j.1.1, j.2.1)) a
    change Continuous (fun t => -shannonEntropy (A t))
    exact (continuous_entropy_of_pmf A hA).neg
  let M (t : Θ) := Bridge.probMix (1 - δ₀) (sub_nonneg.mpr hδ₁) (by linarith) (P t) (Q t)
  have hM (q : U × V × X) : Continuous (fun t => (M t).pmf q) :=
    ((hP q).const_mul (1 - δ₀)).add ((hQ q).const_mul (1 - (1 - δ₀)))
  have hSY := continuousAt_barrierEntropySlope
    (fun t => (J P t).map (fun j => j.2.1)) (fun t => (J Q t).map (fun j => j.2.1)) z
    (continuous_mapped_pmf (J P) (hJ P hP) (fun j => j.2.1))
    (continuous_mapped_pmf (J Q) (hJ Q hQ) (fun j => j.2.1)) hY
  have hSZ := continuousAt_barrierEntropySlope
    (fun t => (J P t).map (fun j => j.2.2)) (fun t => (J Q t).map (fun j => j.2.2)) z
    (continuous_mapped_pmf (J P) (hJ P hP) (fun j => j.2.2))
    (continuous_mapped_pmf (J Q) (hJ Q hQ) (fun j => j.2.2)) hZ
  have hTilt := continuous_finsetSum Finset.univ (fun q _ => ((hQ q).sub (hP q)).mul (hb q.2.2))
  have hOne : Continuous (fun t : Θ => 1 - α t) := continuous_const.sub hα
  have hS := (hOne.continuousAt.mul hSY).add (hα.continuousAt.mul hSZ)
  exact (((((hPhi Q hQ).sub (hPhi P hP)).continuousAt.add hS).add hTilt.continuousAt).add
    (((hK M hM).sub (hK P hP)).const_mul (1 / δ₀)).continuousAt)

/-- The printed strict center secant controls a compact family of attached
rays under perturbation. Strict decay holds at every positive displacement. -/
theorem eventually_dualFuncG_strict_barrier_on_compact {Θ A X Y Z U V : Type*}
    [TopologicalSpace Θ] [TopologicalSpace A]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ)
    (P Q : A → ProbDist (U × V × X)) (center : Θ)
    {K : Set A} (hK : IsCompact K) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y))
    (hα : Continuous α) (hUnit : ∀ t, α t ∈ Set.Icc 0 1)
    (hb : ∀ x, Continuous (fun t => b t x))
    (hP : ∀ q, Continuous (fun a => (P a).pmf q)) (hQ : ∀ q, Continuous (fun a => (Q a).pmf q))
    (hDisjoint : ∀ a ∈ K, ∀ v : V, ((P a).map (fun t => t.2.1)).pmf v = 0 ∨
      ((Q a).map (fun t => t.2.1)).pmf v = 0)
    (hY : ∀ a ∈ K, ∀ y, 0 < ((bcDualJoint (T center) (P a)).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ a ∈ K, ∀ z, 0 < ((bcDualJoint (T center) (P a)).map (fun j => j.2.2)).pmf z)
    (hStrict : ∀ a ∈ K, weightedBarrierSlope (T center) (α center) (b center)
      (P a) (Q a) δ₀ hδ₀.le hδ₁ < 0) :
    ∀ᶠ t in 𝓝 center, ∀ a ∈ K, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ hd : δ ≤ δ₀,
      dualFuncG (T t) (α t) (b t)
        (Bridge.probMix (1 - δ) (sub_nonneg.mpr (hd.trans hδ₁)) (by linarith [hδ]) (P a) (Q a)) <
          dualFuncG (T t) (α t) (b t) (P a) := by
  let J (z : Θ × A) := bcDualJoint (T z.1) (P z.2)
  let y (z : Θ × A) : ProbDist Y := (J z).map (fun j => j.2.1)
  let z (w : Θ × A) : ProbDist Z := (J w).map (fun j => j.2.2)
  let D (z : Θ × A) := weightedBarrierSlope (T z.1) (α z.1) (b z.1) (P z.2) (Q z.2) δ₀ hδ₀.le hδ₁
  let S := {w : Θ × A | (∀ j, 0 < (y w).pmf j) ∧ (∀ j, 0 < (z w).pmf j) ∧ D w < 0}
  have hS : ({center} : Set Θ) ×ˢ K ⊆ interior S := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    change t = center at ht
    subst t
    have hJ (q : (U × V × X) × (Y × Z)) : Continuous (fun w => (J w).pmf q) :=
      ((hP q.1).comp continuous_snd).mul ((hT q.1.2.2 q.2).comp continuous_fst)
    have hYct (y' : Y) : Continuous (fun w => (y w).pmf y') :=
      continuous_mapped_pmf J hJ (fun j => j.2.1) y'
    have hZct (z' : Z) : Continuous (fun w => (z w).pmf z') :=
      continuous_mapped_pmf J hJ (fun j => j.2.2) z'
    have hDct : ContinuousAt D (center, a) :=
      continuousAt_weightedBarrierSlope (T ∘ Prod.fst) (α ∘ Prod.fst)
        (fun w => b w.1) (P ∘ Prod.snd) (Q ∘ Prod.snd) (center, a) hδ₀.le hδ₁
        (fun x r => (hT x r).comp continuous_fst) (hα.comp continuous_fst)
        (fun x => (hb x).comp continuous_fst) (fun j => (hP j).comp continuous_snd)
        (fun j => (hQ j).comp continuous_snd) (hY a ha) (hZ a ha)
    have hyNear : ∀ᶠ w in 𝓝 (center, a), ∀ j, 0 < (y w).pmf j :=
      eventually_all.2 fun j => (hYct j).continuousAt.eventually_const_lt (hY a ha j)
    have hzNear : ∀ᶠ w in 𝓝 (center, a), ∀ j, 0 < (z w).pmf j :=
      eventually_all.2 fun j => (hZct j).continuousAt.eventually_const_lt (hZ a ha j)
    have hDnear : ∀ᶠ w in 𝓝 (center, a), D w < 0 := hDct.eventually_lt_const (hStrict a ha)
    exact mem_interior_iff_mem_nhds.mpr (hyNear.and (hzNear.and hDnear))
  obtain ⟨N, M, hN, _, hCenter, hKM, hNM⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hS
  filter_upwards [hN.mem_nhds (hCenter (Set.mem_singleton _))] with t ht a ha δ hδ hd
  have h : (t, a) ∈ S := interior_subset (hNM (Set.mk_mem_prod ht (hKM ha) : (t, a) ∈ N ×ˢ M))
  have hBound := dualFuncG_le_weightedBarrier (T t) (hUnit t).1 (hUnit t).2 (b t) (P a) (Q a)
    (hDisjoint a ha) h.1 h.2.1 hδ.le hd hδ₀ hδ₁
  exact hBound.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hδ h.2.2))

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_weightedBarrierSlope,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncG_strict_barrier_on_compact] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
