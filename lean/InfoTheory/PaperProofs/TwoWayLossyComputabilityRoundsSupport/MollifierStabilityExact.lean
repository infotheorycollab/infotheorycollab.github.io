import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.MollifierStability
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stability from the manuscript's continuity assumptions

Compactness gives a uniform bound on the input. The partial concave envelope is
continuous on the product interior, which has full measure in the product of
simplices. Its defect is therefore integrable.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset MeasureTheory Set InfoTheory InfoTheory.Bridge
open scoped Classical

private lemma stabilityAffineSimplex_closed (m : ℕ) : IsClosed (affineSimplex m) := by
  rw [show affineSimplex m =
      (⋂ i : Fin (m - 1), {u : Fin (m - 1) → ℝ | 0 ≤ u i}) ∩
        {u : Fin (m - 1) → ℝ | ∑ i, u i ≤ 1} by ext; simp [affineSimplex]]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

private lemma stabilityAffineSimplex_compact (m : ℕ) : IsCompact (affineSimplex m) := by
  refine (isCompact_Icc (a := (0 : Fin (m - 1) → ℝ)) (b := 1)).of_isClosed_subset
    (stabilityAffineSimplex_closed m) ?_
  intro u hu
  exact ⟨hu.1, fun i =>
    (single_le_sum (fun j _ => hu.1 j) (mem_univ i)).trans hu.2⟩

private lemma stabilityAffineSimplex_convex (m : ℕ) : Convex ℝ (affineSimplex m) := by
  intro u hu v hv a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
  · change ∑ i, (a * u i + b * v i) ≤ 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    calc
      a * (∑ i, u i) + b * (∑ i, v i) ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = 1 := by simpa using hab

/-- Evaluate a function on the product of simplices in affine coordinates,
extending it by zero off the domain. -/
noncomputable def stabilityAffineLift {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ)) : ℝ :=
  if hz : z ∈ affineSimplexProd k l then
    h (probDistOfAffine hk z.1 hz.1) (probDistOfAffine hl z.2 hz.2)
  else 0

private lemma stabilityAffineLift_bdd {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hh : ContinuousOn (stabilityAffineLift hk hl h) (affineSimplexProd k l)) :
    ∃ M : ℝ, ∀ a b, |h a b| ≤ M := by
  have hS : IsCompact (affineSimplexProd k l) :=
    (stabilityAffineSimplex_compact k).prod (stabilityAffineSimplex_compact l)
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn (continuous_abs.comp_continuousOn hh)).bddAbove
  refine ⟨M, fun a b => ?_⟩
  let z := (affineOfProbDist hk a, affineOfProbDist hl b)
  have hz : z ∈ affineSimplexProd k l := ⟨affineOfProbDist_mem hk a, affineOfProbDist_mem hl b⟩
  have hb := hM (mem_image_of_mem (fun z => |stabilityAffineLift hk hl h z|) hz)
  simpa [stabilityAffineLift, hz, z, probDistOfAffine_affineOfProbDist] using hb

private lemma concB_abs_sub_first_le {X Y : Type*} [Fintype X] [Fintype Y]
    {h : ProbDist X → ProbDist Y → ℝ} {M ε : ℝ} (hM : ∀ a b, h a b ≤ M)
    (a a' : ProbDist X) (b : ProbDist Y) (hd : ∀ c, |h a c - h a' c| ≤ ε) :
    |concB h a b - concB h a' b| ≤ ε := by
  have hle : ∀ (x y : ProbDist X), (∀ c, h x c - h y c ≤ ε) →
      concB h x b ≤ concB h y b + ε := by
    intro x y hxy
    apply csSup_le (concB_set_nonempty h x b)
    rintro _ ⟨m, v, child, hbary, rfl⟩
    calc
      ∑ j, v.pmf j * h x (child j)
          ≤ ∑ j, v.pmf j * (h y (child j) + ε) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by linarith [hxy (child j)]) (v.nonneg j)
      _ = (∑ j, v.pmf j * h y (child j)) + ε := by
        simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, v.sum_one, one_mul]
      _ ≤ concB h y b + ε := add_le_add
        (le_csSup (concB_set_bddAbove hM y b) ⟨m, v, child, hbary, rfl⟩) le_rfl
  rw [abs_le]
  constructor
  · linarith [hle a' a (fun c => by linarith [(abs_le.mp (hd c)).1])]
  · linarith [hle a a' (fun c => (abs_le.mp (hd c)).2)]

private lemma stabilityConcB_affine_concave {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ) {M : ℝ}
    (hM : ∀ a b, h a b ≤ M) {u : Fin (k - 1) → ℝ} (hu : u ∈ affineSimplex k) :
    ConcaveOn ℝ (affineSimplex l) (fun v => stabilityAffineLift hk hl (concB h) (u, v)) := by
  refine ⟨stabilityAffineSimplex_convex l, ?_⟩
  intro v hv w hw p q hp hq hpq
  have hm := stabilityAffineSimplex_convex l hv hw hp hq hpq
  let weights : ProbDist (Fin 2) :=
    { pmf := Fin.cases p (fun _ => q)
      nonneg := by intro j; fin_cases j <;> assumption
      sum_one := by rw [Fin.sum_univ_two]; exact hpq }
  let b₁ := probDistOfAffine hl v hv
  let b₂ := probDistOfAffine hl w hw
  let bm := probDistOfAffine hl (p • v + q • w) hm
  let child : Fin 2 → ProbDist (Fin l) := Fin.cases b₁ (fun _ => b₂)
  have hbary : ∀ y, ∑ j, weights.pmf j * (child j).pmf y = bm.pmf y := by
    intro y
    rw [Fin.sum_univ_two]
    change p * b₁.pmf y + q * b₂.pmf y = bm.pmf y
    simp only [b₁, b₂, bm, probDistOfAffine]
    split_ifs
    · rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      linarith
  have hj := isConcaveB_concB hM (probDistOfAffine hk u hu) bm 1 weights child hbary
  rw [Fin.sum_univ_two] at hj
  have hv' : (u, v) ∈ affineSimplexProd k l := ⟨hu, hv⟩
  have hw' : (u, w) ∈ affineSimplexProd k l := ⟨hu, hw⟩
  have hm' : (u, p • v + q • w) ∈ affineSimplexProd k l := ⟨hu, hm⟩
  change p * concB h (probDistOfAffine hk u hu) b₁ +
    q * concB h (probDistOfAffine hk u hu) b₂ ≤ concB h (probDistOfAffine hk u hu) bm at hj
  simpa [stabilityAffineLift, hv', hw', hm', smul_eq_mul, bm, b₁, b₂] using hj

private lemma stabilityConcB_continuousOn_interior {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hh : ContinuousOn (stabilityAffineLift hk hl h) (affineSimplexProd k l))
    {M : ℝ} (hM : ∀ a b, h a b ≤ M) :
    ContinuousOn (stabilityAffineLift hk hl (concB h)) (interior (affineSimplexProd k l)) := by
  have hS : IsCompact (affineSimplexProd k l) :=
    (stabilityAffineSimplex_compact k).prod (stabilityAffineSimplex_compact l)
  have hu := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hh)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hxS := interior_subset hx
  have hxB : x.2 ∈ interior (affineSimplex l) := by
    rw [affineSimplexProd, interior_prod_eq] at hx
    exact hx.2
  obtain ⟨δa, hδa, ha⟩ := hu (ε / 3) (by linarith)
  have hconc := stabilityConcB_affine_concave hk hl h hM hxS.1
  obtain ⟨δb, hδb, hb⟩ :=
    Metric.continuousOn_iff.mp hconc.continuousOn_interior x.2 hxB (ε / 3) (by linarith)
  refine ⟨min δa δb, lt_min hδa hδb, ?_⟩
  intro y hy hdist
  have hyS := interior_subset hy
  have hyB : y.2 ∈ interior (affineSimplex l) := by
    rw [affineSimplexProd, interior_prod_eq] at hy
    exact hy.2
  have hdist_a : dist y.1 x.1 < δa := by
    rw [Prod.dist_eq] at hdist
    exact (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdist_b : dist y.2 x.2 < δb := by
    rw [Prod.dist_eq] at hdist
    exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  let mid := (x.1, y.2)
  have hmidS : mid ∈ affineSimplexProd k l := ⟨hxS.1, hyS.2⟩
  have hdiff₁ :
      dist (stabilityAffineLift hk hl (concB h) y) (stabilityAffineLift hk hl (concB h) mid) ≤ ε / 3 := by
    rw [Real.dist_eq]
    simp only [stabilityAffineLift, hyS, hmidS, dite_true, mid]
    apply concB_abs_sub_first_le hM
    intro b
    let v := affineOfProbDist hl b
    have hv := affineOfProbDist_mem hl b
    have hxv : (x.1, v) ∈ affineSimplexProd k l := ⟨hxS.1, hv⟩
    have hyv : (y.1, v) ∈ affineSimplexProd k l := ⟨hyS.1, hv⟩
    have hdist' : dist (y.1, v) (x.1, v) < δa := by simpa using hdist_a
    have h := (ha (y.1, v) hyv (x.1, v) hxv hdist').le
    simpa [Real.dist_eq, stabilityAffineLift, hxv, hyv, v, probDistOfAffine_affineOfProbDist] using h
  have hdiff₂ :
      dist (stabilityAffineLift hk hl (concB h) mid) (stabilityAffineLift hk hl (concB h) x) < ε / 3 :=
    hb y.2 hyB hdist_b
  have ht := dist_triangle (stabilityAffineLift hk hl (concB h) y)
    (stabilityAffineLift hk hl (concB h) mid) (stabilityAffineLift hk hl (concB h) x)
  linarith

private lemma stabilityAffineLift_sub {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (f g : ProbDist (Fin k) → ProbDist (Fin l) → ℝ) :
    stabilityAffineLift hk hl (fun a b => f a b - g a b) =
      fun z => stabilityAffineLift hk hl f z - stabilityAffineLift hk hl g z := by
  funext z
  by_cases hz : z ∈ affineSimplexProd k l <;> simp [stabilityAffineLift, hz]

private lemma stabilityDefect_integrable_B {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hh : ContinuousOn (stabilityAffineLift hk hl h) (affineSimplexProd k l))
    {M : ℝ} (hM : ∀ a b, |h a b| ≤ M) :
    IntegrableOn (stabilityAffineLift hk hl (fun a b => concB h a b - h a b))
      (affineSimplexProd k l) volume := by
  let S := affineSimplexProd k l
  let e := stabilityAffineLift hk hl (fun a b => concB h a b - h a b)
  have hS : IsCompact S := (stabilityAffineSimplex_compact k).prod (stabilityAffineSimplex_compact l)
  have hS_convex : Convex ℝ S := (stabilityAffineSimplex_convex k).prod (stabilityAffineSimplex_convex l)
  have hM_ub : ∀ a b, h a b ≤ M := fun a b => (le_abs_self _).trans (hM a b)
  have hce : ContinuousOn e (interior S) := by
    dsimp only [e]
    rw [stabilityAffineLift_sub]
    exact (stabilityConcB_continuousOn_interior hk hl h hh hM_ub).sub (hh.mono interior_subset)
  let _ : (volume : Measure ((Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ))).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin (k - 1) → ℝ)).prod
      (volume : Measure (Fin (l - 1) → ℝ)))
    infer_instance
  have hfull : interior S =ᵐ[volume] S := interior_ae_eq_of_null_frontier
    (Convex.addHaar_frontier volume hS_convex)
  have hae : AEStronglyMeasurable e (volume.restrict S) := by
    rw [← Measure.restrict_congr_set hfull]
    exact hce.aestronglyMeasurable isOpen_interior.measurableSet
  refine Integrable.mono' (integrableOn_const (hs := hS.measure_lt_top.ne) (C := 2 * M)) hae ?_
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with z hz
  let a := probDistOfAffine hk z.1 hz.1
  let b := probDistOfAffine hl z.2 hz.2
  have hge := le_concB hM_ub a b
  have hle := concB_le_const hM_ub a b
  have hz' : z ∈ affineSimplexProd k l := hz
  simp only [stabilityAffineLift, hz', dite_true, Real.norm_eq_abs]
  change |concB h a b - h a b| ≤ 2 * M
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith [(abs_le.mp (hM a b)).1]

private lemma stabilityAffineLift_swap {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ) :
    stabilityAffineLift hl hk (fun b a => h a b) = stabilityAffineLift hk hl h ∘ Prod.swap := by
  funext ⟨v, u⟩
  by_cases hz : (v, u) ∈ affineSimplexProd l k
  · have hz' : (u, v) ∈ affineSimplexProd k l := ⟨hz.2, hz.1⟩
    simp [stabilityAffineLift, hz, hz']
  · have hz' : (u, v) ∉ affineSimplexProd k l := fun hu => hz ⟨hu.2, hu.1⟩
    simp [stabilityAffineLift, hz, hz']

private lemma stabilityDefect_integrable_A {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hh : ContinuousOn (stabilityAffineLift hk hl h) (affineSimplexProd k l))
    {M : ℝ} (hM : ∀ a b, |h a b| ≤ M) :
    IntegrableOn (stabilityAffineLift hk hl (fun a b => concA h a b - h a b))
      (affineSimplexProd k l) volume := by
  have hc : ContinuousOn (stabilityAffineLift hl hk (fun b a => h a b)) (affineSimplexProd l k) := by
    rw [stabilityAffineLift_swap]
    exact hh.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩)
  have hi := stabilityDefect_integrable_B hl hk (fun b a => h a b) hc (fun b a => hM a b)
  change IntegrableOn (stabilityAffineLift hl hk (fun b a => concA h a b - h a b))
    (affineSimplexProd l k) volume at hi
  rw [stabilityAffineLift_swap] at hi
  have he : (Prod.swap : (Fin (l - 1) → ℝ) × (Fin (k - 1) → ℝ) → _) ⁻¹' affineSimplexProd k l =
      affineSimplexProd l k := by
    ext ⟨v, u⟩
    simp [affineSimplexProd, and_comm]
  rw [← he] at hi
  exact (Measure.measurePreserving_swap.integrableOn_comp_preimage
    (MeasurableEquiv.prodComm).measurableEmbedding).mp hi

/-- Theorem 1 in the first-concave case, with the boundedness and integrability
consequences derived from the printed continuity hypotheses. -/
theorem theorem1_l1_defect_stability_left_exact {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hcont : ContinuousOn (stabilityAffineLift (by omega : 1 ≤ k) (by omega : 1 ≤ l) h)
      (affineSimplexProd k l))
    {ω : ℝ → ℝ}
    (hmod : ∀ a a' b b' (v : ℝ), 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |h a b - h a' b'| ≤ ω v)
    (hconc : ∀ b t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) a₁ a₂,
      t * h a₁ b + (1 - t) * h a₂ b ≤ h (probMix t ht0 ht1 a₁ a₂) b)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    sSup (Set.range (fun s : ProbDist (Fin k) × ProbDist (Fin l) => sconc h s.1 s.2 - h s.1 s.2)) ≤
      2 * ω η + (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
        ∫ z in affineSimplexProd k l,
          stabilityAffineLift (by omega : 1 ≤ k) (by omega : 1 ≤ l)
            (fun a b => concB h a b - h a b) z := by
  obtain ⟨M, hM⟩ := stabilityAffineLift_bdd (by omega : 1 ≤ k) (by omega : 1 ≤ l) h hcont
  have hint := stabilityDefect_integrable_B (by omega : 1 ≤ k) (by omega : 1 ≤ l) h hcont hM
  refine csSup_le ⟨_, ⟨(pointMass ⟨0, by omega⟩, pointMass ⟨0, by omega⟩), rfl⟩⟩ ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact theorem1_l1_defect_stability_left hk hl h hcont hmod hconc ⟨M, hM⟩ hη0 hη1 hint a b

/-- Theorem 1 in the second-concave case, with the boundedness and integrability
consequences derived from the printed continuity hypotheses. -/
theorem theorem1_l1_defect_stability_right_exact {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hcont : ContinuousOn (stabilityAffineLift (by omega : 1 ≤ k) (by omega : 1 ≤ l) h)
      (affineSimplexProd k l))
    {ω : ℝ → ℝ}
    (hmod : ∀ a a' b b' (v : ℝ), 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |h a b - h a' b'| ≤ ω v)
    (hconc : ∀ a t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) b₁ b₂,
      t * h a b₁ + (1 - t) * h a b₂ ≤ h a (probMix t ht0 ht1 b₁ b₂))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    sSup (Set.range (fun s : ProbDist (Fin k) × ProbDist (Fin l) => sconc h s.1 s.2 - h s.1 s.2)) ≤
      2 * ω η + (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
        ∫ z in affineSimplexProd k l,
          stabilityAffineLift (by omega : 1 ≤ k) (by omega : 1 ≤ l)
            (fun a b => concA h a b - h a b) z := by
  obtain ⟨M, hM⟩ := stabilityAffineLift_bdd (by omega : 1 ≤ k) (by omega : 1 ≤ l) h hcont
  have hint := stabilityDefect_integrable_A (by omega : 1 ≤ k) (by omega : 1 ≤ l) h hcont hM
  refine csSup_le ⟨_, ⟨(pointMass ⟨0, by omega⟩, pointMass ⟨0, by omega⟩), rfl⟩⟩ ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact theorem1_l1_defect_stability_right hk hl h hcont hmod hconc ⟨M, hM⟩ hη0 hη1 hint a b

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
