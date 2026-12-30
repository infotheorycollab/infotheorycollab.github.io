import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridDecay
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitSeries
import InfoTheory.Problems.SbmMultiCommunityThreshold

open Set Filter Topology
open InfoTheory.Problems.SbmMultiCommunityThreshold
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

/-- Contiguity in both directions, quantified over arbitrary event sequences. -/
def MutuallyContiguousSBM (q : ℕ) (a b d : ℝ) : Prop :=
  ∀ E : (n : ℕ) → Finset (Graph n),
    Tendsto (fun n => ∑ G ∈ E n, sbmProb n q a b G) atTop (𝓝 0) ↔
      Tendsto (fun n => ∑ G ∈ E n, erProb n d G) atTop (𝓝 0)

def withinRate (q : ℕ) (t d : ℝ) := d * (1 + (q-1:ℝ)*t)
def acrossRate (t d : ℝ) := d * (1-t)

/-- Uniform in all estimators, so the result excludes even subsequential
weak recovery. This quantifier matters for the contiguity theorem. -/
def NoOverlapAdvantage (q : ℕ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ est : Graph n → Fin n → Fin q,
    (1 : ℝ) / ((q ^ n : ℕ) : ℝ) *
      ∑ σ : Fin n → Fin q, ∑ G : Graph n,
        sbmCondProb n q a b σ G * maxPermOverlap σ (est G) < 1 / (q : ℝ) + ε

lemma NoOverlapAdvantage.noRecovery {q : ℕ} {a b : ℝ} (h : NoOverlapAdvantage q a b) :
    ¬ sbmWeakRecoveryAchievable q a b := by
  rintro ⟨δ,hδ,N,hN⟩
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (h δ hδ)).exists
  obtain ⟨f,hf⟩ := hN n hn
  exact (he f).not_ge hf

/-- Cited input. Gu and Polyanskiy, Commun. Math. Phys. 404 (2023),
Theorem 38, p. 811, Eqs. (225)–(227), in the mean/eigenvalue parametrization.
For positive rates see also Mossel, Sly and Sohn, Ann. Probab. 53 (2025),
Theorem 2.1. Level posterior recursion is the distributional formulation
of the broadcast (Gu and Polyanskiy, COLT 2023, Eqs. (6)–(7)), with
zero-information branches removed by independent Poisson thinning. -/
def TreeGraphTransfer : Prop :=
  ∀ (q : ℕ) (t d : ℝ), 3 ≤ q → 1 < d → t ∈ domain q → t < 1 → t ≠ 0 →
    TreeNonreconstruction q d t →
    NoOverlapAdvantage q (withinRate q t d) (acrossRate t d)

/-- Cited input. Mossel, Sly and Sohn, arXiv:2406.15957v2, p. 3,
monotonicity by edge deletion and Theorem 1.1(1). Failure at one
strictly larger degree witnesses strict subcriticality. In Def. 2.3
the limsup uses equal weights per class. This differs from the overlap
here by at most the sum of absolute deviations of empirical class
frequencies from 1/q, vanishing in expectation for the uniform prior. -/
def ContiguityTransfer : Prop :=
  ∀ (q : ℕ) (t d : ℝ), 3 ≤ q → 1 < d → t ∈ domain q → t < 1 → t ≠ 0 →
    0 < withinRate q t d → 0 < acrossRate t d →
    (∃ d' > d, NoOverlapAdvantage q (withinRate q t d') (acrossRate t d')) →
    MutuallyContiguousSBM q (withinRate q t d) (acrossRate t d) d

theorem hybrid_converse (transfer : TreeGraphTransfer) (contig : ContiguityTransfer)
    {q : ℕ} {d t c : ℝ} (hq : 3 ≤ q) (hd : 1 < d) (hc : 0 ≤ c) (hcap : c ≤ cSym q)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0)
    (hm : pathValue q c t d ≤ 1) (hs : pathValue q c t d < 1 ∨ c < cSym q) :
    TreeNonreconstruction q d t ∧
    ¬ sbmWeakRecoveryAchievable q (withinRate q t d) (acrossRate t d) ∧
    (0 < withinRate q t d → 0 < acrossRate t d → pathValue q c t d < 1 →
      MutuallyContiguousSBM q (withinRate q t d) (acrossRate t d) d) := by
  have h := tree_nonreconstruction hq hd hc hcap ht ht1 hne hm hs
  refine ⟨h, (transfer q t d hq hd ht ht1 hne h).noRecovery, ?_⟩
  intro ha hb hlt
  have hC := (pathValue_continuous hq hc ht ht1).continuousAt (Ici_mem_nhds hd)
  have hE := hC.continuousWithinAt (s := Ioi d) |>.eventually (gt_mem_nhds hlt)
  obtain ⟨d',hg,h'⟩ := ((show ∀ᶠ x in 𝓝[>] d, d < x from self_mem_nhdsWithin).and hE).exists
  have hd' := hd.trans (show d < d' from hg)
  refine contig q t d hq hd ht ht1 hne ha hb ⟨d', hg, transfer q t d' hq hd' ht ht1 hne ?_⟩
  exact tree_nonreconstruction hq hd' hc hcap ht ht1 hne h'.le (Or.inl h')


run_cmd do
  for result in #[``NoOverlapAdvantage.noRecovery, ``MutuallyContiguousSBM, ``TreeGraphTransfer, ``ContiguityTransfer, ``hybrid_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
