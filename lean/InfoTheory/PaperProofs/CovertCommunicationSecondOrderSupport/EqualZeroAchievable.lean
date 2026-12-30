import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroShell

/-! Theorem 3(2). All four metric conventions with an explicit logarithmic
remainder and the exact one-key exception. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_achievable (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : binaryVariance W = 0) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {g : FixedKeyMetric} (hg : g.valid δ) :
    let a := g.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M K : ℕ,
      fixedKeyMeasure B W ε n (g.allowed δ (iidDist (dmcRow W false) n)) M K ∧
      (0 < V → 1/2 < ε → K = 1) ∧
      |log M - fixedKeyTarget a D V ε n| ≤ L*log n ∧
      |log K - (√(a*V)*max (gaussQinv ε) 0)*(n:ℝ)^(1/4:ℝ)| ≤ L*log n := by
  intro a D V
  have hχ := chi_pos_of_ne _ _ hw hne
  obtain ⟨hs,hα,hα'⟩ := FixedKeyMetric.parameters hg
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨A,hA,p,hp,hcov⟩ := keyless_slack W hw hχ hs hα hα'
  obtain ⟨H,hH,hr⟩ := shell_round_shift hs hχ hA hp
  obtain ⟨P,hP,hcode⟩ := equalZero_shell B W hb hw hD he hv hε hε' ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcode.and (equalZero_backoff (H := H) ha))
  obtain ⟨L,hL,ht⟩ := equalZero_transfer (V := V) ha hD hH hP hε hε'
  refine ⟨L,hL,?_⟩
  filter_upwards [hcov,hr (max N 1),ht] with n hn hs' htr
  obtain ⟨w,hw',hwn,hwc,hgap,hshift,hslack⟩ := hs'
  obtain ⟨hwN,hw1⟩ := max_le_iff.mp hw'
  obtain ⟨hbook,hback⟩ := hN w hwN
  obtain ⟨m,K,h1,hm,hk,hm',hk',enc,dec,herr,htv⟩ := hbook n hwn hwc
  refine ⟨m,K,⟨hm',hk',enc,dec,herr,FixedKeyMetric.of_budgets hg W _
    (hn w hwn hw1 hwc hshift hslack _ (htv.trans (hback n (hw1.trans hwn) hgap)))⟩,?_,
    htr w hw1 hwn hwc hgap _ _ hm hk⟩
  intro hv' he'
  apply h1
  refine mul_pos (sqrt_pos.mpr hv') (multiTesting_cdf_strict.lt_iff_lt.mp ?_)
  have hz : stdNormalCDF 0 = 1 - stdNormalCDF 0 := by
    simpa only [neg_zero] using normalCDF_neg 0
  have ht' : stdNormalCDF (gaussQinv (1-ε)) = 1-(1-ε) :=
    gaussQinv_cdf (by linarith) (by linarith)
  linarith

end
open Lean in
run_cmd do
  for decl in [``equalZero_achievable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
