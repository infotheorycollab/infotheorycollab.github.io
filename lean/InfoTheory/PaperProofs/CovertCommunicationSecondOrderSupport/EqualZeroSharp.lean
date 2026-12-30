import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyOptimal

/-! Theorem 3(2). Sharp key requirement at equal divergence and zero
warden variance. The lower bound is stated in eventual form to include
unbounded normalized key lengths. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_sharp (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : binaryVariance W = 0) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {g : FixedKeyMetric} (hg : g.valid δ) :
    let A := g.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let C := √(A*V) * max (gaussQinv ε) 0
    let ok := fun n M K => fixedKeyMeasure B W ε n (g.allowed δ (iidDist (dmcRow W false) n)) M K
    ∀ a ∈ Set.Icc (0:ℝ) (1/4),
      (∀ M K : ℕ → ℕ, (∀ᶠ n in atTop, ok n (M n) (K n)) → fixedKeyOptimal A D V ε a M →
        ∀ c < C, ∀ᶠ n : ℕ in atTop, c ≤ log (K n) / (n:ℝ)^(1/4:ℝ)) ∧
      ∃ M K : ℕ → ℕ, fixedKeyOptimal A D V ε a M ∧
        Tendsto (fun n : ℕ => log (K n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 C) ∧
        ∃ L > 0, ∀ᶠ n : ℕ in atTop, ok n (M n) (K n) ∧
          (0 < V → 1/2 < ε → K n = 1) ∧
          |log (M n) - fixedKeyTarget A D V ε n| ≤ L*log n ∧
          |log (K n) - C*(n:ℝ)^(1/4:ℝ)| ≤ L*log n ∧
          (V = 0 ∨ ε = 1/2 → log (K n) ≤ L*log n) := by
  intro A D V C ok a _
  constructor
  · intro M K hfeas hop c hc
    obtain ⟨r,hr,h⟩ := equalZero_converse B W hb hw hne hD he hv hε hε' hg c hc
    filter_upwards [hfeas,hop.firstOrder r hr,h,eventually_gt_atTop 0] with n hf hm hn hp
    exact (le_div_iff₀ (by positivity)).mpr (hn _ _ hf hm)
  obtain ⟨L,hL,h⟩ := equalZero_achievable B W hb hw hne hD he hv hε hε' hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose! M K hMK using hN
  have hseq : ∀ᶠ n : ℕ in atTop, ok n (M n) (K n) ∧ (0 < V → 1/2 < ε → K n = 1) ∧
      |log (M n) - fixedKeyTarget A D V ε n| ≤ L*log n ∧
      |log (K n) - C*(n:ℝ)^(1/4:ℝ)| ≤ L*log n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hMK n hn
  refine ⟨M,K,fixedKeyOptimal.of_log hL (hseq.mono fun _ h => h.2.2.1),
    fixedKey_limit (hseq.mono fun _ h => h.2.2.2),L,hL,?_⟩
  filter_upwards [hseq] with n hn
  refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  intro hz
  have hzero : C = 0 := by
    rcases hz with h|h
    · simp [C,h]
    have hz : stdNormalCDF 0 = 1 - stdNormalCDF 0 := by
      simpa only [neg_zero] using normalCDF_neg 0
    have he' : stdNormalCDF (gaussQinv ε) = 1 - ε := gaussQinv_cdf hε hε'
    have hq : gaussQinv ε = 0 := multiTesting_cdf_strict.injective (by linarith)
    simp [C,hq]
  have hu := (abs_le.mp hn.2.2.2).2
  simpa only [hzero,zero_mul,sub_zero] using hu

end
open Lean in
run_cmd do
  for decl in [``equalZero_sharp] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
