import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveOptimal

/-! Theorem 3(1). Exact achievability for every optimization class, including a = 1/4 and both miss-detection conventions. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_achievable (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {g : FixedKeyMetric} (hg : g.valid δ) :
    let A := g.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let ok := fun n M K => fixedKeyMeasure B W ε n (g.allowed δ (iidDist (dmcRow W false) n)) M K
    ∀ a ∈ Set.Icc (0:ℝ) (1/4),
      ∃ M K : ℕ → ℕ, (∀ᶠ n in atTop, ok n (M n) (K n)) ∧ fixedKeyOptimal A D V ε a M ∧
        Tendsto (fun n : ℕ => log (K n) / ((n:ℝ)^(1/4:ℝ)*√(log n)))
          atTop (𝓝 (√(g.exponent a)*√(A*binaryVariance W))) := by
  intro A D V ok a ha
  have hχ := chi_pos_of_ne _ _ hw hne
  have hs := (FixedKeyMetric.parameters hg).1
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < g.exponent a := by
    cases g <;> simp only [FixedKeyMetric.exponent] <;> linarith only [ha.2]
  let U := 2*g.exponent a*binaryVariance W
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨C,hC,P,hP,L,hL,hcode⟩ := equalPositive_code B W hb hw hD he hv hε hε' ha.2 hA g δ
  obtain ⟨H,hH,hres⟩ := equalPositive_reserve W hw hχ hg ha.1 hC
  obtain ⟨w,ht,hw',hround⟩ := equalPositive_round hA hH ha.2
  have hh : ∀ᶠ n in atTop, ∃ M K : ℕ, ok n M K ∧
      |log M - binaryRate D V ε (w n)| ≤ P ∧ |log K - √(U*w n*log (w n))| ≤ L*√(w n) := by
    filter_upwards [ht.eventually hcode,hres,hround] with n hc hres' hn
    obtain ⟨hwn,hlo,hhi,_⟩ := hn
    have hu : (w n:ℝ) ≤ A*√n := (le_add_of_nonneg_right
      (show 0 ≤ H*equalPositiveGap a n by unfold equalPositiveGap; positivity)).trans hhi
    obtain ⟨m,k,hm,hk,hf⟩ := hc n hwn hu (hres' (w n) hwn hlo hhi)
    exact ⟨m,k,hf,hm,hk⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose! M K hMK using hN
  have hseq : ∀ᶠ n in atTop, ok n (M n) (K n) ∧
      |log (M n) - binaryRate D V ε (w n)| ≤ P ∧
      |log (K n) - √(U*w n*log (w n))| ≤ L*√(w n) :=
    (eventually_ge_atTop N).mono hMK
  refine ⟨M,K,hseq.mono fun _ h => h.1,?_,?_⟩
  · apply equalPositive_optimal ha.2 hA hD (show 0 < H+1 by positivity) hP ht
    filter_upwards [hseq,hround] with n hn hu
    exact ⟨(le_add_of_nonneg_right (show 0 ≤ H*equalPositiveGap a n by unfold equalPositiveGap; positivity)).trans
      hu.2.2.1,hu.2.2.2,hn.2.1⟩
  rw [← sqrt_mul hr.le,show g.exponent a*(A*binaryVariance W) = A*U/2 by unfold U; ring]
  exact equalPositive_limit hA hU ht hw' (hseq.mono fun _ h => h.2.2)

end
open Lean in
run_cmd do
  for decl in [``equalPositive_achievable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
