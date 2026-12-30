import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTestingSlack
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftMargin

/-! Theorem 1, Step 1. Exact finite retained code with testing guarantees.
The false-alarm convention includes all randomized rejection rules. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

theorem multiShell_tv_threshold {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    let s := 2 * gaussQinv ((1-δ)/2)
    0 < s ∧ 2 * stdNormalCDF (s/2) - 1 = δ := by
  refine ⟨(tv_shift_margin hδ hδ').1,?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h : stdNormalCDF (gaussQinv ((1-δ)/2)) = 1 - (1-δ)/2 :=
    gaussQinv_cdf (by linarith) (by linarith)
  linarith only [h]

theorem multiShell_md_threshold {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (had : δ < 1-α) :
    let s := gaussQinv α - gaussQinv (α + δ)
    0 < s ∧ stdNormalCDF (gaussQinv α - s) = 1-α-δ := by
  refine ⟨(md_shift_margin hα hδ had).1,?_⟩
  rw [sub_sub_cancel]
  have h : stdNormalCDF (gaussQinv (α+δ)) = 1 - (α+δ) :=
    gaussQinv_cdf (by linarith) (by linarith)
  linarith only [h]

variable {I Z Y : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype Y]

theorem multiShell_book_testing (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {d b : I → ℝ} {c s α : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) (hb : b ∈ compositionFace u d c g s)
    (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → Option I),
    (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) →
    ∀ {K M : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (hM : 2 ≤ M+1)
    (hM' : (n:ℝ)^4 ≤ ((M+1:ℕ):ℝ)) (γ ε : ℝ)
    (X : Fin K → Fin (M+1) → Equiv.Perm (Fin n))
    (hmiss : multiTrueMiss (P none) (P ∘ x) γ ≤ ε - (n:ℝ)^(-(1/8:ℝ)))
    (havg : (∑ k, ∑ j, multiBookFalsePass (P none) (P ∘ x) γ (X k) j) /
      ((K:ℝ)*((M+1:ℕ):ℝ)) ≤ 1 / (n:ℝ)^10)
    (hsel : finiteTV (multiEmpirical (Q ∘ x) (Function.uncurry X))
      (permutedRows (Q ∘ x)).pmf ≤ 1 / (n:ℝ)^10),
    ∃ k m : ℕ, k+1 ≤ K ∧ m+1 = ⌊(1-1/(n:ℝ)^4)*((M+1:ℕ):ℝ)⌋₊ ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        let R := multiWardenMixture Q (Function.uncurry enc)
        let N := iidDist (Q none) n
        finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (s/2)-1 ∧
        stdNormalCDF (gaussQinv α-s) ≤ randomizedBeta α N R ∧
        stdNormalCDF (gaussQinv α-s) ≤ betaAlpha α N.pmf R.pmf := by
  obtain ⟨δ,hδ,h⟩ := multiShell_testing_slack Q hQ H u hu hs hg hb hα hα'
  filter_upwards [h] with n ht
  intro x hx K M hn hK hM hM' γ ε X hmiss havg hsel
  obtain ⟨k,m,hk,hm,enc,dec,herr,hcov⟩ :=
    multiShell_book P Q x hn hK hM hM' γ ε X hmiss havg hsel
  refine ⟨k,m,hk,hm,enc,dec,herr,?_⟩
  intro R N
  obtain ⟨htv,hmd⟩ := ht x hx R hcov
  have hp : 0 ≤ δ*(n:ℝ)^(-5/16:ℝ) := by positivity
  have hh : stdNormalCDF (gaussQinv α-s) ≤ randomizedBeta α N R :=
    (le_add_of_nonneg_right hp).trans hmd
  exact ⟨(le_add_of_nonneg_right hp).trans htv,hh,
    hh.trans (randomizedBeta_le_deterministic α N R hα.le)⟩

open Lean in
run_cmd do
  for decl in [``multiShell_tv_threshold, ``multiShell_md_threshold, ``multiShell_book_testing] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
