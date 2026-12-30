import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CompactLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
open Filter
open scoped Topology

theorem independent_limit (W : ProbDist (α × α)) (P : ProbDist α)
    (h₁ : W.fst = P) (h₂ : W.snd = P) (he : 2*nats P ≤ nats W) :
    W = P.prod P := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold nats at he
  rw [← mul_assoc] at he
  have hu := le_of_mul_le_mul_right he hl
  have h := shannonEntropy_subadd W
  rw [h₁,h₂] at h
  have hi : mutualInfo W = 0 := by
    unfold mutualInfo
    rw [h₁,h₂]
    linarith
  simpa [h₁,h₂] using (mutualInfo_eq_zero_iff_indep W).mp hi

theorem stable_couplings (P : ProbDist α) (R : ProbDist (α × α) → ℝ → Prop)
    (h : ∀ (W : ProbDist (α × α)), W.fst = P → W.snd = P →
      ∀ (U : ℕ → ProbDist (α × α)), Converges U W →
      ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) → ∀ᶠ k in atTop, R (U k) (d k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : ProbDist (α × α), W.fst = W.snd →
      (∀ a, |W.fst.pmf a - P.pmf a| < δ) → R W δ := by
  by_contra! hc
  let t (k : ℕ) : ℝ := 1 / (k+1:ℝ)
  choose V hv he hr using fun k : ℕ => hc (t k) (by unfold t; positivity)
  obtain ⟨W,φ,hφ,hw⟩ := compact_law V
  have ht : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h₁ := hw.map Prod.fst
  have h₂ := hw.map Prod.snd
  simp only [(map_marginals _).1,Function.comp_apply] at h₁
  simp only [(map_marginals _).2,Function.comp_apply,← hv] at h₂
  have ha : W.fst = P := by
    apply dist_ext
    funext a
    have hz := ((h₁ a).sub (tendsto_const_nhds (x := P.pmf a))).abs
    have hu : |W.fst.pmf a - P.pmf a| ≤ 0 :=
      le_of_tendsto_of_tendsto hz ht (Eventually.of_forall fun k => (he (φ k) a).le)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)
  have hb : W.snd = P := by
    rw [← ha]
    exact dist_ext (funext fun a => tendsto_nhds_unique (h₂ a) (h₁ a))
  obtain ⟨k,hk⟩ := (h W ha hb _ hw _ ht).exists
  exact hr (φ k) hk

open Lean in
run_cmd do
  for n in #[``independent_limit, ``stable_couplings] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
