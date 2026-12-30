import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CouplingInput

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer ShearerGibbsStability
namespace Coupling
variable {G V : Type} [Fintype G] [Fintype V] [AddCommGroup G] {n : ℕ}

abbrev Side (G : Type) (n : ℕ) := (Fin n → G) × (Fin n → G)

def observedPair (v : Side G n → V) (b : Side G n) := (b.2, v b)

/-- Sequential coupling of Z and an independent Z′ with an unchanged
(T,A) observation. Adding the same T to both words preserves every
coordinate mismatch. The arbitrary observation v is allowed to depend
on the entire pair of words. -/
theorem sequential (X : ProbDist (Fin n → G)) (ν : ProbDist G)
    (v : Side G n → V) (hn : 0 < n) (hc : 2 ≤ Fintype.card G) :
    let P := joint X (iidDist ν n)
    let Q := (iidDist ν n).prod P.snd
    let d := n * log2 (Fintype.card G) - shannonEntropy X
    let s : Input G (Side G n) n → Fin n → G := state Prod.fst
    let a : Input G (Side G n) n → (Fin n → G) × V := observedPair v ∘ Prod.snd
    mutualInfo P ≤ d ∧
    (∃ J : ProbDist (Input G (Side G n) n × Input G (Side G n) n),
      J.fst = P ∧ J.snd = Q ∧
      (∀ x y, J.pmf (x,y) ≠ 0 → x.2 = y.2) ∧
      mean J (fun p => hammingCount (s p.1) (s p.2)) / n ≤
        Real.sqrt (Real.log 2 * mutualInfo P / (2*n))) ∧
      given Q s a / n ≤ given P s a / n +
        continuityCost (Fintype.card G) (Real.sqrt (Real.log 2 * d / (2*n))) := by
  intro P Q d s a
  have hp := noise_marginal X (iidDist ν n)
  have hd : mutualInfo P ≤ d := by
    have h := information_deficit X (iidDist ν n)
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log2,Real.log_pow,mul_div_assoc] at h
    exact h
  refine ⟨hd,?_,surrogate ν P hp hn hc Prod.fst (observedPair v) hd⟩
  obtain ⟨J,hf,hs,hfix,hcost⟩ := transport ν P hp
  refine ⟨J,hf,hs,hfix,?_⟩
  have eq : mean J (fun p => hammingCount (s p.1) (s p.2)) =
      mean J (fun p => hammingCount p.1.1 p.2.1) := by
    unfold mean
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : J.pmf z = 0
    · simp [h]
    have he := hfix z.1 z.2 h
    simp [s,state,hammingCount,mismatch,he]
  rw [eq]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_trans (div_le_div_of_nonneg_right hcost hn'.le)
  conv_lhs => rhs; rw [← Real.sqrt_sq hn'.le]
  rw [← Real.sqrt_div (by
    have := mutualInfo_nonneg P
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity)]
  apply Real.sqrt_le_sqrt
  field_simp
  exact le_rfl

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.sequential] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
