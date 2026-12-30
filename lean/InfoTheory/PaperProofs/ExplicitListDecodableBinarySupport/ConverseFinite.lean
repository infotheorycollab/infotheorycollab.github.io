import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseSupply

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {p ε : ℝ} {T Ω : Type} [Fintype T] [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)


lemma reward_total (he : 0 ≤ ε) (ht : 0 ≤ τ) :
    av (fun w => ∑ j, ∑ i, reward P E W τ j i w) ≤
      N*(m*log 2*(depth p s+2*ε) + ∑ j, threshold P τ j) +
      av (z trivObs W) + N*(Fintype.card T:ℝ)*(2+s*2) := by
  have hh : av (fun w => ∑ j, ∑ i, reward P E W τ j i w) ≤
      av (fun w => ∑ i, (m*log 2*(depth p s+2*ε) +
        (∑ j, threshold P τ j) + remainder E W i w)) := by
    apply av_mono
    intro w
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => block_reward P E W τ he ht i w
  conv_rhs at hh => rw [av_sum]; simp only [av_add,av_const]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hh
  linarith [remainder_bound E W]

def finiteCost (p ε C τ k : ℝ) (d : ℕ) :=
  N*(m*log 2*(depth p s+2*ε) + (∑ j, log (P.ell j)) + s*(τ*m)) +
  2*(s*(N*(d:ℝ))*(C*m)/k) +
  N*(d:ℝ)*(2+s*2) + s*((d+1:ℝ)*(C*m)+log P.A+N*(log 2+2)+log P.L) +
  C/τ*(k*(s*log P.A)+s*(N*(d:ℝ))*2)

theorem finite_bound (he : 0 ≤ ε) (ht : 0 < τ) {C k : ℝ} (hc : 0 ≤ C)
    (hq : log q ≤ C*m) (hk : 0 < k)
    (hcov : ∀ w, covered P p (E.X w) (E.Z w)) :
    av (z trivObs E.X) ≤ finiteCost P p ε C τ k (Fintype.card T) := by
  obtain ⟨V,hV,hsel⟩ := decrement (observed E) (symbol E) hk
  let H : Strategy P E V τ (C*m) := fun j w =>
    Classical.choice (witness_exists P E V τ hcov (by positivity) j w)
  have h₁ := supply P E V τ H hc ht hq
  have h₂ := reward_total P E V τ he ht.le
  have h₃ := mul_le_mul_of_nonneg_left (loss_total P E V τ H
    (hsel _ (passes P E V τ H))) (div_nonneg hc ht.le)
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hV
  have h₄ : av (z trivObs V) ≤ s*(N*(Fintype.card T:ℝ))*(C*m)/k := by
    rw [le_div_iff₀ hk,mul_comm _ k]
    exact hV.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  simp only [threshold,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₂
  simp only [toll,Fintype.card_option,Nat.cast_add,Nat.cast_one] at h₁
  unfold finiteCost
  linarith


open Lean in
run_cmd do
  for n in #[``reward_total, ``finite_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
