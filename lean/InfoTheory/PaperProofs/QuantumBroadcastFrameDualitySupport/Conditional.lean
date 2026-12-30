import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Classical

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral TwoBasis
open scoped Classical Matrix
variable {d : ℕ} [NeZero d] (a : Bases (Fin 2) d)

def Conditional (μ : ℝ) : Prop := ∀ (L : Type) [Fintype L] (p : ProbDist L)
    (x : Input L (Fin 2 × Fin d)) (q : Wire L),
    (1-μ)*cond p (first a.channel x) q ≤ cond p (second a.channel x) q

theorem conditional_bound {μ : ℝ} (hμ : 0 ≤ μ) (h : a.Conditional μ)
    (c : CodingLaws a.channel) (b : Bounds) :
    sSup (gaps a.channel) ≤ μ := by
  have hn : (gaps a.channel).Nonempty :=
    ⟨_,Fin 2 × Fin d,_,ProbDist.uniform,id,a.memory,rfl⟩
  apply csSup_le hn
  rintro _ ⟨L,inst,p,x,q,rfl⟩
  apply CQ.contraction _ p hμ x q (h L p x q) (c.entropy L p)
  refine (b.dimension L p _).trans_eq ?_
  change log2 (Fintype.card (Fin 2)) = _
  rw [Fintype.card_fin,Nat.cast_ofNat,InfoTheory.log2,
    div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]

theorem conditional_mub (hm : a.MUB) (h : a.Conditional (1/d))
    (c : CodingLaws a.channel) (b : Bounds)
    (hp : productLaw (X:=Fin 2 × Fin d)) (ht : tagLaw (X:=Fin 2 × Fin d)) :
    sSup (gaps a.channel) = 1/d ∧
    capacity a.channel ⊆ {r : Rate | r.1+r.2 ≤ log2 d + 1/d} := by
  have hu := a.conditional_bound (by positivity) h c b
  have hw : gap a.channel ProbDist.uniform id a.memory = 1/(d:ℝ) := by
    rw [a.quantum_witness hm,Fintype.card_fin,Nat.cast_ofNat,InfoTheory.log2,
      div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  have hr : RegularInputs a.channel := ⟨c.entropy,hp,bounded_gaps c b⟩
  refine ⟨hu.antisymm (le_csSup hr.finite ⟨_,_,_,_,_,hw⟩),?_⟩
  intro r hmem
  exact (sum_capacity a.channel c hr ht (b.output a.channel) hmem).trans
    (add_le_add le_rfl ((limit_chain a.channel hr).2.1.trans hu))

lemma uniform_memory :
    S ProbDist.uniform a.memory = log2 d := by
  rw [entropy_wire]
  change bits (average ProbDist.uniform (fun x : Fin 2 × Fin d => (a.aux x.1 x.2).mat)) = _
  rw [uniform_pair]
  simp only [sum_aux,Finset.sum_const,Finset.card_univ]
  have h : ((Fintype.card (Fin 2):ℂ)*d)⁻¹ • (Fintype.card (Fin 2) • (1 : Op (Fin d))) =
      (Fintype.card (Fin d):ℂ)⁻¹ • (1 : Op (Fin d)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Fintype.card_fin]
    congr 1
    norm_num
    <;> field_simp
  rw [h,mixed_bits,Fintype.card_fin]

lemma saturation (u : Bases (Fin 2) 2) (hm : u.MUB)
    (he : S ProbDist.uniform (u.memory.pair (label id)) = 2) :
    (1/2) * cond ProbDist.uniform (label id) u.memory =
      cond ProbDist.uniform (second u.channel id) u.memory := by
  have h : log2 2 = 1 :=
    div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  have hw := u.quantum_witness hm
  rw [gap,u.tagged,Fintype.card_fin,Nat.cast_ofNat,
    show log2 (2*2) = 2 by
      rw [InfoTheory.log2,Real.log_mul (by norm_num) (by norm_num),add_div]
      change log2 2 + log2 2 = _
      rw [h]
      norm_num,
    h] at hw
  rw [cond,cond,he,u.uniform_memory,Nat.cast_ofNat,h]
  linarith

open Lean in
run_cmd do
  for n in #[``conditional_bound,``conditional_mub,``uniform_memory,``saturation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
