import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConversePayment

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {p ε : ℝ} {T Ω : Type} [Fintype T] [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)

variable {C : ℝ} (H : Strategy P E W τ (C*m))

def toll (C : ℝ) (T : Type) [Fintype T] :=
  Fintype.card (Option T)*(C*m) + log P.A + N*(log 2+2) + log P.L

lemma row_supply (hc : 0 ≤ C) (ht : 0 < τ) (hq : log q ≤ C*m) (j : Fin s) :
    av (z (side E.X W j.val) (row E.X j)) ≤
      av (fun w => ∑ i, reward P E W τ j i w) + toll P C T +
        C/τ * av (fun w => ∑ i, ∑ t, loss P E W τ H (j,i,t) w) := by
  let S := fun w => (H j w).S
  let D := fun w => (H j w).D
  let B := fun w => P.candidates j (past E.X j.val w) (S w) (D w) (masked (row E.X j) D w)
  have hh := row_bound (side E.X W j.val) (row E.X j) S D B
    (fun x w h hS hD hM => by
      unfold B; rw [show past E.X j.val x = past E.X j.val w from congrArg Prod.fst h,hS,hD,hM])
    P.hL (fun _ => P.row_cap _ _ _ _ _) (fun w => by
      have he : masked (row E.X j) D w =
          fun i => if i ∈ D w then some (E.X w j i) else none := by
        funext i; by_cases hi : i ∈ D w <;> simp [masked,hi,row]
      unfold B
      rw [he]
      exact (H j w).ok.2)
  have hp := av_mono (pay_row P E W τ H hc ht j)
  have he : av (fun w => ∑ i, tail E W (C*m) j i w) ≤ N := by
    rw [av_sum]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tail_bound E W hq j i)
  rw [av_add,av_add,av_add,av_const,av_mul] at hp
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  change av (z (side E.X W j.val) (row E.X j)) ≤
    av (fun w => ∑ i ∈ (H j w).D, surprise E.X W j i w) + _ + _ + _ at hh
  unfold toll
  linarith

lemma supply (hc : 0 ≤ C) (ht : 0 < τ) (hq : log q ≤ C*m) :
    av (z trivObs E.X) ≤ av (z trivObs W) +
      av (fun w => ∑ j, ∑ i, reward P E W τ j i w) + s*toll P C T +
      C/τ * av (fun w => ∑ j, ∑ i, ∑ t, loss P E W τ H (j,i,t) w) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => row_supply P E W τ H hc ht hq j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,← Finset.mul_sum] at hh
  simp only [av_sum] at hh ⊢
  linarith [row_chain_av E.X W]


open Lean in
run_cmd do
  for n in #[``row_supply, ``supply] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
