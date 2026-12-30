import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityBlock
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityScore
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


variable {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]

theorem blockScore_le_capacity (W : ∀ j, DMC X (D j)) (E : DMC X Z) (p : Prefix X) :
    blockScore W E p ≤ capacity W E := by
  refine le_csSup ⟨log2 (Fintype.card (D 0)),?_⟩ (Set.mem_range_self _)
  rintro _ ⟨r,rfl⟩
  unfold blockScore
  rw [div_le_iff₀ (by exact_mod_cast r.hn : (0:ℝ)<r.n),mul_comm]
  exact (sub_le_self _ (block_nonneg E r)).trans
    ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (block_bound (W 0) r))

def receiverMod (D : Fin K → Type) [∀ j, Fintype (D j)] (δ : Fin K → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => modulus (Fintype.card (D j)) (δ j))

variable {W W' : ∀ j, DMC X (D j)} {E E' : DMC X Z} {δ : Fin K → ℝ} {η : ℝ}

theorem worst_diff (h : ∀ j, Close (W j) (W' j) (δ j)) (p : Prefix X) :
    Finset.univ.inf' Finset.univ_nonempty (fun j => blockInfo (W j) p) -
    Finset.univ.inf' Finset.univ_nonempty (fun j => blockInfo (W' j) p) ≤ p.n * receiverMod D δ := by
  rw [sub_le_comm]
  apply Finset.le_inf'
  intro j hj
  have hu := Finset.inf'_le (fun i => blockInfo (W i) p) hj
  have hl : modulus (Fintype.card (D j)) (δ j) ≤ receiverMod D δ :=
    Finset.le_sup' (fun i => modulus (Fintype.card (D i)) (δ i)) hj
  linarith [block_diff (h j) p, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p.n : (0:ℝ) ≤ p.n)]

lemma Close.flip (h : Close E E' η) : Close E' E η := fun x =>
  (tvDistance_comm _ _).trans_le (h x)

theorem normalized_diff [Nonempty Z] (h : ∀ j, Close (W j) (W' j) (δ j)) (g : Close E E' η)
    (p : Prefix X) :
    blockScore W E p - blockScore W' E' p ≤ receiverMod D δ + modulus (Fintype.card Z) η := by
  unfold blockScore
  rw [← sub_div,div_le_iff₀ (by exact_mod_cast p.hn : (0:ℝ)<p.n)]
  linarith [worst_diff h p,block_diff g.flip p]

theorem capacity_close [Nonempty X] [Nonempty Z] (h : ∀ j, Close (W j) (W' j) (δ j))
    (g : Close E E' η) :
    |capacity W E - capacity W' E'| ≤ receiverMod D δ + modulus (Fintype.card Z) η := by
  haveI : Nonempty (Prefix X) :=
    ⟨{ n := 1, hn := Nat.one_pos, U := Unit, law := ProbDist.uniform }⟩
  refine sup_change (blockScore_le_capacity W E) (blockScore_le_capacity W' E') fun p => ?_
  exact abs_le.mpr ⟨by linarith [normalized_diff (fun j => (h j).flip) g.flip p],
    normalized_diff h g p⟩

open Lean in
run_cmd do
  for n in #[``blockScore_le_capacity, ``worst_diff, ``normalized_diff, ``capacity_close] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
