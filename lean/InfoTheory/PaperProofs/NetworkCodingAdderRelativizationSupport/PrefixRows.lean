import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sequence
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Select
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

def snocPair (K M : ℕ) : (Msg K M × Fin M) ≃ Msg (K+1) M :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin M)

def rowsOf (G : Finset (Msg (K+1) M)) :=
  G.map (snocPair K M).symm.toEmbedding

theorem rowsOf_mem {G : Finset (Msg (K+1) M)} {x : Msg K M} {z : Fin M}
    (h : (x,z) ∈ rowsOf G) : appendWord x z ∈ G := by
  obtain ⟨y,hy,he⟩ := mem_map.mp h
  change (snocPair K M).symm y = (x,z) at he
  rwa [show appendWord x z = y from ((snocPair K M).symm_apply_eq.mp he).symm]

theorem prefix_bound {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (S : Finset (β × α)) (hq : 0 < q) {r : ℝ}
    (he : (1-r*q)*Fintype.card β*Fintype.card α ≤ (S.card : ℝ)) :
    (1-r)*Fintype.card β ≤ ((denseRows S q).card : ℝ) := by
  have h := prune_rows S hq (r := r) (by
    rw [card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_prod,Nat.cast_mul]
    linarith)
  rw [card_compl,Nat.cast_sub (card_le_univ _)] at h
  linarith

theorem dense_prefix [NeZero M] (G : Finset (Msg (K+1) M)) (hq : 0 < q)
    (he : (1-q^(K+1))*(M:ℝ)^(K+1) ≤ (G.card : ℝ)) :
    (1-q^K)*(M:ℝ)^K ≤ ((denseRows (rowsOf G) q).card : ℝ) := by
  have h := prefix_bound (rowsOf G) hq (r := q^K)
  simp only [Msg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
  apply h
  rw [rowsOf,card_map,mul_assoc,← pow_succ,← pow_succ]
  exact he

open Lean in
run_cmd do
  for n in #[``snocPair, ``rowsOf, ``rowsOf_mem, ``prefix_bound, ``dense_prefix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
