import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryNat
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
variable {A X F B E : Type} [Fintype A] [Fintype X] [Fintype F] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq F] [DecidableEq X] [DecidableEq B] [DecidableEq E]
variable {J : Type} [Fintype J]

lemma sum_support {ρ : J → Op A} (h : ∀ i, (ρ i).PosSemidef) (i : J) :
    suppIncluded (ρ i) (∑ j, ρ j) := by
  intro v hv
  apply (h i).dotProduct_mulVec_zero_iff.mp
  have he : star v ⬝ᵥ ((∑ j, ρ j) *ᵥ v) = 0 := by simp [hv]
  rw [Matrix.sum_mulVec,dotProduct_sum] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (h j).dotProduct_mulVec_nonneg v)).mp he i (Finset.mem_univ _)

lemma sum_qrel {ρ : J → Op A} (h : ∀ i, (ρ i).PosSemidef) :
    ∑ i, qRelEnt (ρ i) (∑ j, ρ j) = S (∑ j, ρ j) - ∑ i, S (ρ i) := by
  have hp : (∑ j, ρ j).PosSemidef := posSemidef_sum _ fun i _ => h i
  simp_rw [fun i => qRelEnt_eq_trace_log (h i) hp (sum_support h i), Matrix.mul_sub,
    Matrix.trace_sub,Complex.sub_re,S_trace_log hp,fun i => S_trace_log (h i)]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Matrix.sum_mul,Matrix.trace_sum,
    Complex.re_sum]
  ring

lemma subadd {ρ : J → Op (B × A)} [Nonempty A] (h : ∀ i, (ρ i).PosSemidef) :
    S (trR (∑ j, ρ j)) - S (∑ j, ρ j) ≤
      ∑ j, (S (trR (ρ j)) - S (ρ j)) := by
  have hp : (∑ j, ρ j).PosSemidef := posSemidef_sum _ fun i _ => h i
  have ht (j : J) : (trR (ρ j)).PosSemidef := by
    have hs : trR (ρ j) = ∑ a, (ρ j).submatrix (fun b => (b,a)) (fun b => (b,a)) := by
      ext i k; simp [trR,Matrix.sum_apply]
    rw [hs]; exact posSemidef_sum _ fun a _ => (h j).submatrix _
  have hs : trR (∑ j, ρ j) = ∑ j, trR (ρ j) := by
    ext i k; simp [trR,Matrix.sum_apply]; exact Finset.sum_comm
  have hd (i : J) : qRelEnt (trR (ρ i)) (trR (∑ j, ρ j)) ≤ qRelEnt (ρ i) (∑ j, ρ j) :=
    qRelEnt_partialTraceRight_le (h i) hp (sum_support h i)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hd i)
  simp only [hs] at he
  rw [sum_qrel ht,sum_qrel h] at he
  rw [hs,Finset.sum_sub_distrib]
  linarith

lemma S_swap (ρ : Op (A × B)) : S (ρ.submatrix Prod.swap Prod.swap) = S ρ := by
  unfold S
  rw [show (ρ.submatrix Prod.swap Prod.swap).charpoly = ρ.charpoly from
    Matrix.charpoly_reindex (Equiv.prodComm A B) ρ]

lemma conditional_sum {ρ : J → Op (A × B)} [Nonempty A] (h : ∀ i, (ρ i).PosSemidef) :
    conditional (∑ j, ρ j) ≤ ∑ j, conditional (ρ j) := by
  let τ := fun j => (ρ j).submatrix Prod.swap Prod.swap
  have he : (∑ j, τ j) = (∑ j, ρ j).submatrix Prod.swap Prod.swap := by
    ext i k; simp [τ,Matrix.sum_apply]
  have hd := subadd (ρ:=τ) (fun i => (h i).submatrix _)
  rw [he,S_swap] at hd
  simp only [τ,S_swap] at hd
  exact hd


open Lean in
run_cmd do
  for n in #[``sum_support, ``sum_qrel, ``subadd, ``S_swap, ``conditional_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
