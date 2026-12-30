import Mathlib.Logic.Equiv.Fintype
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.NormP
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealDisk

/-! Sampling distinct coordinates of a fair word preserves every uniform probability norm. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem coord_norm {m : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (f : Word m → ℂ) (p : ℝ) :
    normP p (fun x : Word n => f (x ∘ e)) = normP p f := by
  have ht : m ≤ n := by simpa using Fintype.card_le_of_injective e he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e (Fin.castAdd k) he
    (fun i j h => Fin.ext (congrArg (@Fin.val (m+k)) h))
  let τ : Equiv.Perm (Word (m+k)) :=
    ⟨fun x => x ∘ σ,fun x => x ∘ σ.symm,fun x => by ext; simp,fun x => by ext; simp⟩
  have hh (x : Word m × Word k) : τ (joinEquiv m k x) ∘ e = x.1 := by
    funext i
    simp [τ,joinEquiv,hσ,Fin.append_left]
  unfold normP
  rw [← Equiv.sum_comp τ,← Equiv.sum_comp (joinEquiv m k),Fintype.sum_prod_type]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [show Fintype.card (Word k) = 2^k by simp [Word],Nat.cast_pow,Nat.cast_ofNat,pow_add,
    mul_comm ((2:ℝ)^m),mul_div_mul_left _ _ (by positivity)]

theorem sampled_norm {L : ℕ} (k : Fin (6*L-1) → ℕ) (hk : ∑ i, k i ≤ L)
    (p : ℝ) (d : ℂ) :
    normP p (fun x : Word (7*L) => sampledReward L (padded x) d k) =
      normP p (fun x => localReward L x d) := by
  let g (i : Fin (6*L)) := ∑ j, if j.val < i.val then k j else 0
  have hg (i : Fin (6*L)) : i.val + g i < 7*L := by
    have hh : g i ≤ ∑ j, k j := sum_le_sum fun j _ => by split <;> omega
    omega
  let e (i : Fin (6*L)) : Fin (7*L) := ⟨i.val + g i,hg i⟩
  have he : StrictMono e := by
    intro i j hij
    have ht : g i ≤ g j := by
      apply sum_le_sum
      intro r _
      split_ifs <;> omega
    exact Nat.add_lt_add_of_lt_of_le hij ht
  rw [← coord_norm e he.injective (fun x => localReward L x d)]
  have hf (x : Word (7*L)) : sampled L (padded x) k = x ∘ e := by
    funext i
    change padded x (i.val + g i) = _
    rw [padded,dite_eq_left (hg i)]
    rfl
  simp only [sampledReward,hf]

open Lean in
run_cmd do
  for nm in #[``coord_norm,``sampled_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
