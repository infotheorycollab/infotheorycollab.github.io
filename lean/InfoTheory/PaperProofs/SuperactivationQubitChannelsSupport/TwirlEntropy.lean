import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.DistillChoi
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ChannelDPI
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
variable (N : Chan X B E)
variable {n : ℕ} [NeZero n] (ρ : Op (Fin n × X))

def ensembleRotate (k : Key n) := alice (weyl k)ᴴ ρ

lemma rotate_iso (X : Type) [Fintype X] [DecidableEq X] (k : Key n) :
    ((weyl k)ᴴ ⊗ₖ (1 : Op X))ᴴ * ((weyl k)ᴴ ⊗ₖ (1 : Op X)) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_conjTranspose,weyl_unit,
    conjTranspose_one,Matrix.one_mul,one_kronecker_one]

lemma rotate_state (h : IsState ρ) (k : Key n) : IsState (ensembleRotate ρ k) :=
  h.conj (rotate_iso _ k)

lemma rotate_sum : ∑ k, ensembleRotate ρ k =
    (((n:ℝ)^2 : ℝ):ℂ) • (mixed n ⊗ₖ trL ρ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.sum_apply,ensembleRotate,alice_entry,Matrix.conjTranspose_apply,Complex.star_def,
    starRingEnd_self_apply]
  have he (i j : Fin n) :
      (∑ k : Key n, conj (weyl k j a) * ρ (j,x) (i,y) * weyl k i b) =
        (if i=j ∧ b=a then (n:ℂ) else 0) * ρ (j,x) (i,y) := by
    rw [← weyl_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_comm]
  simp_rw [show ∀ i, (∑ k, ∑ j, conj (weyl k j a) * ρ (j,x) (i,y) * weyl k i b) =
      ∑ j, (if i=j ∧ b=a then (n:ℂ) else 0) * ρ (j,x) (i,y) by
        intro i; rw [Finset.sum_comm]; simp_rw [he]]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : a = b
  · subst b
    simp [ite_mul,← Finset.mul_sum,mixed,trL]; field_simp
  simp [h,Ne.symm h,mixed,Matrix.one_apply]

lemma rotate_info (h : IsState ρ) :
    S (∑ k, ensembleRotate ρ k) - ∑ k, S (ensembleRotate ρ k) =
      (n:ℝ)^2 * (S (mixed n) + conditional ρ) + negPLogP ((n:ℝ)^2) := by
  have ht := (mixed_state n).kron h.right
  have he (k : Key n) : S (ensembleRotate ρ k) = S ρ := S_iso _ (rotate_iso _ k) _
  simp_rw [rotate_sum ρ,S_smul ht.1 (sq_nonneg _),ht.2,S_kron (mixed_state n) h.right,he]
  simp [Key,conditional]
  ring


open Lean in
run_cmd do
  for n in #[``ensembleRotate, ``rotate_iso, ``rotate_state, ``rotate_sum, ``rotate_info] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
