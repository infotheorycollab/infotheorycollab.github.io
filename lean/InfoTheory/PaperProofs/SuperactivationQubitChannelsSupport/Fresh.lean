import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Route
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwirlJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {I J B E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq E]

abbrev Label := Key 2

def fresh (M : Matrix I Bit ℂ) : Matrix (I × Label) Bit ℂ :=
  Matrix.of fun i a => (1/2:ℂ) * (M * weyl i.2) i.1 a

lemma fresh_joint (M : Matrix I Bit ℂ) : jointR (fresh M) = mixed 2 ⊗ₖ (M*Mᴴ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h (i j : Bit) :
      (∑ k : Label, M x i * weyl k i a * (conj (M y j) * conj (weyl k j b))) =
        M x i * conj (M y j) * (if i = j ∧ a = b then (2:ℂ) else 0) := by
    rw [← show (∑ k : Label, weyl k i a * conj (weyl k j b)) =
      (if i = j ∧ a = b then (2:ℂ) else 0) by simpa using weyl_sum i j a b,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have e : (∑ k : Label, (M * weyl k) x a * conj ((M * weyl k) y b)) =
      if a = b then 2 * (M*Mᴴ) x y else 0 := by
    simp only [Matrix.mul_apply, map_sum,map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [show ∀ i, (∑ k : Label, ∑ j, M x i * weyl k i a * (conj (M y j) * conj (weyl k j b))) =
        ∑ j, M x i * conj (M y j) * (if i = j ∧ a = b then (2:ℂ) else 0) by
          intro i; rw [Finset.sum_comm]; simp_rw [h]]
    by_cases k : a = b <;> simp [k,mul_comm,mul_add]
  simp only [jointR,fresh,Matrix.of_apply,map_mul,map_div₀,map_one,map_ofNat,
    mul_mul_mul_comm (1/2:ℂ) _ (1/2:ℂ) _,← Finset.mul_sum,e,
    kronecker_apply,mixed,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply]
  by_cases k : a = b <;> norm_num [k] <;> ring

lemma fresh_pure {M : Matrix I Bit ℂ} (h : Pure M) : Pure (fresh M) := by
  rw [Pure,← trace_jointR,fresh_joint]
  exact ((mixed_state 2).kron h.state).2

lemma fresh_balanced {M : Matrix I Bit ℂ} (h : Pure M) : (fresh M)ᴴ * fresh M = mixed 2 := by
  ext i j
  have he : ((fresh M)ᴴ * fresh M) i j = trR (jointR (fresh M)) j i := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,trR,jointR,Matrix.of_apply,
      Fintype.sum_prod_type,Complex.star_def,mul_comm]
  rw [he,fresh_joint, trR,Matrix.of_apply]
  simp only [kronecker_apply,← Finset.mul_sum]
  change mixed 2 j i * (M*Mᴴ).trace = _
  rw [show (M*Mᴴ).trace = 1 from h,mul_one]
  simp [mixed,Matrix.one_apply,eq_comm]


open Lean in
run_cmd do
  for n in #[``Label, ``fresh, ``fresh_joint, ``fresh_pure, ``fresh_balanced] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
