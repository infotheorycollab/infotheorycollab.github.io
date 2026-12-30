import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.DistillFilter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

variable (J : Op (Bit × B)) (h : IsState J) (hm : trR J = (2:ℂ)⁻¹ • (1 : Op Bit))

def liftChoi : Matrix (B × (Bit × B)) Bit ℂ :=
  Matrix.of fun i x => (Real.sqrt 2 : ℂ) * rootState J (x,i.1) i.2

include h in
lemma liftChoi_entry (x y : Bit) (b c : B) :
    ∑ i, liftChoi J (b,i) x * conj (liftChoi J (c,i) y) = 2 * J (x,b) (y,c) := by
  have hz : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat]
  have he := congrArg (fun T => T (x,b) (y,c)) (rootState_eq h)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] at he
  simp only [liftChoi,Matrix.of_apply,map_mul,Complex.conj_ofReal,
    mul_mul_mul_comm (Real.sqrt 2 : ℂ) _ (Real.sqrt 2 : ℂ) _,hz,← Finset.mul_sum,he]

def reconstruct (h : IsState J) (hm : trR J = (2:ℂ)⁻¹ • (1 : Op Bit)) :
    Chan Bit B (Bit × B) where
  V := liftChoi J
  iso := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply,Complex.star_def,mul_comm (conj _),
      liftChoi_entry J h,← Finset.mul_sum]
    change (2:ℂ) * trR J y x = _
    rw [hm]
    simp [Matrix.one_apply,eq_comm]

include h hm in
lemma reconstructed : (reconstruct J h hm).choi = J := by
  ext ⟨x,b⟩ ⟨y,c⟩
  simp [Chan.choi,reconstruct,liftChoi_entry J h,Bit]
  <;> ring

lemma alice_marginal (K : Op A) (ρ : Op (A × B)) :
    trR (alice K ρ) = K * trR ρ * Kᴴ := trR_map K ρ

lemma state_of_marginal {ρ : Op (Bit × B)} (hp : ρ.PosSemidef)
    (hm : trR ρ = (2:ℂ)⁻¹ • (1 : Op Bit)) : IsState ρ := by
  refine ⟨hp,?_⟩
  rw [← trace_trR,hm,Matrix.trace_smul,Matrix.trace_one]
  norm_num [Bit]


open Lean in
run_cmd do
  for n in #[``liftChoi, ``liftChoi_entry, ``reconstruct, ``reconstructed, ``alice_marginal, ``state_of_marginal] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
