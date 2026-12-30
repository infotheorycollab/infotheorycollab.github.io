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

def pullback : Op B →ₗ[ℂ] Op X where
  toFun G := N.Vᴴ * (G ⊗ₖ (1 : Op E)) * N.V
  map_add' _ _ := by simp [add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp [smul_kronecker,Matrix.smul_mul,Matrix.mul_smul]

lemma pullback_entry (G : Op B) (x y : X) :
    pullback N G x y =
      ∑ b, ∑ e, (∑ c, star (N.V (c,e) x) * G c b) * N.V (b,e) y := by
  simp [pullback,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite]

lemma pullback_star {G : Op B} (h : G.IsHermitian) : (pullback N G).IsHermitian := by
  simp [pullback,Matrix.IsHermitian,conjTranspose_kronecker,h.eq,Matrix.mul_assoc]

lemma pullback_trace (G : Op B) (ρ : Op X) :
    (pullback N G * ρ).trace = (G * N.out ρ).trace := by
  change (N.Vᴴ * (G ⊗ₖ (1 : Op E)) * N.V * ρ).trace = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm N.Vᴴ, Matrix.mul_assoc,
    ← trace_trR]
  congr 1
  ext b d
  simp [trR,Chan.out,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

lemma pullback_square {G : Op B} (h : G.IsHermitian) :
    (pullback N (G^2) - (pullback N G)^2).PosSemidef := by
  let U := G ⊗ₖ (1 : Op E)
  let T := U * N.V
  have hv : Uᴴ = U := by simp [U,conjTranspose_kronecker,h.eq]
  have he : pullback N (G^2) = Tᴴ * T := by
    have hs : (G^2) ⊗ₖ (1 : Op E) = U * U := by
      rw [pow_two]; unfold U; rw [← mul_kronecker_mul,Matrix.one_mul]
    change N.Vᴴ * _ * N.V = _
    simp only [hs,T,conjTranspose_mul,hv,Matrix.mul_assoc]
  have ht : Tᴴ * N.V = pullback N G := by unfold T; rw [conjTranspose_mul,hv]; rfl
  have ht' : N.Vᴴ * T = pullback N G := by unfold T; rw [← Matrix.mul_assoc]; rfl
  have hp : (1 - N.V * N.Vᴴ).PosSemidef := by
    have hx := posSemidef_conjTranspose_mul_self (1 - N.V * N.Vᴴ)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,
      ← Matrix.mul_assoc N.Vᴴ,N.iso,Matrix.one_mul,sub_self,sub_zero] at hx
    exact hx
  have hx := hp.conjTranspose_mul_mul_same T
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← Matrix.mul_assoc Tᴴ N.V,ht,
    Matrix.mul_assoc _ N.Vᴴ,ht'] at hx
  rw [he,pow_two]; exact hx

lemma pullback_bound {G : Op B} (h : G.IsHermitian) {ρ : Op X} (k : IsState ρ) :
    ((pullback N G)^2 * ρ).trace.re ≤ (G^2 * N.out ρ).trace.re := by
  have he := ((pullback_square N h).conjTranspose_mul_mul_same (rootState ρ)).trace_nonneg
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,rootState_eq k,Matrix.sub_mul,
    Matrix.trace_sub,pullback_trace] at he
  exact sub_nonneg.mp (by simpa using (Complex.nonneg_iff.mp he).1)


open Lean in
run_cmd do
  for n in #[``pullback, ``pullback_entry, ``pullback_star, ``pullback_trace, ``pullback_square, ``pullback_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
