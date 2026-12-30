import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PathRaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {F G X B E : Type} [Fintype F] [Fintype G] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq F] [DecidableEq G] [DecidableEq X] [DecidableEq B] [DecidableEq E]
variable (N : Chan X B E) (M : Matrix (X × (F × G)) Bit ℂ)

def pathState : Op (Bit × (F × X)) :=
  Matrix.of fun i j => ∑ z, M (i.2.2,i.2.1,z) i.1 * conj (M (j.2.2,j.2.1,z) j.1)

def front : Matrix ((F × B) × (E × G)) Bit ℂ :=
  Matrix.of fun i a => ∑ x, N.V (i.1.2,i.2.1) x * M (x,i.1.1,i.2.2) a

lemma front_coh : coh (front N M) = coh (post N (1 : Op (F × G)) M) := by
  let U := basisMap (Prod.swap : B × F → F × B)
  have hu : Uᴴ * U = 1 := basisMap_iso Prod.swap_injective
  have he : front N M = (U ⊗ₖ (1 : Op (E × G))) * (post N (1 : Op (F × G)) M) := by
    ext ⟨⟨f,b⟩,e,g⟩ a
    simp [front,U,post,sideV,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
      basisMap,ite_mul,mul_ite,ite_and,← Finset.ite_sum_zero]
  rw [he,coh_local _ hu (by simp)]

lemma front_joint : jointR (front N M) = extend N.refOut (pathState M) := by
  ext ⟨i,f,b⟩ ⟨j,g,c⟩
  simp only [jointR, Matrix.of_apply, Fintype.sum_prod_type,front, Chan.refOut,
    extend,Chan.out,trR,pathState]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply, Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma coh_front : coh (post N (1 : Op (F × G)) M) = conditional (extend N.refOut (pathState M)) := by
  rw [← front_coh,coh_jointR,front_joint]; rfl

lemma coh_back : coh (post N (basisMap Prod.swap) M) =
    -conditional (extend N.refEnv (pathState M)) := by
  have he : flipBC (post N (basisMap Prod.swap) M) = post N.compl (1 : Op (F × G)) M := by
    ext ⟨⟨e,f⟩,b,g⟩ a
    simp [post,flipBC,sideV,Chan.compl,basisMap,Matrix.mul_apply,Matrix.one_apply,
      Fintype.sum_prod_type,mul_ite,ite_mul,ite_and,← Finset.ite_sum_zero]
  have hs : N.compl.out = N.env := by
    funext ρ
    ext i j
    simp [Chan.compl,Chan.out,Chan.env,trL,trR,Matrix.mul_apply]
  have ht := coh_flip (post N (basisMap Prod.swap) M)
  rw [he,coh_front,show (N.compl.refOut (R:=F)) = N.refEnv from
    by funext ρ; rw [Chan.refOut,hs]; rfl] at ht
  exact neg_eq_iff_eq_neg.mp ht.symm

lemma gap_eq : gap N M =
    conditional (extend N.refOut (pathState M)) - conditional (extend N.refEnv (pathState M)) := by
  rw [gap,coh_front,coh_back,sub_eq_add_neg]

def pathMI {A : Type} [Fintype A] [DecidableEq A] (ρ : Op (Bit × A)) :=
  S (trR ρ) + S (trL ρ) - S ρ

lemma path_ref {A : Type} [Fintype A] (L : Op X → Op A) (h : ∀ ρ, (L ρ).trace = ρ.trace) :
    trR (extend (extend L) (pathState M)) = trR (pathState M) := by
  ext i j
  simp only [trR,Matrix.of_apply,Fintype.sum_prod_type,extend]
  exact Finset.sum_congr rfl (fun f _ => h _)


lemma gap_mi : gap N M =
    pathMI (extend N.refOut (pathState M)) - pathMI (extend N.refEnv (pathState M)) := by
  have hb (ρ : Op X) : (N.out ρ).trace = ρ.trace := by
    rw [Chan.out,trace_trR,trace_mul_cycle,N.iso,Matrix.one_mul]
  have he (ρ : Op X) : (N.env ρ).trace = ρ.trace := by
    rw [Chan.env,trace_trL,trace_mul_cycle,N.iso,Matrix.one_mul]
  rw [gap_eq,pathMI,pathMI,conditional,conditional]
  unfold Chan.refOut Chan.refEnv
  rw [path_ref M _ hb,path_ref M _ he]
  ring

theorem path_erasures (hp : Pure M) {l n : ℕ} (hl : 0 < l) (hf : Fintype.card F ≤ 2^l)
    (hg : Fintype.card G ≤ 2^l) (hn : 64*l-48 ≤ n) :
    ∃ τ : Op (X × Word n), UniformTwo τ ∧
      (N.tensor (damping.power n)).ic τ = (1/2 : ℝ)^(2*l) *
      (pathMI (extend N.refOut (pathState M)) - pathMI (extend N.refEnv (pathState M))) := by
  rw [← gap_mi]
  exact path_raw N M hp hl hf hg hn

open Lean in
run_cmd do
  for n in #[``pathState, ``front, ``front_coh, ``front_joint, ``coh_front, ``coh_back, ``gap_eq, ``pathMI, ``path_ref, ``gap_mi, ``path_erasures] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
