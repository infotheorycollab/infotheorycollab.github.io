import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Side
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {I J A B C D E X Y : Type}
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq X] [DecidableEq Y]

def route (M : Matrix I A ℂ) (b : I → B) (e : I → E) :=
  basisMap (fun i => (b i,e i)) * M

lemma route_entry (M : Matrix I A ℂ) (b : I → B) (e : I → E) (x : B) (y : E) (a : A) :
    route M b e (x,y) a = ∑ i, if b i = x ∧ e i = y then M i a else 0 := by
  simp [route,basisMap,Matrix.mul_apply,ite_mul]

lemma route_flip (M : Matrix I A ℂ) (b : I → B) (e : I → E) :
    flipBC (route M b e) = route M e b := by
  ext ⟨y,x⟩ a
  change route M b e (x,y) a = _
  rw [route_entry,route_entry]
  simp [and_comm]

lemma basis_gram (b : I → B) (i j : I) :
    ((basisMap b)ᴴ * basisMap b) i j = if b i = b j then 1 else 0 := by
  simp [basisMap,Matrix.mul_apply,mul_ite]

def keep (M : Op I) (e : I → E) : Op I :=
  Matrix.of fun i j => if e i = e j then M i j else 0

lemma route_left (M : Matrix I A ℂ) (b : I → B) (e : I → E) :
    rhoB (route M b e) = basisMap b * keep (M * Mᴴ) e * (basisMap b)ᴴ := by
  let V := basisMap fun i => (b i,e i)
  have he : route M b e * (route M b e)ᴴ = V * (M*Mᴴ) * Vᴴ := by
    simp only [route,V,Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [rhoB,he]
  ext x y
  simp only [trR,Matrix.of_apply]
  have h (z : E) : (V * (M*Mᴴ) * Vᴴ) (x,z) (y,z) =
      ∑ j, ∑ i, if e i=z ∧ e j=z then
        basisMap b x i * (M*Mᴴ) i j * conj (basisMap b y j) else 0 := by
    conv_lhs => rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [V,basisMap,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,Prod.mk.injEq]
    split_ifs <;> simp_all
  simp_rw [h]
  rw [Finset.sum_comm,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_and,keep,mul_ite,ite_mul,eq_comm]

lemma route_entropy (M : Matrix I A ℂ) {b : I → B} {e : I → E} {c : I → C} {d : I → D}
    (h : ∀ i j, b i = b j ↔ c i = c j) (k : ∀ i j, e i = e j ↔ d i = d j) :
    S (rhoB (route M b e)) = S (rhoB (route M c d)) := by
  have h₁ : (basisMap b)ᴴ * basisMap b = (basisMap c)ᴴ * basisMap c := by
    ext i j; simp [basis_gram,h]
  have h₂ : keep (M * Mᴴ) e = keep (M * Mᴴ) d := by
    ext i j; simp [keep,k]
  rw [route_left,route_left,S_cycle (basisMap b * _), S_cycle (basisMap c * _),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc (basisMap c)ᴴ, h₁,h₂]

lemma route_coh (M : Matrix I A ℂ) {b : I → B} {e : I → E} {c : I → C} {d : I → D}
    (h : ∀ i j, b i = b j ↔ c i = c j) (k : ∀ i j, e i = e j ↔ d i = d j) :
    coh (route M b e) = coh (route M c d) := by
  rw [coh,coh,rhoE_flip,rhoE_flip,route_flip,route_flip,
    route_entropy M h k,route_entropy M k h]


open Lean in
run_cmd do
  for n in #[``route, ``route_entry, ``route_flip, ``basis_gram, ``keep, ``route_left, ``route_entropy, ``route_coh] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
