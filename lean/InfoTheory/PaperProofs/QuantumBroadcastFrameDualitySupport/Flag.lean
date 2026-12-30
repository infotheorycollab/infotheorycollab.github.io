import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.SingleLetter

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Matrix
open scoped Matrix ComplexOrder
variable {L I X Y : Type} {d e : ℕ} [Fintype L] [Fintype I] [Fintype Y]

def liftMat (g : Fin d ↪ Fin e) : Matrix (Fin e) (Fin d) ℂ :=
  Matrix.of fun i j => if g j=i then 1 else 0

lemma lift_iso (g : Fin d ↪ Fin e) : (liftMat g)ᴴ * liftMat g = 1 := by
  ext i j
  simp [Matrix.mul_apply,liftMat,Matrix.one_apply,ite_mul,eq_comm]

def liftState (g : Fin d ↪ Fin e) (ρ : DensityMatrix d) : DensityMatrix e where
  mat := liftMat g * ρ.mat * (liftMat g)ᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_one := by rw [trace_mul_cycle,lift_iso,Matrix.one_mul,ρ.trace_one]

def inject (q : I → Wire L) (i : I) :
    Fin (q i).dim ↪ Fin (Fintype.card (Σ j, Fin (q j).dim)) where
  toFun a := Fintype.equivFin (Σ j, Fin (q j).dim) ⟨i,a⟩
  inj' := by
    intro a b h
    have he := (Fintype.equivFin (Σ j, Fin (q j).dim)).injective h
    simpa using he

def flag (q : I → Wire L) : Wire (I × L) :=
  ⟨_,fun il => liftState (inject q il.1) ((q il.1).atLabel il.2)⟩

def select (q : I → Wire L) (dim : ℕ) (h : ∀ i, (q i).dim = dim) : Wire (I × L) :=
  ⟨dim,fun il => h il.1 ▸ (q il.1).atLabel il.2⟩

variable [Nonempty I]

def uniformMix (I : Type) [Fintype I] [Nonempty I] (p : ProbDist L) : ProbDist (I × L) :=
  ProbDist.uniform.prod p

/-- Concavity of entropy and the orthogonal direct sum formula. -/
structure FlagLaws (I : Type) [Fintype I] [Nonempty I] (p : ProbDist L) : Prop where
  concave : ∀ (a : I → Wire L) (k : ℕ) (h : ∀ i, (a i).dim = k),
    ∑ i, S p (a i) ≤ Fintype.card I * S (uniformMix I p) (select a k h)
  joint : ∀ (q a : I → Wire L) (k : ℕ) (h : ∀ i, (a i).dim = k),
    Fintype.card I * S (uniformMix I p) ((flag q).pair (select a k h)) =
      Fintype.card I * log2 (Fintype.card I) + ∑ i, S p ((q i).pair (a i))
  alone : ∀ q : I → Wire L,
    Fintype.card I * S (uniformMix I p) (flag q) =
      Fintype.card I * log2 (Fintype.card I) + ∑ i, S p (q i)

variable (N : Channel X Y d) (p : ProbDist L)

lemma collapse (h : FlagLaws I p) (z : I → Step L X)
    (r : Rate) (hr : 0 ≤ r.1) (hs : 0 ≤ r.2)
    (h₁ : Fintype.card I * r.1 ≤ ∑ i, col₁ N p (z i))
    (h₂ : Fintype.card I * r.2 ≤ ∑ i, col₂ N p (z i))
    (h₃ : Fintype.card I * (r.1+r.2) ≤ ∑ i, col₁₂ N p (z i)) :
    r ∈ region N := by
  let x := fun il : I × L => (z il.1).1 il.2
  let q := fun i => (z i).2
  let a := fun i => first N (z i).1
  let b := fun i => second N (z i).1
  have ha : select a (Fintype.card Y) (fun _ => rfl) = first N x := rfl
  have hb : select b d (fun _ => rfl) = second N x := rfl
  have ia := h.concave a (Fintype.card Y) (fun _ => rfl)
  have ib := h.concave b d (fun _ => rfl)
  have ja := h.joint q a (Fintype.card Y) (fun _ => rfl)
  have jb := h.joint q b d (fun _ => rfl)
  have jq := h.alone q
  rw [ha] at ia ja
  rw [hb] at ib jb
  have ht : (0:ℝ) < Fintype.card I := by positivity
  refine ⟨hr,hs,I × L,_,uniformMix I p,x,flag q,
    le_of_mul_le_mul_left (h₁.trans ia) ht,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ht
    change _ ≤ ∑ i, info p (q i) (b i) at h₂
    simp only [info,cond,Finset.sum_sub_distrib] at h₂ ⊢
    linarith only [h₂,ib,jb,jq]
  apply le_of_mul_le_mul_left _ ht
  change _ ≤ ∑ i, (S p (b i) + (S p ((q i).pair (a i)) - S p ((q i).pair (b i)))) at h₃
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at h₃
  linarith only [h₃,ib,ja,jb]

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.collapse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
