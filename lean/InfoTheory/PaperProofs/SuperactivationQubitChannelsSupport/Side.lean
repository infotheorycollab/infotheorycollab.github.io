import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Flags
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {R U W : Type} [Fintype R] [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]

def sideV (N : Chan X A B) (T : Matrix (C × D) Y ℂ) :
    Matrix ((A × C) × (B × D)) (X × Y) ℂ :=
  Matrix.of fun i j => N.V (i.1.1,i.2.1) j.1 * T (i.1.2,i.2.2) j.2

def post (N : Chan X A B) (T : Matrix (C × D) Y ℂ) (M : Matrix (X × Y) R ℂ) :=
  sideV N T * M

variable (N : Chan X A B) (T S : Matrix (C × D) Y ℂ) (M : Matrix (X × Y) R ℂ)

lemma post_add : post N (T+S) M = post N T M + post N S M := by
  have he : sideV N (T+S) = sideV N T + sideV N S := by
    ext i j; simp [sideV,mul_add]
  rw [post,he,Matrix.add_mul]; rfl

lemma post_scale (c : ℂ) : post N (c • T) M = c • post N T M := by
  have he : sideV N (c • T) = c • sideV N T := by
    ext i j; simp [sideV,mul_left_comm]
  rw [post,he,Matrix.smul_mul]; rfl

lemma post_pre (V : Matrix U Y ℂ) (L : Matrix (C × D) U ℂ) :
    post N L (((1 : Op X) ⊗ₖ V) * M) = post N (L * V) M := by
  have he : sideV N L * ((1 : Op X) ⊗ₖ V) = sideV N (L * V) := by
    ext ⟨⟨a,c⟩,b,d⟩ ⟨x,y⟩
    simp only [sideV,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
      Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_zero,zero_mul,← Finset.ite_sum_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum,mul_assoc]
  rw [post,← Matrix.mul_assoc,he]; rfl

lemma post_map (P : Matrix U C ℂ) (Q : Matrix W D ℂ) :
    post N ((P ⊗ₖ Q) * T) M =
    (((1 : Op A) ⊗ₖ P) ⊗ₖ ((1 : Op B) ⊗ₖ Q)) * post N T M := by
  have he : sideV N ((P ⊗ₖ Q) * T) =
      (((1 : Op A) ⊗ₖ P) ⊗ₖ ((1 : Op B) ⊗ₖ Q)) * sideV N T := by
    ext ⟨⟨a,u⟩,b,w⟩ ⟨x,y⟩
    simp only [sideV,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
      Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_zero,zero_mul,← Finset.ite_sum_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [post,he,Matrix.mul_assoc]; rfl

lemma iso_left (B : Type) [Fintype B] [DecidableEq B] {P : Matrix U C ℂ}
    (h : Pᴴ * P = 1) : ((1 : Op B) ⊗ₖ P)ᴴ * ((1 : Op B) ⊗ₖ P) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,h,
    one_kronecker_one]

lemma coh_post_map {P : Matrix U C ℂ} {Q : Matrix W D ℂ}
    (h : Pᴴ * P = 1) (k : Qᴴ * Q = 1) :
    coh (post N ((P ⊗ₖ Q) * T) M) = coh (post N T M) := by
  rw [post_map,coh_local _ (iso_left A h) (iso_left B k)]

lemma post_support {i : (A × C) × (B × D)} {a : R} (h : post N T M i a ≠ 0) :
    ∃ y, T (i.1.2,i.2.2) y ≠ 0 := by
  by_contra! hz
  apply h
  simp [post,sideV,Matrix.mul_apply,hz]

lemma post_apart (h : Apart T S) : Apart (post N T M) (post N S M) := by
  intro i j a b u v
  obtain ⟨x,hx⟩ := post_support N T M u
  obtain ⟨y,hy⟩ := post_support N S M v
  obtain ⟨r,s⟩ := h _ _ x y hx hy
  change i.1.2 ≠ j.1.2 at r
  change i.2.2 ≠ j.2.2 at s
  exact ⟨fun e => r (congrArg Prod.snd e),fun e => s (congrArg Prod.snd e)⟩


open Lean in
run_cmd do
  for n in #[``sideV, ``post, ``post_add, ``post_scale, ``post_pre, ``post_map, ``iso_left, ``coh_post_map, ``post_support, ``post_apart] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
