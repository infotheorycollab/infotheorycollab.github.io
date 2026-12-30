import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Action

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Matrix
open scoped Matrix ComplexConjugate
variable {G X Y : Type} {d n : ℕ} [Fintype G] [Nonempty G]

def kron (f : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun i j => ∏ k, f k (i k) (j k)

lemma kron_mul (f g : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    kron (fun k => f k * g k) = kron f * kron g := by
  ext i j
  simp only [kron,Matrix.of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Fin d)
    (fun k t => f k (i k) t * g k t (j k))

lemma kron_star (f : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    kron (fun k => (f k)ᴴ) = (kron f)ᴴ := by
  ext i j
  simp [kron,star_prod]

lemma kron_one (n d : ℕ) :
    kron (fun _ : Fin n => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext i j
  simp only [kron,Matrix.of_apply,Matrix.one_apply]
  by_cases h : i=j
  · simp [h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]

variable {N : Channel X Y d} (a : Action N G)

def wordOp (g : Fin n → G) := kron (fun i => a.op (g i))

lemma word_unitary (g : Fin n → G) : (wordOp a g)ᴴ * wordOp a g = 1 := by
  rw [wordOp,← kron_star,← kron_mul]
  simp only [a.unitary,kron_one]

lemma word_conjugate (g : Fin n → G) (x : Fin n → X) :
    word (N:=N) (act a g x) = wordOp a g * word (N:=N) x * (wordOp a g)ᴴ := by
  change kron (fun i => (N.state (a.shift (g i) (x i))).mat) =
    kron (fun i => a.op (g i)) * kron (fun i => (N.state (x i)).mat) *
      (kron (fun i => a.op (g i)))ᴴ
  simp only [a.conjugate,kron_mul,kron_star]

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.word_unitary, ``CQ.word_conjugate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
