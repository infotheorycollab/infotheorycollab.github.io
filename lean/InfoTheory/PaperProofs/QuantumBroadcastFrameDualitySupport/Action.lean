import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Marton

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Matrix
open scoped Matrix
variable {G X Y : Type} {d : ℕ} [Fintype G] [Nonempty G]

structure Action (N : Channel X Y d) (G : Type) [Fintype G] [Nonempty G] where
  shift : G → X → X
  op : G → Matrix (Fin d) (Fin d) ℂ
  unitary : ∀ g, (op g)ᴴ * op g = 1
  fixed : ∀ g x, N.f (shift g x) = N.f x
  conjugate : ∀ g x, (N.state (shift g x)).mat = op g * (N.state x).mat * (op g)ᴴ
  design : ∀ ρ : DensityMatrix d,
    ∑ g, op g * ρ.mat * (op g)ᴴ = ((Fintype.card G : ℂ)/d) • (1 : Matrix (Fin d) (Fin d) ℂ)

variable {N : Channel X Y d} (a : Action N G)

def word {N : Channel X Y d} {n : ℕ} (x : Fin n → X) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun i j => ∏ k, (N.state (x k)).mat (i k) (j k)

def act {n : ℕ} (g : Fin n → G) (x : Fin n → X) : Fin n → X :=
  fun i => a.shift (g i) (x i)

lemma fixed_word {n : ℕ} (g : Fin n → G) (x : Fin n → X) :
    N.f ∘ act a g x = N.f ∘ x := funext fun _ => a.fixed _ _

lemma sum_word {n : ℕ} (x : Fin n → X) :
    ∑ g : Fin n → G, word (N:=N) (act a g x) =
      ((Fintype.card G : ℂ)/d)^n • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  ext i j
  have h (k : Fin n) : ∑ g, (N.state (a.shift g (x k))).mat (i k) (j k) =
      ((Fintype.card G : ℂ)/d) * (if i k = j k then 1 else 0) := by
    have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (i k) (j k))
      (a.design (N.state (x k)))
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,a.conjugate] using he
  simp only [Matrix.sum_apply,word,Matrix.of_apply,act,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => G)
    (fun k g => (N.state (a.shift g (x k))).mat (i k) (j k))]
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  by_cases e : i = j
  · simp [e]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp e
  rw [if_neg e,Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]

lemma twirl [Fintype X] {n : ℕ} (p : ProbDist (Fin n → X)) :
    ∑ x, ∑ g : Fin n → G, (p.pmf x : ℂ) • word (N:=N) (act a g x) =
      ((Fintype.card G : ℂ)/d)^n • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  simp only [← Finset.smul_sum,sum_word,← Finset.sum_smul,← Complex.ofReal_sum,
    p.sum_one,Complex.ofReal_one,one_smul]

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.fixed_word, ``CQ.twirl] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
