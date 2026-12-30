import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LinearBudget
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Hamming

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

def Realizes (C : Code k n) (i : Fin k) (g : Fin n → V) (v : V) (J : Finset (Fin n)) :=
  ∀ X : Dual2 V, ∃ x : Word k, x i = asBool (X v) ∧ ∀ j ∉ J, C x j = asBool (X (g j))

lemma Realizes.errors {C : Code k n} {i : Fin k} {g : Fin n → V} {J : Finset (Fin n)}
    (h : Realizes C i g v J) (B : V → Bool) (X : Dual2 V) :
    ∃ x : Word k, x i = asBool (X v) ∧
      (hammingDist (noisyWord g B X) (C x) : ℝ) ≤ J.card + weight g B := by
  obtain ⟨x,hx,hj⟩ := h X
  refine ⟨x,hx,?_⟩
  rw [← errors_eq]
  calc
    _ ≤ ∑ j, ((if j ∈ J then (1:ℝ) else 0) + flipAt g B j) := by
      apply sum_le_sum
      intro j _
      rw [miss_eq]
      by_cases h' : j ∈ J
      · have hp : 0 ≤ flipAt g B j := by unfold flipAt flipVal; split_ifs <;> norm_num
        rw [if_pos h']
        split <;> linarith
      rw [if_neg h',zero_add,hj j h']
      by_cases hz : g j = 0
      · simp [noisyWord,flipAt,hz,asBool]
      · cases hb : B (g j) <;> cases hX : asBool (X (g j)) <;>
          simp [noisyWord,flipAt,hz,hb,hX,flipVal]
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [weight]

abbrev Message (k : ℕ) := Fin k → ZMod 2

def linearCode (g : Fin n → Message k) (x : Word k) (j : Fin n) :=
  asBool (∑ i, (if x i then (1:ZMod 2) else 0)*g j i)

def maskedLabels (g : Fin n → V) (J : Finset (Fin n)) (j : Fin n) :=
  if j ∈ J then 0 else g j

lemma realizeQuotient (g : Fin n → Message k) (W : Submodule (ZMod 2) (Message k))
    (i : Fin k) (J : Finset (Fin n)) :
    Realizes (linearCode g) i (maskedLabels (fun j => W.mkQ (g j)) J)
      (W.mkQ (Pi.single i 1)) J := by
  intro X
  let x : Word k := fun u => asBool (X (W.mkQ (Pi.single u 1)))
  refine ⟨x,rfl,?_⟩
  intro j hj
  rw [maskedLabels,if_neg hj,linearCode]
  congr 1
  have hg : g j = ∑ u : Fin k, g j u • Pi.single u (1:ZMod 2) := by
    ext u
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hg]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro u _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  unfold x asBool
  rcases zmod2_cases (X (W.mkQ (Pi.single u 1))) with h|h <;> rw [h] <;> simp

open Lean in
run_cmd do
  for nm in #[``Realizes.errors, ``realizeQuotient] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
