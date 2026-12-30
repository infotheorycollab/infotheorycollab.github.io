import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PathGap
import Mathlib.Analysis.Matrix.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A X F B E : Type} [Fintype A] [Fintype X] [Fintype F] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq F] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def mark (A : Type) [DecidableEq A] (i : Bit) := basisMap (fun a : A => (i,a))

lemma mark_iso (A : Type) [DecidableEq A] [Fintype A] (i : Bit) :
    (mark A i)ᴴ * mark A i = 1 := basisMap_iso (fun _ _ h => congrArg Prod.snd h)

lemma mark_orth {i j : Bit} (h : i ≠ j) : (mark A i)ᴴ * mark A j = 0 := by
  ext a b
  simp [mark,basisMap,Matrix.mul_apply,Fintype.sum_prod_type,apply_ite star,
    ite_mul,mul_ite,ite_and,h,Ne.symm h,← Finset.ite_sum_zero]

def binaryAvg (ρ : Bit → Op A) := ∑ i, (((1/2 : ℝ):ℂ)) • ρ i

def cq (ρ : Bit → Op A) :=
  ∑ i, mark A i * (((1/2 : ℝ):ℂ) • ρ i) * (mark A i)ᴴ

lemma cq_entry (ρ : Bit → Op A) (i j : Bit) (a b : A) :
    cq ρ (i,a) (j,b) = if i=j then (1/2:ℂ) * ρ i a b else 0 := by
  simp [cq,Matrix.sum_apply,Matrix.mul_apply,mark,basisMap,ite_and,apply_ite star,ite_mul,mul_ite,
    ← Finset.ite_sum_zero]
  split_ifs <;> simp_all

lemma cq_state {ρ : Bit → Op A} (h : ∀ i, IsState (ρ i)) : IsState (cq ρ) := by
  constructor
  · apply posSemidef_sum
    exact fun i _ => ((h i).1.smul (Complex.zero_le_real.mpr (by norm_num :
      (0 : ℝ) ≤ 1/2))).mul_mul_conjTranspose_same _
  simp only [cq,Matrix.trace_sum,trace_mul_cycle,mark_iso,Matrix.one_mul,Matrix.trace_smul,
    fun i => (h i).2]
  norm_num [Bit,Fin.sum_univ_two]

lemma cq_tr (ρ : Bit → Op A) : trL (cq ρ) = binaryAvg ρ := by
  ext a b
  simp [trL,cq_entry,binaryAvg,Matrix.sum_apply]

lemma cq_cond {ρ : Bit → Op A} (h : ∀ i, IsState (ρ i)) :
    conditional (cq ρ) =
      S (binaryAvg ρ) - (∑ i, (1/2 : ℝ) * S (ρ i)) - 2 * negPLogP (1/2) := by
  rw [conditional,cq_tr,cq,S_sum]
  · simp_rw [S_iso _ (mark_iso _ _),fun i => S_smul (h i).1 (by norm_num : (0:ℝ) ≤ 1/2),
      fun i => (h i).2]
    simp [Bit,Fin.sum_univ_two]; ring
  intro i j hij
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (mark A i)ᴴ (mark A j),
    mark_orth hij,Matrix.zero_mul,Matrix.mul_zero]

open scoped MatrixOrder

def rootState (ρ : Op A) := CFC.sqrt ρ

lemma rootState_eq {ρ : Op A} (h : IsState ρ) : rootState ρ * (rootState ρ)ᴴ = ρ := by
  have hh : (rootState ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  rw [hh.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self ρ h.1.nonneg

def purified (ρ : Bit → Op (F × X)) :
    Matrix (X × (F × (Bit × (F × X)))) Bit ℂ :=
  Matrix.of fun i a => rootState (cq ρ) (a,i.2.1,i.1) i.2.2

lemma purified_state {ρ : Bit → Op (F × X)} (h : ∀ i, IsState (ρ i)) :
    pathState (purified ρ) = cq ρ := by
  ext ⟨a,f,x⟩ ⟨b,g,y⟩
  exact congrArg (fun T => T (a,f,x) (b,g,y)) (rootState_eq (cq_state h))

lemma purified_pure {ρ : Bit → Op (F × X)} (h : ∀ i, IsState (ρ i)) :
    Pure (purified ρ) := by
  have ht (T : Matrix (X × (F × (Bit × (F × X)))) Bit ℂ) :
      (T*Tᴴ).trace = (pathState T).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      pathState,Matrix.of_apply,Fintype.sum_prod_type,Complex.star_def]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp [mul_comm]
  rw [Pure,ht,purified_state h,(cq_state h).2]


open Lean in
run_cmd do
  for n in #[``mark, ``mark_iso, ``mark_orth, ``binaryAvg, ``cq, ``cq_entry, ``cq_state, ``cq_tr, ``cq_cond, ``rootState, ``rootState_eq, ``purified, ``purified_state, ``purified_pure] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
