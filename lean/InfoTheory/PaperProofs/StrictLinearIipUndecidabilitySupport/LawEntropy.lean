import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone

/-! Exact entropy formulas for a finite rational joint distribution given by
a uniform list of rows, with repetitions. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset
section
open Classical
variable {α : Type*} [Fintype α]

/-- Probability of the `f`-class of `x`, i.e. `P(f(X) = f(x))`. -/
private noncomputable def cls {A : Type*} [Fintype A] (P : ProbDist α) (f : α → A) (x : α) : ℝ :=
  (P.map f).pmf (f x)

private lemma map_pmf {A : Type*} [Fintype A] (P : ProbDist α) (f : α → A) (b : A) :
    (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := rfl

private lemma negPLogP_eq {q : ℝ} (hq : 0 ≤ q) : negPLogP q = q * (-log2 q) := by
  unfold negPLogP
  split_ifs with h
  · have : q = 0 := le_antisymm h hq
    simp [this]
  · ring

/-- Entropy of `f(X)` as the expectation of `-log₂ P(f(X) = f(x))` over `x ∼ P`. -/
private lemma entropy_map_eq {A : Type*} [Fintype A] (P : ProbDist α) (f : α → A) :
    shannonEntropy (P.map f) = ∑ x, P.pmf x * (-log2 (cls P f x)) := by
  unfold shannonEntropy
  have step : ∀ b : A, negPLogP ((P.map f).pmf b) =
      ∑ x, if f x = b then P.pmf x * (-log2 (cls P f x)) else 0 := by
    intro b
    rw [negPLogP_eq ((P.map f).nonneg b)]
    conv_lhs => arg 1; rw [map_pmf]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · simp [cls, h]
    · simp
  rw [Finset.sum_congr rfl fun b _ => step b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

end

variable {d : ℕ} {A : Type} [Fintype A]

noncomputable def mult (f : Fin d → A) (i : Fin d) : ℕ := by
  classical
  exact (univ.filter fun j => f j = f i).card

noncomputable def massProduct (f : Fin d → A) : ℕ := ∏ i, mult f i

theorem mult_pos (f : Fin d → A) (i : Fin d) : 0 < mult f i := by
  classical
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem massProduct_pos (f : Fin d → A) : 0 < massProduct f :=
  prod_pos (fun i _ => mult_pos f i)


theorem entropy_mult [NeZero d] (f : Fin d → A) :
    (d : ℝ) * Real.log 2 * shannonEntropy (ProbDist.uniform.map f) =
      Real.log (↑(d^d : ℕ) : ℝ) - Real.log (massProduct f) := by
  classical
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hc (i : Fin d) : cls ProbDist.uniform f i = mult f i / (d : ℝ) := by
    rw [cls,map_pmf,← Finset.sum_filter]
    simp [ProbDist.uniform,mult,div_eq_mul_inv]
  rw [entropy_map_eq,massProduct,Nat.cast_prod,Real.log_prod
    (fun i _ => Nat.cast_ne_zero.mpr (mult_pos f i).ne'),Nat.cast_pow,Real.log_pow]
  have hd' : (d : ℝ) * Real.log d = ∑ _ : Fin d, Real.log d := by simp
  rw [hd',← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hc,log2,Real.log_div (Nat.cast_ne_zero.mpr (mult_pos f i).ne') hd]
  simp only [ProbDist.uniform,Fintype.card_fin]
  field_simp
  ring

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.mult_pos,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.massProduct_pos,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.entropy_mult] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
