import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Prior
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Variance
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Slices

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def projection (v : Fin n → ℝ) (x : Word n) := ∑ j, v j * bitSign (x j)

def Thin (P : Law (Word n)) (L : ℝ) :=
  ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1/4) → P.var (projection v) ≤ L/2

lemma abs_sum_cov (M : Fin n → Fin n → ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    (h : frobNormSq M ≤ (n:ℝ)^2 * lam * Real.log 2) :
    ∑ i, ∑ j, |M i j| ≤ (n:ℝ)^2 * Real.sqrt lam := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
    (fun _ => (1:ℝ)) (fun z => |M z.1 z.2|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,mul_one,Fintype.sum_prod_type] at hh
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 : frobNormSq M ≤ (n:ℝ)^2 * lam :=
    h.trans (mul_le_of_le_one_right (by positivity) h2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hl]
  refine hh.trans ?_
  convert mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ n*n by positivity) using 1
  all_goals first | rfl | ring

lemma var_projection (C : Code k n) {A : Finset (Word k)} (ha : A.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam)
    (h : frobNormSq (covMat (signs C) A) ≤ (n:ℝ)^2 * lam * Real.log 2)
    (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1/4) :
    (Law.uniform A ha).var (fun x => projection v (C x)) ≤ (n:ℝ)^2 * Real.sqrt lam / 16 := by
  let P := Law.uniform A ha
  let f := fun (x : Word k) (j : Fin n) => v j * signs C x j
  change P.var (fun x => ∑ j, f x j) ≤ _
  rw [P.var_sum]
  refine le_trans ?_ (div_le_div_of_nonneg_right (abs_sum_cov _ hl h)
    (by norm_num : (0:ℝ) ≤ 16))
  rw [sum_div]
  apply sum_le_sum
  intro i _
  rw [sum_div]
  apply sum_le_sum
  intro j _
  have he : P.avg (fun x => (f x i - P.avg (fun a => f a i)) *
      (f x j - P.avg (fun a => f a j))) =
      v i * v j * covMat (signs C) A i j := by
    have hcov : covMat (signs C) A i j = P.avg (fun x =>
        (signs C x i - P.avg (fun a => signs C a i)) *
        (signs C x j - P.avg (fun a => signs C a j))) := rfl
    rw [hcov,← P.scale]
    apply P.congr
    intro x
    simp only [f,Law.scale]
    ring
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hv i) (hv j) (abs_nonneg _) (by norm_num)) (abs_nonneg _)) ?_
  exact le_of_eq (by ring)

lemma var_subset {α : Type} (A B : Finset α) (ha : A.Nonempty) (hb : B.Nonempty)
    (hs : B ⊆ A) (ht : (A.card:ℝ) ≤ 3 * B.card) (f : α → ℝ) :
    (Law.uniform B hb).var f ≤ 3 * (Law.uniform A ha).var f := by
  let m := (Law.uniform A ha).avg f
  refine ((Law.uniform B hb).optimal f m).trans ?_
  let g := fun x => (f x - m)^2
  change (∑ x ∈ B, g x)/(B.card:ℝ) ≤ 3*((∑ x ∈ A, g x)/(A.card:ℝ))
  have hA : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hB : (0:ℝ) < B.card := Nat.cast_pos.mpr hb.card_pos
  rw [← mul_div_assoc, div_le_div_iff₀ hB hA]
  have hx : ∑ x ∈ B, g x ≤ ∑ x ∈ A, g x :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  refine (mul_le_mul hx ht hA.le (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq ?_
  ring

lemma thin_side (C : Code k n) {A : Finset (Word k)} (ha : A.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam)
    (h : frobNormSq (covMat (signs C) A) ≤ (n:ℝ)^2 * lam * Real.log 2)
    {i : Fin k} (H : Balanced A i) (b : Bool) :
    Thin (conditional H C b) ((n:ℝ)^2 * Real.sqrt lam) := by
  intro v hv
  have hs := var_subset A (side A i b) ha (H.pos b) (filter_subset _ _)
    (H.third b) (fun x => projection v (C x))
  refine hs.trans ?_
  linarith [var_projection C ha hl h v hv,show 0 ≤ (n:ℝ)^2 * Real.sqrt lam by positivity]

open Lean in
run_cmd do
  for nm in #[``abs_sum_cov, ``var_projection, ``var_subset, ``thin_side] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
