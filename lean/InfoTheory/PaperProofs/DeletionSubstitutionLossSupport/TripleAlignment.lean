import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Abundant
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LossSplit

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem cost_ext {x : Word n} {z : Word m} (h : List.ofFn x = List.ofFn z)
    (s : ∀ k, ProbDist (Word k)) :
    cost (row hr x) (s n) = cost (row hr z) (s m) := by
  have he : n = m := by simpa using congrArg List.length h
  subst m
  rw [List.ofFn_injective h]

theorem triple_alignment (l r : Word n) (x : Word m) :
    let z := Fin.append (Fin.append l x) r
    alignment hr hq z = ∑ u, (masks hq m).pmf u *
      ∑ p, pairWeight hq p * term hr l r (extract u x) (givenLength hr hq z) p := by
  dsimp only
  rw [alignment,word_sum,word_sum]
  conv_rhs =>
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro b _
  rw [append_masks,append_masks]
  have he : List.ofFn (extract (Fin.append (Fin.append a u) b) (Fin.append (Fin.append l x) r)) =
      List.ofFn (whole l r (extract u x) (a,b)) := by
    simp only [whole,size,ofFn_append,ofFn_extract,survivors_append]
  rw [cost_ext hr he (givenLength hr hq (Fin.append (Fin.append l x) r))]
  unfold pairWeight term
  dsimp only
  ring

def Bad (ρ : ℝ) (H : ℕ) (w : Word m) : Prop :=
  ∃ j ≤ H, 1 ≤ (mismatch w j : ℝ)*ρ^2

noncomputable def charge : ℝ := (1-exp (-1/2))/8

theorem charge_bound : 1/32 ≤ charge := by
  have he : exp (-1/2) ≤ 2/3 := by
    rw [show (-1:ℝ)/2 = -(1/2) by ring,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1/2)]
  unfold charge
  linarith

open scoped Classical in
noncomputable def fee (ρ : ℝ) (H : ℕ) (w : Word m) := if Bad ρ H w then charge else 0

noncomputable def avgFee (ρ : ℝ) (hq : q ∈ Interior) (H : ℕ) (x : Word m) :=
  ∑ u, (masks hq m).pmf u * fee ρ H (extract u x)

theorem triple_fee {H : ℕ} (hH : 2*(2*(H:ℝ))^2 ≤ (n:ℝ)*(2*q*(1-q)))
    (hm : 8 ≤ (n:ℝ)*(2*q*(1-q))) (l r : Word n) (x : Word m) :
    avgFee ρ hq H x ≤ alignment hr hq (Fin.append (Fin.append l x) r) := by
  rw [triple_alignment]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ ((masks hq m).nonneg _)
  unfold fee
  split
  · rename_i h
    obtain ⟨j,hj,hw⟩ := h
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ 2*(j:ℝ)) (by gcongr : 2*(j:ℝ) ≤ 2*(H:ℝ)) 2)
      (by norm_num : (0:ℝ) ≤ 2)
    exact bad_middle hr hq l r _ _ (given_pos hr hq _) (he.trans hH) hm hw
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg (mul_nonneg ((masks hq n).nonneg _) ((masks hq n).nonneg _))
  exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_cost _ _ (row_pos hr _) (given_pos hr hq _ _))

run_cmd do
  for result in #[``cost_ext, ``triple_alignment, ``charge_bound, ``triple_fee] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
