import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshDensity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CubicLog

/-! Finite relative-entropy bounds from a centered density. The
reference law is pushed forward by the same projection as the input. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

lemma kl_from_density (P : ProbDist B) (U : ProbDist A) (read : A → B)
    (hu : ∀ b, 0 < (U.map read).pmf b)
    (f : A → ℝ) (hf : ∀ a, 1 + f a = P.pmf (read a) / (U.map read).pmf (read a)) :
    av U f = 0 ∧ Real.log 2 * klDivergence P (U.map read) =
      av U (fun a => (1+f a)*Real.log (1+f a)) := by
  let Q := U.map read
  let d := fun b => P.pmf b / Q.pmf b
  have he : f = fun a => d (read a) - 1 := by
    funext a
    change f a = _ - 1
    rw [eq_sub_iff_add_eq,add_comm]
    exact hf a
  have hd : ∀ b, Q.pmf b * d b = P.pmf b :=
    fun b => mul_div_cancel₀ _ (hu b).ne'
  constructor
  · rw [he,av_sub,av_const]
    unfold av
    rw [sum_pmf_mul_comp]
    change (∑ b, Q.pmf b * d b) - (1:ℝ) = 0
    simp only [hd,P.sum_one,sub_self]
  · have hq : (fun a => (1+f a)*Real.log (1+f a)) =
        (fun b => d b * Real.log (d b)) ∘ read := by
      funext a
      rw [hf]
      rfl
    rw [hq]
    unfold klDivergence av
    simp only [Function.comp_apply,mul_sum]
    rw [sum_pmf_mul_comp U read (fun b => d b * Real.log (d b))]
    refine sum_congr rfl fun b _ => ?_
    change _ = Q.pmf b * (d b * Real.log (d b))
    rw [← mul_assoc,hd]
    by_cases h : P.pmf b ≤ 0
    · rw [ite_eq_left h, le_antisymm h (P.nonneg b), zero_mul,mul_zero]
    rw [ite_eq_right h, log2]
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    change Real.log 2 * (P.pmf b * (Real.log (d b) / Real.log 2)) = _
    field_simp

lemma centered_cubic (U : ProbDist A) (f : A → ℝ)
    (hf : ∀ a, -1 ≤ f a) (hm : av U f = 0) :
    av U (fun x => (1+f x)*Real.log (1+f x)) ≤
      av U (fun x => f x^2)/2 + av U (fun x => |f x|^3)/2 := by
  calc
    _ ≤ av U (fun x => f x + f x^2/2 + |f x|^3/2) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cubic_log (hf x)) (U.nonneg x)
    _ = _ := by
      unfold av at *
      simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,hm,zero_add]

lemma centered_chisq (U : ProbDist A) (f : A → ℝ)
    (hf : ∀ a, -1 ≤ f a) (hm : av U f = 0) :
    av U (fun x => (1+f x)*Real.log (1+f x)) ≤ av U (fun x => f x^2) := by
  have h (x : A) : (1+f x)*Real.log (1+f x) ≤ f x + f x^2 := by
    rcases (hf x).eq_or_lt with he|he
    · rw [← he]; norm_num
    have hp : 0 < 1+f x := by linarith
    exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le).trans_eq
      (by ring)
  calc
    _ ≤ av U (fun x => f x + f x^2) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (U.nonneg x)
    _ = _ := by
      unfold av at *
      simp only [mul_add,sum_add_distrib,hm,zero_add]

end
run_cmd do
  for result in #[``kl_from_density, ``centered_cubic, ``centered_chisq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
