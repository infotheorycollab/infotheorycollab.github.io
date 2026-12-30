import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Hamming
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Projection
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Fair

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ L : ℝ}

def MixParams.raw (M : MixParams q t r θ) (R : Law (Word n)) (x y : Word n) :=
  Law.signsOf _ (M.abs_mixed R x y)

def MixParams.costAt (M : MixParams q t r θ) (R : Law (Word n)) (x y : Word n) :=
  (M.raw R x y).avg (errors x)

def MixParams.slope (M : MixParams q t r θ) (R Q : Law (Word n)) (j : Fin n) :=
  (M.c * level R j - M.b * level Q j)/2

lemma MixParams.slope_abs (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (R Q : Law (Word n)) (j : Fin n) : |M.slope R Q j| ≤ 1/4 := by
  rw [slope,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := abs_sub (M.c * level R j) (M.b * level Q j)
  rw [abs_mul,abs_mul,abs_of_nonneg M.cn,abs_of_nonneg M.bn] at h
  linarith [M.aeq,M.total,mul_le_of_le_one_right M.cn (abs_level R j),
    mul_le_of_le_one_right M.bn (abs_level Q j)]

lemma MixParams.cost_formula (M : MixParams q t r θ) (R : Law (Word n)) (x y : Word n) :
    M.costAt R x y = ∑ j, (r + (M.c * level R j - M.b * bitSign (y j))/2 * bitSign (x j)) := by
  unfold costAt raw
  change (Law.signsOf _ _).avg (fun z => ∑ j, miss x z j) = _
  rw [Law.sum]
  apply sum_congr rfl
  intro j _
  rw [miss_mean,mixed,adjust,M.aeq]
  linear_combination -(1-2*r)/2 * bitSign_sq (x j)

lemma MixParams.cost_var (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (R Q : Law (Word n)) (hQ : Thin Q L) (x : Word n) :
    Q.var (M.costAt R x) ≤ L/2 := by
  let v := fun j => -M.b * bitSign (x j)/2
  let s := ∑ j, (r + M.c * level R j/2 * bitSign (x j))
  have he : M.costAt R x = fun y => s + projection v y := by
    funext y
    rw [M.cost_formula,projection,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold v
    ring
  rw [he,Q.var_add]
  apply hQ
  intro j
  unfold v
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg M.bn,abs_bitSign,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [M.aeq,M.total,M.cn]

lemma MixParams.avg_cost (M : MixParams q t r θ) (R Q : Law (Word n)) (x : Word n) :
    Q.avg (M.costAt R x) = (n:ℝ)*r + projection (M.slope R Q) x := by
  have he : M.costAt R x = fun y =>
      ∑ j, (r + (M.c * level R j - M.b * bitSign (y j))/2 * bitSign (x j)) :=
    funext (M.cost_formula R x)
  rw [he]
  simp only [Law.sum,Law.add,Law.const,Law.mul,Law.div,Law.sub,Law.scale,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,projection,slope,level]
  rfl

lemma MixParams.cost_centered (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (R P Q : Law (Word n)) (hP : Thin P L) (hQ : Thin Q L) :
    let u := P.avg (fun x => Q.avg (M.costAt R x))
    P.avg (fun x => Q.avg (fun y => (M.costAt R x y-u)^2)) ≤ L := by
  intro u
  rw [P.var_total Q (M.costAt R)]
  have hp : P.avg (fun x => (Q.avg (M.costAt R x)-u)^2) ≤ L/2 := by
    change P.var (fun x => Q.avg (M.costAt R x)) ≤ _
    simp_rw [M.avg_cost]
    rw [P.var_add]
    exact hP _ (M.slope_abs hr R Q)
  linarith [P.le (M.cost_var hr R Q hQ)]

lemma MixParams.raw_centered (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (R P Q : Law (Word n)) (hP : Thin P L) (hQ : Thin Q L) :
    let u := P.avg (fun x => Q.avg (M.costAt R x))
    P.avg (fun x => Q.avg (fun y =>
      (M.raw R x y).avg (fun z => (errors x z-u)^2))) ≤ n + L := by
  intro u
  have he (x y : Word n) : (M.raw R x y).avg (fun z => (errors x z-u)^2) ≤
      n + (M.costAt R x y-u)^2 := by
    rw [Law.center,costAt]
    have hh : (M.raw R x y).var (errors x) ≤ n := errors_var _ _ _
    rw [Law.var_eq] at hh
    linarith
  refine (P.mono (fun x => Q.mono (he x))).trans ?_
  simp only [Law.add,Law.const]
  exact add_le_add le_rfl (M.cost_centered hr R P Q hP hQ)

open Lean in
run_cmd do
  for nm in #[``MixParams.slope_abs, ``MixParams.cost_formula, ``MixParams.cost_var, ``MixParams.avg_cost, ``MixParams.cost_centered, ``MixParams.raw_centered] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
