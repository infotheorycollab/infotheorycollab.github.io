import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Averages

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {α β : Type}

def Law.var (P : Law α) (f : α → ℝ) := P.avg (fun x => (f x - P.avg f)^2)

lemma Law.center (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.avg (fun x => (f x - c)^2) = P.avg (fun x => (f x)^2) - 2*c*P.avg f + c^2 := by
  simp_rw [show ∀ x : α, (f x-c)^2 = (f x)^2 - (2*c)*f x + c^2 by intro; ring]
  rw [P.add,P.sub,P.scale,P.const]

lemma Law.var_eq (P : Law α) (f : α → ℝ) :
    P.var f = P.avg (fun x => (f x)^2) - (P.avg f)^2 := by
  rw [var,P.center]; ring

lemma Law.optimal (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.var f ≤ P.avg (fun x => (f x-c)^2) := by
  rw [P.center,P.var_eq]
  linarith [sq_nonneg (P.avg f-c)]

lemma Law.var_add (P : Law α) (f : α → ℝ) (r : ℝ) :
    P.var (fun x => r+f x) = P.var f := by
  unfold var
  rw [P.add,P.const]
  apply P.congr
  intro x
  ring

lemma Law.var_iter (P : Law α) (Q : α → Law β) (f : β → ℝ) :
    (P.bind Q).var f =
      P.avg (fun x => (Q x).var f) + P.var (fun x => (Q x).avg f) := by
  simp only [Law.var_eq,Law.bind,Law.sub]
  ring

lemma Law.var_total (P : Law α) (Q : Law β) (f : α → β → ℝ) (c : ℝ) :
    P.avg (fun x => Q.avg (fun y => (f x y-c)^2)) =
      P.avg (fun x => Q.var (f x)) +
      P.avg (fun x => (Q.avg (f x)-c)^2) := by
  rw [← P.add]
  apply P.congr
  intro x
  rw [Q.center,Q.var_eq]
  ring

lemma Law.var_sum (P : Law α) (f : α → Fin n → ℝ) :
    P.var (fun x => ∑ j, f x j) =
      ∑ i, ∑ j, P.avg (fun x =>
        (f x i-P.avg (fun a => f a i)) * (f x j-P.avg (fun a => f a j))) := by
  rw [var,P.sum]
  simp only [← sum_sub_distrib,pow_two,sum_mul,mul_sum,Law.sum]
  rw [sum_comm]

lemma Law.var_diagonal (P : Law α) (f : α → Fin n → ℝ)
    (hd : ∀ i, P.var (fun x => f x i) ≤ 1)
    (hi : ∀ i j, i ≠ j → P.avg (fun x => f x i*f x j) =
      P.avg (fun x => f x i) * P.avg (fun x => f x j)) :
    P.var (fun x => ∑ j, f x j) ≤ n := by
  rw [P.var_sum]
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [sum_eq_single i]
      · simpa only [var,pow_two] using hd i
      · intro j _ hj
        simp only [sub_mul,mul_sub,Law.sub,Law.mul,Law.scale,Law.const,hi i j (Ne.symm hj)]
        ring
      · simp
    _ = _ := by simp

open Lean in
run_cmd do
  for nm in #[``Law.center, ``Law.var_eq, ``Law.optimal, ``Law.var_add, ``Law.var_iter, ``Law.var_total, ``Law.var_sum, ``Law.var_diagonal] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
