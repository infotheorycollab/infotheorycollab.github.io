import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderVariance

/-! Uniform second-moment bound, obtained by iterating on finite histories. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable (Q : FirstOrder) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma predict_empty {B : Type} [Fintype B] (V : DMC Bool B) (S : StationaryInput)
    (y : Fin 0 → B) : predict V S 0 y = S.bias := by
  have he : predict V S 0 = fun _ => predict V S 0 y := by
    funext w
    exact congrArg (predict V S 0) (Subsingleton.elim w y)
  have h := predict_av V S 0
  rw [he,av_const] at h
  exact h

lemma FirstOrder.risk_bound (hq : 0 < Q.q) (hr : (1-2*p)^2 < 1) (n : ℕ) :
    Q.risk p hp hu n ≤ (1-Q.q)^2 * (1-2*p)^2/((1-(1-Q.q)^2)*(1-(1-2*p)^2)) := by
  have h0 : 0 < 1-(1-Q.q)^2 := by nlinarith [Q.upper]
  have h1 := sub_pos.mpr hr
  induction n with
  | zero =>
    unfold risk
    simp only [predict_empty, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, av_const]
    positivity
  | succ n ih =>
    refine (Q.risk_step p hp hu hr n).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ih _) (sq_nonneg (1-Q.q)))
    exact le_of_eq (by field_simp; ring)

lemma FirstOrder.second_moment (n : ℕ) :
    av (inputPast W Q.source n).snd (fun y => (predict W Q.source n y)^2) =
      Q.source.bias^2 + Q.risk p hp hu n := by
  let P := (inputPast W Q.source n).snd
  let f := predict W Q.source n
  let d := Q.source.bias
  have hm : av P f = d := predict_av W Q.source n
  have he : av P (fun y => f y^2) =
      av P (fun y => (f y-d)^2) - av P (fun y => d^2) - av P (fun y => (-2*d)*f y) := by
    rw [← av_sub, ← av_sub]
    congr 1
    funext y
    ring
  rw [av_const,av_scale,hm] at he
  change av P (fun y => f y^2) = d^2 + av P (fun y => (f y-d)^2)
  rw [he]
  ring

end
run_cmd do
  for result in #[``predict_empty, ``FirstOrder.risk_bound, ``FirstOrder.second_moment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
