import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderFilter

/-! The deficit given the past as a function of the sign prior. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

lemma weighted_apply {a x y : ℝ} (f : ℝ → ℝ) (h : a*x = a*y) :
    a*f x = a*f y := by
  by_cases ha : a = 0
  · simp [ha]
  rw [mul_left_cancel₀ ha h]

variable {B : Type} [Fintype B] (V : DMC Bool B) (S : StationaryInput)

lemma predict_deficit (n : ℕ) :
    Real.log 2 - Real.log 2*condEntropy (inputPast V S n) =
    av (inputPast V S n).snd (fun y => deficit (predict V S n y)) := by
  let P := inputPast V S n
  have h := (outputGap_conditional (P.map Prod.swap)).1
  unfold outputGap at h
  rw [fst_map_swap,shannonEntropy_swap] at h
  refine h.trans ?_
  refine sum_congr rfl fun y _ => ?_
  apply weighted_apply deficit
  have he : (P.map Prod.swap).pmf (y,true) = P.pmf (true,y) := by
    classical
    have h0 := sum_pmf_mul_comp P Prod.swap (fun z => if z = (y,true) then (1:ℝ) else 0)
    simpa [Prod.swap_eq_iff_eq_swap] using h0.symm
  have hc := conditionalBit_mass (P.map Prod.swap) y true
  rw [fst_map_swap, he] at hc
  rw [predict_mass,meanSign,mul_sub,mul_one,mul_left_comm _ 2,hc]
  change (∑ b, P.pmf (b,y)) - 2*P.pmf (true,y) = ∑ b, P.pmf (b,y)*spin b
  simp [spin]
  ring

lemma inputPast_start (Q : FirstOrder) (n : ℕ) (f : Bool → ℝ) :
    av (inputPast V Q.source n) (fun p => f p.1) = ∑ b, Q.start b * f b := by
  have hw := Q.source.window (n+1) n 1 (by omega)
  have he : ((Q.law (n+1)).map (fun x => x (Fin.last n))) =
      (Q.law 1).map (bitAt 0) := by
    change _ = (Q.source.law 1).map _
    rw [← hw, map_comp_eq]
    have hi : bitAt 0 ∘ (fun x : Words (n+1) => fun j : Fin 1 => bitAt (n+j.val) x)
        = (fun x : Words (n+1) => x (Fin.last n)) := by
      funext x
      simp [bitAt,Fin.last]
    rw [hi]
    rfl
  rw [inputPast_test]
  simp only [av_const]
  change av (Q.law (n+1)) (fun x => f (x (Fin.last n))) = _
  unfold av
  rw [sum_pmf_mul_comp (Q.law (n+1)) (fun x => x (Fin.last n)) f,he]
  simp only [Q.first_law]

end
run_cmd do
  for result in #[``weighted_apply, ``predict_deficit, ``inputPast_start] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
