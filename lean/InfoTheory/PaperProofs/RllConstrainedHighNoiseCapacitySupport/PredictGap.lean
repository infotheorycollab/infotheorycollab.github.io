import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBayes
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal

/-! Exact output information-rate loss as a limit of prior-sign costs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable (S : StationaryInput) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma bsc_window_pr (n : ℕ) (y : Words n) (b : Bool) :
    (bscWindow (S.law (n+1)) p hp hu).pmf (y,b) =
      (inputPast W S (n+1)).snd.pmf (Fin.snoc y b) := by
  rw [inputPast_snd]
  let P := (((W).power (n+1)).joint (S.law (n+1))).snd
  let f := fun x : Words (n+1) => (front n x, x (Fin.last n))
  have h := sum_pmf_mul_comp P f (fun z => if z = (y,b) then (1:ℝ) else 0)
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp] at h
  have e (u : Bool × Words n) : f ((Fin.snocEquiv fun _ : Fin (n+1) => Bool) u) = u.swap := by
    apply Prod.ext
    · funext i
      simp [f,front]
    simp [f]
  simp only [e,mul_ite,mul_one,mul_zero,
    Prod.swap_eq_iff_eq_swap,sum_ite_eq',mem_univ,↓reduceIte] at h
  exact h.symm

lemma bsc_window_prior (n : ℕ) :
    (bscWindow (S.law (n+1)) p hp hu).fst = (inputPast W S n).snd := by
  unfold bscWindow
  rw [inputPast_snd,← map_fst_eq_fst,map_comp_eq]
  exact out_front p hp hu S n

theorem bsc_predict_gap (n : ℕ) :
    outputGap (bscWindow (S.law (n+1)) p hp hu) =
    av (inputPast W S n).snd (fun y => deficit ((1-2*p)*predict W S n y)) := by
  rw [(outputGap_conditional _).1]
  refine sum_congr rfl fun y _ => ?_
  have h := conditionalBit_mass (bscWindow (S.law (n+1)) p hp hu) y true
  rw [bsc_window_prior,bsc_window_pr,bsc_predict_output] at h
  rw [bsc_window_prior]
  by_cases h0 : (inputPast W S n).snd.pmf y = 0
  · simp [h0]
  rw [meanSign,mul_left_cancel₀ h0 h]
  simp only [spin,↓reduceIte]
  congr 2
  ring

lemma deficit_prior_bound {r m : ℝ} (hr : r^2 ≤ 1/4) (hm : |m| ≤ 1) :
    deficit (r*m) ≤ r^2/2*m^2 + (r^2)^2 := by
  have hm' : m^2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hs : (r*m)^2 ≤ r^2 := by rw [mul_pow]; nlinarith [sq_nonneg r]
  have hx : |r*m| ≤ 1/2 := by nlinarith [sq_abs (r*m)]
  have he : deficit |r*m| = deficit (r*m) := by
    rcases le_total 0 (r*m) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    simpa using deficit_phase (r*m) 1
  rw [← he]
  apply (deficit_quartic (abs_nonneg _) hx).trans
  rw [show |r*m|^4 = (|r*m|^2)^2 by ring,sq_abs]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) hs 2
  rw [mul_pow] at h2 ⊢
  linarith

end
run_cmd do
  for result in #[``bsc_window_pr, ``bsc_window_prior, ``bsc_predict_gap, ``deficit_prior_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
