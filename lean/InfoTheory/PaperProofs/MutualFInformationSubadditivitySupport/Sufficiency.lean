import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Average
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Smoothing

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem regular_ext (f : ℝ → ℝ) {W : Chan X Y} (h : W.Regular p) :
    I (extZero f) p W = I f p W := by
  have e := regular_MI h f
  rw [MI,ite_eq_left (Or.inr h)] at e
  exact WithTop.coe_eq_coe.mp e

theorem All.finite (h : All f) (hf : ∀ x, 0 < x → ContinuousAt f x) (h₀ : FiniteZero f)
    (p : Law X) (W : Chan X Y) (V : Chan X Z) :
    I (extZero f) p (W.prod V) ≤ I (extZero f) p W + I (extZero f) p V := by
  have he := extZero_cont hf h₀
  have hW := tendsto_I he p W (W.smooth p) (W.tendsto_smooth p)
  have hV := tendsto_I he p V (V.smooth p) (V.tendsto_smooth p)
  have hWV := tendsto_I he p (W.prod V)
    (fun t => (W.smooth p t).prod (V.smooth p t))
    (fun yz x => (W.tendsto_smooth p yz.1 x).mul (V.tendsto_smooth p yz.2 x))
  apply le_of_tendsto_of_tendsto hWV (hW.add hV)
  filter_upwards [smooth_range] with t ht
  have hw := W.regular_smooth p ht
  have hv := V.regular_smooth p ht
  rw [regular_ext f hw, regular_ext f hv, regular_ext f ((W.smooth p t).regular_prod hw hv)]
  exact h.regular hw hv

theorem All.subadd (h : All f) (hf : ∀ x, 0 < x → ContinuousAt f x) : Subadd f := by
  intro X Y Z _ _ _ p W V
  by_cases h₀ : FiniteZero f
  · simp only [MI,h₀,true_or,ite_true, ← WithTop.coe_add,WithTop.coe_le_coe]
    exact h.finite hf h₀ p W V
  by_cases hw : W.Regular p
  · by_cases hv : V.Regular p
    · rw [regular_MI hw f, regular_MI hv f, regular_MI (W.regular_prod hw hv) f,
        ← WithTop.coe_add,WithTop.coe_le_coe]
      exact h.regular hw hv
    · simp [MI,h₀,hv]
  · simp [MI,h₀,hw]

open Lean in
run_cmd do
  for n in #[``regular_ext, ``All.finite, ``All.subadd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
