import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityThreshold
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder

/-! The classical-input witness at the certified threshold of Theorem 2. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

/-- The witness covers every depolarizing parameter below the certified root,
including zero, with positive blocks in the X basis for both ensemble states. -/
theorem thm_fourth_order_classical_below_pStar
    (hMiddle : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500)))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < asymPStar) :
    ∃ ρ : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ j, IsDensityMatrix (ρ j) ∧ IsClassicalOnQubitInput (ρ j)) ∧
      holevoNat (fun _ => (1 / 2 : ℝ)) (fun j => depolCompRApply p (ρ j)) <
        holevoNat (fun _ => (1 / 2 : ℝ)) (fun j => depolRApply p (ρ j)) := by
  obtain ⟨q, hpq, hq0, hq34, hQ2, hg⟩ := exists_asym_witness_parameter hMiddle hp
  exact thm_fourth_order_classical_ensemble hp0 hpq hq0 hq34 hQ2 hg

/-- The entire stated interval separates unassisted and qubit-assisted
less-noisy orders, with the assisted failure witnessed by classical inputs. -/
theorem thm_fourth_order_classical_separation
    (hMiddle : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500)))
    {p : ℝ} (hpLn : pLn ≤ p) (hp : p < asymPStar) :
    IsLessNoisyRaw (depolApply p) (depolCompApply p) ∧
      ¬ IsLessNoisyRaw (depolRApply p) (depolCompRApply p) := by
  have hp0 : 0 ≤ p := pLn_mem.1.le.trans hpLn
  have hp1 : p ≤ 1 := hp.le.trans (asymPStar_spec.1.2.trans (by unfold pStarHi; norm_num))
  refine ⟨(thm_unassisted_ln hp0 hp1).1.mpr hpLn, ?_⟩
  obtain ⟨ρ, hρ, hGap⟩ := thm_fourth_order_classical_below_pStar hMiddle hp0 hp
  intro hLess
  have hLe := hLess 2 (fun _ => (1 / 2 : ℝ)) ρ (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun j => (hρ j).1)
  exact hGap.not_ge hLe

run_cmd do
  for result in #[``thm_fourth_order_classical_below_pStar, ``thm_fourth_order_classical_separation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
