import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrder
import Lean.Util.CollectAxioms

/-! The noise threshold used by the fixed-side-channel positivity theorem. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

/-- The checked discriminant root in the printed rational enclosure. The manuscript's
global interval certificate identifies this root uniquely. -/
noncomputable def asymPStar : ℝ := exists_pStar.choose

theorem asymPStar_spec :
    asymPStar ∈ Set.Icc pStarLo pStarHi ∧ discriminantG asymPStar = 0 :=
  exists_pStar.choose_spec

/-- Strict monotonicity on the certified middle interval identifies the checked root
with any zero inside the printed enclosure. -/
theorem asymPStar_unique_in_enclosure
    (hMiddle : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500)))
    {q : ℝ} (hq : q ∈ Set.Icc pStarLo pStarHi) (hRoot : discriminantG q = 0) :
    q = asymPStar := by
  have hMiddle_mem {r : ℝ} (hr : r ∈ Set.Icc pStarLo pStarHi) :
      r ∈ Set.Icc (471 / 2000 : ℝ) (589 / 2500) :=
    ⟨(by norm_num [pStarLo] : (471 / 2000 : ℝ) ≤ pStarLo).trans hr.1,
      hr.2.trans (by norm_num [pStarHi])⟩
  exact hMiddle.injOn (hMiddle_mem hq) (hMiddle_mem asymPStar_spec.1)
    (hRoot.trans asymPStar_spec.2.symm)

/-- The middle interval in the manuscript's exact-rational discriminant certificate
is sufficient for the full open parameter range. The checked lower endpoint
already supplies one common witness parameter for all smaller (p). -/
theorem exists_asym_witness_parameter
    (hMiddle : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500)))
    {p : ℝ} (hp : p < asymPStar) :
    ∃ q : ℝ, p ≤ q ∧ 0 < q ∧ q < 3 / 4 ∧ Q2 q < 0 ∧ discriminantG q < 0 := by
  obtain ⟨⟨hStarLo, hStarHi⟩, hRoot⟩ := asymPStar_spec
  have hLnLo : pLn < pStarLo :=
    pLn_bracket.2.trans_lt (by norm_num [pLnHi, pStarLo])
  have hLoQuarter : pStarLo < 1 / 4 := by norm_num [pStarLo]
  have hStarQuarter : asymPStar < 1 / 4 :=
    hStarHi.trans_lt (by norm_num [pStarHi])
  by_cases h : p ≤ pStarLo
  · exact ⟨pStarLo, h, by norm_num [pStarLo], hLoQuarter.trans (by norm_num),
      Q2_neg_of_gt_pLn hLnLo hLoQuarter.le, discriminantG_pStarLo_neg⟩
  · have hLo : pStarLo < p := lt_of_not_ge h
    have hPos : 0 < p := (by norm_num [pStarLo] : 0 < pStarLo).trans hLo
    have hQuarter : p < 1 / 4 := hp.trans hStarQuarter
    have hStarMid : asymPStar ∈ Set.Icc (471 / 2000 : ℝ) (589 / 2500) :=
      ⟨(by norm_num [pStarLo] : (471 / 2000 : ℝ) ≤ pStarLo).trans hStarLo,
        hStarHi.trans (by norm_num [pStarHi])⟩
    have hpMid : p ∈ Set.Icc (471 / 2000 : ℝ) (589 / 2500) :=
      ⟨(by norm_num [pStarLo] : (471 / 2000 : ℝ) ≤ pStarLo).trans hLo.le,
        hp.le.trans hStarMid.2⟩
    exact ⟨p, le_rfl, hPos, hQuarter.trans (by norm_num),
      Q2_neg_of_gt_pLn (hLnLo.trans hLo) hQuarter.le, hRoot ▸ hMiddle hpMid hStarMid hp⟩

run_cmd do
  for result in #[``asymPStar_spec, ``asymPStar_unique_in_enclosure,
      ``exists_asym_witness_parameter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
