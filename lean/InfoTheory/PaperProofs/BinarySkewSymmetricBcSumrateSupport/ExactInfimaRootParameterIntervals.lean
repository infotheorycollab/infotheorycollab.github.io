import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaConcreteRoots

/-! # Rational parameter enclosures for the exact stationary roots -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

/-- This slightly wider rational box contains either outward-rounded endpoint
of the manuscript's dyadic box. -/
private def contactParameterInterval (center : ℚ) : RootInterval :=
  ⟨center - 1 / 10 ^ 21, center + 1 / 10 ^ 21⟩

private theorem contactParameterInterval_contains {n : ℕ} {z center : Fin n → ℝ}
    (hz : z ∈ optimizerBox center) {i : Fin n} {q : ℚ} (hq : center i = (q : ℝ)) :
    (contactParameterInterval q).Contains (z i) := by
  have h : |z i - center i| ≤ optimizerBoxRadius + 1 / optimizerBoxScale := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (z - center) i).trans (optimizerBox_norm_le hz)
  rw [hq] at h
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  unfold contactParameterInterval RootInterval.Contains
  push_cast
  norm_num [optimizerBoxRadius, optimizerBoxScale] at h₀ h₁ ⊢
  exact ⟨by linarith only [h₀], by linarith only [h₁]⟩

private def fgkBoxRationalCenter (i : Fin 6) : ℚ :=
  (![1731364536730636063765266150647774, 7931315808307996667916480141150878,
    7764473310138594434162174286176492, 2315410233447750932870451890739258,
    8857441562744197633487238800890681, 7679885103426581973351995480235801] : Fin 6 → ℚ) i / 10 ^ 34

private def fgkWeightedBoxRationalCenter (i : Fin 6) : ℚ :=
  (![1730467336792762509713234357137952, 7930383575764052684323241686350808,
    7764456603584789023924117579455944, 2315151418995840865452279449145826,
    8857298837415034140752420730830687, 7704539345573205349745942358935441] : Fin 6 → ℚ) i / 10 ^ 34

def fjRootParameterIntervals (i : Fin 4) : RootInterval := contactParameterInterval (fjRationalCenter i)
def fgkRootParameterIntervals (i : Fin 6) : RootInterval := contactParameterInterval (fgkBoxRationalCenter i)
def fgkWeightedRootParameterIntervals (i : Fin 6) : RootInterval := contactParameterInterval (fgkWeightedBoxRationalCenter i)

theorem fjRootParameterIntervals_contains {z : Fin 4 → ℝ} (hz : z ∈ optimizerBox fjOptimizerCenter) (i : Fin 4) :
    (fjRootParameterIntervals i).Contains (z i) := by
  refine contactParameterInterval_contains hz ?_
  fin_cases i <;> norm_num [fjOptimizerCenter, fjRationalCenter]

theorem fgkRootParameterIntervals_contains {z : Fin 6 → ℝ} (hz : z ∈ optimizerBox fgkOptimizerCenter) (i : Fin 6) :
    (fgkRootParameterIntervals i).Contains (z i) := by
  refine contactParameterInterval_contains hz ?_
  fin_cases i <;> norm_num [fgkOptimizerCenter, fgkBoxRationalCenter]

theorem fgkWeightedRootParameterIntervals_contains {z : Fin 6 → ℝ}
    (hz : z ∈ optimizerBox fgkWeightedOptimizerCenter) (i : Fin 6) : (fgkWeightedRootParameterIntervals i).Contains (z i) := by
  refine contactParameterInterval_contains hz ?_
  fin_cases i <;> norm_num [fgkWeightedOptimizerCenter, fgkWeightedBoxRationalCenter]

def singleKktParameterBox : Fin 3 → RootInterval :=
  ![fjRootParameterIntervals 1, fjRootParameterIntervals 2, fjRootParameterIntervals 3]

theorem singleKktParameterBox_contains (cw : ChordWitness) {a : ℝ}
    (hz : ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter) (i : Fin 3) :
    (singleKktParameterBox i).Contains (![cw.rL, cw.xL, cw.xR] i) := by
  fin_cases i
  · exact fjRootParameterIntervals_contains hz 1
  · exact fjRootParameterIntervals_contains hz 2
  · exact fjRootParameterIntervals_contains hz 3

private def tiltRational (weighted : Bool) : ℚ :=
  if weighted then 86714198190487 / (5 * 10 ^ 17) else 0

private def pairedRootBox (weighted : Bool) : Fin 6 → RootInterval :=
  if weighted then fgkWeightedRootParameterIntervals else fgkRootParameterIntervals

private theorem pairedRootBox_contains (weighted : Bool) {z : Fin 6 → ℝ}
    (hz : z ∈ optimizerBox (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) (i : Fin 6) :
    (pairedRootBox weighted i).Contains (z i) := by
  cases weighted
  · exact fgkRootParameterIntervals_contains hz i
  · exact fgkWeightedRootParameterIntervals_contains hz i

private theorem tiltRational_cast (weighted : Bool) :
    (tiltRational weighted : ℝ) = if weighted then certifiedBsscLam else 0 := by
  cases weighted <;> norm_num [tiltRational, certifiedBsscLam]

def pairKktParameterBox (weighted : Bool) : Fin 5 → RootInterval :=
  let box := pairedRootBox weighted
  ![box 2, box 3, box 4, box 5, RootInterval.point (tiltRational weighted)]

theorem pairKktParameterBox_contains (weighted : Bool) (cw : ChordWitness) {g₀ g₁ : ℝ}
    (hLam : cw.lam = if weighted then certifiedBsscLam else 0)
    (hz : ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox
      (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) (i : Fin 5) :
    (pairKktParameterBox weighted i).Contains (![cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i) := by
  fin_cases i
  · exact pairedRootBox_contains weighted hz 2
  · exact pairedRootBox_contains weighted hz 3
  · exact pairedRootBox_contains weighted hz 4
  · exact pairedRootBox_contains weighted hz 5
  · change (RootInterval.point (tiltRational weighted)).Contains cw.lam
    rw [hLam, ← tiltRational_cast]
    exact RootInterval.point_contains _

def pairChordObjectiveBox (weighted : Bool) : Fin 7 → RootInterval :=
  let box := pairedRootBox weighted
  ![box 0, box 1, box 2, box 3, box 4, box 5, RootInterval.point (tiltRational weighted)]

theorem pairChordObjectiveBox_contains (weighted : Bool) (cw : ChordWitness) {g₀ g₁ : ℝ}
    (hLam : cw.lam = if weighted then certifiedBsscLam else 0)
    (hz : ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox
      (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) (i : Fin 7) :
    (pairChordObjectiveBox weighted i).Contains (![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i) := by
  fin_cases i
  · exact pairedRootBox_contains weighted hz 0
  · exact pairedRootBox_contains weighted hz 1
  · exact pairedRootBox_contains weighted hz 2
  · exact pairedRootBox_contains weighted hz 3
  · exact pairedRootBox_contains weighted hz 4
  · exact pairedRootBox_contains weighted hz 5
  · change (RootInterval.point (tiltRational weighted)).Contains cw.lam
    rw [hLam, ← tiltRational_cast]
    exact RootInterval.point_contains _

def singleChordObjectiveBox : Fin 7 → RootInterval :=
  let box := fjRootParameterIntervals
  ![box 0, (RootInterval.point 1).sub (box 0), box 1, box 2, box 3, RootInterval.point (3 / 4), RootInterval.point 0]

theorem singleChordObjectiveBox_contains (cw : ChordWitness) {a : ℝ} (hLam : cw.lam = 0) (hB : cw.bR = 3 / 4)
    (hz : ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter) (i : Fin 7) :
    (singleChordObjectiveBox i).Contains (![a, 1 - a, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i) := by
  fin_cases i
  · exact fjRootParameterIntervals_contains hz 0
  · change ((RootInterval.point 1).sub (fjRootParameterIntervals 0)).Contains (1 - a)
    have ha : (fjRootParameterIntervals 0).Contains a := fjRootParameterIntervals_contains hz 0
    simpa only [Rat.cast_one] using RootInterval.sub_contains (RootInterval.point_contains 1) ha
  · exact fjRootParameterIntervals_contains hz 1
  · exact fjRootParameterIntervals_contains hz 2
  · exact fjRootParameterIntervals_contains hz 3
  · change (RootInterval.point (3 / 4)).Contains cw.bR
    rw [hB]
    simpa only [Rat.cast_div, Rat.cast_ofNat] using RootInterval.point_contains (3 / 4)
  · change (RootInterval.point 0).Contains cw.lam
    rw [hLam]
    simpa only [Rat.cast_zero] using RootInterval.point_contains 0

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjRootParameterIntervals_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkRootParameterIntervals_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeightedRootParameterIntervals_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singleKktParameterBox_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.pairKktParameterBox_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.pairChordObjectiveBox_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singleChordObjectiveBox_contains] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
