import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChords
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaConverse

/-! # Upper bounds from the one-letter scalar envelope certificates -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- The supporting line for the nested edge and ray for the remaining receiver
give the four-node upper bound at the same uniform prior as the converse. -/
theorem funcFGKlam_uniform_le_of_majorants
    (IY IZ : ProbDist (BoolVec 1) → ℝ) (lam : ℝ) (ν : BlackwellMeasure 1)
    (hZ : ∀ p, IZ p = IY (p.map (tauBoolVecEquiv 1).symm))
    (y g M : ℝ → ℝ) (a b s : ℝ)
    (hY : ∀ p, IY p = y (p.pmf (fun _ => true)))
    (hG : ∀ p, blackwellMI ν p = g (p.pmf (fun _ => true)))
    (hK : ∀ p, blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p = g (1 - p.pmf (fun _ => true)))
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M)
    (hInner : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t - y t ≤ M t)
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, -((1 - lam) / 2) * (g t - y t) + M t ≤ a + b * t)
    (hRay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - lam) / 2) * g (1 - t) - ((1 + lam) / 2) * g t ≤ s * t) :
    funcFGKlam IY IZ lam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform ≤
      (1 + lam) * y (1 / 2) + 2 * a + b + s := by
  let x : BoolVec 1 := fun _ => true
  let u : ProbDist (BoolVec 1) := ProbDist.uniform
  have hu : u.pmf x = 1 / 2 := by norm_num [u, ProbDist.uniform, Fintype.card_fun]
  let D := fun q : ProbDist (BoolVec 1) => g (q.pmf x) - y (q.pmf x)
  let E := fun q : ProbDist (BoolVec 1) => ((1 - lam) / 2) * g (1 - q.pmf x) - ((1 + lam) / 2) * g (q.pmf x)
  have hD : (fun q => blackwellMI ν q - IY q) = D := funext fun q => by rw [hG, hY]
  have hOuterEq : (fun q => ((1 - lam) / 2) * (IY q - blackwellMI ν q) +
      concaveEnv D q) = (fun q => -((1 - lam) / 2) * D q + concaveEnv D q) := by
    funext q
    rw [hY, hG]
    dsimp only [D, x]
    ring
  have hRayEq : (fun q => ((1 - lam) / 2) * blackwellMI (ν.reindex (tauBoolVecEquiv 1)) q -
      ((1 + lam) / 2) * blackwellMI ν q) = E := funext fun q => by rw [hK, hG]
  have hDle : concaveEnv (fun q => -((1 - lam) / 2) * D q + concaveEnv D q) u ≤ a + b * u.pmf x :=
    oneBit_nested_envelope_le_of_majorants (fun t => g t - y t) M (-((1 - lam) / 2)) a b
      hInnerConc hInner hOuter u
  have hEle : concaveEnv E u ≤ s * u.pmf x := by
    apply concaveEnv_le_of_scalar_majorant E (fun t => s * t) x
    · refine ⟨convex_Icc 0 1, ?_⟩
      intro t _ r _ v w _ _ _
      simp only [smul_eq_mul]
      apply le_of_eq
      ring
    · intro p
      exact hRay _ ⟨p.nonneg x, Bridge.pmf_le_one p x⟩
  rw [funcFGKlam_uniform_mirror_legs IY IZ lam ν hZ, hD, hOuterEq, hRayEq, hY]
  change (1 + lam) * y (u.pmf x) + 2 * concaveEnv (fun q =>
    -((1 - lam) / 2) * D q + concaveEnv D q) u + 2 * concaveEnv E u ≤ _
  rw [hu] at hDle hEle ⊢
  linarith only [hDle, hEle]

/-- A reflection-invariant single auxiliary has the same value as the four-node
objective at zero weight. Both additional receiver legs have identically zero value. -/
theorem funcFJ_eq_funcFGKlam_zero_of_symmetric
    (IY IZ : ProbDist (BoolVec 1) → ℝ) (ν : BlackwellMeasure 1)
    (hSym : ∀ p, blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p = blackwellMI ν p)
    (p : ProbDist (BoolVec 1)) :
    funcFJ IY IZ ν p = funcFGKlam IY IZ 0 ν (ν.reindex (tauBoolVecEquiv 1)) p := by
  unfold funcFJ funcFGKlam
  simp only [hSym, add_zero, sub_zero]
  have hCancel : (fun q : ProbDist (BoolVec 1) =>
      (1 / 2 : ℝ) * blackwellMI ν q - (1 / 2 : ℝ) * blackwellMI ν q) = fun _ => 0 := by
    funext q
    exact sub_self _
  have hZero : concaveEnv (fun _ : ProbDist (BoolVec 1) => 0) p = 0 := by
    refine le_antisymm (concaveEnv_le_const (fun _ => le_rfl) p) ?_
    apply le_concaveEnv (f := fun _ => 0) ?_ p
    exact ⟨0, by rintro _ ⟨q, rfl⟩; exact le_rfl⟩
  simp only [hCancel, hZero, add_zero]

/-- The four-node value of the exact rational auxiliary pair printed in Theorem 3(c). -/
noncomputable def certifiedBsscAuxiliaryValue : ℝ :=
  let Ych := oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)
  let Zch := oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)
  let G := oneBitBinaryAux certifiedBsscG₀ certifiedBsscG₁
    (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁])
  let ν := dmcToBlackwellMeasure G
  funcFGKlam Ych.mutualInfo Zch.mutualInfo certifiedBsscLam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform

/-- The Stage 1 scalar majorants bound the actual four-node value at the printed pair. -/
theorem certifiedBsscAuxiliaryValue_le_of_verified_scalar_upper
    (M : ℝ → ℝ) (a b s : ℝ)
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M)
    (hInner : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ t - leftReceiverInfo t ≤ M t)
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, -((1 - certifiedBsscLam) / 2) *
      (auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ t - leftReceiverInfo t) + M t ≤ a + b * t)
    (hRay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - certifiedBsscLam) / 2) *
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ (1 - t) - ((1 + certifiedBsscLam) / 2) *
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ t ≤ s * t) :
    certifiedBsscAuxiliaryValue ≤
      (1 + certifiedBsscLam) * leftReceiverInfo (1 / 2) + 2 * a + b + s := by
  let Ych := oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)
  let Zch := oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)
  let G := oneBitBinaryAux certifiedBsscG₀ certifiedBsscG₁
    (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁])
  let ν := dmcToBlackwellMeasure G
  have hY (p : ProbDist (BoolVec 1)) : Ych.mutualInfo p = leftReceiverInfo (p.pmf (fun _ => true)) :=
    (leftReceiverInfo_eq_dmc p).symm
  have hZ (p : ProbDist (BoolVec 1)) : Zch.mutualInfo p = Ych.mutualInfo (p.map (tauBoolVecEquiv 1).symm) := by
    rw [hY, oneBit_complement_mass]
    change (oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)).mutualInfo p = _
    rw [← auxiliaryInfo_eq_dmc]
    let t := p.pmf (fun _ => true)
    change auxiliaryInfo (1 / 2) 0 t = leftReceiverInfo (1 - t)
    unfold auxiliaryInfo leftReceiverInfo
    have hZero : binaryEntropy 0 = 0 := by norm_num [binaryEntropy, negPLogP, log2]
    rw [Known.binaryEntropy_half, hZero, show (1 - t) * (1 / 2) + t * 0 = (1 - t) / 2 by ring]
    ring
  have hG (p : ProbDist (BoolVec 1)) : blackwellMI ν p =
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ (p.pmf (fun _ => true)) := by
    exact (blackwellMI_dmcToBlackwellMeasure G p).trans (auxiliaryInfo_eq_dmc _ _ _ _ p).symm
  have hK (p : ProbDist (BoolVec 1)) : blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p =
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ (1 - p.pmf (fun _ => true)) :=
    auxiliaryInfo_eq_reflected_blackwellMI _ _ _ _ p
  exact funcFGKlam_uniform_le_of_majorants Ych.mutualInfo Zch.mutualInfo certifiedBsscLam ν hZ
    leftReceiverInfo (auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁) M a b s hY hG hK
    hInnerConc hInner hOuter hRay

private noncomputable def printedWitnessGap (t : ℝ) : ℝ :=
  auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ t - leftReceiverInfo t

private noncomputable def printedWitnessInnerContact : ℝ := 388222830179239451 / 500000000000000000
private noncomputable def printedWitnessInnerSlope : ℝ := 7432967672039581 / 250000000000000000
private noncomputable def printedWitnessOuterIntercept : ℝ := 2016386162246401 / 40000000000000000
private noncomputable def printedWitnessOuterSlope : ℝ := -45566868116642837 / 1000000000000000000
private noncomputable def printedWitnessMirrorSlope : ℝ := 271239704844241 / 100000000000000000

set_option maxRecDepth 4000 in
/-- At the printed rational witness, the Stage 1 scalar checks give the reported
decimal bound on its value, and the operational converse bounds sum capacity by that value. -/
theorem bsscSumCapacity_le_printed_decimal_of_upper_checks
    (hLeft : ∀ t ∈ Set.Icc (0 : ℝ) printedWitnessInnerContact,
      printedWitnessGap t ≤ printedWitnessInnerSlope * t)
    (hTail : ConcaveOn ℝ (Set.Icc printedWitnessInnerContact 1) printedWitnessGap)
    (hSlope : ∀ t ∈ Set.Icc printedWitnessInnerContact 1,
      printedWitnessGap t ≤ printedWitnessGap printedWitnessInnerContact +
        printedWitnessInnerSlope * (t - printedWitnessInnerContact))
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, -((1 - certifiedBsscLam) / 2) * printedWitnessGap t +
      piecewiseMajorant printedWitnessGap printedWitnessInnerContact printedWitnessInnerSlope t ≤
        printedWitnessOuterIntercept + printedWitnessOuterSlope * t)
    (hRay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - certifiedBsscLam) / 2) *
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ (1 - t) - ((1 + certifiedBsscLam) / 2) *
      auxiliaryInfo certifiedBsscG₀ certifiedBsscG₁ t ≤ printedWitnessMirrorSlope * t)
    (hCenter : leftReceiverInfo (1 / 2) ≤ 454933488562315259961015489363323226673549742877 / 2 ^ 160) :
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ certifiedBsscAuxiliaryValue ∧
      certifiedBsscAuxiliaryValue ≤ (3692969459692060 : ℝ) / 10 ^ 16 := by
  obtain ⟨hConc, hMajor⟩ := piecewiseMajorant_concave_and_ge
    (show 0 < printedWitnessInnerContact by norm_num [printedWitnessInnerContact])
    (show printedWitnessInnerContact < 1 by norm_num [printedWitnessInnerContact]) hLeft hTail hSlope
  let c : ℝ := 454933488562315259961015489363323226673549742877 / 2 ^ 160
  let a := printedWitnessOuterIntercept
  let b := printedWitnessOuterSlope
  let s := printedWitnessMirrorSlope
  have hw : 0 ≤ 1 + certifiedBsscLam := by norm_num [certifiedBsscLam]
  refine ⟨bsscSumCapacity_le_certified_auxiliary_pair, ?_⟩
  calc certifiedBsscAuxiliaryValue ≤
      (1 + certifiedBsscLam) * leftReceiverInfo (1 / 2) + 2 * a + b + s :=
    certifiedBsscAuxiliaryValue_le_of_verified_scalar_upper _ a b s hConc hMajor hOuter hRay
    _ ≤ (1 + certifiedBsscLam) * c + 2 * a + b + s := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCenter hw) le_rfl) le_rfl) le_rfl
    _ ≤ (3692969459692060 : ℝ) / 10 ^ 16 := by
      norm_num [a, b, s, c, certifiedBsscLam, printedWitnessOuterIntercept,
        printedWitnessOuterSlope, printedWitnessMirrorSlope]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_uniform_le_of_majorants,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFJ_eq_funcFGKlam_zero_of_symmetric,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.certifiedBsscAuxiliaryValue_le_of_verified_scalar_upper,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_printed_decimal_of_upper_checks] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
