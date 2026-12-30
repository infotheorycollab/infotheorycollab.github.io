import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChords

/-! # Exact finite-channel evaluation of the one-letter KKT kernel -/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private lemma oneBitPrior_mass (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (oneBitPrior t ht).pmf (fun _ => true) = t := by
  simp [oneBitPrior_pmf]

private lemma phi_k_oneBitPrior (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    phi_k 1 θ (oneBitPrior t ht) = phi_1 (θ (fun _ => false)) (1 - θ (fun _ => false)) t := by
  have hsum := hθ.2
  rw [oneBit_sum] at hsum
  have hθtrue : θ (fun _ => true) = 1 - θ (fun _ => false) := by linarith only [hsum]
  rw [phi_k_eq_negPLogP hθ, oneBit_sum, oneBit_sum]
  simp [phi_1, oneBitPrior_pmf, hθtrue]

private lemma phi_1_measurable_on_atom (t : ℝ) : Measurable (fun a => phi_1 a (1 - a) t) := by
  have hTerm : Measurable negPLogP := by
    unfold negPLogP log2
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (measurable_id.neg.mul (Real.measurable_log.div_const _))
  have hLeft : Measurable (fun a : ℝ => 1 - a) := measurable_const.sub measurable_id
  have hMix : Measurable (fun a : ℝ => (1 - t) * a + t * (1 - a)) :=
    (measurable_id.const_mul _).add (hLeft.const_mul _)
  exact (hTerm.comp hMix).sub ((hTerm.const_mul _).add ((hTerm.comp hLeft).const_mul _))

/-- Applying the scalar binary kernel formula to each likelihood column yields the
same mutual information as the finite alphabet used by the operational converse. -/
theorem binaryL_phi_1_eq_auxiliaryInfo (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryL (fun a => phi_1 a (1 - a) t) g₀ g₁ = auxiliaryInfo g₀ g₁ t := by
  let W := oneBitBinaryAux g₀ g₁ h₀ h₁
  let ν := dmcToBlackwellMeasure W
  let p := oneBitPrior t ht
  rw [← blackwell_binary_aux_integral g₀ g₁ h₀ h₁ _ (phi_1_measurable_on_atom t)]
  have hIntegral : (∫ θ, phi_1 (θ (fun _ => false)) (1 - θ (fun _ => false)) t ∂ν.measure) =
      blackwellMI ν p := by
    apply integral_congr_ae
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact (phi_k_oneBitPrior t ht hθ).symm
  rw [hIntegral, blackwellMI_dmcToBlackwellMeasure, ← auxiliaryInfo_eq_dmc, oneBitPrior_mass]

private lemma binaryL_add (f g : ℝ → ℝ) (g₀ g₁ : ℝ) :
    binaryL (fun a => f a + g a) g₀ g₁ = binaryL f g₀ g₁ + binaryL g g₀ g₁ := by
  unfold binaryL
  ring

private lemma binaryL_sub (f g : ℝ → ℝ) (g₀ g₁ : ℝ) :
    binaryL (fun a => f a - g a) g₀ g₁ = binaryL f g₀ g₁ - binaryL g g₀ g₁ := by
  unfold binaryL
  ring

private lemma binaryL_const_mul (c : ℝ) (f : ℝ → ℝ) (g₀ g₁ : ℝ) :
    binaryL (fun a => c * f a) g₀ g₁ = c * binaryL f g₀ g₁ := by
  unfold binaryL
  ring

noncomputable def ChordWitness.auxiliaryChordValue (cw : ChordWitness) (g : ℝ → ℝ) : ℝ :=
  -cw.wL * (1 - cw.lam) * g cw.xL + 2 * cw.wL * cw.uL1 * g cw.rL +
    cw.wR * (1 + cw.lam) * g cw.xR + cw.uB1 * (1 - cw.lam) * g (1 - cw.bR) -
    cw.uB1 * (1 + cw.lam) * g cw.bR

/-- The one-letter two-auxiliary KKT lower bound evaluated at a binary channel is
the exact five-point scalar expression used to certify its value. -/
theorem ChordWitness.binaryL_ell1_eq (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) :
    binaryL (fun a => cw.ell1 a (1 - a)) g₀ g₁ =
      cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) := by
  have hxL : cw.xL ∈ Set.Icc (0 : ℝ) 1 := ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hrL : cw.rL ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hrL_gt], by linarith [cw.hrL_lt, cw.hxR_lt]⟩
  have hxR : cw.xR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  have hbR : cw.bR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hbR_gt], cw.hbR_lt.le⟩
  have hbC : 1 - cw.bR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hbR_lt], by linarith [cw.hbR_gt]⟩
  unfold ChordWitness.ell1 ChordWitness.auxiliaryChordValue
  simp only [binaryL_add, binaryL_sub, binaryL_const_mul,
    binaryL_phi_1_eq_auxiliaryInfo g₀ g₁ _ h₀ h₁ hxL,
    binaryL_phi_1_eq_auxiliaryInfo g₀ g₁ _ h₀ h₁ hrL,
    binaryL_phi_1_eq_auxiliaryInfo g₀ g₁ _ h₀ h₁ hxR,
    binaryL_phi_1_eq_auxiliaryInfo g₀ g₁ _ h₀ h₁ hbC,
    binaryL_phi_1_eq_auxiliaryInfo g₀ g₁ _ h₀ h₁ hbR]

noncomputable def ChordWitness.edgeCurve (cw : ChordWitness) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((1 - cw.lam) / 2) * d t + piecewiseMajorant d cw.rL (d cw.rL / cw.rL) t

noncomputable def ChordWitness.mirrorCurve (cw : ChordWitness) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 - cw.lam) / 2) * g (1 - t) - ((1 + cw.lam) / 2) * g t

/-- The exact inner, outer, and middle contacts make the four-node objective
attain the same one-letter KKT expression used for its global lower bound. -/
theorem ChordWitness.funcFGKlam_uniform_eq_of_contacts (cw : ChordWitness)
    (IY IZ : ProbDist (BoolVec 1) → ℝ) (ν : BlackwellMeasure 1) (y g : ℝ → ℝ)
    (hZ : ∀ p, IZ p = IY (p.map (tauBoolVecEquiv 1).symm))
    (hY : ∀ p, IY p = y (p.pmf (fun _ => true)))
    (hG : ∀ p, blackwellMI ν p = g (p.pmf (fun _ => true)))
    (hK : ∀ p, blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p = g (1 - p.pmf (fun _ => true)))
    (hg₀ : g 0 = 0) (hg₁ : g 1 = 0) (hy₀ : y 0 = 0)
    (hd : BddAbove (Set.range (fun p : ProbDist (BoolVec 1) => g (p.pmf (fun _ => true)) - y (p.pmf (fun _ => true)))))
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (piecewiseMajorant (fun t => g t - y t) cw.rL ((g cw.rL - y cw.rL) / cw.rL)))
    (hInner : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g t - y t ≤ piecewiseMajorant (fun t => g t - y t) cw.rL ((g cw.rL - y cw.rL) / cw.rL) t)
    (a b : ℝ)
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, cw.edgeCurve (fun t => g t - y t) t ≤ a + b * t)
    (hL : cw.edgeCurve (fun t => g t - y t) cw.xL = a + b * cw.xL)
    (hR : cw.edgeCurve (fun t => g t - y t) cw.xR = a + b * cw.xR)
    (hMiddle : ∀ t ∈ Set.Icc (0 : ℝ) 1, cw.mirrorCurve g t ≤ (cw.mirrorCurve g cw.bR / cw.bR) * t) :
    funcFGKlam IY IZ cw.lam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform =
      cw.C0 y + cw.auxiliaryChordValue g := by
  let x : BoolVec 1 := fun _ => true
  let u : ProbDist (BoolVec 1) := ProbDist.uniform
  let d := fun t => g t - y t
  let D := fun p : ProbDist (BoolVec 1) => d (p.pmf x)
  let E := fun p : ProbDist (BoolVec 1) => cw.mirrorCurve g (p.pmf x)
  have hu : u.pmf x = 1 / 2 := by norm_num [u, ProbDist.uniform, Fintype.card_fun]
  have hD : (fun q => blackwellMI ν q - IY q) = D := funext fun q => by rw [hG, hY]
  have hEdge : (fun q => ((1 - cw.lam) / 2) * (IY q - blackwellMI ν q) + concaveEnv D q) =
      (fun q => -((1 - cw.lam) / 2) * D q + concaveEnv D q) := by
    funext q
    rw [hY, hG]
    dsimp only [D, d, x]
    ring
  have hMiddleEq : (fun q => ((1 - cw.lam) / 2) * blackwellMI (ν.reindex (tauBoolVecEquiv 1)) q -
      ((1 + cw.lam) / 2) * blackwellMI ν q) = E := funext fun q => by rw [hK, hG]; rfl
  have hr : cw.rL ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [cw.hrL_gt], by linarith [cw.hrL_lt, cw.hxR_lt]⟩
  have hxL : cw.xL ∈ Set.Icc (0 : ℝ) 1 := ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hxR : cw.xR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  have hw : cw.wR ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨cw.wR_pos.le, sub_le_self _ cw.wL_pos.le⟩
  have hMean : (1 - cw.wR) * cw.xL + cw.wR * cw.xR = 1 / 2 := by
    rw [show 1 - cw.wR = cw.wL by unfold ChordWitness.wR; ring]
    exact cw.w_mean
  have hEdgeValue := oneBit_nested_envelope_eq_of_contacts d (-((1 - cw.lam) / 2)) hr
    (by simp [d, hg₀, hy₀]) hd hInnerConc hInner hxL hxR hw hMean hOuter hL hR
  have hB₀ : cw.mirrorCurve g 0 = 0 := by simp [ChordWitness.mirrorCurve, hg₀, hg₁]
  have hbR : cw.bR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [cw.hbR_gt], cw.hbR_lt.le⟩
  have hMidMean : (1 - cw.uB1) * 0 + cw.uB1 * cw.bR = 1 / 2 := by
    have hbne : cw.bR ≠ 0 := by linarith [cw.hbR_gt]
    simp only [mul_zero, zero_add, ChordWitness.uB1]
    field_simp [hbne]
  let s := cw.mirrorCurve g cw.bR / cw.bR
  have hBdd : BddAbove (Set.range E) := by
    refine ⟨|s|, ?_⟩
    rintro _ ⟨p, rfl⟩
    calc E p ≤ s * p.pmf x := hMiddle _ ⟨p.nonneg x, Bridge.pmf_le_one p x⟩
      _ ≤ |s| * p.pmf x := mul_le_mul_of_nonneg_right (le_abs_self _) (p.nonneg x)
      _ ≤ |s| := by simpa using mul_le_mul_of_nonneg_left (Bridge.pmf_le_one p x) (abs_nonneg s)
  have hMid := oneBit_envelope_eq_of_affine_contacts (cw.mirrorCurve g) hBdd s 0
    (fun t ht => by simpa using hMiddle t ht) ⟨le_rfl, zero_le_one⟩ hbR
    ⟨cw.uB1_mem.1.le, cw.uB1_mem.2.le⟩ hMidMean
    (by simp [hB₀]) (by simp [s, div_mul_cancel₀ _ (by linarith [cw.hbR_gt] : cw.bR ≠ 0)])
  rw [funcFGKlam_uniform_mirror_legs IY IZ cw.lam ν hZ, hD, hEdge, hMiddleEq, hY]
  change (1 + cw.lam) * y (u.pmf x) + 2 * concaveEnv (fun q =>
    -((1 - cw.lam) / 2) * D q + concaveEnv D q) u + 2 * concaveEnv E u = _
  rw [hu, hEdgeValue, hMid, hB₀]
  have hLeft : cw.xL ≤ cw.rL := by linarith [cw.hxL_lt, cw.hrL_gt]
  have hrne : cw.rL ≠ 0 := hr.1.ne'
  simp only [piecewiseMajorant, ite_eq_left hLeft, ite_eq_right (not_le.mpr cw.hrL_lt),
    div_mul_cancel₀ _ hrne, sub_self, add_zero, mul_zero, zero_add]
  unfold ChordWitness.C0 ChordWitness.auxiliaryChordValue ChordWitness.mirrorCurve
  have hW : 1 - cw.wR = cw.wL := by unfold ChordWitness.wR; ring
  rw [hW]
  dsimp only [ChordWitness.uL1, d]
  ring

private theorem ChordWitness.ell1_measurable_on_atom (cw : ChordWitness) :
    Measurable (fun t => cw.ell1 t (1 - t)) := by
  unfold ChordWitness.ell1
  exact ((((phi_1_measurable_on_atom cw.xL).const_mul _).add
    ((phi_1_measurable_on_atom cw.rL).const_mul _)).add
    ((phi_1_measurable_on_atom cw.xR).const_mul _)).add
    ((phi_1_measurable_on_atom (1 - cw.bR)).const_mul _) |>.sub
    ((phi_1_measurable_on_atom cw.bR).const_mul _)

private theorem ChordWitness.ellK_one_bit_eq (cw : ChordWitness)
    {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    cw.ell_k 1 θ = cw.ell1 (θ (fun _ => false)) (1 - θ (fun _ => false)) ∧
    cw.ell_kJ 1 θ = cw.ell1J (θ (fun _ => false)) (1 - θ (fun _ => false)) := by
  let atom : Fin 1 → Bool → ℝ := fun _ b => θ (fun _ => b)
  have hSum : θ (fun _ => false) + θ (fun _ => true) = 1 := by
    simpa only [oneBit_sum] using hθ.2
  have ht : θ (fun _ => true) = 1 - θ (fun _ => false) := by linarith only [hSum]
  have hProd : prodAtom atom = θ := by
    funext x
    simp only [prodAtom, Fin.prod_univ_one, atom]
    congr 1
    funext i
    fin_cases i
    rfl
  have hG := cw.ell_k_prodAtom atom (fun _ b => hθ.1 (fun _ => b)) (fun _ => hSum)
  have hJ := cw.ell_kJ_prodAtom atom (fun _ b => hθ.1 (fun _ => b)) (fun _ => hSum)
  rw [hProd] at hG hJ
  exact ⟨by simpa [Fintype.sum_unique, atom, ht] using hG,
    by simpa [Fintype.sum_unique, atom, ht] using hJ⟩

/-- The printed five-point chord lower bound holds for any actual binary auxiliary
and its mirror, including the published row probabilities used in the correction. -/
theorem ChordWitness.bssc_FGK_chord_lower_at_binary (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ h₀ h₁)
    cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) ≤
      funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo cw.lam ν
        (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform := by
  intro W ν
  have h := (bssc_kLetter_chord_minorants (k := 1) (by omega) cw ν).1
  have hKernel : cw.ell_k 1 =ᵐ[ν.measure] fun θ => cw.ell1 (θ (fun _ => false)) (1 - θ (fun _ => false)) := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact (cw.ellK_one_bit_eq hθ).1
  rw [integral_congr_ae hKernel, blackwell_binary_aux_integral g₀ g₁ h₀ h₁ _ cw.ell1_measurable_on_atom,
    cw.binaryL_ell1_eq g₀ g₁ h₀ h₁] at h
  simpa only [Nat.cast_one, inv_one, one_mul] using h

private theorem oneBit_affine_multiplier_eq (lam₀ lam₁ : ℝ)
    {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    (∑ x, kLetterMultiplier 1 lam₀ lam₁ x * θ x) =
      lam₀ * θ (fun _ => false) + lam₁ * (1 - θ (fun _ => false)) := by
  have hSum : θ (fun _ => false) + θ (fun _ => true) = 1 := by
    simpa only [oneBit_sum] using hθ.2
  have ht : θ (fun _ => true) = 1 - θ (fun _ => false) := by linarith only [hSum]
  rw [oneBit_sum, ht]
  simp [kLetterMultiplier]

/-- The Stage 2 scalar affine minorants bound both one-letter objectives on their
full Blackwell domains, including pairs without mirror symmetry. -/
theorem ChordWitness.bssc_oneBit_lower_of_scalar_affine_minorants (cw : ChordWitness) (lam₀ lam₁ : ℝ) :
    let W := bcPower binarySkewSymmetricBC 1
    let IY := (marginalFst W).mutualInfo
    let IZ := (marginalSnd W).mutualInfo
    let c := cw.C0 (f_a (1 / 2)) + lam₀ + lam₁
    let aff := fun t => lam₀ * t + lam₁ * (1 - t)
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, aff t ≤ cw.ell1 t (1 - t)) →
      ∀ ν ρ, c ≤ funcFGKlam IY IZ cw.lam ν ρ ProbDist.uniform) ∧
    (cw.lam = 0 → (∀ t ∈ Set.Icc (0 : ℝ) 1, aff t ≤ cw.ell1J t (1 - t)) →
      ∀ ν, c ≤ funcFJ IY IZ ν ProbDist.uniform) := by
  intro W IY IZ c aff
  have hCoord {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) : θ (fun _ => false) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hθ.1 _, ?_⟩
    have hSum : θ (fun _ => false) + θ (fun _ => true) = 1 := by simpa only [oneBit_sum] using hθ.2
    linarith only [hSum, hθ.1 (fun _ => true)]
  have hBoth := bssc_kLetter_pointwise_lower (k := 1) (by omega) cw lam₀ lam₁ 0
  refine ⟨?_, ?_⟩
  · intro hDom ν ρ
    have h := hBoth.1 (fun θ hθ => by
      dsimp only
      rw [sub_zero, oneBit_affine_multiplier_eq lam₀ lam₁ hθ, (cw.ellK_one_bit_eq hθ).1]
      exact hDom _ (hCoord hθ)) ν ρ
    simpa only [Nat.cast_one, inv_one, one_mul, mul_zero, sub_zero] using h
  · intro hLam hDom ν
    have h := hBoth.2 hLam (fun θ hθ => by
      dsimp only
      rw [sub_zero, oneBit_affine_multiplier_eq lam₀ lam₁ hθ, (cw.ellK_one_bit_eq hθ).2]
      exact hDom _ (hCoord hθ)) ν
    simpa only [Nat.cast_one, inv_one, one_mul, mul_zero, sub_zero] using h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binaryL_phi_1_eq_auxiliaryInfo,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.binaryL_ell1_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.funcFGKlam_uniform_eq_of_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FGK_chord_lower_at_binary,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_oneBit_lower_of_scalar_affine_minorants] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
