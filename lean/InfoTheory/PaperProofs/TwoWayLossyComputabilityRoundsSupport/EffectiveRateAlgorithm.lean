import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPParameters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSolve
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBudgets
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # Rational estimator built from the encoded LP solver -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

namespace RationalTwoWayInput

def penaltyCutoff (I : RationalTwoWayInput) : ℚ := rationalDualCutoff I.k I.l

def envelopeTolerance (I : RationalTwoWayInput) : ℚ :=
  I.tolerance / (8 * ((I.k * I.l : ℕ) : ℚ))

/-- A rational upper bound on the real Lipschitz modulus coefficient. -/
def penaltySlope (I : RationalTwoWayInput) (lam : ℚ × ℚ) : ℚ :=
  I.penaltyCutoff + lam.1 * I.Dmax + lam.2 * I.Dmax

def meshesAt (I : RationalTwoWayInput) (lam : ℚ × ℚ) : RationalBernsteinMeshes :=
  rationalBernsteinMeshes I.k I.l (I.penaltySlope lam) I.penaltyCutoff I.envelopeTolerance

theorem meshesAt_degree (I : RationalTwoWayInput) (lam : ℚ × ℚ) : 2 ≤ (I.meshesAt lam).n := by
  unfold meshesAt rationalBernsteinMeshes
  exact le_max_left _ _

/-- The concrete program put on the cited binary LP machine's input tape. -/
def programAt (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (lam : ℚ × ℚ) : EncodedRationalLP :=
  let m := I.meshesAt lam
  effectiveBernsteinProgram I.k I.l m.n m.N m.J (I.meshesAt_degree lam)
    I.penaltyCutoff I.envelopeTolerance (fun z =>
      terminalRewardUpperFor I.envelopeTolerance (rationalAffineLikelihood I.p z) I.d₁ I.d₂ lam)

/-- Rational output for every valid input, using the stated exact binary LP solver. -/
def solve (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver) : ℚ :=
  if hk : 0 < I.k then
    if hl : 0 < I.l then
      if I.k = 1 ∧ I.l = 1 then 0
      else
        letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
        letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
        rationalDualEstimate (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
          I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget (fun lam => solver.solve (I.programAt lam))
    else 0
  else 0

private theorem oneLetterRate_eq_zero {k l : ℕ} (hk : k = 1) (hl : l = 1)
    [Nonempty (Fin k)] [Nonempty (Fin l)] (P : ProbDist (Fin k × Fin l))
    (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    (hn₁ : ∀ x x', 0 ≤ d₁ x x') (hn₂ : ∀ y y', 0 ≤ d₂ y y')
    (hz₁ : ∀ x, d₁ x x = 0) (hz₂ : ∀ y, d₂ y y = 0) {D : ℝ × ℝ} (hD : 0 ≤ D) :
    rSumStar P d₁ d₂ D = 0 := by
  have hx := InfoTheory.Bridge.condEntropy_le_log2_card P
  have hy := InfoTheory.Bridge.condEntropy_le_log2_card (P.map Prod.swap)
  have hlog : log2 (1 : ℝ) = 0 := by unfold log2; simp
  simp only [Fintype.card_fin, hk, hl, Nat.cast_one, hlog] at hx hy
  have hC : cutSetConstant P ≤ 0 := by unfold cutSetConstant; linarith
  rw [(proposition1_exact_convex_duality P d₁ d₂ hn₁ hn₂ hz₁ hz₂ hD).2.1]
  have h₁ (lam : ℝ × ℝ) (h : 0 ≤ lam) :
      phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2) ≤ 0 :=
    (sub_le_self _ (add_nonneg (mul_nonneg h.1 hD.1) (mul_nonneg h.2 hD.2))).trans
      ((effectivePhiStar_le_reveal P d₁ d₂ hn₁ hn₂ hz₁ hz₂ h).trans hC)
  have hbdd : BddAbove ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam -
      (lam.1 * D.1 + lam.2 * D.2)) '' Set.Ici 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact h₁ lam hlam
  have hm : phiStar P d₁ d₂ (0, 0) ∈ ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam -
      (lam.1 * D.1 + lam.2 * D.2)) '' Set.Ici 0) := by
    exact ⟨(0, 0), Set.mem_Ici.mpr (by exact le_rfl), by simp⟩
  exact le_antisymm (csSup_le ⟨_, hm⟩ (by rintro _ ⟨lam, hlam, rfl⟩; exact h₁ lam hlam))
    ((effectivePhiStar_nonneg P d₁ d₂ hn₁ hn₂ (lam := (0, 0)) le_rfl).trans (le_csSup hbdd hm))

set_option maxHeartbeats 700000 in
/-- Every program submitted by the estimator is feasible and bounded. Its exact
rational optimum has the envelope certificate used in the accuracy proof. -/
theorem programAt_correct (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1)
    (g : ℚ × ℚ) (hg : g ∈ rationalDualGrid I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ×ˢ
      rationalDualGrid I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance) :
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    let lam : ℝ × ℝ := ((g.1 : ℝ), (g.2 : ℝ))
    let M := I.penaltyCutoff
    let ε := I.envelopeTolerance
    (∃ x, (I.programAt g).feasible x) ∧ (I.programAt g).objectiveBoundedBelow ∧
      ∃ p : BernsteinLPParams I.k I.l (A0Const (Fin I.k) (Fin I.l) (I.Dmax : ℝ) (I.Dmax : ℝ) lam)
          (M : ℝ) (ε : ℝ), ∃ F,
        (solver.solve (I.programAt g) : ℝ) = bernsteinLPVal p F ∧
        ∀ z (hz : z ∈ simplexGrid I.k I.l p.N),
          let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
          let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
          terminalReward P d₁ d₂ lam a b ≤ F z ∧
            F z ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16 := by
  let P := probDistOfRationals I.p hP0 hP1
  let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
  let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
  have hnd₁ (x x') : 0 ≤ d₁ x x' := Rat.cast_nonneg.mpr (hd₁ x x')
  have hnd₂ (y y') : 0 ≤ d₂ y y' := Rat.cast_nonneg.mpr (hd₂ y y')
  have hzd₁ (x) : d₁ x x = 0 := by simp [d₁, hz₁ x]
  have hzd₂ (y) : d₂ y y = 0 := by simp [d₂, hz₂ y]
  have hγr : (0 : ℝ) < (I.tolerance : ℝ) := Rat.cast_pos.mpr hγ
  have hγr1 : (I.tolerance : ℝ) ≤ 1 := by exact_mod_cast hγ1
  let M := I.penaltyCutoff
  let ε := I.envelopeTolerance
  let K : ℝ := (I.k : ℝ) * (I.l : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast Nat.mul_pos hk hl
  have hε_eq : (ε : ℝ) = (I.tolerance : ℝ) / (8 * K) := by
    simp [ε, envelopeTolerance, K]
  have hεr : 0 < (ε : ℝ) := by rw [hε_eq]; positivity
  have hεr1 : (ε : ℝ) ≤ 1 := by rw [hε_eq, div_le_one (by positivity)]; linarith
  have hε : 0 < ε := Rat.cast_pos.mp hεr
  have hnM : (1 : ℝ) ≤ (M : ℝ) := by
    dsimp [M, penaltyCutoff, rationalDualCutoff]
    rw [Rat.cast_max, Rat.cast_one]
    exact le_max_left _ _
  have hM : log2 K ≤ (M : ℝ) := by
    dsimp [M, penaltyCutoff, K]
    rw [rationalDualCutoff_cast hk hl]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hDP := I.interiorBudget_pos hk hl hD hγ
  let lam : ℝ × ℝ := ((g.1 : ℝ), (g.2 : ℝ))
  have hMr : 0 ≤ M := Rat.cast_nonneg.mp (zero_le_one.trans hnM)
  have hlam : 0 ≤ lam := ⟨rationalDualGrid_nonneg hMr hDP.1 (Finset.mem_product.mp hg).1,
    rationalDualGrid_nonneg hMr hDP.2 (Finset.mem_product.mp hg).2⟩
  let A0 := A0Const (Fin I.k) (Fin I.l) (I.Dmax : ℝ) (I.Dmax : ℝ) lam
  have hA0 : 0 ≤ A0 := by
    have hlog : 0 ≤ log2 K := by
      unfold log2
      exact div_nonneg (Real.log_nonneg hK1) (Real.log_nonneg (by norm_num))
    dsimp [A0, A0Const]
    simp only [Fintype.card_fin]
    exact add_nonneg (add_nonneg hlog (mul_nonneg hlam.1 (Rat.cast_nonneg.mpr I.Dmax_nonneg)))
      (mul_nonneg hlam.2 (Rat.cast_nonneg.mpr I.Dmax_nonneg))
  have hA0le : A0 ≤ (I.penaltySlope g : ℝ) := by
    dsimp [A0, A0Const]
    simp only [Fintype.card_fin, penaltySlope, Rat.cast_add, Rat.cast_mul]
    exact add_le_add (add_le_add hM le_rfl) le_rfl
  let p0 := mkBernsteinLPParams hk hl hdim hεr hεr1 (by linarith : 0 < (M : ℝ)) (hA0.trans hA0le)
  let p := p0.weakenSlope hA0 hA0le
  have hmesh := rationalBernsteinMeshes_eq hk hl hdim (hA0.trans hA0le) (by linarith : 0 < (M : ℝ))
    hεr hεr1
  let reward (z : Fin ((I.k - 1) + (I.l - 1)) → ℚ) :=
    terminalRewardUpperFor ε (rationalAffineLikelihood I.p z) I.d₁ I.d₂ g
  have hcert (m : BernsteinSimplexNumerators I.k I.l p.N) :
      let z := fun i => (bernsteinSimplexPoint m i : ℝ)
      let hz := simplexGrid_subset (bernsteinSimplexPoint_mem p.hN1 m)
      let a := probDistOfAffine hk (splitA z) hz.1
      let b := probDistOfAffine hl (splitB z) hz.2
      terminalReward P d₁ d₂ lam a b ≤ (reward (bernsteinSimplexPoint m) : ℝ) ∧
      (reward (bernsteinSimplexPoint m) : ℝ) ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16 := by
    exact terminalRewardUpperFor_spec hε
      (rationalAffineLikelihood_cast hk hl P I.p (fun _ => rfl) (bernsteinSimplexPoint m)
        (simplexGrid_subset (bernsteinSimplexPoint_mem p.hN1 m))) I.d₁ I.d₂ g
  obtain ⟨hfeas, hbounded, F, hval, hF⟩ := effectiveBernsteinProgram_correct hk hl hdim P d₁ d₂
    (fun x x' => ⟨hnd₁ x x', Rat.cast_le.mpr (I.distortion₁_le x x')⟩)
    (fun y y' => ⟨hnd₂ y y', Rat.cast_le.mpr (I.distortion₂_le y y')⟩)
    hzd₁ hzd₂ hlam hM p reward hcert solver
  have hn : (I.meshesAt g).n = p.n := hmesh.2.1
  have hN : (I.meshesAt g).N = p.N := hmesh.2.2.1
  have hJ : (I.meshesAt g).J = p.J := hmesh.2.2.2
  have hprogram : I.programAt g = effectiveBernsteinProgram I.k I.l p.n p.N p.J p.hn2 M ε reward :=
    effectiveBernsteinProgram_congr hn (I.meshesAt_degree g) p.hn2 hN hJ M ε reward
  rw [hprogram]
  exact ⟨hfeas, hbounded, p, F, hval, hF⟩

set_option maxHeartbeats 700000 in
/-- The exact function `solve` returns a rational estimate within the input tolerance.
This theorem assumes only the cited exact binary LP solver. -/
theorem solve_error (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    |(I.solve solver : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
  let P := probDistOfRationals I.p hP0 hP1
  let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
  let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
  have hnd₁ (x x') : 0 ≤ d₁ x x' := Rat.cast_nonneg.mpr (hd₁ x x')
  have hnd₂ (y y') : 0 ≤ d₂ y y' := Rat.cast_nonneg.mpr (hd₂ y y')
  have hzd₁ (x) : d₁ x x = 0 := by simp [d₁, hz₁ x]
  have hzd₂ (y) : d₂ y y = 0 := by simp [d₂, hz₂ y]
  have hγr : (0 : ℝ) < (I.tolerance : ℝ) := Rat.cast_pos.mpr hγ
  have hγr1 : (I.tolerance : ℝ) ≤ 1 := by exact_mod_cast hγ1
  have hDr : (0 : ℝ × ℝ) ≤ ((I.D.1 : ℝ), (I.D.2 : ℝ)) :=
    ⟨Rat.cast_nonneg.mpr hD.1, Rat.cast_nonneg.mpr hD.2⟩
  change |(I.solve solver : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ _
  by_cases hsingle : I.k = 1 ∧ I.l = 1
  · simp [solve, hk, hl, hsingle,
      oneLetterRate_eq_zero hsingle.1 hsingle.2 P d₁ d₂ hnd₁ hnd₂ hzd₁ hzd₂ hDr, hγr.le]
  have hdim : 1 ≤ (I.k - 1) + (I.l - 1) := by omega
  let M := I.penaltyCutoff
  let ε := I.envelopeTolerance
  let K : ℝ := (I.k : ℝ) * (I.l : ℝ)
  have hε_eq : (ε : ℝ) = (I.tolerance : ℝ) / (8 * K) := by
    simp [ε, envelopeTolerance, K]
  let D := I.interiorBudget
  have hDP := I.interiorBudget_pos hk hl hD hγ
  have hgrid := rationalBernsteinEstimate_pos hk hl hdim P d₁ d₂
    (fun x x' => ⟨hnd₁ x x', Rat.cast_le.mpr (I.distortion₁_le x x')⟩)
    (fun y y' => ⟨hnd₂ y y', Rat.cast_le.mpr (I.distortion₂_le y y')⟩)
    hzd₁ hzd₂ I.Dmax_nonneg hγ hDP.1 hDP.2 (cutSetApproximation_error hγ (fun _ => rfl))
    (fun g => solver.solve (I.programAt g)) (by
      intro g hg
      rw [← hε_eq]
      exact (I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 g hg).2.2)
  have hsmall := I.interiorBudget_value_error hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  dsimp only at hsmall
  change |(rationalDualEstimate (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
      M I.Dmax I.tolerance D (fun g => solver.solve (I.programAt g)) : ℝ) -
      rSumStar P d₁ d₂ ((D.1 : ℝ), (D.2 : ℝ))| ≤ (3 : ℝ) / 8 * (I.tolerance : ℝ) at hgrid
  have hs : I.solve solver = rationalDualEstimate (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
      M I.Dmax I.tolerance D (fun g => solver.solve (I.programAt g)) := by
    simp [solve, hk, hl, hsingle, M, D]
  rw [hs]
  have e := abs_add_le (rationalDualEstimate (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
      M I.Dmax I.tolerance D (fun g => solver.solve (I.programAt g)) -
      rSumStar P d₁ d₂ ((D.1 : ℝ), (D.2 : ℝ)))
    (rSumStar P d₁ d₂ ((D.1 : ℝ), (D.2 : ℝ)) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ)))
  rw [sub_add_sub_cancel] at e
  exact e.trans ((add_le_add hgrid hsmall).trans (by linarith only [hγr]))

end RationalTwoWayInput

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
