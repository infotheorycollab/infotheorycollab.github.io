import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualGrid
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveZeroFace

/-!
# Correctness of the executable rational rate estimator

The approximation builds on the analytical LP sandwich, duality and exact-zero repair.
Rather than choosing an approximating real, it bounds the error of the rational maximum
returned from the grid of exact LP optimum values.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory Finset BigOperators
open scoped Topology

section Penalties

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

private theorem uniformLeafCost_le (P : ProbDist (X × Y)) {q : ℕ} {turn : Bool}
    (π : AltTree X Y q turn) (loss : LeafType π → X → Y → ℝ) {B : ℝ}
    (hB : ∀ t x y, loss t x y ≤ B) :
    (Fintype.card X * Fintype.card Y : ℝ) *
        (∑ t, ∑ x, ∑ y, likelihoodTable P ProbDist.uniform ProbDist.uniform x y *
          (treeKernel π x y).pmf t * loss t x y) ≤ B := by
  have hK : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
  have hmass : (Fintype.card X * Fintype.card Y : ℝ) *
      totalMass P ProbDist.uniform ProbDist.uniform = 1 := by
    unfold totalMass likelihoodTable ProbDist.uniform
    rw [Finset.mul_sum]
    calc _ = ∑ x : X, ∑ y : Y, P.pmf (x, y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          field_simp
      _ = 1 := by rw [← Fintype.sum_prod_type]; exact P.sum_one
  have hsum : (∑ t, ∑ x, ∑ y, likelihoodTable P ProbDist.uniform ProbDist.uniform x y *
          (treeKernel π x y).pmf t * loss t x y) ≤ B * totalMass P ProbDist.uniform ProbDist.uniform := by
    calc _ ≤ ∑ t, ∑ x, ∑ y, B *
          (likelihoodTable P ProbDist.uniform ProbDist.uniform x y * (treeKernel π x y).pmf t) := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => ?_
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB t x y)
            (mul_nonneg (likelihoodTable_nonneg P _ _ _ _) ((treeKernel π x y).nonneg t))
      _ = B * totalMass P ProbDist.uniform ProbDist.uniform := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (treeKernel π x y).sum_one, mul_one]
  calc _ ≤ (Fintype.card X * Fintype.card Y : ℝ) * (B * totalMass P ProbDist.uniform ProbDist.uniform) :=
        mul_le_mul_of_nonneg_left hsum hK.le
    _ = B := by rw [mul_left_comm, hmass, mul_one]

private theorem penaltyValue_nonneg_at
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (q : ℕ) (turn : Bool) {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    ∀ p ∈ protocolCosts P d₁ d₂ q turn, 0 ≤ p.1 + lam.1 * p.2.1 + lam.2 * p.2.2 := by
  intro p hp
  have hn := protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ q turn p hp
  exact add_nonneg (add_nonneg hn.1 (mul_nonneg hlam.1 hn.2.1)) (mul_nonneg hlam.2 hn.2.2)

theorem effectivePhiAlt_nonneg
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (q : ℕ) (turn : Bool) {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    0 ≤ phiAlt P d₁ d₂ q turn lam := by
  unfold phiAlt penaltyValue
  refine le_csInf ⟨_, _, ⟨trivialAltTree q turn, rfl⟩, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact penaltyValue_nonneg_at P d₁ d₂ hd₁ hd₂ q turn hlam p hp

theorem effectivePhiAlt_le_cost
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {q : ℕ} {turn : Bool} {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {p : RateDistortionPoint} (hp : p ∈ protocolCosts P d₁ d₂ q turn) :
    phiAlt P d₁ d₂ q turn lam ≤ p.1 + lam.1 * p.2.1 + lam.2 * p.2.2 := by
  unfold phiAlt penaltyValue
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact penaltyValue_nonneg_at P d₁ d₂ hd₁ hd₂ q turn hlam r hr

theorem effectivePhiStar_nonneg
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    0 ≤ phiStar P d₁ d₂ lam :=
  le_ciInf fun q => effectivePhiAlt_nonneg P d₁ d₂ hd₁ hd₂ (q + 1) true hlam

theorem effectivePhiStar_le_reveal
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (hdiag₁ : ∀ x, d₁ x x = 0) (hdiag₂ : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    phiStar P d₁ d₂ lam ≤ cutSetConstant P := by
  have h := ciInf_le (f := fun q : ℕ => phiAlt P d₁ d₂ (q + 1) true lam)
    ⟨0, by rintro _ ⟨q, rfl⟩; exact effectivePhiAlt_nonneg P d₁ d₂ hd₁ hd₂ (q + 1) true hlam⟩ 1
  have hcost := effectivePhiAlt_le_cost P d₁ d₂ hd₁ hd₂ hlam
    (fullReveal_mem_protocolCosts P d₁ d₂ hdiag₁ hdiag₂ (q := 2) le_rfl true)
  exact h.trans (by simpa using hcost)

theorem effectivePhiStar_lipschitz
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    {lam g : ℝ × ℝ} (hlam : 0 ≤ lam) (hg : 0 ≤ g) :
    |phiStar P d₁ d₂ lam - phiStar P d₁ d₂ g| ≤
      Dmax * |lam.1 - g.1| + Dmax * |lam.2 - g.2| := by
  have hnon₁ x x' := (hd₁ x x').1
  have hnon₂ y y' := (hd₂ y y').1
  have oneWay (a b : ℝ × ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      phiStar P d₁ d₂ a ≤ phiStar P d₁ d₂ b + Dmax * |a.1 - b.1| + Dmax * |a.2 - b.2| := by
    let e := Dmax * |a.1 - b.1| + Dmax * |a.2 - b.2|
    have hstep (q : ℕ) : phiAlt P d₁ d₂ (q + 1) true a - e ≤
        phiAlt P d₁ d₂ (q + 1) true b := by
      unfold phiAlt penaltyValue
      refine le_csInf ⟨_, _, ⟨trivialAltTree (q + 1) true, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
      have h₁ : treeDist1 P d₁ π ≤ Dmax := by
        unfold treeDist1
        rw [treeDist1Unnorm_eq_leafSum]
        exact uniformLeafCost_le P π (fun t x y => d₁ x (treeDec1 π t y)) (fun _ _ _ => (hd₁ _ _).2)
      have h₂ : treeDist2 P d₂ π ≤ Dmax := by
        unfold treeDist2
        rw [treeDist2Unnorm_eq_leafSum]
        exact uniformLeafCost_le P π (fun t x y => d₂ y (treeDec2 π t x)) (fun _ _ _ => (hd₂ _ _).2)
      have hp : (treeRate P π, treeDist1 P d₁ π, treeDist2 P d₂ π) ∈
          protocolCosts P d₁ d₂ (q + 1) true := ⟨π, rfl⟩
      have hn := protocolCosts_nonneg P d₁ d₂ hnon₁ hnon₂ (q + 1) true _ hp
      have hle := effectivePhiAlt_le_cost P d₁ d₂ hnon₁ hnon₂ ha hp
      have hdiff (x z c : ℝ) (hc : 0 ≤ c) (hbnd : c ≤ Dmax) :
          (x - z) * c ≤ Dmax * |x - z| :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hc).trans (by
          rw [mul_comm Dmax]
          exact mul_le_mul_of_nonneg_left hbnd (abs_nonneg _))
      change phiAlt P d₁ d₂ (q + 1) true a - e ≤ treeRate P π + b.1 * treeDist1 P d₁ π + b.2 * treeDist2 P d₂ π
      dsimp only at hle hn
      dsimp only [e]
      linarith [hdiff a.1 b.1 _ hn.2.1 h₁, hdiff a.2 b.2 _ hn.2.2 h₂]
    have haBound : BddBelow (Set.range fun q : ℕ => phiAlt P d₁ d₂ (q + 1) true a) :=
      ⟨0, by rintro _ ⟨q, rfl⟩; exact effectivePhiAlt_nonneg P d₁ d₂ hnon₁ hnon₂ (q + 1) true ha⟩
    have hi : phiStar P d₁ d₂ a - e ≤ phiStar P d₁ d₂ b :=
      le_ciInf fun q => (sub_le_sub_right (ciInf_le haBound q) _).trans (hstep q)
    dsimp only [e] at hi
    linarith
  have hforward := oneWay lam g hlam hg
  have hbackward := oneWay g lam hg hlam
  rw [abs_sub_comm g.1 lam.1, abs_sub_comm g.2 lam.2] at hbackward
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem effectivePenalty_lipschitz
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax) {D : ℝ × ℝ} (hD : 0 ≤ D)
    {lam g : ℝ × ℝ} (hlam : 0 ≤ lam) (hg : 0 ≤ g) :
    |(phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) -
      (phiStar P d₁ d₂ g - (g.1 * D.1 + g.2 * D.2))| ≤
      (Dmax + D.1) * |lam.1 - g.1| + (Dmax + D.2) * |lam.2 - g.2| := by
  have h1 := effectivePhiStar_lipschitz P d₁ d₂ hd₁ hd₂ hlam hg
  have h2 := abs_add_le ((lam.1 - g.1) * D.1) ((lam.2 - g.2) * D.2)
  rw [abs_mul, abs_mul, abs_of_nonneg hD.1, abs_of_nonneg hD.2] at h2
  have heq : (phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) -
      (phiStar P d₁ d₂ g - (g.1 * D.1 + g.2 * D.2)) =
      (phiStar P d₁ d₂ lam - phiStar P d₁ d₂ g) -
        ((lam.1 - g.1) * D.1 + (lam.2 - g.2) * D.2) := by ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  linarith

end Penalties


/-- The grid of certified rational Bernstein optima approximates the unrestricted rate
at positive thresholds. The enclosure and LP construction are kept separate from this proof. -/
theorem rationalBernsteinEstimate_pos {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hd : 1 ≤ (k - 1) + (l - 1))
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax γ CP : ℚ} {D : ℚ × ℚ}
    (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ (Dmax : ℝ))
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ (Dmax : ℝ))
    (hdiag₁ : ∀ x, d₁ x x = 0) (hdiag₂ : ∀ y, d₂ y y = 0)
    (hmax : 0 ≤ Dmax) (hγ : 0 < γ) (hD1 : 0 < D.1) (hD2 : 0 < D.2)
    (hCP : |(CP : ℝ) - cutSetConstant P| ≤ (γ : ℝ) / 8)
    (optimum : ℚ × ℚ → ℚ)
    (hopt : ∀ g ∈ rationalDualGrid (rationalDualCutoff k l) D.1 Dmax γ ×ˢ
      rationalDualGrid (rationalDualCutoff k l) D.2 Dmax γ,
      let lam : ℝ × ℝ := ((g.1 : ℝ), (g.2 : ℝ))
      let ε : ℝ := (γ : ℝ) / (8 * ((k : ℝ) * (l : ℝ)))
      ∃ (p : BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax Dmax lam)
            (rationalDualCutoff k l : ℝ) ε) (Fbar : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ),
        ((optimum g : ℚ) : ℝ) = bernsteinLPVal p Fbar ∧
        ∀ z (hz : z ∈ simplexGrid k l p.N),
          let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
          let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
          terminalReward P d₁ d₂ lam a b ≤ Fbar z ∧
            Fbar z ≤ terminalReward P d₁ d₂ lam a b + ε / 16) :
    |(rationalDualEstimate ((k * l : ℕ) : ℚ) CP (rationalDualCutoff k l) Dmax γ D optimum : ℝ) -
        rSumStar P d₁ d₂ ((D.1 : ℝ), (D.2 : ℝ))| ≤ (3 / 8 : ℝ) * (γ : ℝ) := by
  let K : ℝ := (k : ℝ) * (l : ℝ)
  let M := rationalDualCutoff k l
  let Dreal : ℝ × ℝ := ((D.1 : ℝ), (D.2 : ℝ))
  let ψ (lam : ℝ × ℝ) := phiStar P d₁ d₂ lam - (lam.1 * Dreal.1 + lam.2 * Dreal.2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM : log2 K ≤ (M : ℝ) := by
    dsimp [M, K]
    rw [rationalDualCutoff_cast (by omega) (by omega)]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hC_le : cutSetConstant P ≤ (M : ℝ) := by
    have hx := InfoTheory.Bridge.condEntropy_le_log2_card P
    have hy := InfoTheory.Bridge.condEntropy_le_log2_card (P.map Prod.swap)
    have heq : log2 K = log2 (k : ℝ) + log2 (l : ℝ) := by
      unfold K log2
      rw [Real.log_mul (by positivity) (by positivity), add_div]
    apply le_trans _ hM
    simp only [Fintype.card_fin] at hx hy
    unfold cutSetConstant
    linarith
  have hd1r : 0 < Dreal.1 := Rat.cast_pos.mpr hD1
  have hd2r : 0 < Dreal.2 := Rat.cast_pos.mpr hD2
  have hD0 : 0 ≤ Dreal := ⟨hd1r.le, hd2r.le⟩
  have hphi (lam : ℝ × ℝ) (hlam : 0 ≤ lam) : phiStar P d₁ d₂ lam ≤ cutSetConstant P :=
    effectivePhiStar_le_reveal P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) hdiag₁ hdiag₂ hlam
  have hbdd : BddAbove (ψ '' Set.Ici 0) := by
    refine ⟨cutSetConstant P, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact (sub_le_self _ (add_nonneg (mul_nonneg hlam.1 hd1r.le)
      (mul_nonneg hlam.2 hd2r.le))).trans (hphi lam hlam)
  have h0 : 0 ≤ ψ (0, 0) := by
    simpa [ψ] using effectivePhiStar_nonneg P d₁ d₂
      (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1)
      (lam := (0, 0)) (by exact le_rfl)
  have hcut (lam : ℝ × ℝ) (hlam : 0 ≤ lam)
      (hout : ¬ (lam.1 ≤ (M : ℝ) / (D.1 : ℝ) ∧ lam.2 ≤ (M : ℝ) / (D.2 : ℝ))) :
      ψ lam ≤ 0 := by
    have hφ := (hphi lam hlam).trans hC_le
    rw [not_and_or, not_le, not_le] at hout
    have hx : 0 ≤ lam.1 * Dreal.1 := mul_nonneg hlam.1 hd1r.le
    have hy : 0 ≤ lam.2 * Dreal.2 := mul_nonneg hlam.2 hd2r.le
    unfold ψ
    rcases hout with hx' | hy'
    · have hlt : (M : ℝ) < lam.1 * Dreal.1 := (div_lt_iff₀ hd1r).mp hx'
      linarith
    · have hlt : (M : ℝ) < lam.2 * Dreal.2 := (div_lt_iff₀ hd2r).mp hy'
      linarith
  have hlip (lam g : ℝ × ℝ) (hlam : 0 ≤ lam) (hg : 0 ≤ g) :
      |ψ lam - ψ g| ≤ ((Dmax : ℝ) + (D.1 : ℝ)) * |lam.1 - g.1| +
        ((Dmax : ℝ) + (D.2 : ℝ)) * |lam.2 - g.2| :=
    effectivePenalty_lipschitz P d₁ d₂ hd₁ hd₂ hD0 hlam hg
  have happrox (g : ℚ × ℚ) (hg : g ∈ rationalDualGrid M D.1 Dmax γ ×ˢ rationalDualGrid M D.2 Dmax γ) :
      |((CP - ((k * l : ℕ) : ℚ) * optimum g - (g.1 * D.1 + g.2 * D.2) : ℚ) : ℝ) -
          ψ ((g.1 : ℝ), (g.2 : ℝ))| ≤ (γ : ℝ) / 4 := by
    let lam : ℝ × ℝ := ((g.1 : ℝ), (g.2 : ℝ))
    have hlam : 0 ≤ lam := ⟨rationalDualGrid_nonneg hM0 hD1 (Finset.mem_product.mp hg).1,
      rationalDualGrid_nonneg hM0 hD2 (Finset.mem_product.mp hg).2⟩
    obtain ⟨p, Fbar, hval, hcert⟩ := hopt g hg
    let legacy := Classical.choice khachiyanLPInput_nonempty
    have hLP := theorem4_explicit_bernstein_lp hk hl hd P d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ hlam
      hM p Fbar hcert legacy 0
    have hRep := (eq9_envelope_representation P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hlam).2
    simp only [Fintype.card_fin] at hRep
    let G0 := sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform
    have hdiff : |K * (bernsteinLPVal p Fbar - G0)| ≤ (γ : ℝ) / 8 := by
      rw [abs_of_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hLP.2.1))]
      have he : bernsteinLPVal p Fbar - G0 ≤ (γ : ℝ) / (8 * K) := by
        have := hLP.2.2.2.1
        dsimp [G0, K] at *
        linarith
      calc K * (bernsteinLPVal p Fbar - G0) ≤ K * ((γ : ℝ) / (8 * K)) :=
            mul_le_mul_of_nonneg_left he hK.le
        _ = (γ : ℝ) / 8 := by field_simp
    have hsub : ((CP - ((k * l : ℕ) : ℚ) * optimum g -
          (g.1 * D.1 + g.2 * D.2) : ℚ) : ℝ) - ψ lam =
        ((CP : ℝ) - cutSetConstant P) - K * (bernsteinLPVal p Fbar - G0) := by
      push_cast
      rw [hval]
      unfold ψ
      rw [hRep]
      dsimp only [K, lam, Dreal, G0]
      ring
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  have hdual := (proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
    (fun y y' => (hd₂ y y').1) hdiag₁ hdiag₂ hD0).2.1
  change rSumStar P d₁ d₂ Dreal = sSup (ψ '' Set.Ici 0) at hdual
  rw [hdual]
  exact rationalDualEstimate_error hM0 hD1 hD2 hmax hγ optimum ψ hbdd h0 hcut hlip happrox

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
