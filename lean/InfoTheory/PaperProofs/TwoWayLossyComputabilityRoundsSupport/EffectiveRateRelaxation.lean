import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateApproximation

/-!
# Rate error from explicitly relaxing hard-zero coordinates

This applies the verified three-round repair to an arbitrary specified positive threshold.
The estimate is on the unrestricted rate itself.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped Topology

/-- Replace exactly the zero entries of the distortion budget. -/
def rationalRelaxDistortion (D : ℚ × ℚ) (t : ℚ) : ℚ × ℚ :=
  (if D.1 = 0 then t else D.1, if D.2 = 0 then t else D.2)

/-- Number of hard-zero distortion coordinates. -/
def rationalHardZeroCount (D : ℚ × ℚ) : ℕ :=
  (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)

theorem rationalRelaxDistortion_pos {D : ℚ × ℚ} {t : ℚ}
    (hD : 0 ≤ D) (ht : 0 < t) :
    0 < (rationalRelaxDistortion D t).1 ∧ 0 < (rationalRelaxDistortion D t).2 := by
  constructor
  · change 0 < (if D.1 = 0 then t else D.1)
    split_ifs with h
    · exact ht
    · exact lt_of_le_of_ne hD.1 (Ne.symm h)
  · change 0 < (if D.2 = 0 then t else D.2)
    split_ifs with h
    · exact ht
    · exact lt_of_le_of_ne hD.2 (Ne.symm h)

section Relaxation

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

private theorem phiStar_le_tree_cost
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {q : ℕ} {lam : ℝ × ℝ} (hlam : 0 ≤ lam) (π : AltTree X Y (q + 1) true) :
    phiStar P d₁ d₂ lam ≤ treeRate P π + lam.1 * treeDist1 P d₁ π + lam.2 * treeDist2 P d₂ π := by
  have h := ciInf_le (f := fun n => phiAlt P d₁ d₂ (n + 1) true lam)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact effectivePhiAlt_nonneg P d₁ d₂ hd₁ hd₂ (n + 1) true hlam⟩ q
  exact h.trans (effectivePhiAlt_le_cost P d₁ d₂ hd₁ hd₂ hlam ⟨π, rfl⟩)

set_option maxHeartbeats 500000 in
/-- Relaxing only the zero coordinates changes the rate by at most their repair cost. -/
theorem unrestrictedRate_zeroFace_relaxation
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (hdiag₁ : ∀ x, d₁ x x = 0) (hdiag₂ : ∀ y, d₂ y y = 0)
    {D : ℚ × ℚ} (hD : 0 ≤ D) {t : ℚ} (ht : 0 < t)
    {pmin dminPos : ℝ} (hpmin : 0 < pmin) (hdmin : 0 < dminPos)
    (hPmin : ∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y))
    (hd₁min : ∀ x x', D.1 = 0 → 0 < d₁ x x' → dminPos ≤ d₁ x x')
    (hd₂min : ∀ y y', D.2 = 0 → 0 < d₂ y y' → dminPos ≤ d₂ y y') :
    let D0 : ℝ × ℝ := ((D.1 : ℝ), (D.2 : ℝ))
    let E := rationalRelaxDistortion D t
    let Dt : ℝ × ℝ := ((E.1 : ℝ), (E.2 : ℝ))
    let K : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
    0 ≤ rSumStar P d₁ d₂ D0 - rSumStar P d₁ d₂ Dt ∧
    rSumStar P d₁ d₂ D0 - rSumStar P d₁ d₂ Dt ≤
      psiRepair K pmin dminPos ((rationalHardZeroCount D : ℝ) * (t : ℝ)) := by
  dsimp only
  let D0 : ℝ × ℝ := ((D.1 : ℝ), (D.2 : ℝ))
  let E := rationalRelaxDistortion D t
  let Dt : ℝ × ℝ := ((E.1 : ℝ), (E.2 : ℝ))
  let K : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  let cardJ : ℝ := rationalHardZeroCount D
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hDr : 0 ≤ D0 := ⟨Rat.cast_nonneg.mpr hD.1, Rat.cast_nonneg.mpr hD.2⟩
  obtain ⟨hEr1, hEr2⟩ := rationalRelaxDistortion_pos hD ht
  have hEpos1 : 0 < Dt.1 := Rat.cast_pos.mpr hEr1
  have hEpos2 : 0 < Dt.2 := Rat.cast_pos.mpr hEr2
  have hEr : 0 ≤ Dt := ⟨hEpos1.le, hEpos2.le⟩
  have hDle : D0 ≤ Dt := by
    constructor
    · by_cases h : D.1 = 0
      · simp [D0, Dt, E, rationalRelaxDistortion, h, ht.le]
      · simp [D0, Dt, E, rationalRelaxDistortion, h]
    · by_cases h : D.2 = 0
      · simp [D0, Dt, E, rationalRelaxDistortion, h, ht.le]
      · simp [D0, Dt, E, rationalRelaxDistortion, h]
  let penalty (B lam : ℝ × ℝ) := phiStar P d₁ d₂ lam - (lam.1 * B.1 + lam.2 * B.2)
  have hdual (B : ℝ × ℝ) (hB : 0 ≤ B) : rSumStar P d₁ d₂ B = sSup (penalty B '' Set.Ici 0) :=
    (proposition1_exact_convex_duality P d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ hB).2.1
  have hbdd (B : ℝ × ℝ) (hB : 0 ≤ B) : BddAbove (penalty B '' Set.Ici 0) := by
    refine ⟨cutSetConstant P, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact (sub_le_self _ (add_nonneg (mul_nonneg hlam.1 hB.1)
      (mul_nonneg hlam.2 hB.2))).trans
      (effectivePhiStar_le_reveal P d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ hlam)
  change 0 ≤ rSumStar P d₁ d₂ D0 - rSumStar P d₁ d₂ Dt ∧
    rSumStar P d₁ d₂ D0 - rSumStar P d₁ d₂ Dt ≤ psiRepair K pmin dminPos (cardJ * (t : ℝ))
  constructor
  · rw [sub_nonneg, hdual Dt hEr, hdual D0 hDr]
    refine csSup_le ⟨_, (0, 0), Set.mem_Ici.mpr (by exact le_rfl), rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have h₁ := mul_le_mul_of_nonneg_left hDle.1 hlam.1
    have h₂ := mul_le_mul_of_nonneg_left hDle.2 hlam.2
    calc penalty Dt lam ≤ penalty D0 lam := by dsimp [penalty]; linarith
      _ ≤ sSup (penalty D0 '' Set.Ici 0) := le_csSup (hbdd D0 hDr) ⟨lam, hlam, rfl⟩
  · rw [sub_le_iff_le_add, hdual D0 hDr]
    refine csSup_le ⟨_, (0, 0), Set.mem_Ici.mpr (by exact le_rfl), rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have happrox (ν : ℝ) (hν : 0 < ν) : penalty D0 lam ≤
        rSumStar P d₁ d₂ Dt + (1 + (lam.1 + lam.2) / 2) * ν +
          psiRepair K pmin dminPos (cardJ * ((t : ℝ) + ν)) := by
      let S := { R : ℝ | (R, Dt) ∈ unrestrictedRegion P d₁ d₂ }
      have hS : S.Nonempty := ⟨cutSetConstant P, subset_closure ⟨(cutSetConstant P, 0, 0),
        Set.mem_iUnion.mpr ⟨1, fullReveal_mem_protocolCosts P d₁ d₂ hdiag₁ hdiag₂ le_rfl true⟩,
        le_rfl, hEr.1, hEr.2⟩⟩
      obtain ⟨R₀, hR₀, hR⟩ := Real.lt_sInf_add_pos hS (half_pos hν)
      change (R₀, Dt) ∈ closure ↑(upperClosure (⋃ q : ℕ, protocolCosts P d₁ d₂ (q + 1) true)) at hR₀
      rw [Metric.mem_closure_iff] at hR₀
      obtain ⟨r, ⟨p, hp, hr, hx, hy⟩, hdist⟩ := hR₀ (ν / 2) (half_pos hν)
      obtain ⟨q, π, rfl⟩ := Set.mem_iUnion.mp hp
      have ha : |R₀ - r.1| < ν / 2 := by
        have h : dist R₀ r.1 ≤ dist (R₀, Dt) r := by rw [Prod.dist_eq]; exact le_max_left _ _
        rw [← Real.dist_eq]
        exact h.trans_lt hdist
      have hb : |Dt.1 - r.2.1| < ν / 2 := by
        have h : dist Dt.1 r.2.1 ≤ dist Dt r.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
        have h' : dist Dt r.2 ≤ dist (R₀, Dt) r := by rw [Prod.dist_eq]; exact le_max_right _ _
        rw [← Real.dist_eq]
        exact h.trans_lt (h'.trans_lt hdist)
      have hc : |Dt.2 - r.2.2| < ν / 2 := by
        have h : dist Dt.2 r.2.2 ≤ dist Dt r.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
        have h' : dist Dt r.2 ≤ dist (R₀, Dt) r := by rw [Prod.dist_eq]; exact le_max_right _ _
        rw [← Real.dist_eq]
        exact h.trans_lt (h'.trans_lt hdist)
      let hardX : Bool := decide (D.1 = 0)
      let hardY : Bool := decide (D.2 = 0)
      obtain ⟨π', hzero₁, hzero₂, hle₁, hle₂, hrate⟩ :=
        proposition2_three_round_exact_zero_repair P d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ hardX hardY hpmin hdmin hPmin
          (fun x x' hx' hpos => hd₁min x x' (by simpa [hardX] using hx') hpos)
          (fun y y' hy' hpos => hd₂min y y' (by simpa [hardY] using hy') hpos) π
      have hτ₁ : (if hardX then treeDist1 P d₁ π else 0) ≤
          (if D.1 = 0 then 1 else 0) * ((t : ℝ) + ν) := by
        by_cases h : D.1 = 0
        · simp [hardX, h]
          have ht0 : Dt.1 = (t : ℝ) := by simp [Dt, E, rationalRelaxDistortion, h]
          linarith [(abs_lt.mp hb).1]
        · simp [hardX, h]
      have hτ₂ : (if hardY then treeDist2 P d₂ π else 0) ≤
          (if D.2 = 0 then 1 else 0) * ((t : ℝ) + ν) := by
        by_cases h : D.2 = 0
        · simp [hardY, h]
          have ht0 : Dt.2 = (t : ℝ) := by simp [Dt, E, rationalRelaxDistortion, h]
          linarith [(abs_lt.mp hc).1]
        · simp [hardY, h]
      have hJ : cardJ = (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0) := by
        dsimp [cardJ, rationalHardZeroCount]
        split_ifs <;> norm_num
      have hτ : (if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0) ≤
          cardJ * ((t : ℝ) + ν) := by rw [hJ, add_mul]; exact add_le_add hτ₁ hτ₂
      have hΨ := psiRepair_mono hK1 hpmin hdmin hτ
      have hnew₁ : treeDist1 P d₁ π' ≤ D0.1 + ν / 2 := by
        by_cases h : D.1 = 0
        · rw [hzero₁ (by simp [hardX, h])]
          simpa [D0, h] using (div_nonneg hν.le (by norm_num) : 0 ≤ ν / 2)
        · have hEq : Dt.1 = D0.1 := by simp [Dt, D0, E, rationalRelaxDistortion, h]
          linarith [hle₁, (abs_lt.mp hb).1]
      have hnew₂ : treeDist2 P d₂ π' ≤ D0.2 + ν / 2 := by
        by_cases h : D.2 = 0
        · rw [hzero₂ (by simp [hardY, h])]
          simpa [D0, h] using (div_nonneg hν.le (by norm_num) : 0 ≤ ν / 2)
        · have hEq : Dt.2 = D0.2 := by simp [Dt, D0, E, rationalRelaxDistortion, h]
          linarith [hle₂, (abs_lt.mp hc).1]
      have hrate0 : treeRate P π ≤ rSumStar P d₁ d₂ Dt + ν := by
        change R₀ < rSumStar P d₁ d₂ Dt + ν / 2 at hR
        linarith [(abs_lt.mp ha).1]
      have hφ := phiStar_le_tree_cost P d₁ d₂ hd₁ hd₂ (q := q + 3) hlam π'
      have hmul₁ := mul_le_mul_of_nonneg_left hnew₁ hlam.1
      have hmul₂ := mul_le_mul_of_nonneg_left hnew₂ hlam.2
      change treeRate P π' - treeRate P π ≤ psiRepair K pmin dminPos _ at hrate
      dsimp only [penalty]
      linarith
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      exact h.congr fun n => by simp [Function.comp_apply, Nat.cast_add]
    have h1 := h0.const_mul (1 + (lam.1 + lam.2) / 2)
    rw [mul_zero] at h1
    have h2 := (h0.const_add (t : ℝ)).const_mul cardJ
    rw [add_zero] at h2
    have h3 := ((continuous_psiRepair (pmin := pmin) (dminPos := dminPos) hK.le).continuousAt).tendsto.comp h2
    have hconst : Filter.Tendsto (fun _ : ℕ => rSumStar P d₁ d₂ Dt) Filter.atTop
        (𝓝 (rSumStar P d₁ d₂ Dt)) := tendsto_const_nhds
    have htend := (hconst.add h1).add h3
    have hlimit := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun n => happrox ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity))
    linarith

end Relaxation

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
