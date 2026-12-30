import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Cited External Literature Inputs and Explicit Conditional Hypotheses

Per §1.6 of the manuscript standards, external published/textbook theorems cited
in `main.tex` (Gallager 1965, Burnashev 2015, Samorodnitsky 2001, MRRW 1977,
Alsan 2015, DLMF §§19.5/19.12) and the manuscript's explicit Assumption 1
(`SalmonHypothesis` (H1)–(H2) from Salmon 2026) are packaged cleanly as explicit
hypothesis structures — never global `axiom` declarations.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Filter Topology

/-! ### Burnashev (2015) and Gallager (1965) Cited Inputs for Proposition 1 -/

/-- Burnashev's auxiliary function `L(ω)` from Burnashev (2015, eq. (21)). -/
def burnashevL (ω : ℝ) : ℝ :=
  let t := (1 - Real.sqrt (1 - 2 * ω)) / 2
  2 * h2 t - ω - (1 - ω) * h2 ((2 * t - ω) / (2 * (1 - ω)))

/-- Cited bounds from Gallager (1965) and Burnashev (2015, Thm. 1) for BSC(p). -/
structure GallagerBurnashevInput (p : ℝ) where
  hp0 : 0 < p
  hp1 : p < 1 / 2
  /-- Gilbert–Varshamov inverse distance `δ_GV(R) ∈ (0, 1/2)` with `1 - h₂(δ_GV(R)) = R`. -/
  dGV : ℝ → ℝ
  dGV_mem : ∀ R, 0 < R → R < 1 → 0 < dGV R ∧ dGV R < 1 / 2
  dGV_spec : ∀ R, 0 < R → R < 1 → 1 - h2 (dGV R) = R
  /-- LP inverse distance `ω_R = R_LP^{-1}(R) ∈ (0, 1/2)` with `ω_R ≥ δ_GV(R)`. -/
  omegaR : ℝ → ℝ
  omegaR_mem : ∀ R, 0 < R → R < 1 → 0 < omegaR R ∧ omegaR R < 1 / 2
  omegaR_ge_dGV : ∀ R, 0 < R → R < 1 → dGV R ≤ omegaR R
  /-- Burnashev threshold `R₂(p) = R_LP(q)`. -/
  R2 : ℝ
  omegaR_ge_q_iff : ∀ R, 0 < R → R ≤ RcritBSC p → (qParam (zBSC p) ≤ omegaR R ↔ R ≤ R2)
  /-- BSC reliability branches `E_-(p, R) ≤ E_+(p, R)`. -/
  E_minus_bsc : ℝ → ℝ
  E_plus_bsc : ℝ → ℝ
  E_le : ∀ R, 0 < R → R ≤ RcritBSC p → E_minus_bsc R ≤ E_plus_bsc R
  /-- Gallager (1965) lower bound: `max(E_r, E_ex) = G_z(max(q, δ_GV(R))) - R ≤ E_-(p, R)`. -/
  gallager_lower : ∀ R, 0 < R → R ≤ RcritBSC p →
    Gz (zBSC p) (max (qParam (zBSC p)) (dGV R)) - R ≤ E_minus_bsc R
  /-- Burnashev (2015, Thm. 1, eq. (20)): for `0 < R ≤ R₂(p)`, `E_+ ≤ b ω_R + 1 - L(ω_R) - R`. -/
  burnashev_upper_low : ∀ R, 0 < R → R ≤ R2 →
    E_plus_bsc R ≤ bParam (zBSC p) * omegaR R + 1 - burnashevL (omegaR R) - R
  /-- Burnashev (2015, Thm. 1, eq. (18)): for `R₂(p) ≤ R ≤ R_crit(p)`, `E_+ ≤ a_z - R`. -/
  burnashev_upper_high : ∀ R, R2 ≤ R → R ≤ RcritBSC p →
    E_plus_bsc R ≤ aParam (zBSC p) - R

/-! ### Samorodnitsky (2001) and MRRW (1977) Cited Inputs for Theorem 2 -/

/-- Cited primal spectrum construction of Samorodnitsky (2001, Lemma 3.1 & Thm. 1.1)
    and MRRW1 hard-distance LP upper bound (MRRW 1977). -/
structure SamorodnitskyMRRWInput (z : ℝ) where
  hz0 : 0 < z
  hz1 : z < 1
  /-- Samorodnitsky (2001, Lemma 3.1 & Thm. 1.1): for any `δ ∈ (0, 1/2)` and `R < r_S(δ)`,
      for all sufficiently large `n`, there exists a Delsarte-feasible spectrum `A` of mass `M_n(R)`
      whose energy is bounded above by the Samorodnitsky mixture, yielding `F_{D,-}(z, R) ≥ G_z(δ) - R`
      when `δ ≥ q`, and `F_{D,-}(z, R) ≥ b δ - R` in general. -/
  samorodnitsky_energy_lower : ∀ δ R, 0 < δ → δ < 1 / 2 → qParam z ≤ δ →
    0 < R → R < rSamorodnitsky δ → Gz z δ - R ≤ FD_minus z R
  samorodnitsky_hard_lower : ∀ δ R, 0 < δ → δ < 1 / 2 →
    0 < R → R < rSamorodnitsky δ → bParam z * δ - R ≤ FD_minus z R
  /-- MRRW1 (1977) upper bound on hard-distance Delsarte LP `D(n, ⌈δ n⌉)`. -/
  mrrw1_upper : ∀ δ, 0 < δ → δ < 1 / 2 →
    limsup (fun n : ℕ => (1 / (n : ℝ)) * log2 (D_LP n (Nat.ceil (δ * n)))) atTop ≤ MRRW1 δ
  /-- Samorodnitsky (2001): `r_S(δ) > 1 - h₂(δ)` on `(0, 1/2)`, i.e. `MRRW1(δ) > 1 - h₂(δ)`. -/
  mrrw1_gt_gv : ∀ δ, 0 < δ → δ < 1 / 2 → 1 - h2 δ < MRRW1 δ
  /-- Finite-to-asymptotic link from Delsarte deletion inequality (eq. (8)). -/
  deletion_asymptotic : ∀ δ R, 0 < δ → δ < 1 / 2 → 0 < R → R ≤ 1 → MRRW1 δ < R →
    FD_plus z R ≤ bParam z * δ + MRRW1 δ - R
  /-- `FD_minus ≤ FD_plus`. -/
  FD_le : ∀ R, 0 < R → R < 1 → FD_minus z R ≤ FD_plus z R

/-! ### Alsan (2015) Cited Input for Theorem 5 -/

/-- Alsan's extremality theorem (2015, Thm. 1, eq. (48)): among BISO channels with equal
    Bhattacharyya coefficient `z`, `BSC(p)` minimizes `t_W = E₀'(1, W)`. -/
structure AlsanExtremalityInput {Y : Type*} [Fintype Y] (W : BinaryDMC Y) where
  biso : W.IsBISO
  hz0 : 0 < W.zCoeff
  hz1 : W.zCoeff < 1
  tW_ge_tBSC : 1 - h2 ((1 - Real.sqrt ((1 - W.zCoeff) / (1 + W.zCoeff))) / 2) ≤ W.tW

/-! ### Explicit Assumption 1: Salmon's Binary Delsarte Potential Hypothesis (2026) -/

/-- Salmon's (2026) continuous strictly decreasing rate function `J : [0, 1/2] → [0, 1]`
    and its inverse `d_r = J^{-1}(r)`, with the concentration data in (H1)(i)–(ii).
    The obstacle minorant and the differential in (H1)(iii) are modeled separately. -/
structure SalmonHypothesisH1 where
  /-- Salmon's rate function `J : [0, 1/2] → [0, 1]`. -/
  J : ℝ → ℝ
  /-- Inverse `d_r = J^{-1}(r)`. -/
  dInv : ℝ → ℝ
  J_strictAnti : StrictAntiOn J (Set.Icc 0 (1 / 2))
  J_zero : J 0 = 1
  J_half : J (1 / 2) = 0
  J_continuous : ContinuousOn J (Set.Icc 0 (1 / 2))
  dInv_mem : ∀ r, 0 < r → r < 1 → 0 < dInv r ∧ dInv r < 1 / 2
  J_dInv : ∀ r, 0 < r → r < 1 → J (dInv r) = r
  dInv_J : ∀ d, 0 < d → d < 1 / 2 → dInv (J d) = d
  /-- Obstacle potential `V_{r ln 2}(λ)` and its real-axis restriction `W_r(σ) = V_{r ln 2}(σ)`. -/
  V : ℝ → ℂ → ℝ
  W : ℝ → ℝ → ℝ
  W_eq : ∀ r σ, 0 ≤ σ → W r σ = V r (σ : ℂ)
  /-- (H1)(i): Vertical supremum, value at 0, and right derivative at 0. -/
  V_le_W : ∀ r σ η, 0 < r → r < 1 → 0 ≤ σ → V r ⟨σ, η⟩ ≤ W r σ
  W_zero : ∀ r, 0 < r → r < 1 → W r 0 = 0
  W_hasDerivAt_zero : ∀ r, 0 < r → r < 1 →
    HasDerivWithinAt (W r) (1 - 2 * dInv r) (Set.Ici 0) 0
  /-- (H1)(ii): Potential-theoretic concentration for Krawtchouk-nonnegative polynomials `g`. -/
  poly_concentration : ∀ (n : ℕ) (_ : 0 < n) (r : ℝ) (_ : 0 < r) (_ : r < 1)
    (c : Fin (n + 1) → ℝ) (_ : c 0 = 1) (_ : ∀ j, 0 ≤ c j) (lam : ℂ),
    let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
    let L : ℝ := ∑ i, binomWeight n i.1 * |g i|
    0 < L → (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r →
    ‖(1 / (L : ℂ)) * ∑ i : Fin (n + 1),
      (binomWeight n i.1 * g i : ℂ) * Complex.exp (lam * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ ≤
      Real.exp ((n : ℝ) * V r lam)

/-- Continuity of the inverse on interior rates follows from the strictly
decreasing rate function and the inverse relation. -/
theorem SalmonHypothesisH1.dInv_continuous (H : SalmonHypothesisH1) :
    ContinuousOn H.dInv (Set.Ioo 0 1) := by
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x := H.dInv r
  have hx := H.dInv_mem r hr.1 hr.2
  obtain ⟨a, ha, hax⟩ := exists_between (max_lt hx.1 (sub_lt_self x hε))
  obtain ⟨b, hxb, hb⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hε))
  have haMem : a ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(lt_of_le_of_lt (le_max_left _ _) ha).le, (hax.trans hx.2).le⟩
  have hxMem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
  have hbMem : b ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(hx.1.trans hxb).le, (hb.trans_le (min_le_left _ _)).le⟩
  have hJr : H.J x = r := H.J_dInv r hr.1 hr.2
  have hRa : r < H.J a := by
    rw [← hJr]
    exact H.J_strictAnti haMem hxMem hax
  have hBr : H.J b < r := by
    rw [← hJr]
    exact H.J_strictAnti hxMem hbMem hxb
  refine ⟨min (r - H.J b) (H.J a - r), lt_min (sub_pos.mpr hBr) (sub_pos.mpr hRa), ?_⟩
  intro t ht htDist
  rw [Real.dist_eq] at htDist ⊢
  have htAbs := abs_lt.mp htDist
  have htLo : H.J b < t := by linarith only [htAbs.1, min_le_left (r - H.J b) (H.J a - r)]
  have htHi : t < H.J a := by linarith only [htAbs.2, min_le_right (r - H.J b) (H.J a - r)]
  have htD := H.dInv_mem t ht.1 ht.2
  have htMem : H.dInv t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨htD.1.le, htD.2.le⟩
  have hLower : a < H.dInv t := by
    by_contra! h
    have hAnti := H.J_strictAnti.antitoneOn htMem haMem h
    rw [H.J_dInv t ht.1 ht.2] at hAnti
    exact htHi.not_ge hAnti
  have hUpper : H.dInv t < b := by
    by_contra! h
    have hAnti := H.J_strictAnti.antitoneOn hbMem htMem h
    rw [H.J_dInv t ht.1 ht.2] at hAnti
    exact htLo.not_ge hAnti
  change |H.dInv t - x| < ε
  exact abs_lt.mpr ⟨by linarith only [hLower, lt_of_le_of_lt (le_max_right _ _) ha],
    by linarith only [hUpper, hb.trans_le (min_le_right _ _)]⟩

/-- Hypothesis (H2) from Salmon (2026, Thm. 1.1 and §5): tight hard-distance dual certificates
at all sufficiently large blocklengths. -/
structure SalmonHypothesisH2 (H1 : SalmonHypothesisH1) where
  dual_polys : ∀ d, 0 < d → d < 1 / 2 →
    ∃ (c : ℕ → (n : ℕ) → Fin (n + 1) → ℝ),
      (∀ᶠ n : ℕ in atTop, c n n 0 = 1 ∧ (∀ j, 0 ≤ c n n j) ∧
        (∀ i : Fin (n + 1), (n : ℝ) * d ≤ (i.1 : ℝ) →
          ∑ j, c n n j * krawtchoukNorm n j.1 i.1 ≤ 0)) ∧
      Tendsto (fun n : ℕ =>
        (1 / (n : ℝ)) * log2 (∑ j, c n n j * krawtchoukNorm n j.1 0))
        atTop (𝓝 (H1.J d))

/-- DLMF §§19.5, 19.12 standard asymptotic expansions of complete elliptic integrals
    `K(κ), E(κ), K'(κ)` as `m = κ² ↓ 0`, used in Appendix C / Theorem 8(3). -/
structure EllipticExpansionDLMF where
  K : ℝ → ℝ
  E : ℝ → ℝ
  K' : ℝ → ℝ
  K_exp : (fun κ : ℝ => (2 / Real.pi) * K κ - (1 + κ ^ 2 / 4 + 9 * κ ^ 4 / 64))
    =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 6)
  E_exp : (fun κ : ℝ => (2 / Real.pi) * E κ - (1 - κ ^ 2 / 4 - 3 * κ ^ 4 / 64))
    =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 6)
  K'_exp : (fun κ : ℝ =>
    let B0 := Real.log (4 / κ)
    K' κ - (B0 + (κ ^ 2 / 4) * (B0 - 1) + (9 * κ ^ 4 / 64) * (B0 - 7 / 6)))
    =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 6 * Real.log (4 / κ))

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
