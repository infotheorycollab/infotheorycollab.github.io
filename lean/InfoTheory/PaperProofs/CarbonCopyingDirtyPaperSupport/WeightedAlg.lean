import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Profile
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.StateParams

/-!
# Algebra of the weighted genie (Lemma 4 of the paper, `lem:weighted-alg`)

Covariance realization of the weighted genie, the optimal noise correlation `ρ*`, the closed
form `B(κ, q)` of equation (B-closed), and the geometric-mean choice `κ* = √(Q₂/Q₁)`.
-/

open Real Set

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- `σ_G² = κ²Q₁ + 2κβ√(Q₁Q₂) + Q₂`. -/
noncomputable def sigG (Q1 Q2 β κ : ℝ) : ℝ := κ ^ 2 * Q1 + 2 * κ * (β * Real.sqrt (Q1 * Q2)) + Q2

/-- Regression coefficient `a = (κQ₁ + c₁₂)/σ_G²`. -/
noncomputable def aCoef (Q1 Q2 β κ : ℝ) : ℝ := (κ * Q1 + β * Real.sqrt (Q1 * Q2)) / sigG Q1 Q2 β κ

/-- `q_max(κ) = Q₁Q₂(1-β²)/σ_G²`, equation (qmax), `β ∈ (-1, 1)`. -/
noncomputable def qmax (Q1 Q2 β κ : ℝ) : ℝ := Q1 * Q2 * (1 - β ^ 2) / sigG Q1 Q2 β κ

/-- `D(ρ) = [(1+κ)²q + 2N(1-ρ)] N(1+ρ)/2`. -/
noncomputable def Dfun (N κ q ρ : ℝ) : ℝ := ((1 + κ) ^ 2 * q + 2 * N * (1 - ρ)) * (N * (1 + ρ) / 2)

/-- Right-hand side of the weighted-genie bound (weighted-rho), bits. -/
noncomputable def weightedRHS (P N κ q ρ : ℝ) : ℝ :=
  1 / 4 * logb 2 ((1 + κ) ^ 2 * (P + N + κ * q) ^ 2 / (4 * κ * Dfun N κ q ρ))

/-- The closed form `B(κ, q)` of equation (B-closed), bits. -/
noncomputable def Bfun (P N κ q : ℝ) : ℝ :=
  if (1 + κ) ^ 2 * q < 4 * N then
    1 / 2 * logb 2 ((1 + κ) / (2 * Real.sqrt κ) * (P + N + κ * q) / (N + (1 + κ) ^ 2 / 4 * q))
  else 1 / 2 * logb 2 ((P + N + κ * q) / (2 * Real.sqrt (κ * q * N)))

/-- Optimal noise correlation `ρ* = min(1, (1+κ)²q/(4N))`. -/
noncomputable def rhoStar (N κ q : ℝ) : ℝ := min 1 ((1 + κ) ^ 2 * q / (4 * N))

section part1

lemma sigG_sq {s t β κ : ℝ} (hs : 0 < s) (ht : 0 < t) :
    sigG (s ^ 2) (t ^ 2) β κ = κ ^ 2 * s ^ 2 + 2 * κ * β * (s * t) + t ^ 2 := by
  unfold sigG
  rw [show s ^ 2 * t ^ 2 = (s * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

lemma sigG_sq_pos {s t β κ : ℝ} (hs : 0 < s) (ht : 0 < t) (hκ : 0 < κ) (hb : -1 < β) :
    0 < κ ^ 2 * s ^ 2 + 2 * κ * β * (s * t) + t ^ 2 := by
  have h1 : 0 < κ * s * t * (1 + β) := by
    have : 0 < 1 + β := by linarith
    positivity
  nlinarith [sq_nonneg (κ * s - t)]

/-- Lemma 4(1): `σ_G² > 0`, `q_max(κ) > 0` and the three covariance identities. -/
theorem weighted_cov_identities {Q1 Q2 β κ : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb1 : -1 < β)
    (hb2 : β < 1) (hκ : 0 < κ) :
    0 < sigG Q1 Q2 β κ ∧ 0 < qmax Q1 Q2 β κ ∧
    aCoef Q1 Q2 β κ ^ 2 * sigG Q1 Q2 β κ + qmax Q1 Q2 β κ = Q1 ∧
    aCoef Q1 Q2 β κ * (1 - κ * aCoef Q1 Q2 β κ) * sigG Q1 Q2 β κ - κ * qmax Q1 Q2 β κ
      = β * Real.sqrt (Q1 * Q2) ∧
    (1 - κ * aCoef Q1 Q2 β κ) ^ 2 * sigG Q1 Q2 β κ + κ ^ 2 * qmax Q1 Q2 β κ = Q2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = Q1 := ⟨Real.sqrt Q1, Real.sqrt_pos.2 h1,
    Real.sq_sqrt h1.le⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ t ^ 2 = Q2 := ⟨Real.sqrt Q2, Real.sqrt_pos.2 h2,
    Real.sq_sqrt h2.le⟩
  have hw : Real.sqrt (s ^ 2 * t ^ 2) = s * t := by
    rw [show s ^ 2 * t ^ 2 = (s * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hσ := sigG_sq_pos (β := β) (κ := κ) hs ht hκ hb1
  have hσe := sigG_sq (β := β) (κ := κ) hs ht
  have hβ : 0 < 1 - β ^ 2 := by nlinarith
  unfold qmax aCoef
  rw [hσe, hw]
  set σ := κ ^ 2 * s ^ 2 + 2 * κ * β * (s * t) + t ^ 2 with hσdef
  have hσ0 : σ ≠ 0 := hσ.ne'
  refine ⟨hσ, by positivity, ?_, ?_, ?_⟩
  · field_simp; rw [hσdef]; ring
  · field_simp; rw [hσdef]; ring
  · field_simp; rw [hσdef]; ring

end part1

section part2
variable {P N κ q : ℝ}

lemma Dfun_le_rhoStar (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q) {ρ : ℝ} (hρ : ρ ≤ 1) :
    Dfun N κ q ρ ≤ Dfun N κ q (rhoStar N κ q) := by
  unfold Dfun rhoStar
  set s := (1 + κ) ^ 2 * q with hsdef
  have hs : 0 < s := by positivity
  rcases lt_or_ge s (4 * N) with hlt | hge
  · have hm : min 1 (s / (4 * N)) = s / (4 * N) :=
      min_eq_right ((div_le_one (by positivity)).2 hlt.le)
    rw [hm]
    have key : (s + 2 * N * (1 - s / (4 * N))) * (N * (1 + s / (4 * N)) / 2)
        - (s + 2 * N * (1 - ρ)) * (N * (1 + ρ) / 2) = N ^ 2 * (ρ - s / (4 * N)) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (ρ - s / (4 * N)), key]
  · have hm : min 1 (s / (4 * N)) = 1 := min_eq_left ((one_le_div (by positivity)).2 hge)
    rw [hm]
    have key : (s + 2 * N * (1 - 1)) * (N * (1 + 1) / 2)
        - (s + 2 * N * (1 - ρ)) * (N * (1 + ρ) / 2) = N / 2 * ((1 - ρ) * (s - 2 * N * (1 + ρ))) := by
      ring
    have : 0 ≤ (1 - ρ) * (s - 2 * N * (1 + ρ)) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith

lemma Dfun_pos (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q) {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ ≤ 1) :
    0 < Dfun N κ q ρ := by
  unfold Dfun
  have : 0 ≤ 1 - ρ := by linarith
  have : 0 < 1 + ρ := by linarith
  positivity

lemma rhoStar_mem (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q) :
    0 < rhoStar N κ q ∧ rhoStar N κ q ≤ 1 :=
  ⟨lt_min one_pos (by positivity), min_le_left _ _⟩

/-- Lemma 4(2), minimization: the right-hand side of (weighted-rho) is smallest at `ρ*`. -/
theorem weightedRHS_min (hP : 0 < P) (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q) {ρ : ℝ}
    (hρ1 : -1 < ρ) (hρ2 : ρ ≤ 1) :
    weightedRHS P N κ q (rhoStar N κ q) ≤ weightedRHS P N κ q ρ := by
  obtain ⟨hr1, hr2⟩ := rhoStar_mem hN hκ hq
  have hD := Dfun_pos hN hκ hq hρ1 hρ2
  have hDs := Dfun_pos hN hκ hq (by linarith) hr2
  have hle := Dfun_le_rhoStar hN hκ hq hρ2
  unfold weightedRHS
  have hnum : 0 < (1 + κ) ^ 2 * (P + N + κ * q) ^ 2 := by positivity
  have : (1 + κ) ^ 2 * (P + N + κ * q) ^ 2 / (4 * κ * Dfun N κ q (rhoStar N κ q))
      ≤ (1 + κ) ^ 2 * (P + N + κ * q) ^ 2 / (4 * κ * Dfun N κ q ρ) := by
    apply div_le_div_of_nonneg_left hnum.le (by positivity)
    nlinarith
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
  linarith

/-- Lemma 4(2), value: at `ρ*` the right-hand side of (weighted-rho) equals `B(κ, q)`. -/
theorem weightedRHS_rhoStar (hP : 0 < P) (hN : 0 < N) (hκ : 0 < κ) (hq : 0 < q) :
    weightedRHS P N κ q (rhoStar N κ q) = Bfun P N κ q := by
  unfold weightedRHS Bfun Dfun rhoStar
  have hw : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hwpos : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  set s := (1 + κ) ^ 2 * q with hsdef
  have hs : 0 < s := by positivity
  rcases lt_or_ge s (4 * N) with hlt | hge
  · rw [if_pos hlt, min_eq_right ((div_le_one (by positivity)).2 hlt.le)]
    set Y := (1 + κ) / (2 * Real.sqrt κ) * (P + N + κ * q) / (N + (1 + κ) ^ 2 / 4 * q) with hY
    have hYpos : 0 < Y := by positivity
    have hden : 0 < N + (1 + κ) ^ 2 / 4 * q := by positivity
    have hD0 : (s + 2 * N * (1 - s / (4 * N))) * (N * (1 + s / (4 * N)) / 2)
        = (N + (1 + κ) ^ 2 / 4 * q) ^ 2 := by
      rw [hsdef]; field_simp; ring
    have hYsq : (1 + κ) ^ 2 * (P + N + κ * q) ^ 2 /
        (4 * κ * ((s + 2 * N * (1 - s / (4 * N))) * (N * (1 + s / (4 * N)) / 2))) = Y ^ 2 := by
      rw [hD0, hY, div_pow, mul_pow, div_pow, mul_pow (2 : ℝ), hw]
      field_simp
      try ring
    rw [hYsq, logb_pow]
    push_cast
    ring
  · rw [if_neg (not_lt.2 hge), min_eq_left ((one_le_div (by positivity)).2 hge)]
    set Y := (P + N + κ * q) / (2 * Real.sqrt (κ * q * N)) with hY
    have hw2 : Real.sqrt (κ * q * N) ^ 2 = κ * q * N := Real.sq_sqrt (by positivity)
    have hYpos : 0 < Y := by positivity
    have hYsq : (1 + κ) ^ 2 * (P + N + κ * q) ^ 2 /
        (4 * κ * ((s + 2 * N * (1 - 1)) * (N * (1 + 1) / 2))) = Y ^ 2 := by
      rw [hY, div_pow, mul_pow, hw2, hsdef]
      field_simp
      ring
    rw [hYsq, logb_pow]
    push_cast
    ring

end part2

section part34

/-- `κ* = √(Q₂/Q₁)`. -/
noncomputable def kappaStar (Q1 Q2 : ℝ) : ℝ := Real.sqrt (Q2 / Q1)

/-- Lemma 4(3): `κ* q_max(κ*) = g_β` for `β ∈ (-1, 1)`, and `q_max(κ*) = Q₁(1-β)/2`. -/
theorem kappaStar_qmax {Q1 Q2 β : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) (hb1 : -1 < β) (hb2 : β < 1) :
    qmax Q1 Q2 β (kappaStar Q1 Q2) = Q1 * (1 - β) / 2 ∧
    kappaStar Q1 Q2 * qmax Q1 Q2 β (kappaStar Q1 Q2) = gBeta Q1 Q2 β := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = Q1 := ⟨Real.sqrt Q1, Real.sqrt_pos.2 h1,
    Real.sq_sqrt h1.le⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ t ^ 2 = Q2 := ⟨Real.sqrt Q2, Real.sqrt_pos.2 h2,
    Real.sq_sqrt h2.le⟩
  have hk : kappaStar (s ^ 2) (t ^ 2) = t / s := by
    unfold kappaStar
    rw [show t ^ 2 / s ^ 2 = (t / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hw : Real.sqrt (s ^ 2 * t ^ 2) = s * t := by
    rw [show s ^ 2 * t ^ 2 = (s * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h1b : 0 < 1 + β := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  have hσk : sigG (s ^ 2) (t ^ 2) β (t / s) = 2 * t ^ 2 * (1 + β) := by
    rw [sigG_sq hs ht]; field_simp; ring
  unfold qmax gBeta
  rw [hk, hσk, hw]
  have hq : s ^ 2 * t ^ 2 * (1 - β ^ 2) / (2 * t ^ 2 * (1 + β)) = s ^ 2 * (1 - β) / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  rw [hq]
  constructor
  · rfl
  · field_simp
    try ring

/-- Lemma 4(3), the boundary case `β = -1`: `κ* Q₁ = g_{-1}`. -/
theorem kappaStar_qmax_neg_one {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) :
    kappaStar Q1 Q2 * Q1 = gBeta Q1 Q2 (-1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = Q1 := ⟨Real.sqrt Q1, Real.sqrt_pos.2 h1,
    Real.sq_sqrt h1.le⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ t ^ 2 = Q2 := ⟨Real.sqrt Q2, Real.sqrt_pos.2 h2,
    Real.sq_sqrt h2.le⟩
  have hk : kappaStar (s ^ 2) (t ^ 2) = t / s := by
    unfold kappaStar
    rw [show t ^ 2 / s ^ 2 = (t / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hw : Real.sqrt (s ^ 2 * t ^ 2) = s * t := by
    rw [show s ^ 2 * t ^ 2 = (s * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  unfold gBeta
  rw [hk, hw]
  field_simp
  ring

lemma kappaStar_pos {Q1 Q2 : ℝ} (h1 : 0 < Q1) (h2 : 0 < Q2) : 0 < kappaStar Q1 Q2 :=
  Real.sqrt_pos.2 (div_pos h2 h1)

/-- Lemma 4(4): the geometric-mean choice `κ = κ*`, `q = min(g_β, T)/κ*` is admissible,
lies in the second branch of `B`, and gives `B(κ*, q) = F(g_β)`. -/
theorem geometric_choice {P N Q1 Q2 β : ℝ} (hP : 0 < P) (hN : 0 < N) (h1 : 0 < Q1)
    (h2 : 0 < Q2) (hb1 : -1 ≤ β) (hb2 : β < 1) (hg : N ≤ gBeta Q1 Q2 β) :
    0 < min (gBeta Q1 Q2 β) (P + N) / kappaStar Q1 Q2 ∧
    min (gBeta Q1 Q2 β) (P + N) / kappaStar Q1 Q2 ≤ Q1 * (1 - β) / 2 ∧
    4 * N ≤ (1 + kappaStar Q1 Q2) ^ 2 * (min (gBeta Q1 Q2 β) (P + N) / kappaStar Q1 Q2) ∧
    Bfun P N (kappaStar Q1 Q2) (min (gBeta Q1 Q2 β) (P + N) / kappaStar Q1 Q2)
      = F2 P N (gBeta Q1 Q2 β) := by
  have hk := kappaStar_pos h1 h2
  set κ := kappaStar Q1 Q2 with hκ
  set g := gBeta Q1 Q2 β with hgdef
  set q' := min g (P + N) with hq'
  have hq'N : N ≤ q' := le_min hg (by linarith)
  have hq'pos : 0 < q' := lt_of_lt_of_le hN hq'N
  have hkq : κ * (q' / κ) = q' := by field_simp
  -- `κ* · Q₁(1-β)/2 = g_β`
  have hkg : κ * (Q1 * (1 - β) / 2) = g := by
    rcases eq_or_lt_of_le hb1 with hbe | hbl
    · subst hbe
      have := kappaStar_qmax_neg_one h1 h2
      rw [← hκ] at this
      rw [hgdef, ← this]; ring
    · have := (kappaStar_qmax h1 h2 hbl hb2)
      rw [← hκ, this.1] at this
      exact this.2
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hk]
    have : q' ≤ g := min_le_left _ _
    nlinarith
  · have h4 : 4 * κ ≤ (1 + κ) ^ 2 := by nlinarith [sq_nonneg (1 - κ)]
    have : (1 + κ) ^ 2 * (q' / κ) ≥ 4 * κ * (q' / κ) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    rw [show 4 * κ * (q' / κ) = 4 * q' by field_simp] at this
    linarith
  · have h4 : 4 * κ ≤ (1 + κ) ^ 2 := by nlinarith [sq_nonneg (1 - κ)]
    have hbr : ¬ (1 + κ) ^ 2 * (q' / κ) < 4 * N := by
      have : (1 + κ) ^ 2 * (q' / κ) ≥ 4 * κ * (q' / κ) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      rw [show 4 * κ * (q' / κ) = 4 * q' by field_simp] at this
      linarith
    unfold Bfun
    rw [if_neg hbr, hkq]
    unfold F2
    rcases le_or_gt g N with hgN | hgN
    · have hgeq : g = N := le_antisymm hgN hg
      have : q' = N := by rw [hq', hgeq]; exact min_eq_left (by linarith)
      rw [if_pos hgN, this, hgeq, Real.sqrt_mul_self hN.le]
      ring_nf
    · rw [if_neg (not_le.2 hgN)]
      rcases lt_or_ge g (P + N) with hgT | hgT
      · rw [if_pos hgT]
        have : q' = g := min_eq_left hgT.le
        rw [this, mul_comm g N]
      · rw [if_neg (not_lt.2 hgT)]
        have : q' = P + N := min_eq_right hgT
        rw [this]
        have hT : 0 < P + N := by positivity
        have hsq : Real.sqrt ((P + N) * N) = Real.sqrt (P + N) * Real.sqrt N :=
          Real.sqrt_mul hT.le N
        have hT2 := Real.sq_sqrt hT.le
        have hN2 := Real.sq_sqrt hN.le
        have hsT := Real.sqrt_pos.2 hT
        have hsN := Real.sqrt_pos.2 hN
        have e : (P + N + (P + N)) / (2 * Real.sqrt ((P + N) * N)) =
            Real.sqrt (P + N) / Real.sqrt N := by
          rw [hsq]
          field_simp
          nlinarith [hT2]
        have e2 : (P + N) / N = (Real.sqrt (P + N) / Real.sqrt N) ^ 2 := by
          rw [div_pow, hT2, hN2]
        rw [e, e2, logb_pow]
        push_cast
        ring

end part34

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
