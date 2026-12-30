import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PointwiseBasicChannels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.HarrisFKG
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.NetworkMonotonicity
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ConvexityAndSync
import Lean.Util.CollectAxioms

/-!
# Finite-horizon and scalar bounds for the marginal-sufficiency refutation

The conditional queue recurrence gives the finite-horizon Harris bound.
The stationary arithmetic uses explicit zero-to-one balance and the
limiting covariance inequality. The Appendix A profile inequalities and
rational separation constants are proved separately in this module.
-/

noncomputable section

open scoped BigOperators
open Set Finset Filter Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 3. Finite-Horizon Coupled-Coin Queue Distribution and Harris/FKG Bound (Theorem 1, Part 1) -/

/-- Exact distribution `geoQueueDist lam p t u k = P(Q(t) = k | U_{t-1} = u)` of a
    single `Geo/Geo/1` queue started at `Q(0) = 0`, conditioned on the reception-coin
    sequence `u : Fin t → Bool` (indexed backwards: `u 0` is the latest slot `U(t-1)`). -/
def geoQueueDist (lam p : ℝ) : ∀ {t : ℕ}, (Fin t → Bool) → ℕ → ℝ
  | 0, _, k => if k = 0 then 1 else 0
  | _ + 1, u, k =>
    let prev := geoQueueDist lam p (Fin.tail u)
    let s := if u 0 then p else 0
    if k = 0 then
      (1 - lam) * (prev 0 + s * prev 1)
    else if k = 1 then
      lam * prev 0 + (s * lam + (1 - s) * (1 - lam)) * prev 1 + s * (1 - lam) * prev 2
    else
      (1 - s) * lam * prev (k - 1) + (s * lam + (1 - s) * (1 - lam)) * prev k +
        s * (1 - lam) * prev (k + 1)

lemma geoQueueDist_nonneg {lam p : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {t : ℕ} (u : Fin t → Bool) (k : ℕ), 0 ≤ geoQueueDist lam p u k
  | 0, _, k => by simp only [geoQueueDist]; split_ifs <;> norm_num
  | t + 1, u, k => by
    simp only [geoQueueDist]
    have hprev := fun m => geoQueueDist_nonneg hl0 hl1 hp0 hp1 (Fin.tail u) m
    set s := if u 0 then p else 0
    have hs0 : 0 ≤ s := by dsimp [s]; split_ifs <;> linarith
    have hs1 : s ≤ 1 := by dsimp [s]; split_ifs <;> linarith
    have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    change 0 ≤ if k = 0 then (1 - lam) * (geoQueueDist lam p (Fin.tail u) 0 + s * geoQueueDist lam p (Fin.tail u) 1)
      else if k = 1 then lam * geoQueueDist lam p (Fin.tail u) 0 +
        (s * lam + (1 - s) * (1 - lam)) * geoQueueDist lam p (Fin.tail u) 1 +
        s * (1 - lam) * geoQueueDist lam p (Fin.tail u) 2
      else (1 - s) * lam * geoQueueDist lam p (Fin.tail u) (k - 1) +
        (s * lam + (1 - s) * (1 - lam)) * geoQueueDist lam p (Fin.tail u) k +
        s * (1 - lam) * geoQueueDist lam p (Fin.tail u) (k + 1)
    split_ifs
    · exact mul_nonneg h1l (add_nonneg (hprev 0) (mul_nonneg hs0 (hprev 1)))
    · exact add_nonneg (add_nonneg (mul_nonneg hl0 (hprev 0))
        (mul_nonneg (add_nonneg (mul_nonneg hs0 hl0) (mul_nonneg h1s h1l)) (hprev 1)))
        (mul_nonneg (mul_nonneg hs0 h1l) (hprev 2))
    · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h1s hl0) (hprev (k - 1)))
        (mul_nonneg (add_nonneg (mul_nonneg hs0 hl0) (mul_nonneg h1s h1l)) (hprev k)))
        (mul_nonneg (mul_nonneg hs0 h1l) (hprev (k + 1)))

/-- Cumulative distribution function `F_t(u, K) = ∑_{k ≤ K} P(Q(t) = k | U_{t-1} = u)`. -/
def geoQueueCDF (lam p : ℝ) {t : ℕ} (u : Fin t → Bool) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), geoQueueDist lam p u k

/-- Exact one-step CDF recursion:
    `F_{t+1}(u, K) = (1 - s) (1 - lam) F_t(K) + (1 - s) lam F_t(K - 1) + s (1 - lam) F_t(K + 1) + s lam F_t(K)`
    for `K ≥ 1`, and `F_{t+1}(u, 0) = (1 - lam) (F_t(0) + s (F_t(1) - F_t(0)))`. -/
lemma geoQueueCDF_succ (lam p : ℝ) {t : ℕ} (u : Fin (t + 1) → Bool) (K : ℕ) :
    let s := if u 0 then p else 0
    geoQueueCDF lam p u K =
      if K = 0 then
        (1 - lam) * ((1 - s) * geoQueueCDF lam p (Fin.tail u) 0 +
          s * geoQueueCDF lam p (Fin.tail u) 1)
      else
        (1 - s) * lam * geoQueueCDF lam p (Fin.tail u) (K - 1) +
        (s * lam + (1 - s) * (1 - lam)) * geoQueueCDF lam p (Fin.tail u) K +
        s * (1 - lam) * geoQueueCDF lam p (Fin.tail u) (K + 1) := by
  intro s
  induction K with
  | zero =>
    unfold geoQueueCDF
    simp only [Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ, ↓reduceIte,
      geoQueueDist]
    ring
  | succ K ih =>
    unfold geoQueueCDF at ih ⊢
    rw [Finset.sum_range_succ, ih]
    rcases K with _ | K
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [geoQueueDist, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hne0 : K + 2 ≠ 0 := by omega
      have hne1 : K + 2 ≠ 1 := by omega
      have hstep : geoQueueDist lam p u (K + 2) =
          (1 - s) * lam * geoQueueDist lam p (Fin.tail u) (K + 1) +
          (s * lam + (1 - s) * (1 - lam)) * geoQueueDist lam p (Fin.tail u) (K + 2) +
          s * (1 - lam) * geoQueueDist lam p (Fin.tail u) (K + 3) := by
        simp only [geoQueueDist, hne0, hne1, ↓reduceIte]; rfl
      rw [hstep]
      have h1 : ∑ k ∈ Finset.range (K + 2), geoQueueDist lam p (Fin.tail u) k =
          (∑ k ∈ Finset.range (K + 1), geoQueueDist lam p (Fin.tail u) k) +
          geoQueueDist lam p (Fin.tail u) (K + 1) := Finset.sum_range_succ _ _
      have h2 : ∑ k ∈ Finset.range (K + 3), geoQueueDist lam p (Fin.tail u) k =
          (∑ k ∈ Finset.range (K + 2), geoQueueDist lam p (Fin.tail u) k) +
          geoQueueDist lam p (Fin.tail u) (K + 2) := Finset.sum_range_succ _ _
      have h3 : ∑ k ∈ Finset.range (K + 4), geoQueueDist lam p (Fin.tail u) k =
          (∑ k ∈ Finset.range (K + 3), geoQueueDist lam p (Fin.tail u) k) +
          geoQueueDist lam p (Fin.tail u) (K + 3) := Finset.sum_range_succ _ _
      rw [h3, h2, h1]
      ring

/-- **Coordinatewise Stochastic Dominance of `geoQueueCDF` (from first principles):**
    More `true` reception coins `u ≤ u'` yields a larger CDF `F_t(u, K) ≤ F_t(u', K)`
    for every `K : ℕ`. In particular, `Y_t(u) = 1 - P(Q(t) = 0 | u)` is coordinatewise antitone! -/
theorem geoQueueCDF_coordMonotone {lam p : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {t : ℕ} (u u' : Fin t → Bool), (∀ k, u k ≤ u' k) →
      ∀ K : ℕ, geoQueueCDF lam p u K ≤ geoQueueCDF lam p u' K
  | 0, _, _, _, K => by unfold geoQueueCDF geoQueueDist; exact le_rfl
  | t + 1, u, u', hu, K => by
    have htail : ∀ k, Fin.tail u k ≤ Fin.tail u' k := fun k => hu k.succ
    have ih := fun M => geoQueueCDF_coordMonotone hl0 hl1 hp0 hp1 (Fin.tail u) (Fin.tail u') htail M
    have hF_mono : ∀ (v : Fin t → Bool) (M : ℕ),
        geoQueueCDF lam p v M ≤ geoQueueCDF lam p v (M + 1) := fun v M => by
      unfold geoQueueCDF
      rw [Finset.sum_range_succ (geoQueueDist lam p v) (M + 1)]
      exact le_add_of_nonneg_right (geoQueueDist_nonneg hl0 hl1 hp0 hp1 v (M + 1))
    set s := if u 0 then p else 0
    set s' := if u' 0 then p else 0
    have hs_le : s ≤ s' := by
      dsimp [s, s']
      have h0 := hu 0
      cases hb : u 0 <;> cases hb' : u' 0 <;> simp_all
      exact False.elim ((by decide : ¬ (true ≤ false)) h0)
    have hs0 : 0 ≤ s := by dsimp [s]; split_ifs <;> linarith
    have hs1 : s ≤ 1 := by dsimp [s]; split_ifs <;> linarith
    have hs'0 : 0 ≤ s' := by dsimp [s']; split_ifs <;> linarith
    have hs'1 : s' ≤ 1 := by dsimp [s']; split_ifs <;> linarith
    have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
    rw [geoQueueCDF_succ, geoQueueCDF_succ]
    change (if K = 0 then (1 - lam) * ((1 - s) * geoQueueCDF lam p (Fin.tail u) 0 +
          s * geoQueueCDF lam p (Fin.tail u) 1)
      else (1 - s) * lam * geoQueueCDF lam p (Fin.tail u) (K - 1) +
        (s * lam + (1 - s) * (1 - lam)) * geoQueueCDF lam p (Fin.tail u) K +
        s * (1 - lam) * geoQueueCDF lam p (Fin.tail u) (K + 1)) ≤
      (if K = 0 then (1 - lam) * ((1 - s') * geoQueueCDF lam p (Fin.tail u') 0 +
          s' * geoQueueCDF lam p (Fin.tail u') 1)
      else (1 - s') * lam * geoQueueCDF lam p (Fin.tail u') (K - 1) +
        (s' * lam + (1 - s') * (1 - lam)) * geoQueueCDF lam p (Fin.tail u') K +
        s' * (1 - lam) * geoQueueCDF lam p (Fin.tail u') (K + 1))
    split_ifs with hK
    · have h1 := ih 0; have h2 := ih 1; have h3 := hF_mono (Fin.tail u') 0
      apply mul_le_mul_of_nonneg_left _ h1l
      have hstep : (1 - s) * geoQueueCDF lam p (Fin.tail u) 0 + s * geoQueueCDF lam p (Fin.tail u) 1 ≤
          (1 - s) * geoQueueCDF lam p (Fin.tail u') 0 + s * geoQueueCDF lam p (Fin.tail u') 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left h2 hs0)
      nlinarith
    · have h1 := ih (K - 1); have h2 := ih K; have h3 := ih (K + 1)
      have hm1 : geoQueueCDF lam p (Fin.tail u') (K - 1) ≤ geoQueueCDF lam p (Fin.tail u') K := by
        have := hF_mono (Fin.tail u') (K - 1)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hK)] at this
      have hm2 := hF_mono (Fin.tail u') K
      have hstep :
          (1 - s) * lam * geoQueueCDF lam p (Fin.tail u) (K - 1) +
            (s * lam + (1 - s) * (1 - lam)) * geoQueueCDF lam p (Fin.tail u) K +
            s * (1 - lam) * geoQueueCDF lam p (Fin.tail u) (K + 1) ≤
          (1 - s) * lam * geoQueueCDF lam p (Fin.tail u') (K - 1) +
            (s * lam + (1 - s) * (1 - lam)) * geoQueueCDF lam p (Fin.tail u') K +
            s * (1 - lam) * geoQueueCDF lam p (Fin.tail u') (K + 1) := by
        apply add_le_add (add_le_add _ _) _
        · exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hs1) hl0)
        · exact mul_le_mul_of_nonneg_left h2 (add_nonneg (mul_nonneg hs0 hl0) (mul_nonneg (sub_nonneg.mpr hs1) h1l))
        · exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hs0 h1l)
      have hdiff :
          ((1 - s') * lam * geoQueueCDF lam p (Fin.tail u') (K - 1) +
            (s' * lam + (1 - s') * (1 - lam)) * geoQueueCDF lam p (Fin.tail u') K +
            s' * (1 - lam) * geoQueueCDF lam p (Fin.tail u') (K + 1)) -
          ((1 - s) * lam * geoQueueCDF lam p (Fin.tail u') (K - 1) +
            (s * lam + (1 - s) * (1 - lam)) * geoQueueCDF lam p (Fin.tail u') K +
            s * (1 - lam) * geoQueueCDF lam p (Fin.tail u') (K + 1)) =
          (s' - s) * (lam * (geoQueueCDF lam p (Fin.tail u') K - geoQueueCDF lam p (Fin.tail u') (K - 1)) +
            (1 - lam) * (geoQueueCDF lam p (Fin.tail u') (K + 1) - geoQueueCDF lam p (Fin.tail u') K)) := by
        ring
      have hdiff_nn : 0 ≤ (s' - s) *
          (lam * (geoQueueCDF lam p (Fin.tail u') K - geoQueueCDF lam p (Fin.tail u') (K - 1)) +
            (1 - lam) * (geoQueueCDF lam p (Fin.tail u') (K + 1) - geoQueueCDF lam p (Fin.tail u') K)) :=
        mul_nonneg (sub_nonneg.mpr hs_le)
          (add_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hm1)) (mul_nonneg h1l (sub_nonneg.mpr hm2)))
      linarith

/-- Non-emptiness probability `Y_t(u) = 1 - P(Q(t) = 0 | U_{t-1} = u)`. -/
def geoQueueNonEmpty (lam p : ℝ) {t : ℕ} (u : Fin t → Bool) : ℝ :=
  1 - geoQueueDist lam p u 0

lemma geoQueueNonEmpty_antitone {lam p : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    CoordAntitone (geoQueueNonEmpty lam p (t := t)) := by
  intro u u' hu
  unfold geoQueueNonEmpty
  have h := geoQueueCDF_coordMonotone hl0 hl1 hp0 hp1 u u' hu 0
  have h0 : ∀ v : Fin t → Bool, geoQueueCDF lam p v 0 = geoQueueDist lam p v 0 := fun v => by
    unfold geoQueueCDF; simp
  rw [h0, h0] at h
  linarith

set_option maxHeartbeats 600000 in
/-- The exact finite-horizon covariance lower bound for Channel A. -/
theorem theorem1_finite_t_channelA_lb {q lam2 lam3 p2 p3 : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl2_0 : 0 ≤ lam2) (hl2_1 : lam2 ≤ 1) (hl3_0 : 0 ≤ lam3) (hl3_1 : lam3 ≤ 1)
    (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1) (hp3_0 : 0 ≤ p3) (hp3_1 : p3 ≤ 1)
    (t : ℕ) :
    let w := bernWeight q
    let Y2 := geoQueueNonEmpty lam2 p2 (t := t + 1)
    let Y3 := geoQueueNonEmpty lam3 p3 (t := t + 1)
    q * (1 - q) *
      (p2 * (1 - lam2) * prodExpect w (fun u : Fin t → Bool => geoQueueDist lam2 p2 u 1)) *
      (p3 * (1 - lam3) * prodExpect w (fun u : Fin t → Bool => geoQueueDist lam3 p3 u 1)) ≤
    prodExpect w (fun u => Y2 u * Y3 u) - prodExpect w Y2 * prodExpect w Y3 := by
  intro w Y2 Y3
  have hw := bernWeight_nonneg hq0 hq1
  have hsum := bernWeight_sum q
  have hltc := ltc_lower_bound_anti w hw hsum Y2 Y3
    (geoQueueNonEmpty_antitone hl2_0 hl2_1 hp2_0 hp2_1 (t + 1))
    (geoQueueNonEmpty_antitone hl3_0 hl3_1 hp3_0 hp3_1 (t + 1))
  -- Compute exact single-step covariance on the 0-th coordinate b : Bool
  have hcond : ∀ (lam p : ℝ) (b : Bool),
      prodExpect w (fun u : Fin t → Bool => geoQueueNonEmpty lam p (Fin.cons b u)) =
      1 - (1 - lam) * prodExpect w (fun u : Fin t → Bool => geoQueueDist lam p u 0) -
      (if b then p else 0) * (1 - lam) *
        prodExpect w (fun u : Fin t → Bool => geoQueueDist lam p u 1) := by
    intro lam p b
    have hHead (u : Fin t → Bool) : geoQueueNonEmpty lam p (Fin.cons b u) =
        1 - (1 - lam) * (geoQueueDist lam p u 0 + (if b then p else 0) * geoQueueDist lam p u 1) := by
      simp only [geoQueueNonEmpty, geoQueueDist, Fin.tail_cons, Fin.cons_zero, ↓reduceIte]
    rw [funext hHead]
    have hlin : ∀ f g : (Fin t → Bool) → ℝ, ∀ a c : ℝ,
        prodExpect w (fun u => a * f u + c * g u) = a * prodExpect w f + c * prodExpect w g := by
      intro f g a c; unfold prodExpect
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
    have hrw : (fun u : Fin t → Bool =>
        1 - (1 - lam) * (geoQueueDist lam p u 0 + (if b then p else 0) * geoQueueDist lam p u 1)) =
        (fun u => 1 * (1 : ℝ) + (-(1 - lam)) *
          (1 * geoQueueDist lam p u 0 + (if b then p else 0) * geoQueueDist lam p u 1)) := by
      ext u; ring
    have hconst : prodExpect w (fun _ : Fin t → Bool => (1 : ℝ)) = 1 := prodExpect_const w hsum 1
    have hstep1 := hlin (fun _ => (1 : ℝ))
      (fun u => 1 * geoQueueDist lam p u 0 + (if b then p else 0) * geoQueueDist lam p u 1)
      1 (-(1 - lam))
    have hstep2 := hlin (fun u => geoQueueDist lam p u 0) (fun u => geoQueueDist lam p u 1)
      1 (if b then p else 0)
    rw [hrw, hstep1, hconst, hstep2]
    ring
  -- Simplify the 2-point Bool covariance: q(1-q)(f(true) - f(false))(g(true) - g(false))
  have hcov2 : ∀ (f g : Bool → ℝ),
      (∑ b : Bool, w b * (f b * g b)) - (∑ b : Bool, w b * f b) * (∑ b : Bool, w b * g b) =
      q * (1 - q) * (f true - f false) * (g true - g false) := by
    intro f g; simp [w, bernWeight]; ring
  have hEY2 : prodExpect w Y2 = ∑ b : Bool, w b * prodExpect w (fun u => Y2 (Fin.cons b u)) :=
    prodExpect_succ w Y2
  have hEY3 : prodExpect w Y3 = ∑ b : Bool, w b * prodExpect w (fun u => Y3 (Fin.cons b u)) :=
    prodExpect_succ w Y3
  have hCovHead := hcov2 (fun b => prodExpect w (fun u => Y2 (Fin.cons b u)))
    (fun b => prodExpect w (fun u => Y3 (Fin.cons b u)))
  rw [← hEY2, ← hEY3] at hCovHead
  rw [hCovHead] at hltc
  have h2t : prodExpect w (fun u => Y2 (Fin.cons true u)) = _ := hcond lam2 p2 true
  have h2f : prodExpect w (fun u => Y2 (Fin.cons false u)) = _ := hcond lam2 p2 false
  have h3t : prodExpect w (fun u => Y3 (Fin.cons true u)) = _ := hcond lam3 p3 true
  have h3f : prodExpect w (fun u => Y3 (Fin.cons false u)) = _ := hcond lam3 p3 false
  rw [h2t, h2f, h3t, h3f] at hltc
  simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sub_zero] at hltc
  convert hltc using 1 <;> ring

/-- **Theorem 1, Part 1 (Stationary FKG Lower Bound & User-1 Service Rate Gap, eqs. (eq:thm1-fkg)–(eq:thm1-mu1)):**
    Given Geo/Geo/1 balance at state `0` (`λ_i (1 - λ_i / (p_i q)) = p_i q (1 - λ_i) π_i(1)`)
    and the stationary limit of the finite-`t` covariance bound, we obtain the exact closed-form
    bounds (eq:thm1-fkg) and (eq:thm1-mu1). -/
theorem theorem1_part1_stationary_bounds {q eps lam2 lam3 p2 p3 pi11A : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (he0 : 0 ≤ eps) (he1 : eps < 1)
    (hp2_0 : 0 < p2) (hp3_0 : 0 < p3)
    (hl2_0 : 0 < lam2) (hl2_lt : lam2 < p2 * q)
    (hl3_0 : 0 < lam3) (hl3_lt : lam3 < p3 * q)
    (pi2_1 pi3_1 : ℝ)
    (hbal2 : lam2 * (1 - lam2 / (p2 * q)) = p2 * q * (1 - lam2) * pi2_1)
    (hbal3 : lam3 * (1 - lam3 / (p3 * q)) = p3 * q * (1 - lam3) * pi3_1)
    (hcov_lim : q * (1 - q) * (p2 * (1 - lam2) * pi2_1) * (p3 * (1 - lam3) * pi3_1) ≤
      pi11A - (lam2 / (p2 * q)) * (lam3 / (p3 * q))) :
    (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) ≤
      pi11A - lam2 * lam3 / (p2 * p3 * q ^ 2) ∧
    0 < (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) ∧
    (1 - eps) * ((1 - q) / q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) ≤
      (eps + (1 - eps) * (1 - lam2 / q - lam3 / q + p2 * p3 * pi11A)) -
      (eps + (1 - eps) * (1 - lam2 / q) * (1 - lam3 / q)) := by
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hp2_ne : p2 ≠ 0 := ne_of_gt hp2_0
  have hp3_ne : p3 ≠ 0 := ne_of_gt hp3_0
  have h1 : p2 * (1 - lam2) * pi2_1 = lam2 * (p2 * q - lam2) / (p2 * q ^ 2) := by
    have hbal2' : q * (p2 * (1 - lam2) * pi2_1) = lam2 * (p2 * q - lam2) / (p2 * q) := by
      field_simp [hq_ne, hp2_ne] at hbal2 ⊢; linarith
    field_simp [hq_ne, hp2_ne] at hbal2' ⊢; linarith
  have h2 : p3 * (1 - lam3) * pi3_1 = lam3 * (p3 * q - lam3) / (p3 * q ^ 2) := by
    have hbal3' : q * (p3 * (1 - lam3) * pi3_1) = lam3 * (p3 * q - lam3) / (p3 * q) := by
      field_simp [hq_ne, hp3_ne] at hbal3 ⊢; linarith
    field_simp [hq_ne, hp3_ne] at hbal3' ⊢; linarith
  rw [h1, h2] at hcov_lim
  have hfkg : (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) ≤
      pi11A - lam2 * lam3 / (p2 * p3 * q ^ 2) := by
    have hlhs : q * (1 - q) * (lam2 * (p2 * q - lam2) / (p2 * q ^ 2)) *
        (lam3 * (p3 * q - lam3) / (p3 * q ^ 2)) =
        (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) := by
      field_simp [hq_ne, hp2_ne, hp3_ne]
    have hrhs : (lam2 / (p2 * q)) * (lam3 / (p3 * q)) = lam2 * lam3 / (p2 * p3 * q ^ 2) := by
      field_simp [hq_ne, hp2_ne, hp3_ne]
    linarith
  have hpos : 0 < (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) := by
    have : 0 < 1 - q := sub_pos.mpr hq1
    have : 0 < p2 * q - lam2 := sub_pos.mpr hl2_lt
    have : 0 < p3 * q - lam3 := sub_pos.mpr hl3_lt
    positivity
  refine ⟨hfkg, hpos, ?_⟩
  have hdiff : (eps + (1 - eps) * (1 - lam2 / q - lam3 / q + p2 * p3 * pi11A)) -
      (eps + (1 - eps) * (1 - lam2 / q) * (1 - lam3 / q)) =
      (1 - eps) * (p2 * p3) * (pi11A - lam2 * lam3 / (p2 * p3 * q ^ 2)) := by
    field_simp [hq_ne, hp2_ne, hp3_ne]; ring
  rw [hdiff]
  have hmul := mul_le_mul_of_nonneg_left hfkg (mul_nonneg (sub_nonneg.mpr (le_of_lt he1)) (mul_nonneg (le_of_lt hp2_0) (le_of_lt hp3_0)))
  have hsimp : (1 - eps) * (p2 * p3) *
      ((1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3)) =
      (1 - eps) * ((1 - q) / q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) := by
    field_simp [hq_ne, hp2_ne, hp3_ne]
  linarith

/-! ### 4. Theorem 1, Part 2 (Appendix A): Strictly Positive, Strictly Monotone `N ≥ 3` Separation -/

/-- The exact lower-bound function for user-1's persistent service rate in `A_{low,γ}(q', ε')`
    at `λ_2 = λ_3 = 1/4` (Appendix A, eq. (eq:app-Adelta-lb)). -/
def appendixA_mu1_lb (q' eps' gamma : ℝ) : ℝ :=
  eps' + (1 - eps') * ((1 - (1 / 4 : ℝ) / q') ^ 2 +
    (1 - gamma) * ((1 - q') / q' ^ 3) * (1 / 16 : ℝ) * (q' - 1 / 4) ^ 2)

/-- **Appendix A Exact Certified Rational Arithmetic Bounds:**
    At `q = 1/2, ε = 1/4, δ_1 = δ_2 = δ_3 = 10^{-3}, γ = 10^{-2}`:
    - `A_δ`: `mu1_lb(q', ε', 0) ≥ 0.448284 > 0.4375 = 7/16`,
    - `A_{δ,γ}`: `mu1_lb(q', ε', 1/100) ≥ 0.448167 > 0.4375 = 7/16`,
    - For EVERY `N ≥ 3`, there exists `δ_4 ∈ (0, 1)` such that
      `(1 - δ_4)^{N - 3} * mu1_lb(q' (1 - δ_4)^{N - 3}, ε', 1/100) > 0.442 > 0.4375`. -/
theorem theorem1_part2_appendixA_separation :
    let q' : ℝ := (1 / 2 : ℝ) * (1 - 1 / 1000) * (1 - 1 / 1000)
    let eps' : ℝ := (1 / 4 : ℝ) * (1 - 1 / 1000)
    (448284 / 1000000 : ℝ) ≤ appendixA_mu1_lb q' eps' 0 ∧
    (448167 / 1000000 : ℝ) ≤ appendixA_mu1_lb q' eps' (1 / 100) ∧
    (7 / 16 : ℝ) < (442 / 1000 : ℝ) ∧
    ∀ N : ℕ, 3 ≤ N → ∃ δ4 : ℝ, 0 < δ4 ∧ δ4 < 1 ∧
      (1 / 4 : ℝ) < q' * (1 - δ4) ^ (N - 3) ∧
      (442 / 1000 : ℝ) < (1 - δ4) ^ (N - 3) *
        appendixA_mu1_lb (q' * (1 - δ4) ^ (N - 3)) eps' (1 / 100) := by
  intro q' eps'
  have h1 : (448284 / 1000000 : ℝ) ≤ appendixA_mu1_lb q' eps' 0 := by
    unfold appendixA_mu1_lb; dsimp only [q', eps']; norm_num
  have h2 : (448167 / 1000000 : ℝ) ≤ appendixA_mu1_lb q' eps' (1 / 100) := by
    unfold appendixA_mu1_lb; dsimp only [q', eps']; norm_num
  have h3 : (7 / 16 : ℝ) < (442 / 1000 : ℝ) := by norm_num
  refine ⟨h1, h2, h3, ?_⟩
  intro N hN
  let F : ℝ → ℝ := fun d =>
    (1 - d) ^ (N - 3) * appendixA_mu1_lb (q' * (1 - d) ^ (N - 3)) eps' (1 / 100)
  have hq'_pos : 0 < q' := by dsimp [q']; norm_num
  have hpow_cont : ContinuousAt (fun d : ℝ => (1 - d) ^ (N - 3)) 0 :=
    (continuousAt_const.sub continuousAt_id).pow (N - 3)
  have hq_cont : ContinuousAt (fun d : ℝ => q' * (1 - d) ^ (N - 3)) 0 :=
    continuousAt_const.mul hpow_cont
  have hF_cont : ContinuousAt F 0 := by
    have hne : q' * (1 - (0 : ℝ)) ^ (N - 3) ≠ 0 := by simp [ne_of_gt hq'_pos]
    have hne3 : (q' * (1 - (0 : ℝ)) ^ (N - 3)) ^ 3 ≠ 0 := pow_ne_zero 3 hne
    have h1 : ContinuousAt (fun d : ℝ => (1 - (1 / 4 : ℝ) / (q' * (1 - d) ^ (N - 3))) ^ 2) 0 :=
      (continuousAt_const.sub (continuousAt_const.div hq_cont hne)).pow 2
    have h2 : ContinuousAt (fun d : ℝ =>
        (1 - (1 / 100 : ℝ)) * ((1 - q' * (1 - d) ^ (N - 3)) / (q' * (1 - d) ^ (N - 3)) ^ 3) *
        (1 / 16 : ℝ) * (q' * (1 - d) ^ (N - 3) - 1 / 4) ^ 2) 0 :=
      ((continuousAt_const.mul ((continuousAt_const.sub hq_cont).div (hq_cont.pow 3) hne3)).mul
        continuousAt_const).mul ((hq_cont.sub continuousAt_const).pow 2)
    have h3 : ContinuousAt (fun d : ℝ => appendixA_mu1_lb (q' * (1 - d) ^ (N - 3)) eps' (1 / 100)) 0 :=
      continuousAt_const.add (continuousAt_const.mul (h1.add h2))
    exact hpow_cont.mul h3
  have hF0 : (442 / 1000 : ℝ) < F 0 := by
    simp only [F, sub_zero, one_pow, mul_one, one_mul]
    linarith
  have hq0 : (1 / 4 : ℝ) < q' * (1 - (0 : ℝ)) ^ (N - 3) := by
    dsimp [q']; norm_num
  have hev := (hF_cont.eventually (lt_mem_nhds hF0)).and (hq_cont.eventually (lt_mem_nhds hq0))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  let δ4 := min (r / 2) (1 / 2)
  have hδ4_pos : 0 < δ4 := lt_min (by linarith) (by norm_num)
  have hδ4_lt1 : δ4 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdist : dist δ4 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ4_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hres := hball hdist
  exact ⟨δ4, hδ4_pos, hδ4_lt1, hres.2, hres.1⟩

/-- **Appendix A: Existence of Strictly Positive, Strictly Monotone `N`-User Channels
    with Identical Marginals and Full Stochastic Dominance for Every `N ≥ 3`.**
    Constructs `A_{δ,γ}^{(N)}` and `I_δ^{(N)}` explicitly via independent thinning coins. -/
theorem theorem1_part2_N_user_marginals_strict_mono {N : ℕ} (hN : 3 ≤ N)
    (q eps δ1 δ2 δ3 δ4 : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (he0 : 0 < eps) (he1 : eps < 1)
    (hd1 : δ1 ∈ Set.Ioo (0 : ℝ) 1) (hd2 : δ2 ∈ Set.Ioo (0 : ℝ) 1)
    (hd3 : δ3 ∈ Set.Ioo (0 : ℝ) 1) (hd4 : δ4 ∈ Set.Ioo (0 : ℝ) 1) :
    -- The shared marginal profile q_{i | S} for A_{δ,γ}^{(N)} and I_δ^{(N)} is strictly positive
    -- and strictly interference-monotone on all S ⊂ S' ⊆ Fin N!
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    let qShared : Finset (Fin N) → Fin N → ℝ := fun S i =>
      if i ∉ S then 0
      else if i = i0 then
        let k_hi := (S.filter (fun j => 3 ≤ j.1)).card
        let k_23 := (S.filter (fun j => j = i1 ∨ j = i2)).card
        (if k_23 = 0 then 1 else if k_23 = 1 then eps else eps * (1 - δ3)) * (1 - δ4) ^ k_hi
      else if i = i1 ∨ i = i2 then
        let k_hi := (S.filter (fun j => 3 ≤ j.1)).card
        q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) *
          (if i0 ∈ S then 1 - δ2 else 1) * (1 - δ4) ^ k_hi
      else
        q * (1 - δ4) ^ (S.card - 1)
    (∀ S : Finset (Fin N), ∀ i ∈ S, 0 < qShared S i ∧ qShared S i ≤ 1) ∧
    (∀ ⦃S S' : Finset (Fin N)⦄, S ⊂ S' → ∀ i ∈ S, qShared S' i < qShared S i) := by
  intro i0 i1 i2 qShared
  have h1d1 : 0 < 1 - δ1 := sub_pos.mpr hd1.2
  have h1d2 : 0 < 1 - δ2 := sub_pos.mpr hd2.2
  have h1d3 : 0 < 1 - δ3 := sub_pos.mpr hd3.2
  have h1d4 : 0 < 1 - δ4 := sub_pos.mpr hd4.2
  have h1d4_le : 1 - δ4 ≤ 1 := by linarith [hd4.1]
  have h1d4_lt : 1 - δ4 < 1 := by linarith [hd4.1]
  have hdecay : eps * (1 - δ3) < eps := mul_lt_of_lt_one_right he0 (by linarith [hd3.1])
  refine ⟨?_, ?_⟩
  · intro S i hi
    dsimp only [qShared]
    rw [if_neg (not_not.mpr hi)]
    by_cases h0 : i = i0
    · rw [if_pos h0]
      refine ⟨by split_ifs <;> positivity, ?_⟩
      have hpow : (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card ≤ 1 :=
        pow_le_one₀ (le_of_lt h1d4) h1d4_le
      split_ifs
      · simpa using hpow
      · exact (mul_le_of_le_one_right he0.le hpow).trans he1.le
      · exact (mul_le_of_le_one_right (mul_nonneg he0.le h1d3.le) hpow).trans (hdecay.le.trans he1.le)
    · rw [if_neg h0]
      by_cases h12 : i = i1 ∨ i = i2
      · rw [if_pos h12]
        refine ⟨by split_ifs <;> positivity, ?_⟩
        have hpow : (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card ≤ 1 :=
          pow_le_one₀ (le_of_lt h1d4) h1d4_le
        have h1 : (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) ≤ 1 := by split_ifs <;> linarith [hd1.1]
        have h2 : (if i0 ∈ S then 1 - δ2 else 1) ≤ 1 := by split_ifs <;> linarith [hd2.1]
        have h1nn : 0 ≤ (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) := by split_ifs <;> linarith
        have h2nn : 0 ≤ (if i0 ∈ S then 1 - δ2 else 1) := by split_ifs <;> linarith
        have h12_le : (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) ≤ 1 :=
          mul_le_one₀ h1 h2nn h2
        have hq12_le : q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) ≤ 1 := by
          rw [mul_assoc]
          exact mul_le_one₀ (le_of_lt hq1) (mul_nonneg h1nn h2nn) h12_le
        exact mul_le_one₀ hq12_le (pow_nonneg (le_of_lt h1d4) _) hpow
      · rw [if_neg h12]
        refine ⟨by positivity, ?_⟩
        have hpow : (1 - δ4) ^ (S.card - 1) ≤ 1 := pow_le_one₀ (le_of_lt h1d4) h1d4_le
        exact mul_le_one₀ (le_of_lt hq1) (pow_nonneg (le_of_lt h1d4) _) hpow
  · intro S S' hSS' i hi
    have hi' : i ∈ S' := hSS'.1 hi
    obtain ⟨r, hrS', hrS⟩ := Finset.exists_of_ssubset hSS'
    dsimp only [qShared]
    rw [if_neg (not_not.mpr hi'), if_neg (not_not.mpr hi)]
    have hhi_sub : S.filter (fun j => 3 ≤ j.1) ⊆ S'.filter (fun j => 3 ≤ j.1) :=
      Finset.filter_subset_filter _ hSS'.1
    have hhi_le : (S.filter (fun j => 3 ≤ j.1)).card ≤ (S'.filter (fun j => 3 ≤ j.1)).card :=
      Finset.card_le_card hhi_sub
    have hpow_le : (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card ≤
        (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
      pow_le_pow_of_le_one (le_of_lt h1d4) h1d4_le hhi_le
    by_cases h0 : i = i0
    · rw [if_pos h0, if_pos h0]
      have h23_sub : S.filter (fun j => j = i1 ∨ j = i2) ⊆ S'.filter (fun j => j = i1 ∨ j = i2) :=
        Finset.filter_subset_filter _ hSS'.1
      have h23_le : (S.filter (fun j => j = i1 ∨ j = i2)).card ≤
          (S'.filter (fun j => j = i1 ∨ j = i2)).card := Finset.card_le_card h23_sub
      have hr_ne0 : r ≠ i0 := fun h => hrS (h ▸ h0 ▸ hi)
      by_cases hr3 : 3 ≤ r.1
      · have hhi_lt : (S.filter (fun j => 3 ≤ j.1)).card < (S'.filter (fun j => 3 ≤ j.1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hhi_sub, fun heq => by
            have : r ∈ S.filter (fun j => 3 ≤ j.1) := by rw [heq]; exact Finset.mem_filter.mpr ⟨hrS', hr3⟩
            exact hrS (Finset.mem_filter.mp this).1⟩)
        have hpow_lt : (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card <
            (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
          pow_lt_pow_right_of_lt_one₀ h1d4 h1d4_lt hhi_lt
        have hfac_le :
            (if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) ≤
            (if (S.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) := by
          split_ifs <;> (try omega) <;> first
            | exact le_rfl
            | exact he1.le
            | exact hdecay.le
            | exact hdecay.le.trans he1.le
        have hfac_pos : 0 < (if (S.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) := by
          split_ifs <;> positivity
        have hpow_pos : 0 < (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card := pow_pos h1d4 _
        nlinarith
      · have hr12 : r = i1 ∨ r = i2 := by
          have hr_val : r.1 < 3 := by omega
          have hr_ne : r.1 ≠ 0 := fun h => hr_ne0 (Fin.ext h)
          have : r.1 = 1 ∨ r.1 = 2 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have h23_lt : (S.filter (fun j => j = i1 ∨ j = i2)).card <
            (S'.filter (fun j => j = i1 ∨ j = i2)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h23_sub, fun heq => by
            have : r ∈ S.filter (fun j => j = i1 ∨ j = i2) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hrS', hr12⟩
            exact hrS (Finset.mem_filter.mp this).1⟩)
        have h23_le2 : (S'.filter (fun j => j = i1 ∨ j = i2)).card ≤ 2 := by
          have hsub2 : S'.filter (fun j => j = i1 ∨ j = i2) ⊆ {i1, i2} := by
            intro x hx; simp only [Finset.mem_filter] at hx; simp [hx.2]
          exact le_trans (Finset.card_le_card hsub2) (Finset.card_le_two)
        have hfac_lt :
            (if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) <
            (if (S.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) := by
          split_ifs <;> (try omega) <;> first
            | exact he1
            | exact hdecay
            | exact hdecay.trans he1
        have hpow_pos : 0 < (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card := pow_pos h1d4 _
        have hfac_nn : 0 ≤ (if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 0 then 1
             else if (S'.filter (fun j => j = i1 ∨ j = i2)).card = 1 then eps else eps * (1 - δ3)) := by
          split_ifs <;> positivity
        nlinarith
    · rw [if_neg h0, if_neg h0]
      by_cases h12 : i = i1 ∨ i = i2
      · rw [if_pos h12, if_pos h12]
        have hf1_le : (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) ≤
            (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) := by
          by_cases hA : i1 ∈ S' ∧ i2 ∈ S' <;> by_cases hB : i1 ∈ S ∧ i2 ∈ S
          · simp [hA, hB]
          · simp [hA, hB]; linarith [hd1.1]
          · exfalso; exact hA ⟨hSS'.1 hB.1, hSS'.1 hB.2⟩
          · simp [hA, hB]
        have hf2_le : (if i0 ∈ S' then 1 - δ2 else 1) ≤ (if i0 ∈ S then 1 - δ2 else 1) := by
          by_cases hA : i0 ∈ S' <;> by_cases hB : i0 ∈ S
          · simp [hA, hB]
          · simp [hA, hB]; linarith [hd2.1]
          · exfalso; exact hA (hSS'.1 hB)
          · simp [hA, hB]
        have hf1_pos : 0 < (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) := by split_ifs <;> linarith
        have hf2_pos : 0 < (if i0 ∈ S' then 1 - δ2 else 1) := by split_ifs <;> linarith
        have hf1_posS : 0 < (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) := by split_ifs <;> linarith
        have hf2_posS : 0 < (if i0 ∈ S then 1 - δ2 else 1) := by split_ifs <;> linarith
        have hpow_pos : 0 < (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card := pow_pos h1d4 _
        have hpow_posS : 0 < (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card := pow_pos h1d4 _
        by_cases hr3 : 3 ≤ r.1
        · have hhi_lt : (S.filter (fun j => 3 ≤ j.1)).card < (S'.filter (fun j => 3 ≤ j.1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hhi_sub, fun heq => by
              have : r ∈ S.filter (fun j => 3 ≤ j.1) := by rw [heq]; exact Finset.mem_filter.mpr ⟨hrS', hr3⟩
              exact hrS (Finset.mem_filter.mp this).1⟩)
          have hpow_lt : (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card <
              (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
            pow_lt_pow_right_of_lt_one₀ h1d4 h1d4_lt hhi_lt
          have hmul_le : q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) ≤
              q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) := by
            have : (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) ≤
                (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) :=
              mul_le_mul hf1_le hf2_le (le_of_lt hf2_pos) (le_of_lt hf1_posS)
            nlinarith
          have hmul_posS : 0 < q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) :=
            mul_pos (mul_pos hq0 hf1_posS) hf2_posS
          calc q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) *
                (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card
              ≤ q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) *
                (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card :=
                mul_le_mul_of_nonneg_right hmul_le (le_of_lt hpow_pos)
            _ < q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) *
                (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
                mul_lt_mul_of_pos_left hpow_lt hmul_posS
        · by_cases hr0 : r = i0
          · have hf2_lt : (if i0 ∈ S' then 1 - δ2 else 1) < (if i0 ∈ S then 1 - δ2 else 1) := by
              rw [if_pos (hr0 ▸ hrS'), if_neg (hr0 ▸ hrS)]; linarith [hd2.1]
            have h1 : q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) <
                q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) := by
              have hlt1 : (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) <
                  (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) :=
                mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hf1_le hf2_lt (le_of_lt hf2_pos) hf1_posS
              rw [mul_assoc, mul_assoc]
              exact mul_lt_mul_of_pos_left hlt1 hq0
            calc q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card
                ≤ q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
                  mul_le_mul_of_nonneg_left hpow_le (le_of_lt (mul_pos (mul_pos hq0 hf1_pos) hf2_pos))
              _ < q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
                  mul_lt_mul_of_pos_right h1 hpow_posS
          · have hr12 : r = i1 ∨ r = i2 := by
              have : r.1 < 3 := by omega
              have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
              have : r.1 = 1 ∨ r.1 = 2 := by omega
              rcases this with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            have hboth' : i1 ∈ S' ∧ i2 ∈ S' := by
              rcases h12 with h1 | h2 <;> rcases hr12 with hr1 | hr2
              · exact absurd (h1 ▸ hi) (hr1 ▸ hrS)
              · exact ⟨h1 ▸ hi', hr2 ▸ hrS'⟩
              · exact ⟨hr1 ▸ hrS', h2 ▸ hi'⟩
              · exact absurd (h2 ▸ hi) (hr2 ▸ hrS)
            have hnotboth : ¬ (i1 ∈ S ∧ i2 ∈ S) := by
              rcases hr12 with hr1 | hr2
              · exact fun h => hrS (hr1 ▸ h.1)
              · exact fun h => hrS (hr2 ▸ h.2)
            have hf1_lt : (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) <
                (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) := by
              rw [if_pos hboth', if_neg hnotboth]; linarith [hd1.1]
            have h1 : q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) <
                q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) := by
              have hlt1 : (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) <
                  (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) := by
                calc (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1)
                    ≤ (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) :=
                      mul_le_mul_of_nonneg_left hf2_le (le_of_lt hf1_pos)
                  _ < (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) :=
                      mul_lt_mul_of_pos_right hf1_lt hf2_posS
              rw [mul_assoc, mul_assoc]
              exact mul_lt_mul_of_pos_left hlt1 hq0
            calc q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S'.filter (fun j => 3 ≤ j.1)).card
                ≤ q * (if i1 ∈ S' ∧ i2 ∈ S' then 1 - δ1 else 1) * (if i0 ∈ S' then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
                  mul_le_mul_of_nonneg_left hpow_le (le_of_lt (mul_pos (mul_pos hq0 hf1_pos) hf2_pos))
              _ < q * (if i1 ∈ S ∧ i2 ∈ S then 1 - δ1 else 1) * (if i0 ∈ S then 1 - δ2 else 1) *
                  (1 - δ4) ^ (S.filter (fun j => 3 ≤ j.1)).card :=
                  mul_lt_mul_of_pos_right h1 hpow_posS
      · rw [if_neg h12, if_neg h12]
        have hcard_lt : S.card - 1 < S'.card - 1 := by
          have h1 := Finset.card_lt_card hSS'
          have h2 := Finset.one_le_card.mpr ⟨i, hi⟩
          omega
        have hpow_lt : (1 - δ4) ^ (S'.card - 1) < (1 - δ4) ^ (S.card - 1) :=
          pow_lt_pow_right_of_lt_one₀ h1d4 h1d4_lt hcard_lt
        exact mul_lt_mul_of_pos_left hpow_lt hq0

open Lean Elab Command in
run_cmd do
  for n in [``geoQueueDist_nonneg,
      ``geoQueueCDF_succ,
      ``geoQueueCDF_coordMonotone,
      ``geoQueueNonEmpty_antitone,
      ``theorem1_finite_t_channelA_lb,
      ``theorem1_part1_stationary_bounds,
      ``theorem1_part2_appendixA_separation,
      ``theorem1_part2_N_user_marginals_strict_mono] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
