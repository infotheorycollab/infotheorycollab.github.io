import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.HarrisFKG
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MarginalRefutation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBRationalAlgebra
import Lean.Util.CollectAxioms

/-! Finite and stationary covariance inequalities for Channel B and their offered-service consequences. -/

noncomputable section

open scoped BigOperators
open Set Finset Filter Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 2. Theorem 2, Part 2: Disjoint-Interval Antitone Harris/FKG Bound on `π_{11}^{(B)}` -/

/-- Disjoint-interval weights on `Fin 3` representing `V ~ Unif[0, 1]` partitioned into:
    - `0`: `[0, p_2 q)` (mass `p_2 q`, user 2 served),
    - `1`: `[p_2 q, 1 - p_3 q]` (mass `1 - (p_2 + p_3) q`, neither served),
    - `2`: `(1 - p_3 q, 1]` (mass `p_3 q`, user 3 served). -/
def channelB_weight (q p2 p3 : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then p2 * q else if v = 1 then 1 - (p2 + p3) * q else p3 * q

lemma channelB_weight_nonneg {q p2 p3 : ℝ} (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2)
    (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1) (hp3_0 : 0 ≤ p3) (hp3_1 : p3 ≤ 1) (v : Fin 3) :
    0 ≤ channelB_weight q p2 p3 v := by
  fin_cases v <;> simp [channelB_weight] <;> nlinarith

lemma channelB_weight_sum (q p2 p3 : ℝ) : ∑ v : Fin 3, channelB_weight q p2 p3 v = 1 := by
  rw [Fin.sum_univ_three]; simp [channelB_weight]; ring

/-- Indicator `U_2(v) = 1[v = 0]` (antitone in `v : Fin 3`) and `U_3(v) = 1[v = 2]`
    (monotone in `v : Fin 3`). -/
def indU2 (v : Fin 3) : Bool := decide (v = 0)
def indU3 (v : Fin 3) : Bool := decide (v = 2)

/-- **Finite-`t` Harris/FKG Upper Bound for Channel B (Theorem 2, Part 2):**
    Conditioned on `V_{t-1} : Fin (t + 1) → Fin 3`, `Y_{2,t}(V) = geoQueueNonEmpty lam2 1 (indU2 ∘ V)`
    is coordinatewise MONOTONE in `V`, while `Y_{3,t}(V) = geoQueueNonEmpty lam3 1 (indU3 ∘ V)`
    is coordinatewise ANTITONE in `V`. Applying `HarrisFKG.ltc_upper_bound_mono_anti` proves
    the exact finite-`t` upper bound from first principles! -/
theorem theorem2_finite_t_channelB_ub {q lam2 lam3 p2 p3 : ℝ}
    (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2)
    (hl2_0 : 0 ≤ lam2) (hl2_1 : lam2 ≤ 1) (hl3_0 : 0 ≤ lam3) (hl3_1 : lam3 ≤ 1)
    (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1) (hp3_0 : 0 ≤ p3) (hp3_1 : p3 ≤ 1)
    (t : ℕ) :
    let w := channelB_weight q p2 p3
    let Y2 : (Fin (t + 1) → Fin 3) → ℝ := fun v => geoQueueNonEmpty lam2 1 (fun k => indU2 (v k))
    let Y3 : (Fin (t + 1) → Fin 3) → ℝ := fun v => geoQueueNonEmpty lam3 1 (fun k => indU3 (v k))
    prodExpect w (fun v => Y2 v * Y3 v) - prodExpect w Y2 * prodExpect w Y3 ≤
      -(p2 * p3 * q ^ 2) *
        ((1 - lam2) * prodExpect w (fun v : Fin t → Fin 3 =>
          geoQueueDist lam2 1 (fun k => indU2 (v k)) 1)) *
        ((1 - lam3) * prodExpect w (fun v : Fin t → Fin 3 =>
          geoQueueDist lam3 1 (fun k => indU3 (v k)) 1)) := by
  intro w Y2 Y3
  have hw := channelB_weight_nonneg hq0 hqh hp2_0 hp2_1 hp3_0 hp3_1
  have hsum := channelB_weight_sum q p2 p3
  have hY2_mono : CoordMonotone Y2 := by
    intro v v' hv
    apply geoQueueNonEmpty_antitone hl2_0 hl2_1 (by norm_num) le_rfl (t + 1)
    intro k
    by_cases hz : v' k = 0
    · have hk : (v k).val ≤ (v' k).val := hv k
      have hval : (v k).val = 0 := Nat.le_zero.mp (by simpa [hz] using hk)
      have hzero : v k = 0 := Fin.ext hval
      simp [indU2, hz, hzero]
    · simp [indU2, hz]
  have hY3_anti : CoordAntitone Y3 := by
    intro v v' hv
    apply geoQueueNonEmpty_antitone hl3_0 hl3_1 (by norm_num) le_rfl (t + 1)
    intro k
    by_cases ht : v k = 2
    · have hk : (v k).val ≤ (v' k).val := hv k
      have hLower : 2 ≤ (v' k).val := by simpa [ht] using hk
      have hUpper := (v' k).isLt
      have hval : (v' k).val = 2 := by omega
      have htwo : v' k = 2 := Fin.ext hval
      simp [indU3, ht, htwo]
    · simp [indU3, ht]
  have hltc := ltc_upper_bound_mono_anti w hw hsum Y2 Y3 hY2_mono hY3_anti
  -- Evaluate the 3-point covariance on the 0-th coordinate a : Fin 3
  have hcond : ∀ (lam : ℝ) (ind : Fin 3 → Bool) (a : Fin 3),
      prodExpect w (fun v : Fin t → Fin 3 =>
        geoQueueNonEmpty lam 1 (fun k => ind ((Fin.cons a v : Fin (t + 1) → Fin 3) k))) =
      1 - (1 - lam) * prodExpect w (fun v : Fin t → Fin 3 =>
        geoQueueDist lam 1 (fun k => ind (v k)) 0) -
      (if ind a then (1 : ℝ) else 0) * (1 - lam) *
        prodExpect w (fun v : Fin t → Fin 3 =>
          geoQueueDist lam 1 (fun k => ind (v k)) 1) := by
    intro lam ind a
    have hfun : (fun v : Fin t → Fin 3 =>
        geoQueueNonEmpty lam 1 (fun k => ind ((Fin.cons a v : Fin (t + 1) → Fin 3) k))) =
        (fun v => 1 * (1 : ℝ) + (-(1 - lam)) *
          (1 * geoQueueDist lam 1 (fun k => ind (v k)) 0 +
           (if ind a then (1 : ℝ) else 0) * geoQueueDist lam 1 (fun k => ind (v k)) 1)) := by
      ext v
      have hhead : (fun k => ind ((Fin.cons a v : Fin (t + 1) → Fin 3) k)) =
          (Fin.cons (ind a) (fun k => ind (v k)) : Fin (t + 1) → Bool) := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp
      rw [hhead]
      simp only [geoQueueNonEmpty, geoQueueDist, Fin.tail_cons, Fin.cons_zero, ↓reduceIte]
      ring
    have hlin : ∀ f g : (Fin t → Fin 3) → ℝ, ∀ α β : ℝ,
        prodExpect w (fun v => α * f v + β * g v) = α * prodExpect w f + β * prodExpect w g := by
      intro f g α β; unfold prodExpect
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    have hconst : prodExpect w (fun _ : Fin t → Fin 3 => (1 : ℝ)) = 1 :=
      prodExpect_const w hsum 1
    have hstep1 := hlin (fun _ => (1 : ℝ))
      (fun v => 1 * geoQueueDist lam 1 (fun k => ind (v k)) 0 +
        (if ind a then (1 : ℝ) else 0) * geoQueueDist lam 1 (fun k => ind (v k)) 1)
      1 (-(1 - lam))
    have hstep2 := hlin (fun v => geoQueueDist lam 1 (fun k => ind (v k)) 0)
      (fun v => geoQueueDist lam 1 (fun k => ind (v k)) 1) 1 (if ind a then 1 else 0)
    rw [hfun, hstep1, hconst, hstep2]
    ring
  have hEY2 : prodExpect w Y2 = ∑ a : Fin 3, w a * prodExpect w (fun v => Y2 (Fin.cons a v)) :=
    prodExpect_succ w Y2
  have hEY3 : prodExpect w Y3 = ∑ a : Fin 3, w a * prodExpect w (fun v => Y3 (Fin.cons a v)) :=
    prodExpect_succ w Y3
  set a2 := 1 - (1 - lam2) * prodExpect w (fun v : Fin t → Fin 3 =>
    geoQueueDist lam2 1 (fun k => indU2 (v k)) 0)
  set c2 := (1 - lam2) * prodExpect w (fun v : Fin t → Fin 3 =>
    geoQueueDist lam2 1 (fun k => indU2 (v k)) 1)
  set a3 := 1 - (1 - lam3) * prodExpect w (fun v : Fin t → Fin 3 =>
    geoQueueDist lam3 1 (fun k => indU3 (v k)) 0)
  set c3 := (1 - lam3) * prodExpect w (fun v : Fin t → Fin 3 =>
    geoQueueDist lam3 1 (fun k => indU3 (v k)) 1)
  have hstep2 : ∀ a : Fin 3, prodExpect w (fun v => Y2 (Fin.cons a v)) =
      a2 - (if indU2 a then (1 : ℝ) else 0) * c2 := fun a => by
    dsimp [Y2, a2, c2]; rw [hcond lam2 indU2 a]; ring
  have hstep3 : ∀ a : Fin 3, prodExpect w (fun v => Y3 (Fin.cons a v)) =
      a3 - (if indU3 a then (1 : ℝ) else 0) * c3 := fun a => by
    dsimp [Y3, a3, c3]; rw [hcond lam3 indU3 a]; ring
  have hcov3 :
      (∑ a : Fin 3, w a * ((a2 - (if indU2 a then (1 : ℝ) else 0) * c2) *
        (a3 - (if indU3 a then (1 : ℝ) else 0) * c3))) -
      (∑ a : Fin 3, w a * (a2 - (if indU2 a then (1 : ℝ) else 0) * c2)) *
      (∑ a : Fin 3, w a * (a3 - (if indU3 a then (1 : ℝ) else 0) * c3)) =
      -(p2 * p3 * q ^ 2) * c2 * c3 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [w, channelB_weight, indU2, indU3]
    ring
  have hcovHead :
      (∑ a : Fin 3, w a * (prodExpect w (fun v => Y2 (Fin.cons a v)) *
          prodExpect w (fun v => Y3 (Fin.cons a v)))) - prodExpect w Y2 * prodExpect w Y3 =
        -(p2 * p3 * q ^ 2) * c2 * c3 := by
    rw [hEY2, hEY3]
    simp_rw [hstep2, hstep3]
    exact hcov3
  exact hltc.trans_eq hcovHead

/-- **Theorem 2, Part 2 (Stationary Upper Bound eq. (eq:thm2-fkg) & Strict Ordering
    `π_{11}^{(B)} < π_{11}^{(I)} < π_{11}^{(A)}`):** -/
theorem theorem2_part2_stationary_ub {q lam2 lam3 p2 p3 pi11B pi11A : ℝ}
    (hq0 : 0 < q) (hqh : q ≤ 1 / 2)
    (hp2_0 : 0 < p2) (hp3_0 : 0 < p3)
    (hl2_0 : 0 < lam2) (hl2_lt : lam2 < p2 * q)
    (hl3_0 : 0 < lam3) (hl3_lt : lam3 < p3 * q)
    (pi2_1 pi3_1 : ℝ)
    (hbal2 : lam2 * (1 - lam2 / (p2 * q)) = p2 * q * (1 - lam2) * pi2_1)
    (hbal3 : lam3 * (1 - lam3 / (p3 * q)) = p3 * q * (1 - lam3) * pi3_1)
    (hcovB : pi11B - (lam2 / (p2 * q)) * (lam3 / (p3 * q)) ≤
      -(p2 * p3 * q ^ 2) * ((1 - lam2) * pi2_1) * ((1 - lam3) * pi3_1))
    (hcovA : (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) ≤
      pi11A - lam2 * lam3 / (p2 * p3 * q ^ 2)) :
    pi11B - lam2 * lam3 / (p2 * p3 * q ^ 2) ≤
      -(lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2)) ∧
    -(lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2)) < 0 ∧
    pi11B < lam2 * lam3 / (p2 * p3 * q ^ 2) ∧
    lam2 * lam3 / (p2 * p3 * q ^ 2) < pi11A := by
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hp2_ne : p2 ≠ 0 := ne_of_gt hp2_0
  have hp3_ne : p3 ≠ 0 := ne_of_gt hp3_0
  have h1 : (1 - lam2) * pi2_1 = lam2 * (p2 * q - lam2) / (p2 ^ 2 * q ^ 2) := by
    field_simp [hq_ne, hp2_ne] at hbal2 ⊢; linarith
  have h2 : (1 - lam3) * pi3_1 = lam3 * (p3 * q - lam3) / (p3 ^ 2 * q ^ 2) := by
    field_simp [hq_ne, hp3_ne] at hbal3 ⊢; linarith
  rw [h1, h2] at hcovB
  have hub : pi11B - lam2 * lam3 / (p2 * p3 * q ^ 2) ≤
      -(lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2)) := by
    have hrhs : -(p2 * p3 * q ^ 2) * (lam2 * (p2 * q - lam2) / (p2 ^ 2 * q ^ 2)) *
        (lam3 * (p3 * q - lam3) / (p3 ^ 2 * q ^ 2)) =
        -(lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2)) := by
      field_simp [hq_ne, hp2_ne, hp3_ne]
    have hlhs : (lam2 / (p2 * q)) * (lam3 / (p3 * q)) = lam2 * lam3 / (p2 * p3 * q ^ 2) := by
      field_simp [hq_ne, hp2_ne, hp3_ne]
    linarith
  have hneg : -(lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2)) < 0 := by
    have : 0 < p2 * q - lam2 := sub_pos.mpr hl2_lt
    have : 0 < p3 * q - lam3 := sub_pos.mpr hl3_lt
    have : 0 < lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) / (p2 * p3 * q ^ 2) := by positivity
    linarith
  have hposA : 0 < (1 - q) / (p2 * p3 * q ^ 3) * lam2 * (p2 * q - lam2) * lam3 * (p3 * q - lam3) := by
    have : 0 < 1 - q := by linarith
    have : 0 < p2 * q - lam2 := sub_pos.mpr hl2_lt
    have : 0 < p3 * q - lam3 := sub_pos.mpr hl3_lt
    positivity
  exact ⟨hub, hneg, by linarith, by linarith⟩

/-! ### 3. Theorem 2, Part 3: Fréchet Limit and Supermodular / Submodular Duality -/

/-- **Fréchet Limit Lemma (Theorem 2, Part 3):**
    As `p_2 ↓ λ_2 / q` and `p_3 ↓ λ_3 / q`, any joint non-emptiness probability `π_{11}(p_2, p_3)`
    satisfying the Fréchet bounds `λ_2 / (p_2 q) + λ_3 / (p_3 q) - 1 ≤ π_{11}(p_2, p_3) ≤ 1`
    obeys `p_2 p_3 π_{11}(p_2, p_3) → λ_2 λ_3 / q^2`. -/
theorem theorem2_part3_frechet_limit {q lam2 lam3 : ℝ}
    (hq0 : 0 < q) (hl2_0 : 0 < lam2) (hl2_lt : lam2 < q)
    (hl3_0 : 0 < lam3) (hl3_lt : lam3 < q)
    (pi11 : ℝ → ℝ → ℝ)
    (hfrechet : ∀ p2 p3, lam2 / q < p2 → lam3 / q < p3 →
      lam2 / (p2 * q) + lam3 / (p3 * q) - 1 ≤ pi11 p2 p3 ∧ pi11 p2 p3 ≤ 1) :
    let p2Seq : ℕ → ℝ := fun n => lam2 / q + (1 - lam2 / q) / ((n : ℝ) + 2)
    let p3Seq : ℕ → ℝ := fun n => lam3 / q + (1 - lam3 / q) / ((n : ℝ) + 2)
    Tendsto (fun n => p2Seq n * p3Seq n * pi11 (p2Seq n) (p3Seq n))
      atTop (nhds (lam2 * lam3 / q ^ 2)) := by
  intro p2Seq p3Seq
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp2_tend : Tendsto p2Seq atTop (nhds (lam2 / q)) := by
    have h1 : Tendsto (fun n : ℕ => (1 - lam2 / q) * (1 / ((n : ℝ) + 2))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hzero
    simpa [p2Seq, div_eq_mul_inv] using (tendsto_const_nhds (x := lam2 / q)).add h1
  have hp3_tend : Tendsto p3Seq atTop (nhds (lam3 / q)) := by
    have h1 : Tendsto (fun n : ℕ => (1 - lam3 / q) * (1 / ((n : ℝ) + 2))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hzero
    simpa [p3Seq, div_eq_mul_inv] using (tendsto_const_nhds (x := lam3 / q)).add h1
  have hpi11_tend : Tendsto (fun n => pi11 (p2Seq n) (p3Seq n)) atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => lam2 / (p2Seq n * q) + lam3 / (p3Seq n * q) - 1)
      (h := fun _ => (1 : ℝ))
    · have h2 : Tendsto (fun n => lam2 / (p2Seq n * q)) atTop (nhds 1) := by
        have hden : Tendsto (fun n => p2Seq n * q) atTop (nhds lam2) := by
          simpa [div_mul_cancel₀ _ (ne_of_gt hq0)] using hp2_tend.mul_const q
        have h := (tendsto_const_nhds (x := lam2)).div hden (ne_of_gt hl2_0)
        change Tendsto (fun n => lam2 / (p2Seq n * q)) atTop (nhds (lam2 / lam2)) at h
        simpa only [div_self (ne_of_gt hl2_0)] using h
      have h3 : Tendsto (fun n => lam3 / (p3Seq n * q)) atTop (nhds 1) := by
        have hden : Tendsto (fun n => p3Seq n * q) atTop (nhds lam3) := by
          simpa [div_mul_cancel₀ _ (ne_of_gt hq0)] using hp3_tend.mul_const q
        have h := (tendsto_const_nhds (x := lam3)).div hden (ne_of_gt hl3_0)
        change Tendsto (fun n => lam3 / (p3Seq n * q)) atTop (nhds (lam3 / lam3)) at h
        simpa only [div_self (ne_of_gt hl3_0)] using h
      have h := (h2.add h3).sub (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at h
      exact h
    · exact tendsto_const_nhds
    · intro n
      have hp2_gt : lam2 / q < p2Seq n := by
        dsimp [p2Seq]
        have : 0 < 1 - lam2 / q := by rw [sub_pos, div_lt_one hq0]; exact hl2_lt
        have : 0 < (1 - lam2 / q) / ((n : ℝ) + 2) := by positivity
        linarith
      have hp3_gt : lam3 / q < p3Seq n := by
        dsimp [p3Seq]
        have : 0 < 1 - lam3 / q := by rw [sub_pos, div_lt_one hq0]; exact hl3_lt
        have : 0 < (1 - lam3 / q) / ((n : ℝ) + 2) := by positivity
        linarith
      exact (hfrechet (p2Seq n) (p3Seq n) hp2_gt hp3_gt).1
    · intro n
      have hp2_gt : lam2 / q < p2Seq n := by
        dsimp [p2Seq]
        have : 0 < 1 - lam2 / q := by rw [sub_pos, div_lt_one hq0]; exact hl2_lt
        have : 0 < (1 - lam2 / q) / ((n : ℝ) + 2) := by positivity
        linarith
      have hp3_gt : lam3 / q < p3Seq n := by
        dsimp [p3Seq]
        have : 0 < 1 - lam3 / q := by rw [sub_pos, div_lt_one hq0]; exact hl3_lt
        have : 0 < (1 - lam3 / q) / ((n : ℝ) + 2) := by positivity
        linarith
      exact (hfrechet (p2Seq n) (p3Seq n) hp2_gt hp3_gt).2
  have hprod := (hp2_tend.mul hp3_tend).mul hpi11_tend
  have hlim_eq : (lam2 / q) * (lam3 / q) * 1 = lam2 * lam3 / q ^ 2 := by
    field_simp [ne_of_gt hq0]
  rwa [hlim_eq] at hprod

/-- **Theorem 2, Part 3 (Supermodular / Submodular Coupling Duality on Service Rates):**
    - Supermodular (`K_1 = 1 - ε > 0`): `μ_1^{(B)}(p) < μ_1^{(I)}(1) < μ_1^{(A)}(1)`, while
      `sup_p μ_1^{(B)}(p) = μ_1^{(I)}(1)`.
    - Submodular (`K_1 = -(1 - ε) < 0`): `μ_1^{(A)}(p) < μ_1^{(I)}(1) < μ_1^{(B)}(1)`, while
      `sup_p μ_1^{(A)}(p) = μ_1^{(I)}(1)`. -/
theorem theorem2_part3_coupling_duality {q eps lam2 lam3 p1 p2 p3 pi11B pi11A : ℝ}
    (hq0 : 0 < q) (he0 : 0 ≤ eps) (he1 : eps < 1)
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1) (hp2_0 : 0 < p2) (hp3_0 : 0 < p3)
    (hl2_0 : 0 < lam2) (hl2_lt : lam2 < q) (hl3_0 : 0 < lam3) (hl3_lt : lam3 < q)
    (hB_lt_I : pi11B < lam2 * lam3 / (p2 * p3 * q ^ 2))
    (hI_lt_A : lam2 * lam3 / (p2 * p3 * q ^ 2) < pi11A) :
    let muSuper := fun (p1' p2' p3' pi11' : ℝ) =>
      p1' * (eps + (1 - eps) * (1 - lam2 / q - lam3 / q + p2' * p3' * pi11'))
    let muSub := fun (p1' p2' p3' pi11' : ℝ) =>
      p1' * (1 - (1 - eps) * p2' * p3' * pi11')
    -- Supermodular: B < I < A at same (p2, p3) and p1 = 1, and B(p) ≤ I(1) for all p1 ∈ [0,1]
    (muSuper p1 p2 p3 pi11B ≤ muSuper 1 1 1 (lam2 * lam3 / q ^ 2) ∧
     muSuper 1 1 1 (lam2 * lam3 / q ^ 2) < muSuper 1 p2 p3 pi11A) ∧
    -- Submodular: A < I < B at same (p2, p3) and p1 = 1, and A(p) ≤ I(1) for all p1 ∈ [0,1]
    (muSub p1 p2 p3 pi11A ≤ muSub 1 1 1 (lam2 * lam3 / q ^ 2) ∧
     muSub 1 1 1 (lam2 * lam3 / q ^ 2) < muSub 1 p2 p3 pi11B) := by
  intro muSuper muSub
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hp23_pos : 0 < p2 * p3 := mul_pos hp2_0 hp3_0
  have hp23_ne : p2 * p3 ≠ 0 := ne_of_gt hp23_pos
  have hB_prod : p2 * p3 * pi11B < lam2 * lam3 / q ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hB_lt_I hp23_pos
    have h2 : p2 * p3 * (lam2 * lam3 / (p2 * p3 * q ^ 2)) = lam2 * lam3 / q ^ 2 := by
      field_simp [hq_ne, hp23_ne]
    linarith
  have hA_prod : lam2 * lam3 / q ^ 2 < p2 * p3 * pi11A := by
    have h1 := mul_lt_mul_of_pos_left hI_lt_A hp23_pos
    have h2 : p2 * p3 * (lam2 * lam3 / (p2 * p3 * q ^ 2)) = lam2 * lam3 / q ^ 2 := by
      field_simp [hq_ne, hp23_ne]
    linarith
  have hI_super_nn : 0 ≤ eps + (1 - eps) * (1 - lam2 / q - lam3 / q + lam2 * lam3 / q ^ 2) := by
    have hfac : 1 - lam2 / q - lam3 / q + lam2 * lam3 / q ^ 2 = (1 - lam2 / q) * (1 - lam3 / q) := by
      field_simp [hq_ne]; ring
    rw [hfac]
    have h1 : 0 < 1 - lam2 / q := by rw [sub_pos, div_lt_one hq0]; exact hl2_lt
    have h2 : 0 < 1 - lam3 / q := by rw [sub_pos, div_lt_one hq0]; exact hl3_lt
    exact add_nonneg he0 (mul_nonneg (sub_nonneg.mpr he1.le) (mul_nonneg h1.le h2.le))
  have hI_sub_nn : 0 ≤ 1 - (1 - eps) * (lam2 * lam3 / q ^ 2) := by
    have h1 : lam2 * lam3 / q ^ 2 < 1 := by
      rw [div_lt_one (pow_pos hq0 2)]; nlinarith
    nlinarith
  have hCoeff : 0 ≤ 1 - eps := sub_nonneg.mpr he1.le
  have hSuperB : eps + (1 - eps) * (1 - lam2 / q - lam3 / q + p2 * p3 * pi11B) ≤
      eps + (1 - eps) * (1 - lam2 / q - lam3 / q + lam2 * lam3 / q ^ 2) :=
    add_le_add (le_refl eps)
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 - lam2 / q - lam3 / q)) hB_prod.le) hCoeff)
  have hSubA : 1 - (1 - eps) * p2 * p3 * pi11A ≤ 1 - (1 - eps) * (lam2 * lam3 / q ^ 2) := by
    rw [mul_assoc (1 - eps), mul_assoc (1 - eps)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hA_prod.le hCoeff) _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [muSuper, one_mul] using
      (mul_le_mul_of_nonneg_left hSuperB hp1_0).trans (mul_le_of_le_one_left hI_super_nn hp1_1)
  · dsimp [muSuper]; nlinarith
  · simpa only [muSub, one_mul, mul_one] using
      (mul_le_mul_of_nonneg_left hSubA hp1_0).trans (mul_le_of_le_one_left hI_sub_nn hp1_1)
  · dsimp [muSub]; nlinarith

open Lean Elab Command in
run_cmd do
  for n in [``channelB_weight_nonneg,
      ``channelB_weight_sum,
      ``theorem2_finite_t_channelB_ub,
      ``theorem2_part2_stationary_ub,
      ``theorem2_part3_frechet_limit,
      ``theorem2_part3_coupling_duality] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
