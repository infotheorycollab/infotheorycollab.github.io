import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs

/-!
# Proposition 2: Realizable ρ₀-Tilted Laws and Canonical Weight Obstruction

Formalizes **Proposition 2** (`prop:rho0_obstruction`):
- **Part (1) (`prop2_tilted_laws_forward`, `prop2_tilted_laws_converse`):**
  For any binary-input DMC `W`, `ρ₀ > 0` (`s₀ = 1 + ρ₀`), and interior `ρ₀`-optimal input `q₀ ∈ (0, 1)`,
  the tilted law `(Q₀, α)` satisfies `E_{Q₀}[α] = q₀`, `E_{Q₀}[a^{s₀}] = E_{Q₀}[b^{s₀}] = Z₀⁻¹`,
  and `Z(s, q) = Z₀ E_{Q₀}[(q a^r + (1 - q) b^r)^s]` for every `s > 1` (`r = s₀ / s`).
  Conversely, every finitely supported law `(w, α)` on `[0, 1]` with `E[α] = q₀ ∈ (0, 1)` and
  `E[a^{s₀}] = E[b^{s₀}] > 0` arises as the `ρ₀`-tilted law of a binary-input DMC with
  `ρ₀`-optimal input `q₀`.
- **Part (2) (`prop2_canonical_weight_eliminates_q`):**
  The canonical weight `g₀ = (a - b)/(a^r - b^r)` eliminates `q` identically inside Hölder's
  inequality (`E_{Q₀}[g₀ (q a^r + (1 - q) b^r)] = E_{Q₀}[g₀ u₀]`).
  (The `2 × 3` rational witness certifying failure of the single-weight inequality at `ρ₀ = 1/2, ρ = 1/2000`
  is verified in 160-bit outward-rounded interval arithmetic in `code/verify_dmc_low_rate.py`.)
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real

/-- Tilted mixture `m(y) = q₀ P₀(y)^{1/s₀} + (1 - q₀) P₁(y)^{1/s₀}`. -/
def tiltedM {β : Type*} [Fintype β] (W : DMC Bool β) (s₀ q₀ : ℝ) (y : β) : ℝ :=
  q₀ * (W.trans false y) ^ (1 / s₀) + (1 - q₀) * (W.trans true y) ^ (1 / s₀)

/-- Tilted output law `Q₀(y) = m(y)^{s₀} / Z₀`. -/
def tiltedQ0 {β : Type*} [Fintype β] (W : DMC Bool β) (s₀ q₀ Z₀ : ℝ) (y : β) : ℝ :=
  (tiltedM W s₀ q₀ y) ^ s₀ / Z₀

/-- Tilted posterior `α(y) = q₀ P₀(y)^{1/s₀} / m(y)` (`0` if `m(y) = 0`). -/
def tiltedAlpha {β : Type*} [Fintype β] (W : DMC Bool β) (s₀ q₀ : ℝ) (y : β) : ℝ :=
  if tiltedM W s₀ q₀ y = 0 then 0 else q₀ * (W.trans false y) ^ (1 / s₀) / tiltedM W s₀ q₀ y

/-- Likelihood-ratio factors `a(y) = α(y) / q₀` and `b(y) = (1 - α(y)) / (1 - q₀)`. -/
def tiltedA {β : Type*} [Fintype β] (W : DMC Bool β) (s₀ q₀ : ℝ) (y : β) : ℝ :=
  tiltedAlpha W s₀ q₀ y / q₀

def tiltedB {β : Type*} [Fintype β] (W : DMC Bool β) (s₀ q₀ : ℝ) (y : β) : ℝ :=
  (1 - tiltedAlpha W s₀ q₀ y) / (1 - q₀)

/-- **Proposition 2(1) (Forward direction):** Moment constraints and change-of-measure identity
    for the `ρ₀`-tilted law `(Q₀, α)`. -/
theorem prop2_tilted_laws_forward {β : Type*} [Fintype β] (W : DMC Bool β)
    {s₀ q₀ : ℝ} (hs₀ : 1 < s₀) (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1)
    (hZ₀_pos : 0 < gallagerZ W s₀ (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith)))
    (hfoc : ∑ y : β, (tiltedM W s₀ q₀ y) ^ (s₀ - 1) *
      ((W.trans false y) ^ (1 / s₀) - (W.trans true y) ^ (1 / s₀)) = 0) :
    let Z₀ := gallagerZ W s₀ (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith))
    let Q₀ := tiltedQ0 W s₀ q₀ Z₀
    let α := tiltedAlpha W s₀ q₀
    let a := tiltedA W s₀ q₀
    let b := tiltedB W s₀ q₀
    (∑ y : β, Q₀ y = 1) ∧
    (∑ y : β, Q₀ y * α y = q₀) ∧
    (∑ y : β, Q₀ y * (a y) ^ s₀ = Z₀⁻¹) ∧
    (∑ y : β, Q₀ y * (b y) ^ s₀ = Z₀⁻¹) ∧
    (∀ (s q : ℝ) (_ : 1 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      gallagerZ W s (ProbDist.bernoulli (1 - q) (by linarith) (by linarith)) =
        Z₀ * ∑ y : β, Q₀ y * (q * (a y) ^ (s₀ / s) + (1 - q) * (b y) ^ (s₀ / s)) ^ s) := by
  intro Z₀ Q₀ α a b
  have hs₀0 : 0 < s₀ := by linarith
  have h1mq₀ : 0 < 1 - q₀ := by linarith
  have hZ₀_eq : Z₀ = ∑ y : β, (tiltedM W s₀ q₀ y) ^ s₀ := by
    unfold Z₀ gallagerZ tiltedM
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.sum_bool, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true, sub_sub_cancel]
    congr 1; ring
  have hQ0_sum : ∑ y : β, Q₀ y = 1 := by
    unfold Q₀ tiltedQ0
    rw [← Finset.sum_div, ← hZ₀_eq, div_self (ne_of_gt hZ₀_pos)]
  have hm_nonneg : ∀ y : β, 0 ≤ tiltedM W s₀ q₀ y := fun y => by
    unfold tiltedM
    exact add_nonneg (mul_nonneg hq₀0.le (Real.rpow_nonneg (W.nonneg false y) _))
      (mul_nonneg h1mq₀.le (Real.rpow_nonneg (W.nonneg true y) _))
  -- Pointwise identities: `a(y) * m(y) = P₀(y)^{1/s₀}` and `b(y) * m(y) = P₁(y)^{1/s₀}`
  have ha_mul : ∀ y : β, a y * tiltedM W s₀ q₀ y = (W.trans false y) ^ (1 / s₀) := by
    intro y
    unfold a tiltedA tiltedAlpha
    split_ifs with hm
    · have h0 : (W.trans false y) ^ (1 / s₀) = 0 := by
        unfold tiltedM at hm
        have h1 : 0 ≤ q₀ * (W.trans false y) ^ (1 / s₀) :=
          mul_nonneg hq₀0.le (Real.rpow_nonneg (W.nonneg false y) _)
        have h2 : 0 ≤ (1 - q₀) * (W.trans true y) ^ (1 / s₀) :=
          mul_nonneg h1mq₀.le (Real.rpow_nonneg (W.nonneg true y) _)
        have h3 : q₀ * (W.trans false y) ^ (1 / s₀) = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hq₀0)
      rw [hm, h0]; ring
    · field_simp [ne_of_gt hq₀0, hm]
  have hb_mul : ∀ y : β, b y * tiltedM W s₀ q₀ y = (W.trans true y) ^ (1 / s₀) := by
    intro y
    unfold b tiltedB tiltedAlpha
    split_ifs with hm
    · have h1 : (W.trans true y) ^ (1 / s₀) = 0 := by
        unfold tiltedM at hm
        have ha : 0 ≤ q₀ * (W.trans false y) ^ (1 / s₀) :=
          mul_nonneg hq₀0.le (Real.rpow_nonneg (W.nonneg false y) _)
        have hb : 0 ≤ (1 - q₀) * (W.trans true y) ^ (1 / s₀) :=
          mul_nonneg h1mq₀.le (Real.rpow_nonneg (W.nonneg true y) _)
        have h3 : (1 - q₀) * (W.trans true y) ^ (1 / s₀) = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt h1mq₀)
      rw [hm, h1]; ring
    · have hnum : 1 - q₀ * (W.trans false y) ^ (1 / s₀) / tiltedM W s₀ q₀ y =
          (1 - q₀) * (W.trans true y) ^ (1 / s₀) / tiltedM W s₀ q₀ y := by
        field_simp [hm]; unfold tiltedM; ring
      rw [hnum]
      field_simp [ne_of_gt h1mq₀, hm]
  -- `E_{Q₀}[a - b] = 0` from `hfoc`
  have hEab : ∑ y : β, Q₀ y * (a y - b y) = 0 := by
    have hterm : ∀ y : β, Q₀ y * (a y - b y) =
        ((tiltedM W s₀ q₀ y) ^ (s₀ - 1) *
          ((W.trans false y) ^ (1 / s₀) - (W.trans true y) ^ (1 / s₀))) / Z₀ := by
      intro y
      unfold Q₀ tiltedQ0
      rcases eq_or_lt_of_le (hm_nonneg y) with hmz | hmp
      · have h0 : tiltedM W s₀ q₀ y = 0 := hmz.symm
        rw [h0, Real.zero_rpow (ne_of_gt hs₀0), Real.zero_rpow (by linarith)]
        simp
      · have hsplit : (tiltedM W s₀ q₀ y) ^ s₀ = (tiltedM W s₀ q₀ y) ^ (s₀ - 1) * tiltedM W s₀ q₀ y := by
          rw [← Real.rpow_add_one (ne_of_gt hmp), sub_add_cancel]
        rw [hsplit]
        have hdiff : tiltedM W s₀ q₀ y * (a y - b y) =
            (W.trans false y) ^ (1 / s₀) - (W.trans true y) ^ (1 / s₀) := by
          rw [mul_sub, mul_comm _ (a y), mul_comm _ (b y), ha_mul y, hb_mul y]
        rw [div_mul_eq_mul_div, mul_assoc, hdiff]
    simp_rw [hterm, ← Finset.sum_div, hfoc, zero_div]
  have hEα : ∑ y : β, Q₀ y * α y = q₀ := by
    have hrel : ∀ y : β, q₀ * (1 - q₀) * (a y - b y) = α y - q₀ := by
      intro y
      unfold a b tiltedA tiltedB α
      field_simp [ne_of_gt hq₀0, ne_of_gt h1mq₀]; ring
    have hsum : ∑ y : β, Q₀ y * (α y - q₀) = 0 := by
      have : ∑ y : β, Q₀ y * (α y - q₀) = q₀ * (1 - q₀) * ∑ y : β, Q₀ y * (a y - b y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [← hrel y]; ring
      rw [this, hEab, mul_zero]
    have hsplit : ∑ y : β, Q₀ y * (α y - q₀) = (∑ y : β, Q₀ y * α y) - q₀ * (∑ y : β, Q₀ y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ q₀]
    rw [hsplit, hQ0_sum, mul_one] at hsum
    linarith
  have ha_nonneg : ∀ y : β, 0 ≤ a y := fun y => by
    unfold a tiltedA tiltedAlpha
    split_ifs with hm
    · simp
    · have hmp : 0 < tiltedM W s₀ q₀ y := lt_of_le_of_ne (hm_nonneg y) (Ne.symm hm)
      have := Real.rpow_nonneg (W.nonneg false y) (1 / s₀)
      positivity
  have hb_nonneg : ∀ y : β, 0 ≤ b y := fun y => by
    unfold b tiltedB tiltedAlpha
    split_ifs with hm
    · positivity
    · have hmp : 0 < tiltedM W s₀ q₀ y := lt_of_le_of_ne (hm_nonneg y) (Ne.symm hm)
      have hle : q₀ * (W.trans false y) ^ (1 / s₀) ≤ tiltedM W s₀ q₀ y := by
        unfold tiltedM
        have := mul_nonneg h1mq₀.le (Real.rpow_nonneg (W.nonneg true y) (1 / s₀))
        linarith
      have h1 : q₀ * (W.trans false y) ^ (1 / s₀) / tiltedM W s₀ q₀ y ≤ 1 := (div_le_one hmp).mpr hle
      exact div_nonneg (by linarith) h1mq₀.le
  have hEa_pow : ∑ y : β, Q₀ y * (a y) ^ s₀ = Z₀⁻¹ := by
    have hterm : ∀ y : β, Q₀ y * (a y) ^ s₀ = W.trans false y / Z₀ := by
      intro y
      unfold Q₀ tiltedQ0
      rw [div_mul_eq_mul_div, ← Real.mul_rpow (hm_nonneg y) (ha_nonneg y), mul_comm (tiltedM W s₀ q₀ y),
          ha_mul y, ← Real.rpow_mul (W.nonneg false y), one_div_mul_cancel (ne_of_gt hs₀0), Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_div, W.sum_one, one_div]
  have hEb_pow : ∑ y : β, Q₀ y * (b y) ^ s₀ = Z₀⁻¹ := by
    have hterm : ∀ y : β, Q₀ y * (b y) ^ s₀ = W.trans true y / Z₀ := by
      intro y
      unfold Q₀ tiltedQ0
      rw [div_mul_eq_mul_div, ← Real.mul_rpow (hm_nonneg y) (hb_nonneg y), mul_comm (tiltedM W s₀ q₀ y),
          hb_mul y, ← Real.rpow_mul (W.nonneg true y), one_div_mul_cancel (ne_of_gt hs₀0), Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_div, W.sum_one, one_div]
  refine ⟨hQ0_sum, hEα, hEa_pow, hEb_pow, ?_⟩
  intro s q hs hq0 hq1
  have hs0 : 0 < s := by linarith
  unfold gallagerZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Q₀ tiltedQ0
  rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hZ₀_pos)]
  simp only [Fintype.sum_bool, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true, sub_sub_cancel]
  have hP0_r : (W.trans false y) ^ (1 / s) = (tiltedM W s₀ q₀ y) ^ (s₀ / s) * (a y) ^ (s₀ / s) := by
    rw [← Real.mul_rpow (hm_nonneg y) (ha_nonneg y), mul_comm (tiltedM W s₀ q₀ y), ha_mul y,
        ← Real.rpow_mul (W.nonneg false y)]
    congr 1; field_simp [ne_of_gt hs₀0, ne_of_gt hs0]
  have hP1_r : (W.trans true y) ^ (1 / s) = (tiltedM W s₀ q₀ y) ^ (s₀ / s) * (b y) ^ (s₀ / s) := by
    rw [← Real.mul_rpow (hm_nonneg y) (hb_nonneg y), mul_comm (tiltedM W s₀ q₀ y), hb_mul y,
        ← Real.rpow_mul (W.nonneg true y)]
    congr 1; field_simp [ne_of_gt hs₀0, ne_of_gt hs0]
  rw [hP0_r, hP1_r]
  have hlin0 : 0 ≤ q * (a y) ^ (s₀ / s) + (1 - q) * (b y) ^ (s₀ / s) :=
    add_nonneg (mul_nonneg hq0 (Real.rpow_nonneg (ha_nonneg y) _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg (hb_nonneg y) _))
  have hpull : (1 - q) * ((tiltedM W s₀ q₀ y) ^ (s₀ / s) * (b y) ^ (s₀ / s)) +
      q * ((tiltedM W s₀ q₀ y) ^ (s₀ / s) * (a y) ^ (s₀ / s)) =
      (tiltedM W s₀ q₀ y) ^ (s₀ / s) * (q * (a y) ^ (s₀ / s) + (1 - q) * (b y) ^ (s₀ / s)) := by ring
  rw [hpull, Real.mul_rpow (Real.rpow_nonneg (hm_nonneg y) _) hlin0,
      ← Real.rpow_mul (hm_nonneg y), div_mul_cancel₀ _ (ne_of_gt hs0)]

/-- **Proposition 2(1) (Converse direction):** Every finitely supported law `(w, α)` on `[0, 1]`
    with `E_w[α] = q₀ ∈ (0, 1)` and `c := E_w[a^{s₀}] = E_w[b^{s₀}] > 0` arises as the `ρ₀`-tilted
    law of an explicit binary-input DMC `W` with `ρ₀`-optimal input `q₀`. -/
theorem prop2_tilted_laws_converse {β : Type*} [Fintype β]
    (w : ProbDist β) (α : β → ℝ) (hα : ∀ y, 0 ≤ α y ∧ α y ≤ 1)
    {s₀ q₀ : ℝ} (hs₀ : 1 < s₀) (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1)
    (hmean : ∑ y : β, w.pmf y * α y = q₀)
    (hmom : ∑ y : β, w.pmf y * (α y / q₀) ^ s₀ = ∑ y : β, w.pmf y * ((1 - α y) / (1 - q₀)) ^ s₀)
    (hc_pos : 0 < ∑ y : β, w.pmf y * (α y / q₀) ^ s₀) :
    ∃ W : DMC Bool β,
      (∀ y : β, tiltedQ0 W s₀ q₀ (gallagerZ W s₀ (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith))) y = w.pmf y) ∧
      (∀ y : β, 0 < w.pmf y → tiltedAlpha W s₀ q₀ y = α y) ∧
      (∑ y : β, (tiltedM W s₀ q₀ y) ^ (s₀ - 1) *
        ((W.trans false y) ^ (1 / s₀) - (W.trans true y) ^ (1 / s₀)) = 0) := by
  set c := ∑ y : β, w.pmf y * (α y / q₀) ^ s₀
  have hs₀0 : 0 < s₀ := by linarith
  have h1mq₀ : 0 < 1 - q₀ := by linarith
  let W : DMC Bool β :=
    { trans := fun x y => match x with
        | false => w.pmf y * (α y / q₀) ^ s₀ / c
        | true => w.pmf y * ((1 - α y) / (1 - q₀)) ^ s₀ / c
      nonneg := fun x y => by
        cases x
        · exact div_nonneg (mul_nonneg (w.nonneg y) (Real.rpow_nonneg (div_nonneg (hα y).1 hq₀0.le) _)) hc_pos.le
        · exact div_nonneg (mul_nonneg (w.nonneg y) (Real.rpow_nonneg (div_nonneg (by linarith [(hα y).2]) h1mq₀.le) _)) hc_pos.le
      sum_one := fun x => by
        cases x
        · simp only [← Finset.sum_div]; exact div_self (ne_of_gt hc_pos)
        · simp only [← Finset.sum_div, ← hmom]; exact div_self (ne_of_gt hc_pos) }
  have hm_eq : ∀ y : β, tiltedM W s₀ q₀ y = (w.pmf y / c) ^ (1 / s₀) := by
    intro y
    unfold tiltedM W
    dsimp only
    have ha0 : 0 ≤ α y / q₀ := div_nonneg (hα y).1 hq₀0.le
    have hb0 : 0 ≤ (1 - α y) / (1 - q₀) := div_nonneg (by linarith [(hα y).2]) h1mq₀.le
    have hwc : 0 ≤ w.pmf y / c := div_nonneg (w.nonneg y) hc_pos.le
    have h1 : (w.pmf y * (α y / q₀) ^ s₀ / c) ^ (1 / s₀) = (w.pmf y / c) ^ (1 / s₀) * (α y / q₀) := by
      rw [mul_div_right_comm, Real.mul_rpow hwc (Real.rpow_nonneg ha0 _),
          ← Real.rpow_mul ha0, mul_one_div_cancel (ne_of_gt hs₀0), Real.rpow_one]
    have h2 : (w.pmf y * ((1 - α y) / (1 - q₀)) ^ s₀ / c) ^ (1 / s₀) =
        (w.pmf y / c) ^ (1 / s₀) * ((1 - α y) / (1 - q₀)) := by
      rw [mul_div_right_comm, Real.mul_rpow hwc (Real.rpow_nonneg hb0 _),
          ← Real.rpow_mul hb0, mul_one_div_cancel (ne_of_gt hs₀0), Real.rpow_one]
    rw [h1, h2]
    field_simp [ne_of_gt hq₀0, ne_of_gt h1mq₀]
    ring
  have hZ_eq : gallagerZ W s₀ (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith)) = c⁻¹ := by
    unfold gallagerZ
    have hterm : ∀ y : β, (∑ x : Bool, (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith)).pmf x *
        (W.trans x y) ^ (1 / s₀)) ^ s₀ = w.pmf y / c := by
      intro y
      have h1 : ∑ x : Bool, (ProbDist.bernoulli (1 - q₀) (by linarith) (by linarith)).pmf x *
          (W.trans x y) ^ (1 / s₀) = tiltedM W s₀ q₀ y := by
        simp only [Fintype.sum_bool, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true, sub_sub_cancel]
        unfold tiltedM; ring
      rw [h1, hm_eq y, ← Real.rpow_mul (div_nonneg (w.nonneg y) hc_pos.le),
          one_div_mul_cancel (ne_of_gt hs₀0), Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_div, w.sum_one, one_div]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro y
    unfold tiltedQ0
    rw [hm_eq y, hZ_eq, ← Real.rpow_mul (div_nonneg (w.nonneg y) hc_pos.le),
        one_div_mul_cancel (ne_of_gt hs₀0), Real.rpow_one, div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
  · intro y hwy
    unfold tiltedAlpha
    have hmpos : 0 < tiltedM W s₀ q₀ y := by rw [hm_eq y]; exact Real.rpow_pos_of_pos (div_pos hwy hc_pos) _
    rw [if_neg (ne_of_gt hmpos), hm_eq y]
    have ha0 : 0 ≤ α y / q₀ := div_nonneg (hα y).1 hq₀0.le
    have hwc : 0 ≤ w.pmf y / c := div_nonneg (w.nonneg y) hc_pos.le
    have h1 : (W.trans false y) ^ (1 / s₀) = (w.pmf y / c) ^ (1 / s₀) * (α y / q₀) := by
      change (w.pmf y * (α y / q₀) ^ s₀ / c) ^ (1 / s₀) = _
      rw [mul_div_right_comm, Real.mul_rpow hwc (Real.rpow_nonneg ha0 _),
          ← Real.rpow_mul ha0, mul_one_div_cancel (ne_of_gt hs₀0), Real.rpow_one]
    rw [h1]
    have hpow_ne : (w.pmf y / c) ^ (1 / s₀) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (div_pos hwy hc_pos) _)
    field_simp [hpow_ne, ne_of_gt hq₀0]
  · -- First-order condition `∑ m^{s₀-1} (P₀^{1/s₀} - P₁^{1/s₀}) = 0`
    have hterm : ∀ y : β, (tiltedM W s₀ q₀ y) ^ (s₀ - 1) *
        ((W.trans false y) ^ (1 / s₀) - (W.trans true y) ^ (1 / s₀)) =
        (w.pmf y / c) * (α y / q₀ - (1 - α y) / (1 - q₀)) := by
      intro y
      have ha0 : 0 ≤ α y / q₀ := div_nonneg (hα y).1 hq₀0.le
      have hb0 : 0 ≤ (1 - α y) / (1 - q₀) := div_nonneg (by linarith [(hα y).2]) h1mq₀.le
      have hwc : 0 ≤ w.pmf y / c := div_nonneg (w.nonneg y) hc_pos.le
      have h1 : (W.trans false y) ^ (1 / s₀) = (w.pmf y / c) ^ (1 / s₀) * (α y / q₀) := by
        change (w.pmf y * (α y / q₀) ^ s₀ / c) ^ (1 / s₀) = _
        rw [mul_div_right_comm, Real.mul_rpow hwc (Real.rpow_nonneg ha0 _),
            ← Real.rpow_mul ha0, mul_one_div_cancel (ne_of_gt hs₀0), Real.rpow_one]
      have h2 : (W.trans true y) ^ (1 / s₀) = (w.pmf y / c) ^ (1 / s₀) * ((1 - α y) / (1 - q₀)) := by
        change (w.pmf y * ((1 - α y) / (1 - q₀)) ^ s₀ / c) ^ (1 / s₀) = _
        rw [mul_div_right_comm, Real.mul_rpow hwc (Real.rpow_nonneg hb0 _),
            ← Real.rpow_mul hb0, mul_one_div_cancel (ne_of_gt hs₀0), Real.rpow_one]
      rw [hm_eq y, h1, h2, ← mul_sub, ← mul_assoc, ← Real.rpow_mul hwc]
      rcases eq_or_lt_of_le hwc with hwz | hwp
      · rw [← hwz, Real.zero_rpow (by positivity), zero_mul, zero_mul]
      · rw [← Real.rpow_add hwp]
        have hexp : 1 / s₀ * (s₀ - 1) + 1 / s₀ = 1 := by field_simp [ne_of_gt hs₀0]; ring
        rw [hexp, Real.rpow_one]
    simp_rw [hterm]
    have hpull : ∑ y : β, (w.pmf y / c) * (α y / q₀ - (1 - α y) / (1 - q₀)) =
        (1 / (c * q₀ * (1 - q₀))) * ∑ y : β, w.pmf y * (α y - q₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp [ne_of_gt hc_pos, ne_of_gt hq₀0, ne_of_gt h1mq₀]; ring
    rw [hpull]
    have hzero : ∑ y : β, w.pmf y * (α y - q₀) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_one, hmean]; ring
    rw [hzero, mul_zero]

/-- Canonical `q`-eliminating Hölder weight `g₀(y) = (a(y) - b(y)) / (a(y)^r - b(y)^r)`. -/
def canonicalWeight (r a b : ℝ) : ℝ :=
  if a = b then 1 / r else (a - b) / (a ^ r - b ^ r)

/-- **Proposition 2(2) (Algebraic elimination of `q`):** `g₀(a^r - b^r) = a - b`, so
    `E_{Q₀}[g₀ (q a^r + (1 - q) b^r)] = E_{Q₀}[g₀ (q₀ a^r + (1 - q₀) b^r)]` for all `q`. -/
theorem prop2_canonical_weight_eliminates_q {β : Type*} [Fintype β]
    (Q₀ a b : β → ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    {r q₀ q : ℝ} (hr : 0 < r) (hmean : ∑ y : β, Q₀ y * (a y - b y) = 0) :
    ∑ y : β, Q₀ y * (canonicalWeight r (a y) (b y) * (q * (a y) ^ r + (1 - q) * (b y) ^ r)) =
    ∑ y : β, Q₀ y * (canonicalWeight r (a y) (b y) * (q₀ * (a y) ^ r + (1 - q₀) * (b y) ^ r)) := by
  have hmul : ∀ y : β, canonicalWeight r (a y) (b y) * ((a y) ^ r - (b y) ^ r) = a y - b y := by
    intro y
    unfold canonicalWeight
    split_ifs with h
    · simp [h]
    · have hne : (a y) ^ r - (b y) ^ r ≠ 0 := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · exact ne_of_lt (sub_neg.mpr (Real.rpow_lt_rpow (ha y) hlt hr))
        · exact ne_of_gt (sub_pos.mpr (Real.rpow_lt_rpow (hb y) hgt hr))
      exact div_mul_cancel₀ _ hne
  have hdiff : ∀ y : β,
      canonicalWeight r (a y) (b y) * (q * (a y) ^ r + (1 - q) * (b y) ^ r) -
      canonicalWeight r (a y) (b y) * (q₀ * (a y) ^ r + (1 - q₀) * (b y) ^ r) =
      (q - q₀) * (a y - b y) := by
    intro y
    have : canonicalWeight r (a y) (b y) * (q * (a y) ^ r + (1 - q) * (b y) ^ r) -
        canonicalWeight r (a y) (b y) * (q₀ * (a y) ^ r + (1 - q₀) * (b y) ^ r) =
        (q - q₀) * (canonicalWeight r (a y) (b y) * ((a y) ^ r - (b y) ^ r)) := by ring
    rw [this, hmul y]
  have hzero : ∑ y : β, Q₀ y *
      (canonicalWeight r (a y) (b y) * (q * (a y) ^ r + (1 - q) * (b y) ^ r) -
       canonicalWeight r (a y) (b y) * (q₀ * (a y) ^ r + (1 - q₀) * (b y) ^ r)) = 0 := by
    simp_rw [hdiff]
    have : ∑ y : β, Q₀ y * ((q - q₀) * (a y - b y)) = (q - q₀) * ∑ y : β, Q₀ y * (a y - b y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, hmean, mul_zero]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hzero
  linarith

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
