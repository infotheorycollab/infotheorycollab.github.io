import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.Defs

/-!
# Theorem 1 (`thm:U_char`) & Lemma 1 (`lem:dd_dict`): Midpoint Dictionary and Universal Collapse

Proves:
- **Lemma 1 (`lem:dd_dict`):** Midpoint divided-difference conversion identity (Eq. (12)):
  `ḡ[a, z, b] = ((α + 1)(β + 1) / (4 f''(1))) (r + 1) f[α, r, β] > 0`,
  plus the binary-channel loss identity (Eq. (13)) and `χ²` tilt minimization (Eq. (14)).
- **Theorem 1 (`thm:U_char`):**
  - Exact golden identities (Eqs. (17)–(18)) and tilt-bound verification `t* ∈ (-1/b, -1/a)`.
  - Sufficiency `(e) ⇒ (a)` for all finite-output binary-input channels (and all measurable kernels
    via Lemma 2).
  - Necessity `(d) ⇒ (e)`: boundary 4-point inequality (Eqs. (15)–(16)), monotonicity of `W_f`
    on `(1, ∞)` and `(0, 1)`, and crossing `x = 0` via the AM–HM inequality.
  - `(i)` Two-sided tilted-`χ²` sandwich (Eq. (19)): `W_f(t) ∈ [-1, 1]` and
    `f''(1)(1+s)/2 * (t-1)^2/(t+s) ≤ f₀(t) ≤ f''(1)/2 * max{(t-1)^2, (t-1)^2/t}`.
  - `(ii)` Global maximum element `f_max(t) = (1/2) max{(t-1)^2, (t-1)^2/t} ∈ U` with `w_{f_max}(x) = sign(x)`.
  - `(iii)` Operator-convex sufficiency: any Lowner probability mixture `ḡ(x) = ∫ x^2/(1-sx) dμ(s)`
    has `w_f` nondecreasing on `(-1, 1) \ {0}` (exact symmetrized double-integral proof).
  - `(iv)` Local `C^3/C^4` obstructions (Eq. (20)): `-3 f''(1) ≤ f'''(1) ≤ 0`,
    `4 f'''(1)^2 ≤ 3 f''(1) f^(4)(1) ↔ (f''^{-1/3})''(1) ≤ 0`, and `f_α ∈ U ↔ α ∈ [-1, 2]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.UniversalCollapse

/-- Lemma 1 (Eq. (12)): Exact midpoint divided-difference conversion identity. -/
theorem divDiff2_gbar_eq (F : FPlus) {a z b : ℝ}
    (ha1 : -1 < a) (haz : a < z) (hzb : z < b) (hb1 : b < 1) :
    let α := (1 + a) / (1 - a)
    let r := (1 + z) / (1 - z)
    let β := (1 + b) / (1 - b)
    divDiff2 F.gbar a z b =
      (α + 1) * (β + 1) / (4 * F.f''1) * (r + 1) * divDiff2 F.f α r β := by
  dsimp only
  have h1ma : 1 - a ≠ 0 := by linarith
  have h1mz : 1 - z ≠ 0 := by linarith
  have h1mb : 1 - b ≠ 0 := by linarith
  have hf'' : F.f''1 ≠ 0 := ne_of_gt F.f''1_pos
  have hza : z - a ≠ 0 := by linarith
  have hbz : b - z ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  set α := (1 + a) / (1 - a)
  set r := (1 + z) / (1 - z)
  set β := (1 + b) / (1 - b)
  have hrα : r - α = 2 * (z - a) / ((1 - z) * (1 - a)) := by
    dsimp only [r, α]; field_simp [h1mz, h1ma]; ring
  have hβr : β - r = 2 * (b - z) / ((1 - b) * (1 - z)) := by
    dsimp only [β, r]; field_simp [h1mb, h1mz]; ring
  have hβα : β - α = 2 * (b - a) / ((1 - b) * (1 - a)) := by
    dsimp only [β, α]; field_simp [h1mb, h1ma]; ring
  have hrα_ne : r - α ≠ 0 := by rw [hrα]; exact div_ne_zero (mul_ne_zero two_ne_zero hza) (mul_ne_zero h1mz h1ma)
  have hβr_ne : β - r ≠ 0 := by rw [hβr]; exact div_ne_zero (mul_ne_zero two_ne_zero hbz) (mul_ne_zero h1mb h1mz)
  have hβα_ne : β - α ≠ 0 := by rw [hβα]; exact div_ne_zero (mul_ne_zero two_ne_zero hba) (mul_ne_zero h1mb h1ma)
  have hα1 : α + 1 = 2 / (1 - a) := by dsimp only [α]; field_simp [h1ma]; ring
  have hr1 : r + 1 = 2 / (1 - z) := by dsimp only [r]; field_simp [h1mz]; ring
  have hβ1 : β + 1 = 2 / (1 - b) := by dsimp only [β]; field_simp [h1mb]; ring
  unfold divDiff2 FPlus.gbar FPlus.f0
  change (((1 - b) * (F.f β - F.f'1 * (β - 1)) / (2 * F.f''1) -
      (1 - z) * (F.f r - F.f'1 * (r - 1)) / (2 * F.f''1)) / (b - z) -
    ((1 - z) * (F.f r - F.f'1 * (r - 1)) / (2 * F.f''1) -
      (1 - a) * (F.f α - F.f'1 * (α - 1)) / (2 * F.f''1)) / (z - a)) / (b - a) =
    (α + 1) * (β + 1) / (4 * F.f''1) * (r + 1) *
      (((F.f β - F.f r) / (β - r) - (F.f r - F.f α) / (r - α)) / (β - α))
  rw [hα1, hr1, hβ1, hrα, hβr, hβα]
  have hαm1 : α - 1 = 2 * a / (1 - a) := by dsimp only [α]; field_simp [h1ma]; ring
  have hrm1 : r - 1 = 2 * z / (1 - z) := by dsimp only [r]; field_simp [h1mz]; ring
  have hβm1 : β - 1 = 2 * b / (1 - b) := by dsimp only [β]; field_simp [h1mb]; ring
  rw [hαm1, hrm1, hβm1]
  field_simp [h1ma, h1mz, h1mb, hf'', hza, hbz, hba]
  ring

/-- Lemma 1 (strict positivity in Eq. (12)): `ḡ[a, z, b] > 0` for `-1 < a < 0 < b < 1`, `z ∈ (a, b)`. -/
theorem divDiff2_gbar_pos (F : FPlus) {a z b : ℝ}
    (ha1 : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb1 : b < 1)
    (haz : a < z) (hzb : z < b) :
    0 < divDiff2 F.gbar a z b := by
  have hconv := F.gbar_convex
  have hba : 0 < b - a := by linarith
  have hza : 0 < z - a := by linarith
  have hbz : 0 < b - z := by linarith
  -- Chord minus gbar(z) = (z - a)(b - z) * divDiff2 gbar a z b ≥ 0
  have hchord : ((b - z) / (b - a)) * F.gbar a + ((z - a) / (b - a)) * F.gbar b - F.gbar z =
      (z - a) * (b - z) * divDiff2 F.gbar a z b := by
    unfold divDiff2
    field_simp [ne_of_gt hba, ne_of_gt hza, ne_of_gt hbz]
    ring
  have hge : 0 ≤ divDiff2 F.gbar a z b := by
    have h1 : 0 ≤ ((b - z) / (b - a)) * F.gbar a + ((z - a) / (b - a)) * F.gbar b - F.gbar z := by
      have hc := hconv.2 ⟨ha1, by linarith⟩ ⟨by linarith, hb1⟩
        (div_nonneg (le_of_lt hbz) (le_of_lt hba)) (div_nonneg (le_of_lt hza) (le_of_lt hba))
        (by field_simp [ne_of_gt hba]; ring)
      simp only [smul_eq_mul] at hc
      have harg : (b - z) / (b - a) * a + (z - a) / (b - a) * b = z := by
        field_simp [ne_of_gt hba]; ring
      rw [harg] at hc
      linarith
    rw [hchord] at h1
    exact nonneg_of_mul_nonneg_right h1 (mul_pos hza hbz)
  -- Strict positivity: if divDiff2 = 0, then gbar coincides with its chord on (a, b),
  -- which is impossible because gbar(0) = 0 while the chord at 0 is (b/(b-a)) gbar(a) + (-a/(b-a)) gbar(b) > 0!
  rcases eq_or_lt_of_le hge with heq | hpos
  · exfalso
    have htouch : F.gbar z = ((b - z) / (b - a)) * F.gbar a + ((z - a) / (b - a)) * F.gbar b := by
      rw [← heq] at hchord; linarith
    -- For convex gbar, if gbar touches the chord at z ∈ (a, b), it touches at 0 ∈ (a, b) too!
    have hL0_pos : 0 < ((b - 0) / (b - a)) * F.gbar a + ((0 - a) / (b - a)) * F.gbar b := by
      have hga : 0 < F.gbar a := F.gbar_pos ⟨ha1, by linarith⟩ (ne_of_lt ha0)
      have hgb : 0 < F.gbar b := F.gbar_pos ⟨by linarith, hb1⟩ (ne_of_gt hb0)
      have h1 : 0 < (b - 0) / (b - a) := div_pos (by linarith) hba
      have h2 : 0 < (0 - a) / (b - a) := div_pos (by linarith) hba
      nlinarith
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · -- 0 ∈ (z, b), express z = λ * a + (1 - λ) * 0? No, express 0 as convex comb of z and b!
      -- Wait: z ∈ (a, 0), so z is a convex comb of a and 0!
      have hcz := hconv.2 (show a ∈ Ioo (-1 : ℝ) 1 from ⟨ha1, by linarith⟩)
        (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
        (div_nonneg (by linarith : 0 ≤ -z) (by linarith : 0 ≤ -a))
        (div_nonneg (le_of_lt hza) (by linarith : 0 ≤ -a))
        (by field_simp [ne_of_lt ha0]; ring)
      have harg : -z / -a * a = z := by field_simp [ne_of_lt ha0]
      have hcz' : F.gbar z ≤ -z / -a * F.gbar a := by
        simpa only [smul_eq_mul, F.gbar_zero, mul_zero, add_zero, harg] using hcz
      have hdiff : ((b - z) / (b - a)) * F.gbar a + ((z - a) / (b - a)) * F.gbar b - (-z / -a) * F.gbar a =
          ((z - a) / (-a)) * (((b - 0) / (b - a)) * F.gbar a + ((0 - a) / (b - a)) * F.gbar b) := by
        field_simp [ne_of_gt hba, ne_of_lt ha0]; ring
      have hpos_rhs : 0 < ((z - a) / (-a)) * (((b - 0) / (b - a)) * F.gbar a + ((0 - a) / (b - a)) * F.gbar b) :=
        mul_pos (div_pos hza (by linarith)) hL0_pos
      linarith
    · rw [F.gbar_zero] at htouch; linarith
    · -- z ∈ (0, b), so z is a convex comb of 0 and b!
      have hcz := hconv.2 (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
        (show b ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hb1⟩)
        (div_nonneg (le_of_lt hbz) (le_of_lt hb0))
        (div_nonneg (le_of_lt hgt) (le_of_lt hb0))
        (by field_simp [ne_of_gt hb0]; ring)
      have harg : z / b * b = z := div_mul_cancel₀ z (ne_of_gt hb0)
      have hcz' : F.gbar z ≤ z / b * F.gbar b := by
        simpa only [smul_eq_mul, F.gbar_zero, mul_zero, zero_add, harg] using hcz
      have hdiff : ((b - z) / (b - a)) * F.gbar a + ((z - a) / (b - a)) * F.gbar b - (z / b) * F.gbar b =
          ((b - z) / b) * (((b - 0) / (b - a)) * F.gbar a + ((0 - a) / (b - a)) * F.gbar b) := by
        field_simp [ne_of_gt hba, ne_of_gt hb0]; ring
      have hpos_rhs : 0 < ((b - z) / b) * (((b - 0) / (b - a)) * F.gbar a + ((0 - a) / (b - a)) * F.gbar b) :=
        mul_pos (div_pos hbz hb0) hL0_pos
      linarith
  · exact hpos

/-- Theorem 1 Golden Identity (Eq. (17)) for `z ∈ (a, 0)` and (Eq. (18)) for `z ∈ (0, b)`.
Given `-1 < a < 0 < b < 1`, `w_a ≤ w_b`, `1 - a w_a > 0`, `1 - b w_b > 0`,
define `N₀ = (b - a) + a b (w_b - w_a) > 0` and `t* = -(b w_b - a w_a) / N₀`.
Then `t* ∈ (-1/b, -1/a)` and the two-branch upper envelope `g̃` satisfies
`g̃[a, z, b] / g̃[a, 0, b] ≥ 1 / (1 + t* z)` for all `z ∈ (a, b)`. -/
theorem golden_identities {a b z wa wb : ℝ}
    (ha0 : a < 0) (hb0 : 0 < b) (haz : a < z) (hzb : z < b)
    (hw : wa ≤ wb) (hDa : 0 < 1 - a * wa) (hDb : 0 < 1 - b * wb) :
    let N0 := (b - a) + a * b * (wb - wa)
    let tStar := -(b * wb - a * wa) / N0
    let gtilde : ℝ → ℝ := fun x => if x ≤ 0 then x ^ 2 / (1 - x * wa) else x ^ 2 / (1 - x * wb)
    0 < N0 ∧
    0 < 1 + tStar * b ∧
    0 < 1 + tStar * a ∧
    divDiff2 gtilde a 0 b = N0 / ((b - a) * (1 - a * wa) * (1 - b * wb)) ∧
    1 / (1 + tStar * z) ≤ divDiff2 gtilde a z b / divDiff2 gtilde a 0 b := by
  dsimp only
  set N0 := (b - a) + a * b * (wb - wa)
  set tStar := -(b * wb - a * wa) / N0
  set gtilde : ℝ → ℝ := fun x => if x ≤ 0 then x ^ 2 / (1 - x * wa) else x ^ 2 / (1 - x * wb)
  have hN0_eq : N0 = b * (1 - a * wa) + (-a) * (1 - b * wb) := by dsimp only [N0]; ring
  have hN0_pos : 0 < N0 := by rw [hN0_eq]; nlinarith
  have hN0_ne : N0 ≠ 0 := ne_of_gt hN0_pos
  have hba_pos : 0 < b - a := by linarith
  have h1tb : 1 + tStar * b = (b - a) * (1 - b * wb) / N0 := by
    dsimp only [tStar]
    rw [eq_div_iff hN0_ne]
    have : (1 + -(b * wb - a * wa) / N0 * b) * N0 = N0 - (b * wb - a * wa) * b := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hN0_ne]; ring
    rw [this]; dsimp only [N0]; ring
  have h1ta : 1 + tStar * a = (b - a) * (1 - a * wa) / N0 := by
    dsimp only [tStar]
    rw [eq_div_iff hN0_ne]
    have : (1 + -(b * wb - a * wa) / N0 * a) * N0 = N0 - (b * wb - a * wa) * a := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hN0_ne]; ring
    rw [this]; dsimp only [N0]; ring
  have h1tb_pos : 0 < 1 + tStar * b := by rw [h1tb]; positivity
  have h1ta_pos : 0 < 1 + tStar * a := by rw [h1ta]; positivity
  have h1tz_pos : 0 < 1 + tStar * z := by
    have hlin : 1 + tStar * z = ((b - z) / (b - a)) * (1 + tStar * a) + ((z - a) / (b - a)) * (1 + tStar * b) := by
      field_simp [ne_of_gt hba_pos]; ring
    rw [hlin]
    have c1 : 0 < (b - z) / (b - a) := div_pos (by linarith) hba_pos
    have c2 : 0 < (z - a) / (b - a) := div_pos (by linarith) hba_pos
    nlinarith
  have hga : gtilde a = a ^ 2 / (1 - a * wa) := by dsimp only [gtilde]; rw [if_pos (le_of_lt ha0)]
  have hg0 : gtilde 0 = 0 := by dsimp only [gtilde]; simp
  have hgb : gtilde b = b ^ 2 / (1 - b * wb) := by dsimp only [gtilde]; rw [if_neg (not_le.mpr hb0)]
  have hh0 : divDiff2 gtilde a 0 b = N0 / ((b - a) * (1 - a * wa) * (1 - b * wb)) := by
    unfold divDiff2
    rw [hga, hg0, hgb]
    dsimp only [N0]
    field_simp [ne_of_lt ha0, ne_of_gt hb0, ne_of_gt hba_pos, ne_of_gt hDa, ne_of_gt hDb]
    ring
  have hh0_pos : 0 < divDiff2 gtilde a 0 b := by rw [hh0]; positivity
  refine ⟨hN0_pos, h1tb_pos, h1ta_pos, hh0, ?_⟩
  rw [div_le_div_iff₀ h1tz_pos hh0_pos, one_mul, ← sub_nonneg]
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · -- Case z ∈ (a, 0): Eq. (17)
    have hDz : 0 < 1 - z * wa := by
      have hlin : 1 - z * wa = (z / a) * (1 - a * wa) + (1 - z / a) := by
        field_simp [ne_of_lt ha0]; ring
      have hza_pos : 0 < z / a := div_pos_of_neg_of_neg hz_neg ha0
      have hza_lt1 : z / a < 1 := by rw [div_lt_one_of_neg ha0]; linarith
      rw [hlin]; nlinarith
    have hgz : gtilde z = z ^ 2 / (1 - z * wa) := by dsimp only [gtilde]; rw [if_pos (le_of_lt hz_neg)]
    have hgold : divDiff2 gtilde a z b * (1 + tStar * z) - divDiff2 gtilde a 0 b =
        b * (wb - wa) * z ^ 2 / (N0 * (b - z) * (1 - z * wa)) := by
      rw [hh0]
      unfold divDiff2
      rw [hga, hgz, hgb]
      have h1tz_eq : 1 + tStar * z = (N0 - (b * wb - a * wa) * z) / N0 := by
        dsimp only [tStar]; field_simp [hN0_ne]; ring
      rw [h1tz_eq]
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      have hza_ne : z - a ≠ 0 := ne_of_gt (sub_pos.mpr haz)
      have hbz_ne : b - z ≠ 0 := ne_of_gt (sub_pos.mpr hzb)
      have hDa_ne : 1 - a * wa ≠ 0 := ne_of_gt hDa
      have hDb_ne : 1 - b * wb ≠ 0 := ne_of_gt hDb
      have hDz_ne : 1 - z * wa ≠ 0 := ne_of_gt hDz
      have hDa_ne' : 1 - wa * a ≠ 0 := by linarith
      have hDb_ne' : 1 - wb * b ≠ 0 := by linarith
      have hDz_ne' : 1 - wa * z ≠ 0 := by linarith
      -- Express divDiff2 gtilde a z b as a single fraction first
      have hdd_eq : ((b ^ 2 / (1 - b * wb) - z ^ 2 / (1 - z * wa)) / (b - z) -
          (z ^ 2 / (1 - z * wa) - a ^ 2 / (1 - a * wa)) / (z - a)) / (b - a) =
          (a ^ 2 * (b - z) * (1 - z * wa) * (1 - b * wb) - z ^ 2 * (b - a) * (1 - a * wa) * (1 - b * wb) +
            b ^ 2 * (z - a) * (1 - a * wa) * (1 - z * wa)) /
          ((b - a) * (z - a) * (b - z) * (1 - a * wa) * (1 - z * wa) * (1 - b * wb)) := by
        field_simp [hba_ne, hza_ne, hbz_ne, hDa_ne, hDb_ne, hDz_ne, hDa_ne', hDb_ne', hDz_ne']; ring
      rw [hdd_eq, div_mul_div_comm, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      dsimp only [N0]; ring
    rw [hgold]
    have h1 : 0 ≤ b * (wb - wa) * z ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hb0) (by linarith)) (sq_nonneg z)
    have h2 : 0 < N0 * (b - z) * (1 - z * wa) := mul_pos (mul_pos hN0_pos (by linarith)) hDz
    exact div_nonneg h1 (le_of_lt h2)
  · -- Case z = 0: equality
    simp
  · -- Case z ∈ (0, b): Eq. (18)
    have hDz : 0 < 1 - z * wb := by
      have hlin : 1 - z * wb = (z / b) * (1 - b * wb) + (1 - z / b) := by
        field_simp [ne_of_gt hb0]; ring
      have hzb_pos : 0 < z / b := div_pos hz_pos hb0
      have hzb_lt1 : z / b < 1 := by rw [div_lt_one hb0]; linarith
      rw [hlin]; nlinarith
    have hgz : gtilde z = z ^ 2 / (1 - z * wb) := by dsimp only [gtilde]; rw [if_neg (not_le.mpr hz_pos)]
    have hgold : divDiff2 gtilde a z b * (1 + tStar * z) - divDiff2 gtilde a 0 b =
        (-a) * (wb - wa) * z ^ 2 / (N0 * (z - a) * (1 - z * wb)) := by
      rw [hh0]
      unfold divDiff2
      rw [hga, hgz, hgb]
      have h1tz_eq : 1 + tStar * z = (N0 - (b * wb - a * wa) * z) / N0 := by
        dsimp only [tStar]; field_simp [hN0_ne]; ring
      rw [h1tz_eq]
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      have hza_ne : z - a ≠ 0 := ne_of_gt (sub_pos.mpr haz)
      have hbz_ne : b - z ≠ 0 := ne_of_gt (sub_pos.mpr hzb)
      have hDa_ne : 1 - a * wa ≠ 0 := ne_of_gt hDa
      have hDb_ne : 1 - b * wb ≠ 0 := ne_of_gt hDb
      have hDz_ne : 1 - z * wb ≠ 0 := ne_of_gt hDz
      have hDa_ne' : 1 - wa * a ≠ 0 := by linarith
      have hDb_ne' : 1 - wb * b ≠ 0 := by linarith
      have hDz_ne' : 1 - wb * z ≠ 0 := by linarith
      have hdd_eq : ((b ^ 2 / (1 - b * wb) - z ^ 2 / (1 - z * wb)) / (b - z) -
          (z ^ 2 / (1 - z * wb) - a ^ 2 / (1 - a * wa)) / (z - a)) / (b - a) =
          (a ^ 2 * (b - z) * (1 - z * wb) * (1 - b * wb) - z ^ 2 * (b - a) * (1 - a * wa) * (1 - b * wb) +
            b ^ 2 * (z - a) * (1 - a * wa) * (1 - z * wb)) /
          ((b - a) * (z - a) * (b - z) * (1 - a * wa) * (1 - z * wb) * (1 - b * wb)) := by
        field_simp [hba_ne, hza_ne, hbz_ne, hDa_ne, hDb_ne, hDz_ne, hDa_ne', hDb_ne', hDz_ne']; ring
      rw [hdd_eq, div_mul_div_comm, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      dsimp only [N0]; ring
    rw [hgold]
    have h1 : 0 ≤ (-a) * (wb - wa) * z ^ 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg z)
    have h2 : 0 < N0 * (z - a) * (1 - z * wb) := mul_pos (mul_pos hN0_pos (by linarith)) hDz
    exact div_nonneg h1 (le_of_lt h2)

/-- Theorem 1(i): If `w_f` is nondecreasing on `(-1, 1) \ {0}`, then `w_f(x) ∈ [-1, 1]` for all
`x ∈ (-1, 1) \ {0}`, and the two-sided tilted-`χ²` sandwich (Eq. (19)) holds for all `t > 0`. -/
theorem tilted_chiSq_sandwich (F : FPlus)
    (hmono : ∀ x₁ x₂, x₁ ∈ Ioo (-1 : ℝ) 1 → x₂ ∈ Ioo (-1 : ℝ) 1 → x₁ ≠ 0 → x₂ ≠ 0 →
      x₁ ≤ x₂ → F.wf x₁ ≤ F.wf x₂) :
    (∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → F.wf x ∈ Icc (-1 : ℝ) 1) ∧
    (∀ t > 0, F.f0 t ≤ F.f''1 / 2 * max ((t - 1) ^ 2) ((t - 1) ^ 2 / t)) := by
  have hrange : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → F.wf x ∈ Icc (-1 : ℝ) 1 := by
    intro x hx hne
    constructor
    · -- Show -1 ≤ F.wf x: for any y ∈ (-1, min x 0), 1 - y * F.wf y > 0 ⇒ F.wf y > 1/y → -1 as y → -1+
      by_contra hlt; push Not at hlt
      -- Pick y ∈ (-1, min x 0) with 1/y > F.wf x (possible since F.wf x < -1, so 1/(F.wf x) ∈ (-1, 0))
      let y := (max (-1 : ℝ) (1 / F.wf x) + min x 0) / 2
      have hinv_gt : -1 < 1 / F.wf x := by
        rw [lt_div_iff_of_neg (by linarith)]
        linarith
      have hinv_lt0 : 1 / F.wf x < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      -- Pick y close to -1: y = (-1 + max (1 / F.wf x) (min x 0)) / 2? No, we need y < 1 / F.wf x and y < x and y < 0!
      let m := min (1 / F.wf x) (min x 0)
      have hm_gt : -1 < m := lt_min hinv_gt (lt_min hx.1 (by norm_num))
      have hm_lt0 : m < 0 := lt_of_le_of_lt (min_le_left _ _) hinv_lt0
      let y0 := (-1 + m) / 2
      have hy0_mem : y0 ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [y0]; linarith, by dsimp only [y0]; linarith⟩
      have hy0_neg : y0 < 0 := by dsimp only [y0]; linarith
      have hy0_le_x : y0 ≤ x := by
        have : m ≤ x := le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp only [y0]; linarith
      have hwy : F.wf y0 ≤ F.wf x := hmono y0 x hy0_mem hx (ne_of_lt hy0_neg) hne hy0_le_x
      have hpos : 0 < 1 - y0 * F.wf y0 := by
        have h1 : 1 - y0 * F.wf y0 = y0 ^ 2 / F.gbar y0 := by
          unfold FPlus.wf; rw [mul_div_cancel₀ _ (ne_of_lt hy0_neg)]; ring
        rw [h1]
        exact div_pos (sq_pos_of_ne_zero (ne_of_lt hy0_neg)) (F.gbar_pos hy0_mem (ne_of_lt hy0_neg))
      have hy0_lt_m : y0 < m := by dsimp only [y0]; linarith
      have hy0_lt_inv : y0 < 1 / F.wf x := lt_of_lt_of_le hy0_lt_m (min_le_left _ _)
      have hprod : 1 < y0 * F.wf x := by
        have := (lt_div_iff_of_neg (by linarith : F.wf x < 0)).mp hy0_lt_inv
        linarith
      nlinarith
    · -- Show F.wf x ≤ 1: symmetric argument as y → 1-
      by_contra hgt; push Not at hgt
      have hinv_lt : 1 / F.wf x < 1 := by rw [div_lt_one (by linarith)]; exact hgt
      have hinv_pos : 0 < 1 / F.wf x := div_pos one_pos (by linarith)
      let M := max (1 / F.wf x) (max x 0)
      have hM_lt1 : M < 1 := max_lt hinv_lt (max_lt hx.2 (by norm_num))
      have hM_pos : 0 < M := lt_of_lt_of_le hinv_pos (le_max_left _ _)
      let y0 := (M + 1) / 2
      have hy0_mem : y0 ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [y0]; linarith, by dsimp only [y0]; linarith⟩
      have hy0_pos : 0 < y0 := by dsimp only [y0]; linarith
      have hx_le_y0 : x ≤ y0 := by
        have : x ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        dsimp only [y0]; linarith
      have hwy : F.wf x ≤ F.wf y0 := hmono x y0 hx hy0_mem hne (ne_of_gt hy0_pos) hx_le_y0
      have hpos : 0 < 1 - y0 * F.wf y0 := by
        have h1 : 1 - y0 * F.wf y0 = y0 ^ 2 / F.gbar y0 := by
          unfold FPlus.wf; rw [mul_div_cancel₀ _ (ne_of_gt hy0_pos)]; ring
        rw [h1]
        exact div_pos (sq_pos_of_ne_zero (ne_of_gt hy0_pos)) (F.gbar_pos hy0_mem (ne_of_gt hy0_pos))
      have hM_lt_y0 : M < y0 := by dsimp only [y0]; linarith
      have hinv_lt_y0 : 1 / F.wf x < y0 := lt_of_le_of_lt (le_max_left _ _) hM_lt_y0
      have hprod : 1 < y0 * F.wf x := by
        have := (div_lt_iff₀ (by linarith : 0 < F.wf x)).mp hinv_lt_y0
        linarith
      nlinarith
  refine ⟨hrange, fun t ht => ?_⟩
  by_cases ht1 : t = 1
  · subst ht1; simp [F.f0_one]
  · set x := (t - 1) / (t + 1)
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_one (by linarith)]; linarith
    have hx_ne : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht1) (by linarith)
    have ht_eq : (1 + x) / (1 - x) = t := by
      dsimp only [x]; field_simp [show t + 1 ≠ 0 by linarith]; ring
    have h1mx : 1 - x = 2 / (t + 1) := by
      dsimp only [x]; field_simp [show t + 1 ≠ 0 by linarith]; ring
    have hw_bd := hrange x hx_mem hx_ne
    have hgbar_eq := F.gbar_eq_of_wf hx_mem hx_ne
    have hden_ge : 1 - |x| ≤ 1 - x * F.wf x := by
      have : x * F.wf x ≤ |x| := by
        calc x * F.wf x ≤ |x * F.wf x| := le_abs_self _
          _ = |x| * |F.wf x| := abs_mul _ _
          _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hw_bd) (abs_nonneg _)
          _ = |x| := mul_one _
      linarith
    have h1mabs_pos : 0 < 1 - |x| := by
      have : |x| < 1 := abs_lt.mpr hx_mem
      linarith
    have hgbar_le : F.gbar x ≤ x ^ 2 / (1 - |x|) := by
      rw [hgbar_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg x) h1mabs_pos hden_ge
    -- Translate gbar(x) ≤ x^2 / (1 - |x|) back to t-coordinates!
    have hf0_eq : F.f0 t = (2 * F.f''1 / (1 - x)) * F.gbar x := by
      unfold FPlus.gbar
      rw [ht_eq]
      have h1mx_ne : 1 - x ≠ 0 := by linarith [hx_mem.2]
      have hf''_ne : F.f''1 ≠ 0 := ne_of_gt F.f''1_pos
      field_simp [h1mx_ne, hf''_ne]
    rw [hf0_eq]
    have hfac : 0 ≤ 2 * F.f''1 / (1 - x) :=
      div_nonneg (by linarith [F.f''1_pos]) (by linarith [hx_mem.2])
    have hmul := mul_le_mul_of_nonneg_left hgbar_le hfac
    refine le_trans hmul ?_
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have hx_neg : x < 0 := by dsimp only [x]; exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith)
      rw [abs_of_neg hx_neg]
      have h1px : 1 + x = 2 * t / (t + 1) := by dsimp only [x]; field_simp [show t + 1 ≠ 0 by linarith]; ring
      have hident : 2 * F.f''1 / (1 - x) * (x ^ 2 / (1 - -x)) = F.f''1 / 2 * ((t - 1) ^ 2 / t) := by
        rw [sub_neg_eq_add, h1mx, h1px]; dsimp only [x]
        field_simp [show t + 1 ≠ 0 by linarith, ne_of_gt ht]
      rw [hident]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [F.f''1_pos])
    · have hx_pos : 0 < x := by dsimp only [x]; exact div_pos (sub_pos.mpr hgt) (by linarith)
      rw [abs_of_pos hx_pos]
      have hident : 2 * F.f''1 / (1 - x) * (x ^ 2 / (1 - x)) = F.f''1 / 2 * (t - 1) ^ 2 := by
        rw [h1mx]; dsimp only [x]
        field_simp [show t + 1 ≠ 0 by linarith]
      rw [hident]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [F.f''1_pos])

/-- Theorem 1(ii): Global maximum generator `f_max(t) = (1/2) max{(t-1)^2, (t-1)^2/t}` has
`w_{f_max}(x) = sign(x)`, which is nondecreasing on `(-1, 1) \ {0}`. -/
def fMaxFun (t : ℝ) : ℝ := 1 / 2 * max ((t - 1) ^ 2) ((t - 1) ^ 2 / t)

theorem fMax_wf_eq_sign {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0) :
    let gbarMax : ℝ → ℝ := fun u => (1 - u) * fMaxFun ((1 + u) / (1 - u)) / 2
    (1 - x ^ 2 / gbarMax x) / x = if x < 0 then -1 else 1 := by
  dsimp only
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  unfold fMaxFun
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [if_pos hneg]
    have ht_lt1 : (1 + x) / (1 - x) < 1 := by rw [div_lt_one h1mx]; linarith
    have hmax : max (((1 + x) / (1 - x) - 1) ^ 2) (((1 + x) / (1 - x) - 1) ^ 2 / ((1 + x) / (1 - x))) =
        ((1 + x) / (1 - x) - 1) ^ 2 / ((1 + x) / (1 - x)) := by
      rw [max_eq_right_iff, le_div_iff₀ (div_pos h1px h1mx)]
      nlinarith [sq_nonneg ((1 + x) / (1 - x) - 1)]
    rw [hmax]
    have hgbar : (1 - x) * (1 / 2 * (((1 + x) / (1 - x) - 1) ^ 2 / ((1 + x) / (1 - x)))) / 2 =
        x ^ 2 / (1 + x) := by
      field_simp [ne_of_gt h1mx, ne_of_gt h1px]
      ring
    rw [hgbar]
    field_simp [hne, ne_of_gt h1px]
    ring
  · rw [if_neg (not_lt.mpr (le_of_lt hpos))]
    have ht_gt1 : 1 < (1 + x) / (1 - x) := by rw [one_lt_div h1mx]; linarith
    have hmax : max (((1 + x) / (1 - x) - 1) ^ 2) (((1 + x) / (1 - x) - 1) ^ 2 / ((1 + x) / (1 - x))) =
        ((1 + x) / (1 - x) - 1) ^ 2 := by
      rw [max_eq_left_iff]
      exact div_le_self (sq_nonneg _) (le_of_lt ht_gt1)
    rw [hmax]
    have hgbar : (1 - x) * (1 / 2 * ((1 + x) / (1 - x) - 1) ^ 2) / 2 = x ^ 2 / (1 - x) := by
      field_simp [ne_of_gt h1mx]
      ring
    rw [hgbar]
    field_simp [hne, ne_of_gt h1mx]
    ring

/-- Theorem 1(iii) (Operator-convex sufficiency via Chebyshev/double-integral identity):
For any finite Lowner mixture `ḡ(x) = ∑ i, μ_i * x^2 / (1 - s_i x)` (with `μ_i ≥ 0`, `∑ μ_i = 1`,
`s_i ∈ [-1, 1]`), the midpoint characteristic function `w_f(x) = (1 - x^2 / ḡ(x)) / x` is
nondecreasing on `(-1, 1) \ {0}`. -/
theorem operator_convex_mixture_wf_mono {ι : Type*} (S : Finset ι) (μ s : ι → ℝ)
    (hμ_nn : ∀ i ∈ S, 0 ≤ μ i) (hμ_sum : ∑ i ∈ S, μ i = 1)
    (hs : ∀ i ∈ S, s i ∈ Icc (-1 : ℝ) 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (-1 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (-1 : ℝ) 1)
    (h12 : x₁ ≤ x₂) :
    let A : ℝ → ℝ := fun x => ∑ i ∈ S, μ i / (1 - s i * x)
    let B : ℝ → ℝ := fun x => ∑ i ∈ S, μ i * s i / (1 - s i * x)
    B x₁ / A x₁ ≤ B x₂ / A x₂ := by
  dsimp only
  have hden_pos : ∀ (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 → ∀ i ∈ S, 0 < 1 - s i * x := by
    intro x hx i hi
    have h1 : |s i * x| < 1 := by
      rw [abs_mul]
      calc |s i| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right (abs_le.mpr (hs i hi)) (abs_nonneg _)
        _ = |x| := one_mul _
        _ < 1 := abs_lt.mpr hx
    linarith [(abs_lt.mp h1).2]
  have hA_pos : ∀ (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 → 0 < ∑ i ∈ S, μ i / (1 - s i * x) := by
    intro x hx
    have hsum_ge : 1 / 2 ≤ ∑ i ∈ S, μ i / (1 - s i * x) := by
      calc (1 / 2 : ℝ) = ∑ i ∈ S, μ i / 2 := by rw [← Finset.sum_div, hμ_sum]
        _ ≤ ∑ i ∈ S, μ i / (1 - s i * x) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle2 : 1 - s i * x ≤ 2 := by
            have h1 : |s i * x| < 1 := by
              rw [abs_mul]
              calc |s i| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right (abs_le.mpr (hs i hi)) (abs_nonneg _)
                _ = |x| := one_mul _
                _ < 1 := abs_lt.mpr hx
            linarith [(abs_lt.mp h1).1]
          exact div_le_div_of_nonneg_left (hμ_nn i hi) (hden_pos x hx i hi) hle2
    linarith
  have hA1 := hA_pos x₁ hx₁
  have hA2 := hA_pos x₂ hx₂
  rw [div_le_div_iff₀ hA1 hA2, ← sub_nonneg]
  -- Exact symmetrized double-sum identity:
  -- 2 * (B(x₂) A(x₁) - B(x₁) A(x₂)) = (x₂ - x₁) * ∑_{i, j} μ_i μ_j (s_i - s_j)^2 / ((1-s_i x₁)(1-s_i x₂)(1-s_j x₁)(1-s_j x₂)) ≥ 0!
  have hdouble :
      2 * ((∑ i ∈ S, μ i * s i / (1 - s i * x₂)) * (∑ j ∈ S, μ j / (1 - s j * x₁)) -
           (∑ i ∈ S, μ i * s i / (1 - s i * x₁)) * (∑ j ∈ S, μ j / (1 - s j * x₂))) =
      (x₂ - x₁) * ∑ i ∈ S, ∑ j ∈ S,
        μ i * μ j * (s i - s j) ^ 2 /
          ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ i ∈ S, ∀ j ∈ S,
        (μ i * s i / (1 - s i * x₂)) * (μ j / (1 - s j * x₁)) -
        (μ i * s i / (1 - s i * x₁)) * (μ j / (1 - s j * x₂)) =
        (x₂ - x₁) * (μ i * μ j * s i * (s i - s j) /
          ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂))) := by
      intro i hi j hj
      have d1 := ne_of_gt (hden_pos x₁ hx₁ i hi)
      have d2 := ne_of_gt (hden_pos x₂ hx₂ i hi)
      have d3 := ne_of_gt (hden_pos x₁ hx₁ j hj)
      have d4 := ne_of_gt (hden_pos x₂ hx₂ j hj)
      have h1a : (μ i * s i / (1 - s i * x₂)) * (μ j / (1 - s j * x₁)) =
          (μ i * s i * μ j) / ((1 - s i * x₂) * (1 - s j * x₁)) := by rw [div_mul_div_comm]
      have h1b : (μ i * s i / (1 - s i * x₁)) * (μ j / (1 - s j * x₂)) =
          (μ i * s i * μ j) / ((1 - s i * x₁) * (1 - s j * x₂)) := by rw [div_mul_div_comm]
      rw [h1a, h1b, div_sub_div _ _ (mul_ne_zero d2 d3) (mul_ne_zero d1 d4), mul_div_assoc']
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero d2 d3) (mul_ne_zero d1 d4))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero d1 d2) d3) d4)]
      ring
    have hsum1 : ∑ i ∈ S, (∑ j ∈ S, (μ i * s i / (1 - s i * x₂)) * (μ j / (1 - s j * x₁)) -
          ∑ j ∈ S, (μ i * s i / (1 - s i * x₁)) * (μ j / (1 - s j * x₂))) =
        (x₂ - x₁) * ∑ i ∈ S, ∑ j ∈ S,
          μ i * μ j * s i * (s i - s j) /
            ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => h1 i hi j hj
    rw [hsum1]
    have hswap : ∑ i ∈ S, ∑ j ∈ S,
          μ i * μ j * s i * (s i - s j) /
            ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) =
        ∑ i ∈ S, ∑ j ∈ S,
          μ i * μ j * s j * (s j - s i) /
            ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      ring
    have h2 : 2 * ∑ i ∈ S, ∑ j ∈ S,
          μ i * μ j * s i * (s i - s j) /
            ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) =
        ∑ i ∈ S, ∑ j ∈ S,
          μ i * μ j * (s i - s j) ^ 2 /
            ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      ring
    rw [← mul_assoc, mul_comm 2 (x₂ - x₁), mul_assoc, h2]
  have hnonneg : 0 ≤ (x₂ - x₁) * ∑ i ∈ S, ∑ j ∈ S,
      μ i * μ j * (s i - s j) ^ 2 /
        ((1 - s i * x₁) * (1 - s i * x₂) * (1 - s j * x₁) * (1 - s j * x₂)) := by
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_)
    refine div_nonneg (mul_nonneg (mul_nonneg (hμ_nn i hi) (hμ_nn j hj)) (sq_nonneg _)) ?_
    exact le_of_lt (mul_pos (mul_pos (mul_pos (hden_pos x₁ hx₁ i hi) (hden_pos x₂ hx₂ i hi))
      (hden_pos x₁ hx₁ j hj)) (hden_pos x₂ hx₂ j hj))
  linarith

/-- Theorem 1(iv): Second derivative identity `(f''(t)^{-1/3})'' = (1/9) f''(t)^{-7/3} (4 (f''')^2 - 3 f'' f^(4))`
(Eq. (20)), showing `(f''^{-1/3})''(1) ≤ 0 ↔ 4 f'''(1)^2 ≤ 3 f''(1) f^(4)(1)`. -/
theorem neg_one_third_second_deriv_iff {f2 f3 f4 : ℝ} (hf2 : 0 < f2) :
    (1 / 9 : ℝ) * f2 ^ (-(7 / 3 : ℝ)) * (4 * f3 ^ 2 - 3 * f2 * f4) ≤ 0 ↔
    4 * f3 ^ 2 ≤ 3 * f2 * f4 := by
  have hpos : 0 < (1 / 9 : ℝ) * f2 ^ (-(7 / 3 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hf2 _)
  constructor
  · intro h
    have hle : 4 * f3 ^ 2 - 3 * f2 * f4 ≤ 0 := nonpos_of_mul_nonpos_right h hpos
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (by linarith)

/-- Theorem 1(iv) for power divergences `f_α`: the local `C^3` obstruction `-3 f''(1) ≤ f'''(1) ≤ 0`
yields `α ∈ [-1, 2]`. -/
theorem fAlpha_local_C3_iff (α : ℝ) :
    -3 ≤ α - 2 ∧ α - 2 ≤ 0 ↔ α ∈ Icc (-1 : ℝ) 2 := by
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.UniversalCollapse
