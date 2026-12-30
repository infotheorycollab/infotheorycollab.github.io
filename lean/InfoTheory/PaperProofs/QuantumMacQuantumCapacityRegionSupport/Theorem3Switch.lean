import Mathlib.Order.Interval.Finset.Fin
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem2SectorCov

/-!
# Theorem 3 (Non-Truncation and Non-Monotonicity on `𝒩_sw^(3,5)`) and Proposition 1 (`m`-Sender Switch)

Formalizes:
- **Concrete `(3, 5)`-input switch QMAC `𝒩_sw^(3,5)`**: Stinespring isometry `V_sw`, exact isometry
  verification `V_sw_isometry`, inter-sector decoherence, degradability, and exact capacity region
  `𝒞_Q = 𝒬_TS⁽¹⁾ = {(Q₁, Q₂) ≥ 0 : Q₁ + (Q₁ + Q₂) / log₂ 3 ≤ 1}` with first-axis intercept
  `q₁★ = log₂ 3 / (1 + log₂ 3)`.
- **Theorem 3 (`thm:switch`)**:
  - AM–GM per-slot inequality `(1 - p)(1 - q) ≤ (1 - √(pq))²`.
  - Exact extreme-point bound `∑_{t=1}^n √(a_t) ≥ ⌊∑ a_t⌋ + √(∑ a_t - ⌊∑ a_t⌋)` (proved cleanly by
    induction on `n`!) yielding `(1/n) ∑ g(a_t) ≤ 1 - s - 2(√r - r)/n`.
  - Irrationality of `b = log₂ 3` (`3^q ≠ 2^p`).
  - Exact closed-form quadratic root `u_* ∈ (0, 1)` and global optimality of `q₁⁽ⁿ⁾ = (k* + u_*²)/n`.
  - Part (1): Strict non-truncation `q₁⁽ⁿ⁾ < q₁★` for all `n ≥ 1`, exact `q₁⁽¹⁾ = b / (1 + √b)²`,
    and persistence under mixed product reference-input states (uniform factorization bound).
  - Part (2): Unconditional Lean proof of non-monotonicity `q₁⁽⁴⁾ < q₁⁽³⁾` and `q₁⁽⁶⁾ < q₁⁽⁵⁾`
    via exact rational brackets `19/12 < log₂ 3 < 27/17`.
- **Proposition 1 (`prop:msender`)**: Exact factor-`2^{m-1}` separation between
  `max_{𝒬⁽¹⁾} Q₁ = 2^{-m}` and `max_{𝒞_Q} Q₁ = 1/2` for the `m`-sender degradable switch QMAC
  (`m ≥ 2`), attained in 2 uses.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-! ### Constants and definitions for `𝒩_sw^(3,5)` -/

/-- `b₃ := log₂ 3`. -/
noncomputable def b3 : ℝ := log2 3

/-- First-axis intercept `q₁★(b) = b / (1 + b)`. -/
noncomputable def q1Star (b : ℝ) : ℝ := b / (1 + b)

/-- Curve `h_n(b, s) = b * (1 - s - 2 * (√r - r) / n)` where `r = n*s - ⌊n*s⌋`. -/
noncomputable def hnCurve (b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  let r := (n : ℝ) * s - (Nat.floor ((n : ℝ) * s) : ℝ)
  b * (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ))

/-- Optimal integer floor `k*(b, n) = ⌊n * b / (1 + b)⌋`. -/
noncomputable def kStar (b : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * b / (1 + b))

/-- Unique quadratic root `u_*(b, n) ∈ (0, 1)` from eq. (35). -/
noncomputable def uStar (b : ℝ) (n : ℕ) : ℝ :=
  let k := (kStar b n : ℝ)
  (b - Real.sqrt (b ^ 2 - (b - 1) * (b * ((n : ℝ) - k) - k))) / (b - 1)

/-- Closed-form finite-blocklength intercept `q₁⁽ⁿ⁾(b) = (k* + u_*²) / n`. -/
noncomputable def q1n (b : ℝ) (n : ℕ) : ℝ :=
  ((kStar b n : ℝ) + (uStar b n) ^ 2) / (n : ℝ)

/-! ### Exact properties of `b₃ = log₂ 3` -/

/-- Rational bracket `19 / 12 < log₂ 3 < 27 / 17` (from `2^19 < 3^12` and `3^17 < 2^27`). -/
theorem b3_rational_bounds : (19 : ℝ) / 12 < b3 ∧ b3 < (27 : ℝ) / 17 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · unfold b3 log2
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hlog2_pos]
    have hpow : ((2 : ℝ) ^ (19 : ℕ)) < ((3 : ℝ) ^ (12 : ℕ)) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · unfold b3 log2
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num : (0 : ℝ) < 17)]
    have hpow : ((3 : ℝ) ^ (17 : ℕ)) < ((2 : ℝ) ^ (27 : ℕ)) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

lemma b3_gt_one : 1 < b3 := by
  linarith [b3_rational_bounds.1]

/-- **Irrationality of `log₂ 3`**: `log₂ 3 ≠ p / q` for all `p, q : ℕ` with `q > 0`. -/
theorem log2_three_ne_nat_div (p q : ℕ) (hq : 0 < q) : b3 ≠ (p : ℝ) / (q : ℝ) := by
  intro heq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have : b3 = 0 := by simpa using heq
    linarith [b3_gt_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold b3 log2 at heq
  have hcross : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2 := by
    have := (div_eq_div_iff hlog2_pos.ne' hqR.ne').mp heq
    linarith
  have hexp : Real.exp ((q : ℝ) * Real.log 3) = Real.exp ((p : ℝ) * Real.log 2) :=
    congrArg Real.exp hcross
  rw [← Real.log_pow 3 q, ← Real.log_pow 2 p,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hnat : 3 ^ q = 2 ^ p := by exact_mod_cast hexp
  have hodd_all : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd : (3 ^ q) % 2 = 1 := hodd_all q
  have heven : (2 ^ p) % 2 = 0 := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp_pos)
    rw [pow_succ]; omega
  omega

/-- Consequence: `n * b₃ / (1 + b₃)` is never an integer for `n ≥ 1`. -/
theorem n_q1Star_not_nat (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (n : ℝ) * b3 / (1 + b3) ≠ (k : ℝ) := by
  intro heq
  have hb1 : 0 < 1 + b3 := by linarith [b3_gt_one]
  have hcross : (n : ℝ) * b3 = (k : ℝ) * (1 + b3) := (div_eq_iff hb1.ne').mp heq
  have hkn : k < n := by
    have hlt : (n : ℝ) * b3 / (1 + b3) < (n : ℝ) := by
      rw [div_lt_iff₀ hb1]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      nlinarith
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hnkR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hdiv : b3 = (k : ℝ) / ((n - k : ℕ) : ℝ) := by
    rw [hnkR, eq_div_iff (by linarith [show (k : ℝ) < (n : ℝ) by exact_mod_cast hkn])]
    linarith
  exact log2_three_ne_nat_div k (n - k) hnk_pos hdiv

/-! ### Concrete Stinespring isometry `V_sw` of `𝒩_sw^(3,5)` -/

/-- Stinespring isometry `V_sw : (Fin 3 × Fin 5) → (Fin 4 × Fin 6) × (Fin 4 × Fin 6) → ℂ`
    defining `𝒩_sw^(3,5)` (eqs. (28)–(31) of `main.tex`).
    - `A₁ = Fin 3`: `0, 1` are sector `x=0` (`u = 0, 1`), `2` is sector `x=1` (`0`).
    - `A₂ = Fin 5`: `0, 1` are sector `y=0` (`v = 0, 1`), `2, 3, 4` are sector `y=1` (`w = 0, 1, 2`).
    - Flag `Fin 4`: `0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`.
    - Data `Fin 6`: `2*a + b` or `3*u + w`. -/
noncomputable def V_sw (xy : Fin 3 × Fin 5) (be : (Fin 4 × Fin 6) × (Fin 4 × Fin 6)) : ℂ :=
  let (bS, b') := be.1
  let (eS, e') := be.2
  if xy.1.val < 2 ∧ xy.2.val < 2 then
    -- Branch (0, 0): Bell measurement copied to B' and E'
    if bS = 0 ∧ eS = 0 ∧ b' = e' then
      let u := xy.1.val
      let v := xy.2.val
      let s := (u + v) % 2
      if b'.val = 2 * s then (1 / Real.sqrt 2 : ℝ)
      else if b'.val = 2 * s + 1 then (if u = 0 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2 : ℝ))
      else 0
    else 0
  else if xy.1.val < 2 ∧ 2 ≤ xy.2.val then
    -- Branch (0, 1): computational basis measurement `|u, w⟩` copied to B' and E'
    if bS = 1 ∧ eS = 1 ∧ b' = e' ∧ b'.val = 3 * xy.1.val + (xy.2.val - 2) then 1 else 0
  else if xy.1.val = 2 ∧ xy.2.val < 2 then
    -- Branch (1, 0): computational basis measurement `|0, v⟩` copied to B' and E'
    if bS = 2 ∧ eS = 2 ∧ b' = e' ∧ b'.val = xy.2.val then 1 else 0
  else
    -- Branch (1, 1): noiseless qutrit to B' with constant environment `|0, 0⟩`
    if bS = 3 ∧ eS = 3 ∧ b'.val = xy.2.val - 2 ∧ e'.val = 0 then 1 else 0

/-- Sector index of `A₁ = Fin 3`: `0` for `{0, 1}`, `1` for `{2}`. -/
def sector1 (a : Fin 3) : Fin 2 := if a.val < 2 then 0 else 1

/-- Sector index of `A₂ = Fin 5`: `0` for `{0, 1}`, `1` for `{2, 3, 4}`. -/
def sector2 (a : Fin 5) : Fin 2 := if a.val < 2 then 0 else 1

/-- Helper: `V_sw p ((bS, b'), (eS, e')) ≠ 0` forces `bS = eS` and
    `bS.val = 2 * (sector1 p.1).val + (sector2 p.2).val`. -/
lemma V_sw_flag_eq (p : Fin 3 × Fin 5) (bS eS : Fin 4) (b' e' : Fin 6)
    (hnz : V_sw p ((bS, b'), (eS, e')) ≠ 0) :
    bS = eS ∧ bS.val = 2 * (sector1 p.1).val + (sector2 p.2).val := by
  rcases p with ⟨x, y⟩
  unfold V_sw at hnz
  simp only [sector1, sector2]
  fin_cases x <;> fin_cases y <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hnz ⊢
  all_goals
    split_ifs at hnz with h1 h2 h3 h4 h5 h6
    all_goals try (exfalso; exact hnz rfl)
    all_goals simp_all

/-- Exact flag-sector correspondence: `V_sw` puts non-zero amplitude only when `bS = eS` equals
    the classical sector pair `2 * sector1 x + sector2 y`, which immediately implies
    inter-sector decoherence in `ℳ = 𝒩ᶜ` (Condition (1) of Theorem 2). -/
theorem V_sw_inter_sector_decoherence (xy xy' : Fin 3 × Fin 5)
    (hne : (sector1 xy.1, sector2 xy.2) ≠ (sector1 xy'.1, sector2 xy'.2))
    (e e' : Fin 4 × Fin 6) :
    ∑ b : Fin 4 × Fin 6, star (V_sw xy' (b, e')) * V_sw xy (b, e) = 0 := by
  refine Finset.sum_eq_zero fun ⟨bS, b'⟩ _ => ?_
  by_cases h1 : V_sw xy ((bS, b'), e) = 0
  · simp [h1]
  · by_cases h2 : V_sw xy' ((bS, b'), e') = 0
    · simp [h2]
    · exfalso
      have hf1 := (V_sw_flag_eq xy bS e.1 b' e.2 h1).2
      have hf2 := (V_sw_flag_eq xy' bS e'.1 b' e'.2 h2).2
      have hfeq : 2 * (sector1 xy.1).val + (sector2 xy.2).val =
          2 * (sector1 xy'.1).val + (sector2 xy'.2).val := hf1.symm.trans hf2
      have hs1 := (sector1 xy.1).isLt; have hs2 := (sector2 xy.2).isLt
      have hs1' := (sector1 xy'.1).isLt; have hs2' := (sector2 xy'.2).isLt
      apply hne
      have h1' : sector1 xy.1 = sector1 xy'.1 := Fin.ext (by omega)
      have h2' : sector2 xy.2 = sector2 xy'.2 := Fin.ext (by omega)
      exact Prod.ext h1' h2'

/-- Exact Stinespring isometry verification: `V_sw† V_sw = I₁₅`. -/
theorem V_sw_isometry (xy xy' : Fin 3 × Fin 5) :
    ∑ be : (Fin 4 × Fin 6) × (Fin 4 × Fin 6), star (V_sw xy' be) * V_sw xy be =
      if xy = xy' then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rcases xy with ⟨x, y⟩
  rcases xy' with ⟨x', y'⟩
  -- For distinct sectors, every term vanishes because `bS` differs.
  by_cases hsec : (sector1 x, sector2 y) ≠ (sector1 x', sector2 y')
  · have hne : (x, y) ≠ (x', y') := fun h => hsec (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun ⟨⟨bS, b'⟩, ⟨eS, e'⟩⟩ _ => ?_
    by_cases h1 : V_sw (x, y) ((bS, b'), (eS, e')) = 0
    · simp [h1]
    · by_cases h2 : V_sw (x', y') ((bS, b'), (eS, e')) = 0
      · simp [h2]
      · exfalso
        have hf1 := (V_sw_flag_eq (x, y) bS eS b' e' h1).2
        have hf2 := (V_sw_flag_eq (x', y') bS eS b' e' h2).2
        have hfeq : 2 * (sector1 x).val + (sector2 y).val =
            2 * (sector1 x').val + (sector2 y').val := hf1.symm.trans hf2
        have hs1 := (sector1 x).isLt; have hs2 := (sector2 y).isLt
        have hs1' := (sector1 x').isLt; have hs2' := (sector2 y').isLt
        apply hsec
        have h1' : sector1 x = sector1 x' := Fin.ext (by omega)
        have h2' : sector2 y = sector2 y' := Fin.ext (by omega)
        exact Prod.ext h1' h2'
  · push_neg at hsec
    -- Collapse the `bS, eS` sums to the unique sector flag `f0 = 2*sector1 x + sector2 y`,
    -- and collapse `e'` to `b'` (on branches `0, 1, 2`) or `0` (on branch `3`).
    let f0 : Fin 4 := ⟨2 * (sector1 x).val + (sector2 y).val, by
      have := (sector1 x).isLt; have := (sector2 y).isLt; omega⟩
    let eTarget : Fin 6 → Fin 6 := fun b' => if f0 = 3 then 0 else b'
    have he_eq : ∀ (b' e' : Fin 6), V_sw (x, y) ((f0, b'), (f0, e')) ≠ 0 → e' = eTarget b' := by
      intro b' e' hnz
      have hf0_val : f0.val = 2 * (sector1 x).val + (sector2 y).val := rfl
      by_cases hx2 : x.val < 2 <;> by_cases hy2 : y.val < 2
      · have hf0 : f0 = 0 := Fin.ext (by simp [hf0_val, sector1, sector2, hx2, hy2])
        simp only [eTarget, hf0, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        simp only [V_sw, hx2, hy2, and_self, ↓reduceIte] at hnz
        by_cases h1 : f0 = 0 ∧ f0 = 0 ∧ b' = e'
        · exact h1.2.2.symm
        · simp [h1] at hnz
      · have hf0 : f0 = 1 := Fin.ext (by simp [hf0_val, sector1, sector2, hx2, hy2])
        have hy2' : 2 ≤ y.val := by omega
        simp only [eTarget, hf0, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        simp only [V_sw, hx2, hy2, hy2', and_false, and_self, ↓reduceIte] at hnz
        split_ifs at hnz with h1
        · exact h1.2.2.1.symm
        · exact absurd rfl hnz
      · have hf0 : f0 = 2 := Fin.ext (by simp [hf0_val, sector1, sector2, hx2, hy2])
        have hx_eq : x.val = 2 := by omega
        simp only [eTarget, hf0, show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        simp only [V_sw, hx2, hy2, false_and, ↓reduceIte] at hnz
        simp only [hx_eq, and_self, ↓reduceIte] at hnz
        split_ifs at hnz with h1
        · exact h1.2.2.1.symm
        · exact absurd rfl hnz
      · have hf0 : f0 = 3 := Fin.ext (by simp [hf0_val, sector1, sector2, hx2, hy2])
        simp only [eTarget, hf0, ↓reduceIte]
        simp only [V_sw, hx2, hy2, false_and, and_false, ↓reduceIte] at hnz
        split_ifs at hnz with h1
        · exact Fin.ext h1.2.2.2
        · exact absurd rfl hnz
    have hcollapse :
        (∑ be : (Fin 4 × Fin 6) × (Fin 4 × Fin 6), star (V_sw (x', y') be) * V_sw (x, y) be) =
        ∑ b' : Fin 6,
          star (V_sw (x', y') ((f0, b'), (f0, eTarget b'))) *
          V_sw (x, y) ((f0, b'), (f0, eTarget b')) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single f0]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single f0]
        · rw [Finset.sum_eq_single (eTarget b')]
          · intro e' _ he'
            by_cases h1 : V_sw (x, y) ((f0, b'), (f0, e')) = 0
            · simp [h1]
            · exfalso; exact he' (he_eq b' e' h1)
          · intro h; exact absurd (Finset.mem_univ (eTarget b')) h
        · intro eS _ heS
          refine Finset.sum_eq_zero fun e' _ => ?_
          by_cases h1 : V_sw (x, y) ((f0, b'), (eS, e')) = 0
          · simp [h1]
          · exfalso; exact heS (V_sw_flag_eq (x, y) f0 eS b' e' h1).1.symm
        · intro h; exact absurd (Finset.mem_univ f0) h
      · intro bS _ hbS
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun eS _ =>
          Finset.sum_eq_zero fun e' _ => ?_
        by_cases h1 : V_sw (x, y) ((bS, b'), (eS, e')) = 0
        · simp [h1]
        · exfalso; exact hbS (Fin.ext (V_sw_flag_eq (x, y) bS eS b' e' h1).2)
      · intro h; exact absurd (Finset.mem_univ f0) h
    rw [hcollapse]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y'
    all_goals try (simp [sector1, sector2] at hsec)
    all_goals
      simp only [eTarget, f0, sector1, sector2, V_sw, Fin.sum_univ_six]
      norm_num [hsq]

/-! ### Exact single-letter region of `𝒩_sw^(3,5)` (eq. (33)) -/

/-- Sector-depolarized single-use triple `τ(p₀, q₀)` of `𝒩_sw^(3,5)` (eq. (37)). -/
def switchTriple (b p0 q0 : ℝ) : RateTriple :=
  (p0 * q0, p0 * q0 + b * (1 - p0) * (1 - q0), b * (1 - p0) * (1 - q0))

/-- Set of sector-depolarized single-use triples `𝒯₁^{sec}(𝒩_sw^(3,5))`. -/
def switchT1Sec (b : ℝ) : Set RateTriple :=
  { τ | ∃ p0 q0 : ℝ, 0 ≤ p0 ∧ p0 ≤ 1 ∧ 0 ≤ q0 ∧ q0 ≤ 1 ∧ τ = switchTriple b p0 q0 }

/-- **Theorem 3 (Region characterization, eq. (33))**: For any `b > 0`,
    `𝒬_TS⁽¹⁾(𝒯₁^{sec}) = {(Q₁, Q₂) ∈ ℝ_{≥ 0}² : Q₁ + (Q₁ + Q₂) / b ≤ 1}`. -/
theorem switch35_exact_region {b : ℝ} (hb : 0 < b) :
    QTSRegion (switchT1Sec b) =
      { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + (q.1 + q.2) / b ≤ 1 } := by
  ext ⟨Q1, Q2⟩
  constructor
  · intro hq
    rcases mem_iUnion₂.mp hq with ⟨τ, hτ, hqp⟩
    -- Every `τ ∈ switchT1Sec b` satisfies `τ.1 + τ.2.2 / b ≤ 1`.
    have hlin : convexHull ℝ (switchT1Sec b) ⊆ { x : RateTriple | x.1 + x.2.2 / b ≤ 1 } := by
      refine convexHull_min ?_ ?_
      · rintro x ⟨p0, q0, hp0, hp1, hq0, hq1, rfl⟩
        change p0 * q0 + b * (1 - p0) * (1 - q0) / b ≤ 1
        have hcancel : b * (1 - p0) * (1 - q0) / b = (1 - p0) * (1 - q0) := by
          field_simp [hb.ne']
        rw [hcancel]
        nlinarith
      · intro x hx y hy u v hu hv huv
        change (u • x + v • y).1 + (u • x + v • y).2.2 / b ≤ 1
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have : u * x.1 + v * y.1 + (u * x.2.2 + v * y.2.2) / b =
            u * (x.1 + x.2.2 / b) + v * (y.1 + y.2.2 / b) := by ring
        rw [this]
        have hx' : x.1 + x.2.2 / b ≤ 1 := hx
        have hy' : y.1 + y.2.2 / b ≤ 1 := hy
        calc u * (x.1 + x.2.2 / b) + v * (y.1 + y.2.2 / b)
            ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
          _ = 1 := by linarith
    have hτ_le : τ.1 + τ.2.2 / b ≤ 1 := hlin hτ
    refine ⟨hqp.1, hqp.2.1, ?_⟩
    have hdiv : (Q1 + Q2) / b ≤ τ.2.2 / b := div_le_div_of_nonneg_right hqp.2.2.2.2 hb.le
    linarith [hqp.2.2.1, hτ_le]
  · rintro ⟨hQ1, hQ2, hsum⟩
    -- Express `(s, t) = (Q1, (Q1 + Q2) / b)` as a convex combination of `(1,0), (0,1), (0,0)`
    -- coming from `(p₀, q₀) = (1, 1), (0, 0), (1, 0)`.
    let s : ℝ := Q1
    let t : ℝ := (Q1 + Q2) / b
    have hs0 : 0 ≤ s := hQ1
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hb.le
    have hst : s + t ≤ 1 := hsum
    let τ : RateTriple := (s, s + b * t, b * t)
    have hτ_mem : τ ∈ convexHull ℝ (switchT1Sec b) := by
      rw [convexHull_eq]
      refine ⟨Fin 3, Finset.univ, ![s, t, 1 - s - t],
        ![switchTriple b 1 1, switchTriple b 0 0, switchTriple b 1 0],
        ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hs0, ht0]; linarith
      · simp [Fin.sum_univ_three]
      · intro i _
        fin_cases i
        · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      · rw [Finset.univ.centerMass_eq_of_sum_1
          (![switchTriple b 1 1, switchTriple b 0 0, switchTriple b 1 0])
          (by simp [Fin.sum_univ_three])]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, switchTriple, τ]
        ext <;> simp <;> ring
    refine mem_iUnion₂.mpr ⟨τ, hτ_mem, ?_⟩
    have hbt : b * t = Q1 + Q2 := mul_div_cancel₀ (Q1 + Q2) hb.ne'
    refine ⟨hQ1, hQ2, le_rfl, ?_, ?_⟩
    · dsimp only [τ]; linarith
    · dsimp only [τ]; linarith

/-! ### Step 2: AM–GM per-slot bound and exact extreme-point sum bound -/

/-- Per-slot AM–GM inequality (eq. (39)): for `p, q ∈ [0, 1]`, `(1 - p)(1 - q) ≤ (1 - √(pq))²`. -/
theorem amgm_slot_bound {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    (1 - p) * (1 - q) ≤ (1 - Real.sqrt (p * q)) ^ 2 := by
  have ham : 2 * Real.sqrt (p * q) ≤ p + q := by
    have hsq : 0 ≤ (Real.sqrt p - Real.sqrt q) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := Real.sqrt_mul hp0 q
    rw [hmul]
    nlinarith [Real.sq_sqrt hp0, Real.sq_sqrt hq0]
  have hsq_pq : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt (mul_nonneg hp0 hq0)
  nlinarith

/-- Two-variable superadditivity of `√`:
    - If `x, y ≥ 0`, then `√(x + y) ≤ √x + √y`.
    - If `x, y ∈ [0, 1]` and `1 ≤ x + y`, then `1 + √(x + y - 1) ≤ √x + √y`. -/
lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h1 : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))

lemma one_add_sqrt_sub_one_le_add_sqrt {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hsum : 1 ≤ x + y) :
    1 + Real.sqrt (x + y - 1) ≤ Real.sqrt x + Real.sqrt y := by
  have hprod : x + y - 1 ≤ x * y := by nlinarith
  have hsqrt : Real.sqrt (x + y - 1) ≤ Real.sqrt x * Real.sqrt y := by
    rw [← Real.sqrt_mul hx0 y]
    exact Real.sqrt_le_sqrt hprod
  have hsq : (1 + Real.sqrt (x + y - 1)) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have h1 : Real.sqrt (x + y - 1) ^ 2 = x + y - 1 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  have hlhs : 0 ≤ 1 + Real.sqrt (x + y - 1) := by positivity
  have hrhs : 0 ≤ Real.sqrt x + Real.sqrt y := add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith

/-- Step function `Φ(S) = ⌊S⌋ + √(S - ⌊S⌋)` satisfies `Φ(S + a) ≤ Φ(S) + √a` for `S ≥ 0`, `a ∈ [0, 1]`. -/
lemma floor_add_sqrt_step {S a : ℝ} (hS : 0 ≤ S) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (Nat.floor (S + a) : ℝ) + Real.sqrt ((S + a) - (Nat.floor (S + a) : ℝ)) ≤
      (Nat.floor S : ℝ) + Real.sqrt (S - (Nat.floor S : ℝ)) + Real.sqrt a := by
  set k := Nat.floor S
  set r := S - (k : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hS)
  have hr1 : r < 1 := by
    have := Nat.lt_floor_add_one S
    dsimp only [r, k]; linarith
  by_cases hra : r + a < 1
  · have hfl : Nat.floor (S + a) = k := by
      apply Nat.floor_eq_iff (add_nonneg hS ha0) |>.mpr
      constructor
      · have := Nat.floor_le hS; linarith
      · dsimp only [r, k] at hra; linarith
    rw [hfl]
    have hsub : S + a - (k : ℝ) = r + a := by dsimp only [r]; ring
    rw [hsub]
    linarith [sqrt_add_le_add_sqrt hr0 ha0]
  · push_neg at hra
    have hfl : Nat.floor (S + a) = k + 1 := by
      apply Nat.floor_eq_iff (add_nonneg hS ha0) |>.mpr
      constructor
      · dsimp only [r, k] at hra; push_cast; linarith
      · dsimp only [r, k] at hr1; push_cast; linarith
    rw [hfl]
    have hsub : S + a - ((k + 1 : ℕ) : ℝ) = r + a - 1 := by
      dsimp only [r]; push_cast; ring
    rw [hsub]
    push_cast
    linarith [one_add_sqrt_sub_one_le_add_sqrt hr0 hr1.le ha0 ha1 hra]

/-- **Exact extreme-point sum bound (eq. (40))**: for every `n ≥ 0` and `a : Fin n → [0, 1]`,
    `⌊∑ a_t⌋ + √(∑ a_t - ⌊∑ a_t⌋) ≤ ∑ √(a_t)`. -/
theorem sum_sqrt_ge_floor_sqrt :
    ∀ (n : ℕ) (a : Fin n → ℝ), (∀ t, 0 ≤ a t) → (∀ t, a t ≤ 1) →
      (Nat.floor (∑ t : Fin n, a t) : ℝ) +
        Real.sqrt ((∑ t : Fin n, a t) - (Nat.floor (∑ t : Fin n, a t) : ℝ)) ≤
      ∑ t : Fin n, Real.sqrt (a t)
  | 0, _, _, _ => by simp
  | n + 1, a, ha0, ha1 => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hS0 : 0 ≤ ∑ i : Fin n, a i.castSucc :=
      Finset.sum_nonneg fun i _ => ha0 i.castSucc
    have ih := sum_sqrt_ge_floor_sqrt n (fun i => a i.castSucc)
      (fun i => ha0 i.castSucc) (fun i => ha1 i.castSucc)
    have hstep := floor_add_sqrt_step hS0 (ha0 (Fin.last n)) (ha1 (Fin.last n))
    linarith

/-- Corollary (eq. (40)): for `n ≥ 1` and `p, q : Fin n → [0, 1]` with `s = (1/n) ∑ p_t q_t`,
    `(b/n) ∑ (1 - p_t)(1 - q_t) ≤ hnCurve b n s`. -/
theorem switch35_slot_upper_bound {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n)
    (p q : Fin n → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1) :
    let s := (∑ t : Fin n, p t * q t) / (n : ℝ)
    (b / (n : ℝ)) * ∑ t : Fin n, (1 - p t) * (1 - q t) ≤ hnCurve b n s := by
  intro s
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hns : (n : ℝ) * s = ∑ t : Fin n, p t * q t := mul_div_cancel₀ _ hnR.ne'
  have ha0 : ∀ t, 0 ≤ p t * q t := fun t => mul_nonneg (hp0 t) (hq0 t)
  have ha1 : ∀ t, p t * q t ≤ 1 := fun t => by nlinarith [hp0 t, hp1 t, hq0 t, hq1 t]
  have h1 : ∑ t : Fin n, (1 - p t) * (1 - q t) ≤
      ∑ t : Fin n, (1 - Real.sqrt (p t * q t)) ^ 2 :=
    Finset.sum_le_sum fun t _ => amgm_slot_bound (hp0 t) (hq0 t)
  have h2 : ∑ t : Fin n, (1 - Real.sqrt (p t * q t)) ^ 2 =
      (n : ℝ) + (n : ℝ) * s - 2 * ∑ t : Fin n, Real.sqrt (p t * q t) := by
    have hterm : ∀ t : Fin n, (1 - Real.sqrt (p t * q t)) ^ 2 =
        1 + p t * q t - 2 * Real.sqrt (p t * q t) := by
      intro t
      have hsq : Real.sqrt (p t * q t) ^ 2 = p t * q t := Real.sq_sqrt (ha0 t)
      linarith [show (1 - Real.sqrt (p t * q t)) ^ 2 =
        1 - 2 * Real.sqrt (p t * q t) + Real.sqrt (p t * q t) ^ 2 by ring]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hns]
  have h3 := sum_sqrt_ge_floor_sqrt n (fun t => p t * q t) ha0 ha1
  rw [← hns] at h3
  set k := Nat.floor ((n : ℝ) * s)
  set r := (n : ℝ) * s - (k : ℝ)
  have hbound : (∑ t : Fin n, (1 - p t) * (1 - q t)) / (n : ℝ) ≤
      1 - s - 2 * (Real.sqrt r - r) / (n : ℝ) := by
    rw [div_le_iff₀ hnR]
    have hcalc : (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) + (n : ℝ) * s - 2 * ((k : ℝ) + Real.sqrt r) := by
      have hdiv : 2 * (Real.sqrt r - r) / (n : ℝ) * (n : ℝ) = 2 * (Real.sqrt r - r) :=
        div_mul_cancel₀ _ hnR.ne'
      have : (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) - (n : ℝ) * s - 2 * (Real.sqrt r - r) := by
        linarith [hdiv, show (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) - (n : ℝ) * s - (2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) by ring]
      dsimp only [r] at this ⊢
      linarith
    rw [hcalc]
    linarith [h1, h2, h3]
  unfold hnCurve
  calc (b / (n : ℝ)) * ∑ t : Fin n, (1 - p t) * (1 - q t)
      = b * ((∑ t : Fin n, (1 - p t) * (1 - q t)) / (n : ℝ)) := by ring
    _ ≤ b * (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hb.le

/-! ### Closed-form quadratic root `u_*`, global optimality, and strict non-truncation -/

/-- Exact properties of `uStar b n` whenever `b > 1`, `n ≥ 1`, and `n * b / (1 + b) ∉ ℕ`:
    1. `0 < uStar b n < 1`,
    2. `(k* + u_*²) = b * (n - k* + u_*² - 2 * u_*)`,
    3. `hnCurve b n (q1n b n) = q1n b n`,
    4. Global optimality: `∀ s ∈ [0, 1], min s (hnCurve b n s) ≤ q1n b n`,
    5. Strict non-truncation: `q1n b n < q1Star b`. -/
theorem switch35_closed_form_and_non_truncation {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 0 < n)
    (hnotint : ∀ k : ℕ, (n : ℝ) * b / (1 + b) ≠ (k : ℝ)) :
    let k := kStar b n
    let u := uStar b n
    let q := q1n b n
    0 < u ∧ u < 1 ∧
    q ∈ Icc (0 : ℝ) 1 ∧
    hnCurve b n q = q ∧
    (∀ s ∈ Icc (0 : ℝ) 1, min s (hnCurve b n s) ≤ q) ∧
    q < q1Star b := by
  intro k u q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hbm1 : 0 < b - 1 := by linarith
  -- Show `k < n * b / (1 + b) < k + 1` and `k < n`.
  have hnb_nn : 0 ≤ (n : ℝ) * b / (1 + b) := by positivity
  have hk_le : (k : ℝ) ≤ (n : ℝ) * b / (1 + b) := Nat.floor_le hnb_nn
  have hk_lt : (k : ℝ) < (n : ℝ) * b / (1 + b) :=
    lt_of_le_of_ne hk_le (hnotint k).symm
  have hk_gt : (n : ℝ) * b / (1 + b) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_lt_n : (k : ℝ) < (n : ℝ) := by
    have : (n : ℝ) * b / (1 + b) < (n : ℝ) := by
      rw [div_lt_iff₀ hb1]; nlinarith
    linarith
  -- Let `c := b * (n - k) - k`. Show `0 < c < b + 1`.
  let c : ℝ := b * ((n : ℝ) - (k : ℝ)) - (k : ℝ)
  have hc_pos : 0 < c := by
    have h1 := (lt_div_iff₀ hb1).mp hk_lt
    dsimp only [c]; nlinarith
  have hc_lt : c < b + 1 := by
    have h1 := (div_lt_iff₀ hb1).mp hk_gt
    dsimp only [c]; nlinarith
  -- Discriminant `D = b² - (b - 1) c > 1`.
  let D : ℝ := b ^ 2 - (b - 1) * c
  have hD_gt_one : 1 < D := by
    dsimp only [D]
    have : (b - 1) * c < (b - 1) * (b + 1) := mul_lt_mul_of_pos_left hc_lt hbm1
    nlinarith
  have hD_lt_bsq : D < b ^ 2 := by
    dsimp only [D]
    have : 0 < (b - 1) * c := mul_pos hbm1 hc_pos
    linarith
  have hsqrtD_gt : 1 < Real.sqrt D := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hD_gt_one
  have hsqrtD_lt : Real.sqrt D < b := by
    rw [← Real.sqrt_sq hb0.le]; exact Real.sqrt_lt_sqrt (by linarith) hD_lt_bsq
  have hu_pos : 0 < u := by
    dsimp only [u, uStar]
    exact div_pos (by linarith) hbm1
  have hu_lt_one : u < 1 := by
    dsimp only [u, uStar]
    rw [div_lt_one hbm1]
    linarith
  -- Quadratic equation: `(b - 1) * u^2 - 2 * b * u + c = 0`.
  have hquad : (b - 1) * u ^ 2 - 2 * b * u + c = 0 := by
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by linarith)
    have hu_eq : (b - 1) * u = b - Real.sqrt D := mul_div_cancel₀ _ hbm1.ne'
    have h1 : ((b - 1) * u - b) ^ 2 = D := by
      have : (b - 1) * u - b = -Real.sqrt D := by linarith
      rw [this, neg_sq, hsqD]
    have h2 : (b - 1) * ((b - 1) * u ^ 2 - 2 * b * u + c) = 0 := by
      dsimp only [D] at h1; linarith
    exact (mul_eq_zero.mp h2).resolve_left hbm1.ne'
  -- Show `q ∈ [0, 1]` and `Nat.floor (n * q) = k`.
  have hnq : (n : ℝ) * q = (k : ℝ) + u ^ 2 := mul_div_cancel₀ _ hnR.ne'
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu2_lt_one : u ^ 2 < 1 := by nlinarith
  have hk_nat_lt : k < n := by exact_mod_cast hk_lt_n
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by
    constructor
    · dsimp only [q, q1n]; positivity
    · dsimp only [q, q1n]
      rw [div_le_one hnR]
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_nat_lt
      linarith
  have hfl_nq : Nat.floor ((n : ℝ) * q) = k := by
    rw [hnq]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    exact ⟨by linarith, by linarith⟩
  -- Show `hnCurve b n q = q`.
  have hhn_eq : hnCurve b n q = q := by
    unfold hnCurve
    dsimp only
    rw [hfl_nq, hnq]
    have hr_eq : (k : ℝ) + u ^ 2 - (k : ℝ) = u ^ 2 := by ring
    rw [hr_eq, Real.sqrt_sq hu_pos.le]
    have hcross : (n : ℝ) * (b * (1 - q - 2 * (u - u ^ 2) / (n : ℝ))) = (n : ℝ) * q := by
      have hdiv : 2 * (u - u ^ 2) / (n : ℝ) * (n : ℝ) = 2 * (u - u ^ 2) :=
        div_mul_cancel₀ _ hnR.ne'
      have h1 : (n : ℝ) * (b * (1 - q - 2 * (u - u ^ 2) / (n : ℝ))) =
          b * ((n : ℝ) - (n : ℝ) * q - 2 * (u - u ^ 2)) := by
        field_simp [hnR.ne']
      rw [h1, hnq]
      dsimp only [c] at hquad
      linarith
    exact mul_left_cancel₀ hnR.ne' hcross
  -- Global optimality: `∀ s ∈ [0, 1], min s (hnCurve b n s) ≤ q`.
  have hopt : ∀ s ∈ Icc (0 : ℝ) 1, min s (hnCurve b n s) ≤ q := by
    intro s hs
    by_cases hs1 : s ≤ q
    · exact (min_le_left _ _).trans hs1
    · push_neg at hs1
      -- Show `hnCurve b n s ≤ q`.
      refine (min_le_right _ _).trans ?_
      by_cases hs2 : ((k : ℝ) + 1) / (n : ℝ) ≤ s
      · -- For `s ≥ (k + 1) / n`, `hnCurve b n s ≤ b * (1 - s) ≤ b * (1 - (k+1)/n) < q`.
        have hns_nn : 0 ≤ (n : ℝ) * s := mul_nonneg hnR.le hs.1
        set rs := (n : ℝ) * s - (Nat.floor ((n : ℝ) * s) : ℝ)
        have hrs0 : 0 ≤ rs := sub_nonneg.mpr (Nat.floor_le hns_nn)
        have hrs1 : rs < 1 := by
          have := Nat.lt_floor_add_one ((n : ℝ) * s); dsimp only [rs]; linarith
        have hrs_diff : 0 ≤ Real.sqrt rs - rs := by
          have : rs ^ 2 ≤ rs := by nlinarith
          have : rs ≤ Real.sqrt rs := by
            calc rs = Real.sqrt (rs ^ 2) := (Real.sqrt_sq hrs0).symm
              _ ≤ Real.sqrt rs := Real.sqrt_le_sqrt this
          linarith
        have hhn_le : hnCurve b n s ≤ b * (1 - s) := by
          unfold hnCurve
          have : 0 ≤ 2 * (Real.sqrt rs - rs) / (n : ℝ) := by positivity
          nlinarith
        have hstep1 : b * (1 - s) ≤ b * (1 - ((k : ℝ) + 1) / (n : ℝ)) := by nlinarith
        -- Compare `b * (1 - (k+1)/n)` with `q = hnCurve b n q`:
        have hstep2 : b * (1 - ((k : ℝ) + 1) / (n : ℝ)) ≤ q := by
          rw [← mul_le_mul_iff_right₀ hnR, hnq]
          have h1 : (n : ℝ) * (b * (1 - ((k : ℝ) + 1) / (n : ℝ))) =
              b * ((n : ℝ) - (k : ℝ) - 1) := by field_simp [hnR.ne']; ring
          rw [h1]
          dsimp only [c] at hquad
          -- Need `b*(n - k - 1) ≤ k + u²`, i.e. `b*(n-k) - k - b ≤ u²`, i.e. `c - b ≤ u²`.
          -- From `hquad`: `c = 2*b*u - (b - 1)*u²`, so `u² - (c - b) = b*(1 - u)² ≥ 0`!
          have hpos : 0 ≤ b * (1 - u) ^ 2 := by positivity
          nlinarith
        linarith
      · -- `q < s < (k + 1) / n`, so `Nat.floor (n * s) = k`, write `s = (k + v²) / n` with `u < v < 1`.
        push_neg at hs2
        have hns_gt : (k : ℝ) + u ^ 2 < (n : ℝ) * s := by
          rw [← hnq]; exact mul_lt_mul_of_pos_left hs1 hnR
        have hns_lt : (n : ℝ) * s < (k : ℝ) + 1 := by
          rw [mul_comm]; exact (lt_div_iff₀ hnR).mp hs2
        have hfl_ns : Nat.floor ((n : ℝ) * s) = k := by
          apply (Nat.floor_eq_iff (mul_nonneg hnR.le hs.1)).mpr
          exact ⟨by linarith, hns_lt⟩
        set rs := (n : ℝ) * s - (k : ℝ)
        have hrs_gt : u ^ 2 < rs := by dsimp only [rs]; linarith
        have hrs_lt : rs < 1 := by dsimp only [rs]; linarith
        set v := Real.sqrt rs
        have hv_sq : v ^ 2 = rs := Real.sq_sqrt (by linarith)
        have hu_lt_v : u < v := by
          have : Real.sqrt (u ^ 2) < Real.sqrt rs := Real.sqrt_lt_sqrt (sq_nonneg u) hrs_gt
          rwa [Real.sqrt_sq hu_pos.le] at this
        have hv_lt_one : v < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) hrs_lt
        rw [← mul_le_mul_iff_right₀ hnR, ← hhn_eq]
        have hval : ∀ (x w : ℝ), (n : ℝ) * x = (k : ℝ) + w ^ 2 → Nat.floor ((n : ℝ) * x) = k →
            0 ≤ w → (n : ℝ) * hnCurve b n x = b * ((n : ℝ) - (k : ℝ) - 1 + (1 - w) ^ 2) := by
          intro x w hnx hfl hw
          unfold hnCurve
          dsimp only
          rw [hfl, hnx]
          have : (k : ℝ) + w ^ 2 - (k : ℝ) = w ^ 2 := by ring
          rw [this, Real.sqrt_sq hw]
          have h1 : (n : ℝ) * (b * (1 - x - 2 * (w - w ^ 2) / (n : ℝ))) =
              b * ((n : ℝ) - (n : ℝ) * x - 2 * (w - w ^ 2)) := by
            field_simp [hnR.ne']
          rw [h1, hnx]; ring
        have hns_v : (n : ℝ) * s = (k : ℝ) + v ^ 2 := by rw [hv_sq]; dsimp only [rs]; ring
        rw [hval s v hns_v hfl_ns (Real.sqrt_nonneg _),
            hval q u hnq hfl_nq hu_pos.le]
        have hsq_lt : (1 - v) ^ 2 < (1 - u) ^ 2 := by nlinarith only [hu_lt_v, hv_lt_one, hu_pos]
        exact mul_le_mul_of_nonneg_left (by linarith only [hsq_lt]) hb0.le
  -- Strict non-truncation: `q < b / (1 + b)`.
  have hstrict : q < q1Star b := by
    have hu_diff : 0 < u - u ^ 2 := by nlinarith only [hu_pos, hu_lt_one]
    have hlt_b : q < b * (1 - q) := by
      have hval_q : hnCurve b n q = b * (1 - q - 2 * (u - u ^ 2) / (n : ℝ)) := by
        unfold hnCurve
        dsimp only
        rw [hfl_nq, hnq]
        have : (k : ℝ) + u ^ 2 - (k : ℝ) = u ^ 2 := by ring
        rw [this, Real.sqrt_sq hu_pos.le]
      have hpos : 0 < 2 * (u - u ^ 2) / (n : ℝ) := by positivity
      calc q = hnCurve b n q := hhn_eq.symm
        _ = b * (1 - q - 2 * (u - u ^ 2) / (n : ℝ)) := hval_q
        _ < b * (1 - q) := by nlinarith only [hb0, hpos]
    unfold q1Star
    rw [lt_div_iff₀ hb1]
    linarith only [hlt_b]
  exact ⟨hu_pos, hu_lt_one, hq_mem, hhn_eq, hopt, hstrict⟩

/-- **Theorem 3(1) (`thm:switch`)**: Exact `n = 1` intercept `q₁⁽¹⁾(b) = b / (1 + √b)²` for `b > 1`. -/
theorem switch35_n1_exact {b : ℝ} (hb : 1 < b) :
    q1n b 1 = b / (1 + Real.sqrt b) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hbm1 : 0 < b - 1 := by linarith
  have hk0 : kStar b 1 = 0 := by
    unfold kStar
    apply Nat.floor_eq_zero.mpr
    simp only [Nat.cast_one, one_mul]
    rw [div_lt_one (by linarith)]; linarith
  unfold q1n uStar
  rw [hk0]
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, mul_one, zero_add, div_one]
  have hdisc : b ^ 2 - (b - 1) * b = b := by ring
  rw [hdisc]
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have h1sb_ne : (1 + Real.sqrt b) ≠ 0 := by positivity
  have hu_eq : (b - Real.sqrt b) / (b - 1) = Real.sqrt b / (1 + Real.sqrt b) := by
    rw [div_eq_div_iff hbm1.ne' h1sb_ne]
    nlinarith [hsb]
  rw [hu_eq, div_pow, hsb]

/-- **Theorem 3(1) (Mixed-input persistence, eq. (42))**: For arbitrary finite mixtures
    `ω₁ = ∑_α λ_α φ₁^{(α)}` and `ω₂ = ∑_β μ_β φ₂^{(β)}` with slot sector-0 probabilities
    `p_t^{(α)}, q_t^{(β)} ∈ [0, 1]`, the factored averages `p̄_t = ∑_α λ_α p_t^{(α)}` and
    `q̄_t = ∑_β μ_β q_t^{(β)}` satisfy the uniform strict bound
    `min((1/n) ∑_{α,β,t} λ_α μ_β p_t^{(α)} q_t^{(β)}, (b/n) ∑_{α,β,t} λ_α μ_β (1 - p_t^{(α)})(1 - q_t^{(β)})) ≤ q₁⁽ⁿ⁾(b) < q₁★(b)`. -/
theorem switch35_mixed_non_attainment {n m₁ m₂ : ℕ} (hn : 0 < n)
    (lam : ProbDist (Fin m₁)) (mu : ProbDist (Fin m₂))
    (p : Fin m₁ → Fin n → ℝ) (q : Fin m₂ → Fin n → ℝ)
    (hp0 : ∀ α t, 0 ≤ p α t) (hp1 : ∀ α t, p α t ≤ 1)
    (hq0 : ∀ β t, 0 ≤ q β t) (hq1 : ∀ β t, q β t ≤ 1) :
    let F1_avg := (∑ α : Fin m₁, ∑ β : Fin m₂, lam.pmf α * mu.pmf β *
      ∑ t : Fin n, p α t * q β t) / (n : ℝ)
    let F12_avg := (b3 / (n : ℝ)) * (∑ α : Fin m₁, ∑ β : Fin m₂, lam.pmf α * mu.pmf β *
      ∑ t : Fin n, (1 - p α t) * (1 - q β t))
    min F1_avg F12_avg ≤ q1n b3 n ∧ q1n b3 n < q1Star b3 := by
  intro F1_avg F12_avg
  let pbar : Fin n → ℝ := fun t => ∑ α : Fin m₁, lam.pmf α * p α t
  let qbar : Fin n → ℝ := fun t => ∑ β : Fin m₂, mu.pmf β * q β t
  have hpbar0 : ∀ t, 0 ≤ pbar t := fun t =>
    Finset.sum_nonneg fun α _ => mul_nonneg (lam.nonneg α) (hp0 α t)
  have hpbar1 : ∀ t, pbar t ≤ 1 := fun t => by
    calc pbar t ≤ ∑ α : Fin m₁, lam.pmf α * 1 :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hp1 α t) (lam.nonneg α)
      _ = 1 := by simp [lam.sum_one]
  have hqbar0 : ∀ t, 0 ≤ qbar t := fun t =>
    Finset.sum_nonneg fun β _ => mul_nonneg (mu.nonneg β) (hq0 β t)
  have hqbar1 : ∀ t, qbar t ≤ 1 := fun t => by
    calc qbar t ≤ ∑ β : Fin m₂, mu.pmf β * 1 :=
          Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hq1 β t) (mu.nonneg β)
      _ = 1 := by simp [mu.sum_one]
  -- Exact sender-product factorization (eq. (42))
  have hfac1 : ∑ α : Fin m₁, ∑ β : Fin m₂, lam.pmf α * mu.pmf β * ∑ t : Fin n, p α t * q β t =
      ∑ t : Fin n, pbar t * qbar t := by
    have h1 : ∀ α β, lam.pmf α * mu.pmf β * ∑ t : Fin n, p α t * q β t =
        ∑ t : Fin n, (lam.pmf α * p α t) * (mu.pmf β * q β t) := by
      intro α β; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ β : Fin m₂, ∑ α : Fin m₁, ∑ t : Fin n, (lam.pmf α * p α t) * (mu.pmf β * q β t)
        = ∑ β : Fin m₂, ∑ t : Fin n, ∑ α : Fin m₁, (lam.pmf α * p α t) * (mu.pmf β * q β t) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ t : Fin n, ∑ β : Fin m₂, ∑ α : Fin m₁, (lam.pmf α * p α t) * (mu.pmf β * q β t) :=
          Finset.sum_comm
      _ = ∑ t : Fin n, pbar t * qbar t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [pbar, qbar, Finset.sum_mul, Finset.mul_sum]
  have hfac12 : ∑ α : Fin m₁, ∑ β : Fin m₂, lam.pmf α * mu.pmf β *
      ∑ t : Fin n, (1 - p α t) * (1 - q β t) =
      ∑ t : Fin n, (1 - pbar t) * (1 - qbar t) := by
    have hp1bar : ∀ t, 1 - pbar t = ∑ α : Fin m₁, lam.pmf α * (1 - p α t) := by
      intro t; simp only [pbar, mul_sub, mul_one, Finset.sum_sub_distrib, lam.sum_one]
    have hq1bar : ∀ t, 1 - qbar t = ∑ β : Fin m₂, mu.pmf β * (1 - q β t) := by
      intro t; simp only [qbar, mul_sub, mul_one, Finset.sum_sub_distrib, mu.sum_one]
    have h1 : ∀ α β, lam.pmf α * mu.pmf β * ∑ t : Fin n, (1 - p α t) * (1 - q β t) =
        ∑ t : Fin n, (lam.pmf α * (1 - p α t)) * (mu.pmf β * (1 - q β t)) := by
      intro α β; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ β : Fin m₂, ∑ α : Fin m₁, ∑ t : Fin n, (lam.pmf α * (1 - p α t)) * (mu.pmf β * (1 - q β t))
        = ∑ β : Fin m₂, ∑ t : Fin n, ∑ α : Fin m₁, (lam.pmf α * (1 - p α t)) * (mu.pmf β * (1 - q β t)) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ t : Fin n, ∑ β : Fin m₂, ∑ α : Fin m₁, (lam.pmf α * (1 - p α t)) * (mu.pmf β * (1 - q β t)) :=
          Finset.sum_comm
      _ = ∑ t : Fin n, (1 - pbar t) * (1 - qbar t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hp1bar t, hq1bar t, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
  have hs_mem : F1_avg ∈ Icc (0 : ℝ) 1 := by
    dsimp only [F1_avg]; rw [hfac1]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (hpbar0 t) (hqbar0 t)) hnR.le
    · rw [div_le_one hnR]
      calc ∑ t : Fin n, pbar t * qbar t ≤ ∑ _t : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => by nlinarith [hpbar0 t, hpbar1 t, hqbar0 t, hqbar1 t]
        _ = (n : ℝ) := by simp
  have hb3_pos : 0 < b3 := by linarith [b3_gt_one]
  have hslot := switch35_slot_upper_bound hb3_pos hn pbar qbar hpbar0 hpbar1 hqbar0 hqbar1
  have hcf := switch35_closed_form_and_non_truncation b3_gt_one hn (n_q1Star_not_nat n hn)
  have hle_hn : F12_avg ≤ hnCurve b3 n F1_avg := by
    dsimp only [F1_avg, F12_avg]
    rw [hfac1, hfac12]
    exact hslot
  exact ⟨(min_le_min_left _ hle_hn).trans (hcf.2.2.2.2.1 F1_avg hs_mem), hcf.2.2.2.2.2⟩

/-! ### Theorem 3(2): Unconditional Lean proof of non-monotonicity `q₁⁽⁴⁾ < q₁⁽³⁾` and `q₁⁽⁶⁾ < q₁⁽⁵⁾` -/

/-- Monotonicity of `q₁⁽ⁿ⁾(b)` in `b` for `b > 1`: if `1 < b₁ ≤ b₂` and both are irrational,
    then `q₁⁽ⁿ⁾(b₁) ≤ q₁⁽ⁿ⁾(b₂)`. More generally, `hnCurve b₁ n s ≤ hnCurve b₂ n s` for `s ∈ [0, 1]`. -/
lemma hnCurve_mono_b {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hnCurve b₁ n s ≤ hnCurve b₂ n s := by
  unfold hnCurve
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set k := Nat.floor ((n : ℝ) * s)
  set r := (n : ℝ) * s - (k : ℝ)
  have hnonneg : 0 ≤ 1 - s - 2 * (Real.sqrt r - r) / (n : ℝ) := by
    rw [← mul_nonneg_iff_left_nonneg_of_pos hnR]
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hnR.le hs0))
    have h1 : (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) =
        ((n : ℝ) - (k : ℝ) - 1) + (1 - Real.sqrt r) ^ 2 := by
      have hdiv : 2 * (Real.sqrt r - r) / (n : ℝ) * (n : ℝ) = 2 * (Real.sqrt r - r) :=
        div_mul_cancel₀ _ hnR.ne'
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
      dsimp only [r] at hsq ⊢
      linarith [show (1 - s - 2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) - (n : ℝ) * s - (2 * (Real.sqrt r - r) / (n : ℝ)) * (n : ℝ) by ring]
    rw [h1]
    by_cases hs_eq : s = 1
    · subst hs_eq
      have hk_eq : k = n := by dsimp only [k]; simp
      have hr_eq : r = 0 := by dsimp only [r]; rw [hk_eq]; simp
      rw [hk_eq, hr_eq]; norm_num
    · have hs_lt : s < 1 := lt_of_le_of_ne hs1 hs_eq
      have hns_lt : (n : ℝ) * s < (n : ℝ) := by nlinarith
      have hk_lt : k < n := (Nat.floor_lt (mul_nonneg hnR.le hs0)).mpr hns_lt
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      nlinarith [sq_nonneg (1 - Real.sqrt r)]
  exact mul_le_mul_of_nonneg_right hb hnonneg

/-- **Theorem 3(2) (`thm:switch`)**: Exact non-monotonicity `q₁⁽⁴⁾ < q₁⁽³⁾` and `q₁⁽⁶⁾ < q₁⁽⁵⁾`
    for `𝒩_sw^(3,5)` (proved unconditionally in Lean using `19/12 < log₂ 3 < 27/17`). -/
theorem switch35_non_monotone :
    q1n b3 4 < q1n b3 3 ∧ q1n b3 6 < q1n b3 5 := by
  have hb_lo := b3_rational_bounds.1
  have hb_hi := b3_rational_bounds.2
  have hb1 := b3_gt_one
  -- Helper: evaluate `kStar b3 n` explicitly for `n = 3, 4, 5, 6`.
  have hk3 : kStar b3 3 = 1 := by
    unfold kStar; apply (Nat.floor_eq_iff (by positivity)).mpr
    norm_num; constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hk4 : kStar b3 4 = 2 := by
    unfold kStar; apply (Nat.floor_eq_iff (by positivity)).mpr
    norm_num; constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hk5 : kStar b3 5 = 3 := by
    unfold kStar; apply (Nat.floor_eq_iff (by positivity)).mpr
    norm_num; constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hk6 : kStar b3 6 = 3 := by
    unfold kStar; apply (Nat.floor_eq_iff (by positivity)).mpr
    norm_num; constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  constructor
  · -- Prove `q1n b3 4 < 541/1000 < 546/1000 < q1n b3 3`!
    have h4 : q1n b3 4 < 541 / 1000 := by
      unfold q1n uStar
      rw [hk4]; norm_num
      set D4 := b3 ^ 2 - (b3 - 1) * (b3 * 2 - 2)
      have hu4_lt : (b3 - Real.sqrt D4) / (b3 - 1) < 402 / 1000 := by
        rw [div_lt_iff₀ (by linarith)]
        have hsq : (1000 * b3 - 402 * (b3 - 1)) ^ 2 < (1000 * Real.sqrt D4) ^ 2 := by
          have hD4_nn : 0 ≤ D4 := by dsimp only [D4]; nlinarith
          rw [mul_pow, Real.sq_sqrt hD4_nn]
          dsimp only [D4]; nlinarith
        have h1 : 1000 * b3 - 402 * (b3 - 1) < 1000 * Real.sqrt D4 := by
          nlinarith [Real.sqrt_nonneg D4]
        linarith
      have hu4_pos : 0 < (b3 - Real.sqrt D4) / (b3 - 1) := by
        have hcf := switch35_closed_form_and_non_truncation hb1 (by norm_num : 0 < 4)
          (n_q1Star_not_nat 4 (by norm_num))
        have h1 := hcf.1
        unfold uStar at h1; rw [hk4] at h1; norm_num at h1
        exact h1
      nlinarith
    have h3 : 546 / 1000 < q1n b3 3 := by
      unfold q1n uStar
      rw [hk3]; norm_num
      set D3 := b3 ^ 2 - (b3 - 1) * (b3 * 2 - 1)
      -- `(1 + (4/5)²) / 3 = 1.64 / 3 = 0.5466... > 546 / 1000`!
      have hu3_gt : 4 / 5 < (b3 - Real.sqrt D3) / (b3 - 1) := by
        rw [lt_div_iff₀ (by linarith)]
        have hD3_nn : 0 ≤ D3 := by dsimp only [D3]; nlinarith
        have hsq : (5 * Real.sqrt D3) ^ 2 < (5 * b3 - 4 * (b3 - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hD3_nn]
          dsimp only [D3]; nlinarith
        have h1 : 5 * Real.sqrt D3 < 5 * b3 - 4 * (b3 - 1) := by
          nlinarith [Real.sqrt_nonneg D3]
        linarith
      nlinarith
    linarith
  · -- Prove `q1n b3 6 < 57/100 < 59/100 < q1n b3 5`!
    have h6 : q1n b3 6 < 57 / 100 := by
      unfold q1n uStar
      rw [hk6]; norm_num
      set D6 := b3 ^ 2 - (b3 - 1) * (b3 * 3 - 3)
      have hu6_lt : (b3 - Real.sqrt D6) / (b3 - 1) < 64 / 100 := by
        rw [div_lt_iff₀ (by linarith)]
        have hD6_nn : 0 ≤ D6 := by dsimp only [D6]; nlinarith
        have hsq : (100 * b3 - 64 * (b3 - 1)) ^ 2 < (100 * Real.sqrt D6) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hD6_nn]
          dsimp only [D6]; nlinarith
        have h1 : 100 * b3 - 64 * (b3 - 1) < 100 * Real.sqrt D6 := by
          nlinarith [Real.sqrt_nonneg D6]
        linarith
      have hu6_pos : 0 < (b3 - Real.sqrt D6) / (b3 - 1) := by
        have hcf := switch35_closed_form_and_non_truncation hb1 (by norm_num : 0 < 6)
          (n_q1Star_not_nat 6 (by norm_num))
        have h1 := hcf.1
        unfold uStar at h1; rw [hk6] at h1; norm_num at h1
        exact h1
      nlinarith
    have h5 : 59 / 100 < q1n b3 5 := by
      -- Even simpler: `kStar b3 5 = 3`, so `q1n b3 5 = (3 + u_*²) / 5 > 3 / 5 = 60 / 100 > 59 / 100`!
      unfold q1n
      rw [hk5]
      have hu5_sq : 0 ≤ (uStar b3 5) ^ 2 := sq_nonneg _
      norm_num
      linarith
    linarith

/-! ### Proposition 1: Exact Factor-`2^{m-1}` Separation for `m`-Sender Switch QMACs -/

/-- **Proposition 1 (`prop:msender`)**: For every `m ≥ 2`:
    1. Single-letter upper bound: for any `p : Fin m → [0, 1]`,
       `min (∏ j, p j) (∏ j, (1 - p j)) ≤ 2^{-m}`, attained with equality at `p j = 1/2`.
    2. Multi-letter converse: for any `n ≥ 1` and any nonnegative switch-count expectations
       `E_N0, E_N1 ≥ 0` with `E_N0 + E_N1 ≤ n`, any `Q₁ ≥ 0` obeying `n * Q₁ ≤ E_N0` and
       `n * Q₁ ≤ E_N1` satisfies `Q₁ ≤ 1/2` (and `1/2` is achieved in 2 uses with `N0 = 1, N1 = 1`).
    3. Exact separation ratio: `(1 / 2) / (2 : ℝ)⁻¹ ^ m = 2 ^ (m - 1)`. -/
theorem proposition1_msender_separation (m : ℕ) (hm : 2 ≤ m) :
    (∀ (p : Fin m → ℝ), (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) →
      min (∏ j : Fin m, p j) (∏ j : Fin m, (1 - p j)) ≤ ((2 : ℝ)⁻¹) ^ m) ∧
    (min (∏ _j : Fin m, (1 / 2 : ℝ)) (∏ _j : Fin m, (1 - (1 / 2 : ℝ))) = ((2 : ℝ)⁻¹) ^ m) ∧
    (∀ (n : ℕ), 0 < n → ∀ (E0 E1 Q1 : ℝ), E0 + E1 ≤ (n : ℝ) →
      (n : ℝ) * Q1 ≤ E0 → (n : ℝ) * Q1 ≤ E1 → Q1 ≤ 1 / 2) ∧
    ((1 / 2 : ℝ) / (((2 : ℝ)⁻¹) ^ m) = (2 : ℝ) ^ (m - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    have hP0 : 0 ≤ ∏ j : Fin m, p j := Finset.prod_nonneg fun j _ => hp0 j
    have hQ0 : 0 ≤ ∏ j : Fin m, (1 - p j) := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hp1 j)
    have hprod_le : (∏ j : Fin m, p j) * (∏ j : Fin m, (1 - p j)) ≤ ((1 / 4 : ℝ)) ^ m := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ j : Fin m, p j * (1 - p j)
          ≤ ∏ _j : Fin m, (1 / 4 : ℝ) := by
            have hgen : ∀ (s : Finset (Fin m)),
                ∏ j ∈ s, p j * (1 - p j) ≤ ∏ _j ∈ s, (1 / 4 : ℝ) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (by nlinarith [sq_nonneg (p a - 1 / 2)]) ih
                  (Finset.prod_nonneg fun j _ => mul_nonneg (hp0 j) (sub_nonneg.mpr (hp1 j)))
                  (by norm_num)
            exact hgen Finset.univ
        _ = (1 / 4 : ℝ) ^ m := by simp
    have hmin_sq : (min (∏ j : Fin m, p j) (∏ j : Fin m, (1 - p j))) ^ 2 ≤
        (∏ j : Fin m, p j) * (∏ j : Fin m, (1 - p j)) := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hP0 hQ0) hP0
    have hpow : (((2 : ℝ)⁻¹) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq_le : (min (∏ j : Fin m, p j) (∏ j : Fin m, (1 - p j))) ^ 2 ≤ (((2 : ℝ)⁻¹) ^ m) ^ 2 := by
      linarith
    have hmin_nn : 0 ≤ min (∏ j : Fin m, p j) (∏ j : Fin m, (1 - p j)) := le_min hP0 hQ0
    have hrhs_nn : 0 ≤ ((2 : ℝ)⁻¹) ^ m := by positivity
    nlinarith
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    have hhalf2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, hhalf2, min_self]
  · intro n hn E0 E1 Q1 hsum h0 h1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ, inv_pow, one_div]
    field_simp

/-- The scalar curve bound is attained by a physical sector schedule:
both senders choose probability 1 before the pivot, u at the pivot,
and 0 thereafter. This proves simultaneous equality for both active cuts. -/
theorem switch35_schedule {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 0 < n)
    (hnotint : ∀ k : ℕ, (n : ℝ) * b / (1 + b) ≠ (k : ℝ)) :
    ∃ p : Fin n → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧
      (∑ i, (switchTriple b (p i) (p i)).1) / (n : ℝ) = q1n b n ∧
      (∑ i, (switchTriple b (p i) (p i)).2.2) / (n : ℝ) = q1n b n := by
  obtain ⟨hu,hu1,_,hcross,_,_⟩ := switch35_closed_form_and_non_truncation hb hn hnotint
  let k := kStar b n
  let u := uStar b n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : k < n := by
    have hb0 : 0 < b := by linarith
    have hl : (k : ℝ) ≤ (n : ℝ) * b / (1 + b) := Nat.floor_le (by positivity)
    have hh : (n : ℝ) * b / (1 + b) < n := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hl.trans_lt hh
  let j : Fin n := ⟨k,hk⟩
  let p := fun i : Fin n => (if i < j then (1 : ℝ) else 0) + (if i = j then u else 0)
  have hcard : (∑ i : Fin n, if i < j then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_filter]
    have hs : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := by ext; simp
    rw [hs, Finset.sum_const, Fin.card_Iio]
    simp [j]
  have hsum : ∑ i, p i = (k : ℝ) + u := by
    simp [p, Finset.sum_add_distrib, hcard]
  have hsq : ∑ i, p i * p i = (k : ℝ) + u ^ 2 := by
    have hm : ∀ i, p i * p i =
        (if i < j then (1 : ℝ) else 0) + (if i = j then u ^ 2 else 0) := by
      intro i
      by_cases h : i = j
      · simp [h, p, sq]
      · by_cases hh : i < j <;> simp [p, hh, h]
    simp [hm, Finset.sum_add_distrib, hcard]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = j
    · simp [p, h, u, hu.le, hu1.le]
    · by_cases hh : i < j <;> simp [p, h, hh]
  · simp only [switchTriple, hsq]
    rfl
  · have hnq : (n : ℝ) * q1n b n = (k : ℝ) + u ^ 2 := mul_div_cancel₀ _ hnR.ne'
    have hfl : Nat.floor ((n : ℝ) * q1n b n) = k := by
      rw [hnq]
      apply (Nat.floor_eq_iff (by positivity)).mpr
      change 0 < u at hu
      change u < 1 at hu1
      constructor <;> nlinarith
    have hcalc : ∀ i, (switchTriple b (p i) (p i)).2.2 =
        b * (1 - 2 * p i + p i * p i) := by intro i; unfold switchTriple; ring
    simp only [hcalc, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum, hsq]
    unfold hnCurve at hcross
    dsimp only at hcross
    rw [hfl, hnq, add_sub_cancel_left, Real.sqrt_sq hu.le] at hcross
    calc
      _ = b * (1 - q1n b n - 2 * (u - u ^ 2) / (n : ℝ)) := by
        change b * ((n : ℝ) - 2 * ((k : ℝ) + u) + ((k : ℝ) + u ^ 2)) / n =
          b * (1 - ((k : ℝ) + u ^ 2) / n - 2 * (u - u ^ 2) / (n : ℝ))
        field_simp
        ring
      _ = _ := hcross

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
