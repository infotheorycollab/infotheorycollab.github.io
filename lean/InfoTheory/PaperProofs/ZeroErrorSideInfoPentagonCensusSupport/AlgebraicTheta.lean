import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.SmallGraphs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Shannon Capacities and Cubic Algebraic Lovász Theta Values (Theorem 2(a)–(c))

This module proves unconditionally (zero cited inputs):
- **Theorem 2(a):** `Θ(Q9) = Θ(Q10) = Θ(Q14) = √5` and `Θ(Q12) = 3`.
- **Theorem 2(b):** Spanning-subgraph chain `Q9 ⊂neq Q10 ⊂neq Q14`, unique root `t_* ∈ (3, 4)`
  of `P₁(t) = t³ - 5t² - 8t + 44`, bracket `t_* ∈ (3.19655759, 3.19655760)`, exact equality
  `ϑ(Q9ᶜ) = ϑ(Q10ᶜ) = ϑ(Q14ᶜ) = t_*`, and `7 / √5 < 3.13050 < t_* < 1 + √5`.
- **Theorem 2(c):** Unique root `4 cos(2π/9) ∈ (3, 4)` of `P₂(t) = t³ - 12t + 8`,
  bracket `(3.06417777, 3.06417778)`, and exact equality `ϑ(Q12ᶜ) = 4 cos(2π/9)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Spanning-subgraph chain `Q9 ↪ Q10 ↪ Q14`, cohomomorphisms, and Theorem 2(a) -/

/-- Spanning-subgraph embedding `φ_{9,10} : Q9 →g Q10` (`c_i ↦ c_{4-i}`, `x ↦ x`, `y ↦ y`). -/
def phi9_10_fun : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 5, 6]

def phi9_10 : Q9 →g Q10 where
  toFun := phi9_10_fun
  map_rel' := by decide

theorem phi9_10_bijective : Function.Bijective phi9_10_fun :=
  Finite.injective_iff_bijective.mp (by decide)

/-- Inverse of `φ_{9,10}` is a cohomomorphism `Q10ᶜ →g Q9ᶜ`. -/
def cohom10_9 : Q10ᶜ →g Q9ᶜ where
  toFun := phi9_10_fun
  map_rel' := by decide

/-- Spanning-subgraph embedding `φ_{10,14} : Q10 →g Q14` (`c_i ↦ c_{2-i}`, `x ↦ x`, `y ↦ y`). -/
def phi10_14_fun : Fin 7 → Fin 7 := ![2, 1, 0, 4, 3, 5, 6]

def phi10_14 : Q10 →g Q14 where
  toFun := phi10_14_fun
  map_rel' := by decide

theorem phi10_14_bijective : Function.Bijective phi10_14_fun :=
  Finite.injective_iff_bijective.mp (by decide)

/-- Inverse of `φ_{10,14}` is a cohomomorphism `Q14ᶜ →g Q10ᶜ`. -/
def cohom14_10 : Q14ᶜ →g Q10ᶜ where
  toFun := phi10_14_fun
  map_rel' := by decide

/-- Cohomomorphism `g9 : Q9ᶜ →g C5ᶜ` sending `(c0..c4, x, y) ↦ (0, 1, 2, 3, 4, 0, 2)`. -/
def cohomQ9_C5 : Q9ᶜ →g (cycleGraph 5)ᶜ where
  toFun := ![0, 1, 2, 3, 4, 0, 2]
  map_rel' := by decide

/-- Induced `C_5` cohomomorphism `C5ᶜ →g Q14ᶜ`. -/
def cohomC5_Q14 : (cycleGraph 5)ᶜ →g Q14ᶜ where
  toFun i := ⟨i.val, by have := ZMod.val_lt i; omega⟩
  map_rel' := by decide

/-- 3-clique cover cohomomorphism `Q12ᶜ →g (⊥ : SimpleGraph (Fin 3))ᶜ`.
Cliques: `{0, 4, 5} ↦ 0`, `{1, 2} ↦ 1`, `{3, 6} ↦ 2`. -/
def cohomQ12_E3 : Q12ᶜ →g (⊥ : SimpleGraph (Fin 3))ᶜ where
  toFun := ![0, 1, 1, 2, 0, 0, 2]
  map_rel' := by decide

/-- **Theorem 2(a):** Exact Shannon capacities `Θ(Q9) = Θ(Q10) = Θ(Q14) = √5` and `Θ(Q12) = 3`. -/
theorem shannonCapacity_Q9_Q10_Q14_Q12 :
    shannonCapacity Q9 = Real.sqrt 5 ∧
    shannonCapacity Q10 = Real.sqrt 5 ∧
    shannonCapacity Q14 = Real.sqrt 5 ∧
    shannonCapacity Q12 = 3 := by
  have h1 : Real.sqrt 5 ≤ shannonCapacity Q14 := by
    rw [← shannonCapacity_cycle5]; exact shannonCapacity_mono_cohom cohomC5_Q14
  have h2 : shannonCapacity Q14 ≤ shannonCapacity Q10 := shannonCapacity_mono_cohom cohom14_10
  have h3 : shannonCapacity Q10 ≤ shannonCapacity Q9 := shannonCapacity_mono_cohom cohom10_9
  have h4 : shannonCapacity Q9 ≤ Real.sqrt 5 := by
    rw [← shannonCapacity_cycle5]; exact shannonCapacity_mono_cohom cohomQ9_C5
  have hQ12_ge : (3 : ℝ) ≤ shannonCapacity Q12 := by
    have hα : 3 ≤ indepNumber Q12 :=
      le_indepNumber_iff.2 ⟨{0, 2, 6}, by decide, by decide⟩
    exact (by exact_mod_cast hα : (3 : ℝ) ≤ indepNumber Q12).trans (le_shannonCapacity Q12)
  have hQ12_le : shannonCapacity Q12 ≤ 3 := by
    calc shannonCapacity Q12 ≤ shannonCapacity (⊥ : SimpleGraph (Fin 3)) :=
          shannonCapacity_mono_cohom cohomQ12_E3
      _ ≤ (Fintype.card (Fin 3) : ℝ) := shannonCapacity_le_card _
      _ = 3 := by simp
  exact ⟨le_antisymm h4 (h1.trans (h2.trans h3)),
    le_antisymm (h3.trans h4) (h1.trans h2),
    le_antisymm (h2.trans (h3.trans h4)) h1,
    le_antisymm hQ12_le hQ12_ge⟩

/-! ## Cubic polynomial `P₁(t) = t³ - 5t² - 8t + 44` and `t_*` (Theorem 2(b)) -/

/-- The irreducible cubic `P₁(t) = t³ - 5t² - 8t + 44`. -/
def P1 (t : ℝ) : ℝ := t ^ 3 - 5 * t ^ 2 - 8 * t + 44

theorem P1_strictAntiOn : StrictAntiOn P1 (Set.Icc 3 4) := by
  intro x hx y hy hxy
  have hx3 : 3 ≤ x := hx.1
  have hy4 : y ≤ 4 := hy.2
  -- `P1 y - P1 x = (y - x) * (x^2 + x*y + y^2 - 5*(x + y) - 8)`
  -- Since `x < y ≤ 4`, `x + y < 8`, wait: on `[3, 4]`, `3t^2 - 10t - 8 = (3t+2)(t-4) ≤ 0`.
  -- Actually `x^2 + x*y + y^2 - 5*(x + y) - 8 = (x - 4)*(x + y) + (y - 4)*y + (y - 4) + (x - 4)`?
  -- Let's factor: `x^2 + x*y + y^2 - 5*x - 5*y - 8`:
  -- `≤ 4*x + 4*y + 4*y - 5*x - 5*y - 8`? No, check at `(x,y) = (3,4)`: `9+12+16-35-8 = -6 < 0`,
  -- at `(4,4)`: `48-40-8 = 0`. In fact:
  -- `x^2 + x*y + y^2 - 5*x - 5*y - 8 = (x - 4)*(x + 2) + (y - 4)*(x + y - 1) - (4 - x)`? Let's check:
  -- `x^2 - 2x - 8 + x*y + y^2 - 5y - 4x + 4` no!
  -- Exact identity: `x^2 + x*y + y^2 - 5*x - 5*y - 8 = (x - 4)*(x + y + 1) + (y - 4)*(y + 2)`!
  -- Check: `(x-4)(x+y+1) + (y-4)(y+2) = x^2+xy+x-4x-4y-4 + y^2+2y-4y-8 = x^2+xy+y^2-3x-6y-12` (close).
  -- Exact identity: `x^2 + x*y + y^2 - 5*x - 5*y - 8 = (x - 4)*(x + y - 1) + (y - 4)*(y + 2)`? No.
  -- Just use `3t^2 - 10t - 8 = (3t + 2)(t - 4)`:
  -- `x^2 + x*y + y^2 - 5*x - 5*y - 8 = ((x - 4)*(x + 1) + (y - 4)*(y + 1) + (x*y - 4*x - 4*y + 16) + 2*(x - 4) + 2*(y - 4))`?
  -- Check: `(x-4)(x+y-1) + (y-4)(y-1) + 2*(x-4) + 2*(y-4)`:
  -- Let's write `(x-4)(x+2) + (y-4)(y+2) + (x-4)(y-4) + 2*(x-4) + 2*(y-4)`?
  -- Simple: `x = 4 - a`, `y = 4 - b` with `0 ≤ b < a ≤ 1`:
  -- `x^2 + xy + y^2 - 5x - 5y - 8 = a^2 + ab + b^2 - 7(a + b)`!
  -- Since `a ≤ 1` and `b < a ≤ 1`, `a^2 + ab + b^2 ≤ a + b + b < 7(a + b)`!
  have hfac : P1 y - P1 x = (y - x) *
      ((4 - x) ^ 2 + (4 - x) * (4 - y) + (4 - y) ^ 2 - 7 * ((4 - x) + (4 - y))) := by
    unfold P1; ring
  have ha : 0 < 4 - x := by linarith
  have hb : 0 ≤ 4 - y := by linarith
  have ha1 : 4 - x ≤ 1 := by linarith
  have hb1 : 4 - y ≤ 1 := by linarith
  have hneg : (4 - x) ^ 2 + (4 - x) * (4 - y) + (4 - y) ^ 2 - 7 * ((4 - x) + (4 - y)) < 0 := by
    nlinarith
  have hdiff : P1 y - P1 x < 0 := hfac.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hneg
  linarith

theorem P1_root_exists_unique :
    ∃! t : ℝ, t ∈ Set.Ioo (3 : ℝ) 4 ∧ P1 t = 0 := by
  have hlo : 0 < P1 (319655759 / 100000000) := by unfold P1; norm_num
  have hhi : P1 (319655760 / 100000000) < 0 := by unfold P1; norm_num
  have hcont : ContinuousOn P1 (Set.Icc (319655759 / 100000000 : ℝ) (319655760 / 100000000)) :=
    (by unfold P1; fun_prop : Continuous P1).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (P1 (319655760 / 100000000)) (P1 (319655759 / 100000000)) :=
    ⟨hhi.le, hlo.le⟩
  obtain ⟨t, htIcc, hPt⟩ :=
    intermediate_value_Icc' (by norm_num : (319655759 / 100000000 : ℝ) ≤ 319655760 / 100000000)
      hcont hmem
  refine ⟨t, ⟨⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩, hPt⟩, ?_⟩
  rintro s ⟨hs, hPs⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P1_strictAntiOn ⟨hs.1.le, hs.2.le⟩ ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩ hlt
    linarith
  · have := P1_strictAntiOn ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩ ⟨hs.1.le, hs.2.le⟩ hgt
    linarith

/-- The exact algebraic value `t_* = ϑ(Q9ᶜ) = ϑ(Q10ᶜ) = ϑ(Q14ᶜ)`. -/
noncomputable def tStar : ℝ := Classical.choose P1_root_exists_unique

theorem tStar_mem : tStar ∈ Set.Ioo (3 : ℝ) 4 :=
  (Classical.choose_spec P1_root_exists_unique).1.1

theorem P1_tStar : P1 tStar = 0 :=
  (Classical.choose_spec P1_root_exists_unique).1.2

theorem tStar_unique {t : ℝ} (ht : t ∈ Set.Ioo (3 : ℝ) 4) (hP : P1 t = 0) : t = tStar :=
  (Classical.choose_spec P1_root_exists_unique).2 t ⟨ht, hP⟩

theorem tStar_bracket : (3.19655759 : ℝ) < tStar ∧ tStar < 3.19655760 := by
  have hlo : 0 < P1 3.19655759 := by unfold P1; norm_num
  have hhi : P1 3.19655760 < 0 := by unfold P1; norm_num
  have htIcc : tStar ∈ Set.Icc (3 : ℝ) 4 := ⟨tStar_mem.1.le, tStar_mem.2.le⟩
  constructor
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← heq] at hlo; linarith [P1_tStar]
    · have := P1_strictAntiOn htIcc ⟨by norm_num, by norm_num⟩ hlt
      linarith [P1_tStar]
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hhi; linarith [P1_tStar]
    · have := P1_strictAntiOn ⟨by norm_num, by norm_num⟩ htIcc hlt
      linarith [P1_tStar]

theorem tStar_lt_one_add_sqrt5 : tStar < 1 + Real.sqrt 5 := by
  have hr5 : (2.236 : ℝ) < Real.sqrt 5 := by
    have : (2.236 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith [tStar_bracket.2]

theorem seven_div_sqrt5_lt_tStar : 7 / Real.sqrt 5 < (3.13050 : ℝ) ∧ (3.13050 : ℝ) < tStar := by
  have hr5_pos : 0 < Real.sqrt 5 := by positivity
  have h1 : 7 / Real.sqrt 5 < 3.13050 := by
    rw [div_lt_iff₀ hr5_pos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  exact ⟨h1, by linarith [tStar_bracket.1]⟩

/-- Dual upper bound `ϑ(Q14ᶜ) ≤ t_*` via the $V_4$-block-diagonalized rank-4 PSD certificate
(zero square roots!). -/
theorem lovaszTheta_compl_Q14_le_tStar : lovaszTheta Q14ᶜ ≤ tStar := by
  set t := tStar
  have hP : t ^ 3 - 5 * t ^ 2 - 8 * t + 44 = 0 := P1_tStar
  have hlo : 3.19655759 < t := tStar_bracket.1
  have hhi : t < 3.19655760 := tStar_bracket.2
  have htpos : 0 < t := by linarith
  have htm1 : 0 < t - 1 := by linarith
  set κ : ℝ := (8 + 2 * t - t ^ 2) / 4
  set b : ℝ := κ - 1
  set c : ℝ := -(t - 1) * κ / 2
  set twoA : ℝ := t - 2 - 4 / (t - 1)
  -- The symmetric 7×7 matrix `A^(14)` from `main.tex`
  let A : Fin 7 → Fin 7 → ℝ := fun i j =>
    if i = j ∨ Q14.Adj i j then 1
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then twoA - 1
    else if (i = 4 ∧ (j = 1 ∨ j = 2)) ∨ (j = 4 ∧ (i = 1 ∨ i = 2)) then c
    else b
  -- 4 rank-1 PSD factors of `t I_7 - A` (with all `√2` absorbed into the weights!)
  let w : Fin 4 → ℝ := ![1 / (t - 1), 1 / (2 * t), (t - (twoA - 2)) / 4, (t - (2 - twoA)) / 4]
  let z : Fin 4 → Fin 7 → ℝ :=
    ![ ![-1, -c, -c, -1, t - 1, -1, -1],
       ![b - 1, t, -t, -(b - 1), 0, -(b - 1), b - 1],
       ![1, 0, 0, 1, 0, -1, -1],
       ![1, 0, 0, -1, 0, 1, -1] ]
  have hw : ∀ s : Fin 4, 0 ≤ w s := by
    intro s
    fin_cases s
    · dsimp [w]; positivity
    · dsimp [w]; positivity
    · dsimp [w, twoA]
      have : 0 < 4 / (t - 1) := by positivity
      linarith
    · dsimp [w, twoA]
      -- `t - (2 - twoA) = 2*t - 4 - 4/(t - 1) = (2*t^2 - 6*t)/(t - 1) > 0`
      have hnum : 0 < 2 * t ^ 2 - 6 * t := by nlinarith
      have heq : t - (2 - (t - 2 - 4 / (t - 1))) = (2 * t ^ 2 - 6 * t) / (t - 1) := by
        field_simp [htm1.ne']; ring
      rw [heq]; positivity
  -- Polynomial reduction table modulo `P1(t) = t^3 - 5t^2 - 8t + 44 = 0`
  have ht3 : t ^ 3 = 5 * t ^ 2 + 8 * t - 44 := by linarith [hP]
  have ht4 : t ^ 4 = 33 * t ^ 2 - 4 * t - 220 := by linear_combination (t + 5) * hP
  have ht5 : t ^ 5 = 161 * t ^ 2 + 44 * t - 1452 := by linear_combination (t ^ 2 + 5 * t + 33) * hP
  have ht6 : t ^ 6 = 849 * t ^ 2 - 164 * t - 7084 := by
    linear_combination (t ^ 3 + 5 * t ^ 2 + 33 * t + 161) * hP
  refine lovaszTheta_compl_le_of_dual_sum Q14 htpos A (fun v => by simp [A])
    (fun v w' h => by simp [A, h]) w hw z ?_
  intro i j
  fin_cases i <;> fin_cases j <;> (
    simp only [A, Q14, splitApexGraph, c5AdjFin, w, z, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    norm_num
    first | done | (
      try dsimp only [κ, b, c, twoA]
      field_simp [htpos.ne', htm1.ne']
      first | done | (
        ring_nf
        try simp only [ht5, ht4, ht3]
        try ring)))

/-- Primal lower bound `t_* ≤ ϑ(Q9ᶜ)` and `t_* ≤ χ_∞(Q9)` via the rank-3 PSD certificate `X^(9)`
(zero square roots!). -/
theorem tStar_le_lovaszTheta_compl_and_chiInf_Q9 :
    tStar ≤ lovaszTheta Q9ᶜ ∧ tStar ≤ chiInf Q9 := by
  set t := tStar
  have hP : t ^ 3 - 5 * t ^ 2 - 8 * t + 44 = 0 := P1_tStar
  have hlo : 3.19655759 < t := tStar_bracket.1
  have hhi : t < 3.19655760 := tStar_bracket.2
  have htpos : 0 < t := by linarith
  have htm1 : 0 < t - 1 := by linarith
  set κ : ℝ := (8 + 2 * t - t ^ 2) / 4
  set b : ℝ := κ - 1
  set c : ℝ := -(t - 1) * κ / 2
  have hκpos : 0 < κ := by dsimp [κ]; nlinarith
  have hcneg : c < 0 := by dsimp [c]; nlinarith
  have hbm1neg : b - 1 < 0 := by dsimp [b, κ]; nlinarith
  set γ : ℝ := t * (b - 1) / (2 * c)
  set α : ℝ := (t ^ 2 - γ * (t - 1) * (t - 2)) / (t - 1) ^ 2
  have hγpos : 0 < γ := div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  have hαpos : 0 < α := by
    -- `γ < 1.34`, `(t-1)(t-2) < 2.2 * 1.2 = 2.64`, `γ*(t-1)*(t-2) < 3.6 < 10 < t^2`
    have hγlt : γ < 2 := by
      dsimp [γ]
      rw [div_lt_iff_of_neg (by linarith)]
      dsimp [b, c, κ]
      nlinarith
    dsimp [α]
    refine div_pos ?_ (by positivity)
    nlinarith
  -- 3 rank-1 PSD summands of `X^(9)` (with `√2` absorbed into `w 1 = γ / 2`)
  let w : Fin 3 → ℝ := fun s => match s with
    | 0 => α | 1 => γ / 2 | 2 => 1
  let v : Fin 3 → Fin 7 → ℝ := fun s i => match s, i with
    | 0, 0 => (t - 1) / 2 | 0, 1 => 2 | 0, 2 => (t - 1) / 2 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => (t - 1) / 2 | 0, 6 => (t - 1) / 2
    | 1, 0 => -c | 1, 1 => 0 | 1, 2 => -c | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => -c | 1, 6 => -c
    | 2, 0 => t / 2 | 2, 1 => 0 | 2, 2 => -t / 2 | 2, 3 => b - 1 | 2, 4 => -(b - 1) | 2, 5 => t / 2 | 2, 6 => -t / 2
  have hw : ∀ s : Fin 3, 0 ≤ w s := by
    intro s; fin_cases s <;> dsimp [w] <;> linarith
  -- Key polynomial identities modulo `P1(t) = 0`
  have hid_c : 2 * c ^ 2 = (t - 1) * (t - 2) := by
    dsimp [c, κ]
    linear_combination (t - 1) * t ^ 2 / 32 * hP
  have hid_b : (t - 1) * (b - 1) ^ 2 = t ^ 2 * (t - 3) := by
    dsimp [b, κ]
    linear_combination t ^ 2 / 16 * hP
  have hαeq : α * (t - 1) ^ 2 = t ^ 2 - γ * (t - 1) * (t - 2) := by
    dsimp only [α]; field_simp [htm1.ne']
  have hγeq : 2 * γ * c = t * (b - 1) := by
    dsimp only [γ]; field_simp [hcneg.ne]
  have hOA : α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (t / 2) * (-t / 2) = 0 := by
    linear_combination (1 / 4) * hαeq + (γ / 4) * hid_c
  have hOC : α * ((t - 1) / 2) * 0 + γ / 2 * (-c) * 2 + 1 * (t / 2) * (b - 1) = 0 := by
    linear_combination -(1 / 2) * hγeq
  have hzero : ∀ i j : Fin 7, i ≠ j → ¬ Q9.Adj i j →
      ∑ s : Fin 3, w s * v s i * v s j = 0 := by
    intro i j hne hnadj
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hnadj
      | (rw [Fin.sum_univ_three]; dsimp only [w, v]
         first
         | (ring; done)
         | (linear_combination hOA; done)
         | (linear_combination hOC; done))
  have htr : 0 < ∑ i : Fin 7, ∑ s : Fin 3, w s * v s i * v s i := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun s _ => ?_)
      ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun s _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩⟩
    · have : w s * v s i * v s i = w s * (v s i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hw s) (sq_nonneg _)
    · have : w s * v s 1 * v s 1 = w s * (v s 1) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hw s) (sq_nonneg _)
    · dsimp only [w, v]; positivity
  have hge := lovaszTheta_compl_ge_of_psd_sum Q9 w hw v hzero htr
  have hge_chi := chiInf_ge_of_psd_sum Q9 w hw v hzero htr
  -- Show `1ᵀ X^(9) 1 = t * Tr(X^(9))`
  have hratio : (∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 3, w s * v s i * v s j) =
      t * (∑ i : Fin 7, ∑ s : Fin 3, w s * v s i * v s i) := by
    have hnum_eq : (∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 3, w s * v s i * v s j) =
        ∑ s : Fin 3, w s * (∑ i : Fin 7, v s i) ^ 2 := by
      have h1 : ∀ s : Fin 3, w s * (∑ i : Fin 7, v s i) ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, w s * v s i * v s j := by
        intro s
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp only [h1]
      calc ∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 3, w s * v s i * v s j
          = ∑ i : Fin 7, ∑ s : Fin 3, ∑ j : Fin 7, w s * v s i * v s j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ s : Fin 3, ∑ i : Fin 7, ∑ j : Fin 7, w s * v s i * v s j := Finset.sum_comm
    rw [hnum_eq, Fin.sum_univ_three, Fin.sum_univ_seven]
    simp only [Fin.sum_univ_three, Fin.sum_univ_seven]
    dsimp only [w, v]
    -- Reduce using `hαeq`, `hγeq`, `hid_c`, `hid_b` first so degree in `t` stays ≤ 6
    have hstep : (t - 1) * (2 * c) *
        ((α * ((t - 1) / 2 + 2 + (t - 1) / 2 + 0 + 0 + (t - 1) / 2 + (t - 1) / 2) ^ 2 +
          γ / 2 * (-c + 0 + -c + 2 + 2 + -c + -c) ^ 2 +
          1 * (t / 2 + 0 + -t / 2 + (b - 1) + -(b - 1) + t / 2 + -t / 2) ^ 2) -
        t * ((α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (t / 2) * (t / 2)) +
          (α * 2 * 2 + γ / 2 * 0 * 0 + 1 * 0 * 0) +
          (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (-t / 2) * (-t / 2)) +
          (α * 0 * 0 + γ / 2 * 2 * 2 + 1 * (b - 1) * (b - 1)) +
          (α * 0 * 0 + γ / 2 * 2 * 2 + 1 * (-(b - 1)) * (-(b - 1))) +
          (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (t / 2) * (t / 2)) +
          (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (-t / 2) * (-t / 2)))) = 0 := by
      have h1 : (t - 1) * (2 * c) *
          ((α * ((t - 1) / 2 + 2 + (t - 1) / 2 + 0 + 0 + (t - 1) / 2 + (t - 1) / 2) ^ 2 +
            γ / 2 * (-c + 0 + -c + 2 + 2 + -c + -c) ^ 2 +
            1 * (t / 2 + 0 + -t / 2 + (b - 1) + -(b - 1) + t / 2 + -t / 2) ^ 2) -
          t * ((α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (t / 2) * (t / 2)) +
            (α * 2 * 2 + γ / 2 * 0 * 0 + 1 * 0 * 0) +
            (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (-t / 2) * (-t / 2)) +
            (α * 0 * 0 + γ / 2 * 2 * 2 + 1 * (b - 1) * (b - 1)) +
            (α * 0 * 0 + γ / 2 * 2 * 2 + 1 * (-(b - 1)) * (-(b - 1))) +
            (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (t / 2) * (t / 2)) +
            (α * ((t - 1) / 2) * ((t - 1) / 2) + γ / 2 * (-c) * (-c) + 1 * (-t / 2) * (-t / 2)))) =
          2 * c * (t * (5 - t) * t ^ 2 - t ^ 3 * (3 * t - 7)) +
          t * (b - 1) * ((t - 1) * (8 - 4 * t - 16 * c) - 4 * (t - 1) * (t - 2)) := by
        linear_combination
          (2 * c * t * (5 - t)) * hαeq
          + (2 * c * (t - 1) * (4 - t) * γ) * hid_c
          - (4 * c * t) * hid_b
          + ((t - 1) * (8 - 4 * t - 16 * c) - 4 * (t - 1) * (t - 2)) * hγeq
      rw [h1]
      dsimp only [b, c, κ]
      have ht3 : t ^ 3 = 5 * t ^ 2 + 8 * t - 44 := by linarith [hP]
      have ht4 : t ^ 4 = 33 * t ^ 2 - 4 * t - 220 := by linear_combination (t + 5) * hP
      have ht5 : t ^ 5 = 161 * t ^ 2 + 44 * t - 1452 := by linear_combination (t ^ 2 + 5 * t + 33) * hP
      have ht6 : t ^ 6 = 849 * t ^ 2 - 164 * t - 7084 := by
        linear_combination (t ^ 3 + 5 * t ^ 2 + 33 * t + 161) * hP
      have ht7 : t ^ 7 = 4081 * t ^ 2 - 292 * t - 37356 := by
        linear_combination (t ^ 4 + 5 * t ^ 3 + 33 * t ^ 2 + 161 * t + 849) * hP
      ring_nf
      try simp only [ht7, ht6, ht5, ht4, ht3]
      ring
    have hfac_ne : (t - 1) * (2 * c) ≠ 0 := mul_ne_zero htm1.ne' (mul_ne_zero two_ne_zero hcneg.ne)
    have hsub := (mul_eq_zero.mp hstep).resolve_left hfac_ne
    linarith
  rw [hratio, mul_div_cancel_right₀ t htr.ne'] at hge hge_chi
  exact ⟨hge, hge_chi⟩

/-- **Theorem 2(b):** `ϑ(Q9ᶜ) = ϑ(Q10ᶜ) = ϑ(Q14ᶜ) = t_*`. -/
theorem lovaszTheta_compl_Q9_Q10_Q14 :
    lovaszTheta Q9ᶜ = tStar ∧ lovaszTheta Q10ᶜ = tStar ∧ lovaszTheta Q14ᶜ = tStar := by
  have h1 : tStar ≤ lovaszTheta Q9ᶜ := tStar_le_lovaszTheta_compl_and_chiInf_Q9.1
  have h2 : lovaszTheta Q9ᶜ ≤ lovaszTheta Q10ᶜ := lovaszTheta_compl_mono_hom phi9_10
  have h3 : lovaszTheta Q10ᶜ ≤ lovaszTheta Q14ᶜ := lovaszTheta_compl_mono_hom phi10_14
  have h4 : lovaszTheta Q14ᶜ ≤ tStar := lovaszTheta_compl_Q14_le_tStar
  exact ⟨le_antisymm (h2.trans (h3.trans h4)) h1,
    le_antisymm (h3.trans h4) (h1.trans h2),
    le_antisymm h4 (h1.trans (h2.trans h3))⟩

/-! ## Cubic polynomial `P₂(t) = t³ - 12t + 8` and `ϑ(Q12ᶜ) = 4 cos(2π/9)` (Theorem 2(c)) -/

/-- The cubic `P₂(t) = t³ - 12t + 8`. -/
def P2 (t : ℝ) : ℝ := t ^ 3 - 12 * t + 8

theorem P2_strictMonoOn : StrictMonoOn P2 (Set.Icc 3 4) := by
  intro x hx y hy hxy
  have hfac : P2 y - P2 x = (y - x) * (x ^ 2 + x * y + y ^ 2 - 12) := by unfold P2; ring
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 - 12 := by nlinarith [hx.1, hy.1]
  have hdiff : 0 < P2 y - P2 x := hfac.symm ▸ mul_pos (sub_pos.mpr hxy) hpos
  linarith

/-- `a := 2 cos(2π/9)` satisfies `a³ - 3a + 1 = 0`. -/
theorem two_cos_two_pi_div_nine_cubic :
    (2 * Real.cos (2 * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (2 * Real.pi / 9)) + 1 = 0 := by
  have h3 : Real.cos (3 * (2 * Real.pi / 9)) = -1 / 2 := by
    rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  rw [Real.cos_three_mul] at h3
  linarith

/-- `t₁₂ := 4 cos(2π/9)` is the unique root of `P₂(t) = t³ - 12t + 8` in `(3, 4)`,
and lies in `(3.06417777, 3.06417778)`. -/
theorem four_cos_two_pi_div_nine_spec :
    P2 (4 * Real.cos (2 * Real.pi / 9)) = 0 ∧
    (3.06417777 : ℝ) < 4 * Real.cos (2 * Real.pi / 9) ∧
    4 * Real.cos (2 * Real.pi / 9) < 3.06417778 ∧
    ∀ t ∈ Set.Ioo (3 : ℝ) 4, P2 t = 0 → t = 4 * Real.cos (2 * Real.pi / 9) := by
  set a := 2 * Real.cos (2 * Real.pi / 9)
  set t12 := 4 * Real.cos (2 * Real.pi / 9)
  have ht12 : t12 = 2 * a := by ring
  have ha_cub : a ^ 3 - 3 * a + 1 = 0 := two_cos_two_pi_div_nine_cubic
  have hP2 : P2 t12 = 0 := by
    unfold P2; rw [ht12]; linear_combination 8 * ha_cub
  -- Show `a > 1` (since `0 < 2π/9 < π/3`, `cos(2π/9) > cos(π/3) = 1/2`)
  have ha_gt1 : 1 < a := by
    have hcos : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 9) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hcos
    linarith
  have ha_le2 : a ≤ 2 := by linarith [Real.cos_le_one (2 * Real.pi / 9)]
  -- Since `a > 1` and `a^3 - 3a + 1 = 0`, we have `t12 ∈ (3, 4)`
  have ht12_gt3 : 3 < t12 := by
    by_contra h
    push Not at h
    have ha_le : a ≤ 3 / 2 := by linarith
    -- On `(1, 3/2]`, `a^3 - 3a + 1 = (a - 3/2)*(a^2 + 3a/2 - 3/4) - 1/8 < 0`
    have hfac : a ^ 3 - 3 * a + 1 = (a - 3 / 2) * (a ^ 2 + 3 / 2 * a - 3 / 4) - 1 / 8 := by ring
    have hpos : 0 < a ^ 2 + 3 / 2 * a - 3 / 4 := by nlinarith
    nlinarith
  have ht12_lt4 : t12 < 4 := by
    by_contra h
    push Not at h
    have ha_ge2 : 2 ≤ a := by linarith
    have : a = 2 := le_antisymm ha_le2 ha_ge2
    rw [this] at ha_cub; norm_num at ha_cub
  have hlo : P2 3.06417777 < 0 := by unfold P2; norm_num
  have hhi : 0 < P2 3.06417778 := by unfold P2; norm_num
  have htIcc : t12 ∈ Set.Icc (3 : ℝ) 4 := ⟨ht12_gt3.le, ht12_lt4.le⟩
  have hbr_lo : 3.06417777 < t12 := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← heq] at hlo; linarith
    · have := P2_strictMonoOn htIcc ⟨by norm_num, by norm_num⟩ hlt; linarith
  have hbr_hi : t12 < 3.06417778 := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hhi; linarith
    · have := P2_strictMonoOn ⟨by norm_num, by norm_num⟩ htIcc hlt; linarith
  refine ⟨hP2, hbr_lo, hbr_hi, fun t ht hPt => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P2_strictMonoOn ⟨ht.1.le, ht.2.le⟩ htIcc hlt; linarith
  · have := P2_strictMonoOn htIcc ⟨ht.1.le, ht.2.le⟩ hgt; linarith

private lemma Q12_nonedges : ∀ i j : Fin 7, i ≠ j → ¬ Q12.Adj i j →
    (i, j) ∈ ({(0,2),(2,0),(0,6),(6,0),(2,6),(6,2),
               (0,3),(3,0),(2,4),(4,2),(6,5),(5,6),
               (1,3),(3,1),(1,4),(4,1),(1,5),(5,1)} : Finset (Fin 7 × Fin 7)) := by
  decide

/-- Dual upper bound `ϑ(Q12ᶜ) ≤ 4 cos(2π/9)` via the $S_3$-symmetric matrix `A^(12)`. -/
theorem lovaszTheta_compl_Q12_le : lovaszTheta Q12ᶜ ≤ 4 * Real.cos (2 * Real.pi / 9) := by
  set a := 2 * Real.cos (2 * Real.pi / 9)
  set t := 4 * Real.cos (2 * Real.pi / 9)
  have ht2a : t = 2 * a := by ring
  have ha_cub : a ^ 3 - 3 * a + 1 = 0 := two_cos_two_pi_div_nine_cubic
  have hspec := four_cos_two_pi_div_nine_spec
  have ha_lo : 1.5320888 < a := by linarith [hspec.2.1]
  have ha_hi : a < 1.5320889 := by linarith [hspec.2.2.1]
  have htpos : 0 < t := by linarith [hspec.2.1]
  set u : ℝ := 5 - 2 * a ^ 2
  set v : ℝ := 3 - 2 * a ^ 2
  set A : ℝ := 4 * a ^ 2 + 2 * a - 11
  set B : ℝ := 2 * a ^ 2 - 5
  have hApos : 0 < A := by dsimp [A]; nlinarith
  set w0 : ℝ := B / A
  have ha3 : a ^ 3 = 3 * a - 1 := by linarith [ha_cub]
  have ha4 : a ^ 4 = 3 * a ^ 2 - a := by linear_combination a * ha_cub
  let M : Fin 7 → Fin 7 → ℝ := fun i j =>
    if i = j ∨ Q12.Adj i j then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 0) ∨
            (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) then u
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
            (i = 6 ∧ j = 5) ∨ (i = 5 ∧ j = 6) then v
    else w0
  let wt : Fin 3 → ℝ := ![1 / (3 * A), 1 / (2 * t), 1 / (6 * t)]
  let zv : Fin 3 → Fin 7 → ℝ :=
    ![ ![A, -3, A, B, B, B, A],
       ![1 - v, 0, -(1 - v), t, -t, 0, 0],
       ![1 - v, 0, 1 - v, t, t, -2 * t, -2 * (1 - v)] ]
  have hwt : ∀ s : Fin 3, 0 ≤ wt s := by
    intro s; fin_cases s <;> dsimp [wt] <;> positivity
  refine lovaszTheta_compl_le_of_dual_sum Q12 htpos M (fun x => by simp [M])
    (fun x y h => by simp [M, h]) wt hwt zv ?_
  intro i j
  fin_cases i <;> fin_cases j <;> (
    simp only [M, Q12, splitApexGraph, c5AdjFin, wt, zv, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    norm_num
    try dsimp only [w0]
    field_simp [htpos.ne', hApos.ne']
    first | done | (
      try rw [ht2a]
      try dsimp only [u, v, A, B]
      ring_nf
      try simp only [ha4, ha3]
      try ring))

/-- Primal lower bound `4 cos(2π/9) ≤ ϑ(Q12ᶜ)` via the $S_3$-symmetric PSD matrix `X^(12)`. -/
theorem lovaszTheta_compl_Q12_ge : 4 * Real.cos (2 * Real.pi / 9) ≤ lovaszTheta Q12ᶜ := by
  set a := 2 * Real.cos (2 * Real.pi / 9)
  set t := 4 * Real.cos (2 * Real.pi / 9)
  have ht2a : t = 2 * a := by ring
  have ha_cub : a ^ 3 - 3 * a + 1 = 0 := two_cos_two_pi_div_nine_cubic
  have hspec := four_cos_two_pi_div_nine_spec
  have ha_lo : 1.5320888 < a := by linarith [hspec.2.1]
  have ha_hi : a < 1.5320889 := by linarith [hspec.2.2.1]
  have htpos : 0 < t := by linarith [hspec.2.1]
  set v : ℝ := 3 - 2 * a ^ 2
  set A : ℝ := 4 * a ^ 2 + 2 * a - 11
  set B : ℝ := 2 * a ^ 2 - 5
  have hApos : 0 < A := by dsimp [A]; nlinarith
  have hBneg : B < 0 := by dsimp [B]; nlinarith
  have hv1neg : v - 1 < 0 := by dsimp [v]; nlinarith
  have ha3 : a ^ 3 = 3 * a - 1 := by linarith [ha_cub]
  have ha4 : a ^ 4 = 3 * a ^ 2 - a := by linear_combination a * ha_cub
  have ha5 : a ^ 5 = -a ^ 2 + 9 * a - 3 := by linear_combination (a ^ 2 + 3) * ha_cub
  have ha6 : a ^ 6 = 9 * a ^ 2 - 6 * a + 1 := by linear_combination (a ^ 3 + 3 * a - 1) * ha_cub
  have ha7 : a ^ 7 = -6 * a ^ 2 + 28 * a - 9 := by
    linear_combination (a ^ 4 + 3 * a ^ 2 - a + 9) * ha_cub
  have ha8 : a ^ 8 = 28 * a ^ 2 - 27 * a + 6 := by
    linear_combination (a ^ 5 + 3 * a ^ 3 - a ^ 2 + 9 * a - 6) * ha_cub
  have ha9 : a ^ 9 = -27 * a ^ 2 + 90 * a - 28 := by
    calc a ^ 9 = a * a ^ 8 := by ring
      _ = a * (28 * a ^ 2 - 27 * a + 6) := by rw [ha8]
      _ = -27 * a ^ 2 + 90 * a - 28 := by linear_combination 28 * ha_cub
  have ha10 : a ^ 10 = 90 * a ^ 2 - 109 * a + 27 := by
    calc a ^ 10 = a * a ^ 9 := by ring
      _ = a * (-27 * a ^ 2 + 90 * a - 28) := by rw [ha9]
      _ = 90 * a ^ 2 - 109 * a + 27 := by linear_combination -27 * ha_cub
  have ha11 : a ^ 11 = -109 * a ^ 2 + 297 * a - 90 := by
    calc a ^ 11 = a * a ^ 10 := by ring
      _ = a * (90 * a ^ 2 - 109 * a + 27) := by rw [ha10]
      _ = -109 * a ^ 2 + 297 * a - 90 := by linear_combination 90 * ha_cub
  have ha12 : a ^ 12 = 297 * a ^ 2 - 417 * a + 109 := by
    calc a ^ 12 = a * a ^ 11 := by ring
      _ = a * (-109 * a ^ 2 + 297 * a - 90) := by rw [ha11]
      _ = 297 * a ^ 2 - 417 * a + 109 := by linear_combination -109 * ha_cub
  set α12 : ℝ := 2 * t * (v - 1) / (A * B)
  set γ12 : ℝ := (t ^ 2 - α12 * B ^ 2) / 3
  have hα12_pos : 0 < α12 := by
    dsimp [α12]
    exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  have hγ12_pos : 0 < γ12 := by
    dsimp [γ12, α12]
    have hrew : (t ^ 2 - 2 * t * (v - 1) / (A * B) * B ^ 2) / 3 =
        (t ^ 2 * A - 2 * t * (v - 1) * B) / (3 * A) := by
      field_simp [hApos.ne', hBneg.ne]
    rw [hrew]
    refine div_pos ?_ (by positivity)
    rw [ht2a]; dsimp [v, A, B]; nlinarith [ha_cub]
  let wt : Fin 4 → ℝ := fun s => match s with
    | 0 => α12 / 3 | 1 => γ12 | 2 => 1 / 2 | 3 => 1 / 6
  let xv : Fin 4 → Fin 7 → ℝ := fun s i => match s, i with
    | 0, 0 => B | 0, 1 => 0 | 0, 2 => B | 0, 3 => -A | 0, 4 => -A | 0, 5 => -A | 0, 6 => B
    | 1, 0 => 1 | 1, 1 => A | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0 | 1, 6 => 1
    | 2, 0 => t | 2, 1 => 0 | 2, 2 => -t | 2, 3 => v - 1 | 2, 4 => 1 - v | 2, 5 => 0 | 2, 6 => 0
    | 3, 0 => t | 3, 1 => 0 | 3, 2 => t | 3, 3 => v - 1 | 3, 4 => v - 1 | 3, 5 => 2 * (1 - v) | 3, 6 => -2 * t
  have hwt : ∀ s : Fin 4, 0 ≤ wt s := by
    intro s; fin_cases s <;> dsimp [wt] <;> linarith
  have hzero : ∀ i j : Fin 7, i ≠ j → ¬ Q12.Adj i j →
      ∑ s : Fin 4, wt s * xv s i * xv s j = 0 := by
    have hαAB : α12 * A * B = 2 * t * (v - 1) := by
      dsimp only [α12]; field_simp [hApos.ne', hBneg.ne]
    have hγeq : 3 * γ12 + α12 * B ^ 2 = t ^ 2 := by
      dsimp only [γ12]; ring
    intro i j hne hnadj
    have hmem := Q12_nonedges i j hne hnadj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      rw [Fin.sum_univ_four]
      dsimp only [wt, xv]
      first | linear_combination | linear_combination hγeq / 3 | linear_combination -hαAB / 3)
  have htr : 0 < ∑ i : Fin 7, ∑ s : Fin 4, wt s * xv s i * xv s i := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun s _ => ?_)
      ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun s _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩⟩
    · have : wt s * xv s i * xv s i = wt s * (xv s i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hwt s) (sq_nonneg _)
    · have : wt s * xv s 1 * xv s 1 = wt s * (xv s 1) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hwt s) (sq_nonneg _)
    · dsimp only [wt, xv]; positivity
  have hprim := lovaszTheta_compl_ge_of_psd_sum Q12 wt hwt xv hzero htr
  have hratio : (∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 4, wt s * xv s i * xv s j) =
      t * (∑ i : Fin 7, ∑ s : Fin 4, wt s * xv s i * xv s i) := by
    have hnum_eq : (∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 4, wt s * xv s i * xv s j) =
        ∑ s : Fin 4, wt s * (∑ i : Fin 7, xv s i) ^ 2 := by
      have h1 : ∀ s : Fin 4, wt s * (∑ i : Fin 7, xv s i) ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, wt s * xv s i * xv s j := by
        intro s
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp only [h1]
      calc ∑ i : Fin 7, ∑ j : Fin 7, ∑ s : Fin 4, wt s * xv s i * xv s j
          = ∑ i : Fin 7, ∑ s : Fin 4, ∑ j : Fin 7, wt s * xv s i * xv s j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ s : Fin 4, ∑ i : Fin 7, ∑ j : Fin 7, wt s * xv s i * xv s j := Finset.sum_comm
    rw [hnum_eq, Fin.sum_univ_four, Fin.sum_univ_seven]
    simp only [Fin.sum_univ_four, Fin.sum_univ_seven]
    dsimp only [wt, xv, γ12, α12]
    field_simp [hApos.ne', hBneg.ne]
    rw [ht2a]
    dsimp only [v, A, B]
    ring_nf
    simp only [ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3]
    ring
  rw [hratio, mul_div_cancel_right₀ t htr.ne'] at hprim
  exact hprim

/-- **Theorem 2(c):** Exact algebraic Lovász theta `ϑ(Q12ᶜ) = 4 cos(2π/9)` via the
$S_3$-symmetric primal–dual certificates `(X^(12), A^(12))` (zero square roots!). -/
theorem lovaszTheta_compl_Q12 : lovaszTheta Q12ᶜ = 4 * Real.cos (2 * Real.pi / 9) :=
  le_antisymm lovaszTheta_compl_Q12_le lovaszTheta_compl_Q12_ge

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
