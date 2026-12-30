import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Achieve
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.WordLin

/-!
# The three-state family `W_exog(t)` and its capacities
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- `v = (1, -1, 0)`. -/
noncomputable def vv : Fin 3 → ℝ := ![1, -1, 0]
/-- `z = (1, 1, -2)`. -/
noncomputable def zz : Fin 3 → ℝ := ![1, 1, -2]

/-- `U₃ + c P_v + d P_z` with `P_v = vᵀv/2`, `P_z = zᵀz/6`. -/
noncomputable def TT (c d : ℝ) (i j : Fin 3) : ℝ := 1 / 3 + c * (vv i * vv j / 2) + d * (zz i * zz j / 6)

/-- The reset law `ρ(t) = u₃ + (t v - z)/12`. -/
noncomputable def rhoT (t : ℝ) (i : Fin 3) : ℝ := 1 / 3 + (t * vv i - zz i) / 12

/-- Mark law: `P(M = 1 | S = s) = 1/2 + (1{s = 1} - 1/3)/2`. -/
noncomputable def kap (s : Fin 3) (μ : Bool) : ℝ :=
  if μ then 1 / 2 + 1 / 2 * ((if s = 0 then 1 else 0) - 1 / 3)
  else 1 - (1 / 2 + 1 / 2 * ((if s = 0 then 1 else 0) - 1 / 3))

/-- Letter matrices: `true` is `+`, `false` is `-`. -/
noncomputable def Tex (j : Bool) : Fin 3 → Fin 3 → ℝ :=
  if j then TT (1 / 4) (1 / 8) else TT (1 / 8) (1 / 4)

/-- Renewal data of `W_exog(t)`, `t ∈ (0, 2)`. -/
noncomputable def exData (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) : RData Bool Bool (Fin 3) where
  T := Tex
  ρ := rhoT t
  κ := kap
  win a μ := a == μ
  T_nonneg := by
    intro j s s'
    cases j <;> fin_cases s <;> fin_cases s' <;> norm_num [Tex, TT, vv, zz]
  T_sum := by
    intro j s
    cases j <;> fin_cases s <;> norm_num [Tex, TT, vv, zz, Fin.sum_univ_three]
  ρ_nonneg := by
    obtain ⟨h0, h2⟩ := ht
    intro s; fin_cases s <;> simp [rhoT, vv, zz] <;> linarith
  ρ_sum := by simp [rhoT, vv, zz, Fin.sum_univ_three]; ring
  κ_nonneg := by
    intro s μ; cases μ <;> fin_cases s <;> norm_num [kap]
  κ_sum := by
    intro s; rw [Fintype.sum_bool]; simp [kap]

/-- The channel `W_exog(t)`. -/
noncomputable def Wexog (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) : FSC XA (YA Bool Bool) (Fin 3) :=
  (exData t ht).chan

/-- `A(w) = 4^{-i} 8^{-j}` for `i` pluses and `j` minuses. -/
noncomputable def Aw : List Bool → ℝ
  | [] => 1
  | j :: w => Aw w * if j then 1 / 4 else 1 / 8

/-- `B(w) = 8^{-i} 4^{-j}`. -/
noncomputable def Bw : List Bool → ℝ
  | [] => 1
  | j :: w => Bw w * if j then 1 / 8 else 1 / 4

theorem Aw_eq (w : List Bool) :
    Aw w = (1 / 4) ^ (w.count true) * (1 / 8) ^ (w.count false) := by
  induction w with
  | nil => simp [Aw]
  | cons j w ih => cases j <;> simp [Aw, ih, pow_succ] <;> ring

theorem Bw_eq (w : List Bool) :
    Bw w = (1 / 8) ^ (w.count true) * (1 / 4) ^ (w.count false) := by
  induction w with
  | nil => simp [Bw]
  | cons j w ih => cases j <;> simp [Bw, ih, pow_succ] <;> ring

theorem AB_bounds (w : List Bool) : 0 < Aw w ∧ Aw w ≤ (1 / 4) ^ w.length ∧ 0 < Bw w ∧
    Bw w ≤ (1 / 4) ^ w.length := by
  induction w with
  | nil => simp [Aw, Bw]
  | cons j w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hp : (0 : ℝ) < (1 / 4) ^ w.length := by positivity
    rw [List.length_cons, pow_succ]
    cases j <;> simp only [Aw, Bw, if_true, Bool.false_eq_true, if_false] <;>
      refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

theorem pow4_le_one (n : ℕ) : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem AB_abs (w : List Bool) : |Aw w| ≤ 1 ∧ |Bw w| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := AB_bounds w
  have := pow4_le_one w.length
  exact ⟨by rw [abs_of_pos h1]; linarith, by rw [abs_of_pos h3]; linarith⟩

variable (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2)

/-- State law after a word. -/
theorem ex_bw (w : List Bool) (i : Fin 3) :
    (exData t ht).bw w i = 1 / 3 + (t * Aw w * vv i - Bw w * zz i) / 12 := by
  induction w generalizing i with
  | nil => simp [RData.bw, exData, rhoT, Aw, Bw]
  | cons j w ih =>
    simp only [RData.bw, ih, Fin.sum_univ_three]
    cases j <;> fin_cases i <;> simp [exData, Tex, TT, vv, zz, Aw, Bw] <;> ring

/-- Win probabilities: `p₁(w) = 1/2 + (t A(w) - B(w))/24` and `p₀ = 1 - p₁`. -/
theorem ex_gw (w : List Bool) :
    (exData t ht).gw true w = 1 / 2 + (t * Aw w - Bw w) / 24 ∧
    (exData t ht).gw false w = 1 / 2 - (t * Aw w - Bw w) / 24 := by
  constructor <;>
  · simp only [RData.gw, RData.pw, RData.mkP, Fintype.sum_bool, Fin.sum_univ_three, ex_bw]
    simp [exData, kap, vv, zz]; ring

theorem ex_gmax (w : List Bool) :
    (exData t ht).gmax w = 1 / 2 + |t * Aw w - Bw w| / 24 := by
  obtain ⟨h1, h2⟩ := ex_gw t ht w
  rw [RData.gmax, h1, h2]
  rcases abs_cases (t * Aw w - Bw w) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · rw [max_eq_right (by linarith)]
  · rw [max_eq_left (by linarith)]; ring

theorem Eword_Aw : Eword Aw = 16 / 29 ∧ Eword Bw = 16 / 29 := by
  constructor
  · rw [Eword_of_solution (V := fun w => 32 / 29 * Aw w) (B := 2) (B' := 1) (fun w => (AB_abs w).1)
      (fun w => by have := (AB_abs w).1; rw [abs_mul]; norm_num; linarith)
      (fun w => by simp [avgStep, Aw]; ring)]
    norm_num [Aw]
  · rw [Eword_of_solution (V := fun w => 32 / 29 * Bw w) (B := 2) (B' := 1) (fun w => (AB_abs w).2)
      (fun w => by have := (AB_abs w).2; rw [abs_mul]; norm_num; linarith)
      (fun w => by simp [avgStep, Bw]; ring)]
    norm_num [Bw]

theorem tA_abs {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) (w : List Bool) : |t * Aw w - Bw w| ≤ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := AB_bounds w
  have := pow4_le_one w.length
  obtain ⟨h5, h6⟩ := ht
  rw [abs_le]; constructor <;> nlinarith

theorem Eword_tA : Eword (fun w => t * Aw w - Bw w) = 16 / 29 * (t - 1) := by
  have h := Eword_add (f := fun w => t * Aw w) (g := fun w => (-1) * Bw w) (B := |t|) (B' := 1)
    (fun w => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (AB_abs w).1)
    (fun w => by rw [abs_mul]; simpa using (AB_abs w).2)
  rw [Eword_const_mul, Eword_const_mul, Eword_Aw.1, Eword_Aw.2] at h
  rw [show (fun w => t * Aw w - Bw w) = fun w => t * Aw w + (-1) * Bw w by funext w; ring, h]; ring

/-- Mean absolute difference `E|t A(W) - B(W)|`. -/
noncomputable def fE (t : ℝ) : ℝ := Eword fun w => |t * Aw w - Bw w|

/-- Feedback capacity along the family. -/
theorem capFb_exog : (Wexog t ht).capFb = 1 / 16 + 1 / 192 * fE t := by
  rw [Wexog, RData.capFb_eq]
  have : (exData t ht).gmax = fun w => (1 / 2 : ℝ) + 1 / 24 * |t * Aw w - Bw w| := by
    funext w; rw [ex_gmax]; ring
  rw [this, Eword_add (B := 1 / 2) (B' := 1) (fun w => by norm_num) (fun w => by
    have := tA_abs ht w; rw [abs_mul, abs_abs]; norm_num; linarith), Eword_const, Eword_const_mul, fE]
  ring

/-- Capacity without feedback along the family. -/
theorem capNoFb_exog : (Wexog t ht).capNoFb = 1 / 16 + 1 / 348 * |t - 1| := by
  rw [Wexog, RData.capNoFb_eq]
  have h1 : (exData t ht).gw true = fun w => (1 / 2 : ℝ) + 1 / 24 * (t * Aw w - Bw w) := by
    funext w; rw [(ex_gw t ht w).1]; ring
  have h0 : (exData t ht).gw false = fun w => (1 / 2 : ℝ) + -(1 / 24) * (t * Aw w - Bw w) := by
    funext w; rw [(ex_gw t ht w).2]; ring
  rw [h1, h0, Eword_add (B := 1 / 2) (B' := 1) (fun w => by norm_num) (fun w => by
      have := tA_abs ht w; rw [abs_mul]; norm_num; linarith),
    Eword_add (B := 1 / 2) (B' := 1) (fun w => by norm_num) (fun w => by
      have := tA_abs ht w; rw [abs_mul]; norm_num; linarith),
    Eword_const, Eword_const_mul, Eword_const_mul, Eword_tA]
  rcases abs_cases (t - 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

/-! ### Closed form at `t = 1` -/

/-- Letter difference: pluses minus minuses. -/
def dw : List Bool → ℤ
  | [] => 0
  | j :: w => dw w + if j then 1 else -1

theorem dw_eq (w : List Bool) : dw w = (w.count true : ℤ) - w.count false := by
  induction w with
  | nil => simp [dw]
  | cons j w ih => cases j <;> simp [dw, ih] <;> ring

theorem Aw_eq_Bw (w : List Bool) : Aw w = Bw w * (2 : ℝ) ^ dw w := by
  induction w with
  | nil => simp [Aw, Bw, dw]
  | cons j w ih =>
    cases j <;> simp only [Aw, Bw, dw, ih, if_true, Bool.false_eq_true, if_false]
    · rw [zpow_add₀ (by norm_num), zpow_neg_one]; ring
    · rw [zpow_add₀ (by norm_num), zpow_one]; ring

/-- Decay rate: `1/u` with `u = 16 + √254`. -/
noncomputable def ru : ℝ := (16 - √254) / 2

theorem ru_facts : 0 < ru ∧ ru < 1 ∧ 1 / 16 * ru + 1 / 32 * ru⁻¹ = 1 ∧ ru = (16 - √254) / 2 := by
  have hs : √254 ^ 2 = 254 := Real.sq_sqrt (by norm_num)
  have h1 : √254 < 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 15 < √254 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h0 : 0 < ru := by unfold ru; linarith
  refine ⟨h0, by unfold ru; linarith, ?_, rfl⟩
  have : 1 / 16 * ru ^ 2 + 1 / 32 = ru := by unfold ru; nlinarith
  field_simp
  field_simp at this
  linarith

/-- Explicit solution of the Poisson equation for `|A - B|`. -/
noncomputable def Vsol (κ : ℝ) (w : List Bool) : ℝ :=
  32 / 29 * |Aw w - Bw w| + κ * (max (Aw w) (Bw w) * ru ^ (dw w).natAbs)

theorem Vsol_step {κ : ℝ} (hκ : κ = 2 / 29 + κ * (ru / 8)) (w : List Bool) :
    Vsol κ w = |Aw w - Bw w| + avgStep (Vsol κ) w := by
  obtain ⟨hr0, hr1, hr, -⟩ := ru_facts
  obtain ⟨hA, -, hB, -⟩ := AB_bounds w
  have hAB := Aw_eq_Bw w
  have havg : avgStep (Vsol κ) w = 1 / 4 * (Vsol κ (true :: w) + Vsol κ (false :: w)) := by
    simp [avgStep]; norm_num
  rw [havg]
  unfold Vsol
  simp only [Aw, Bw, dw, if_true, Bool.false_eq_true, if_false]
  set b := Bw w
  rcases lt_trichotomy (dw w) 0 with hd | hd | hd
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, dw w = -((n : ℤ) + 1) := ⟨(-dw w - 1).toNat, by omega⟩
    have hq : (2 : ℝ) ^ dw w ≤ 1 / 2 := by
      rw [hn, zpow_neg, one_div]
      apply inv_anti₀ (by norm_num)
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ ((n : ℤ) + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    set q := (2 : ℝ) ^ dw w
    have hq0 : 0 < q := by positivity
    rw [hAB]
    have e1 : (dw w).natAbs = n + 1 := by omega
    have e2 : (dw w + 1).natAbs = n := by omega
    have e3 : (dw w + -1).natAbs = n + 2 := by omega
    rw [e1, e2, e3, abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith),
      max_eq_right (by nlinarith), max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    have hr' : 1 / 16 * ru ^ 2 + 1 / 32 = ru := by field_simp at hr ⊢; linarith
    have : κ * (b * ru ^ (n + 1)) =
        1 / 4 * (κ * (b * (1 / 8) * ru ^ n) + κ * (b * (1 / 4) * ru ^ (n + 2))) := by
      rw [pow_succ, pow_add]; linear_combination (-(κ * b * ru ^ n)) * hr'
    linear_combination this
  · rw [hAB, hd]
    simp only [zpow_zero, mul_one, sub_self, abs_zero, max_self]
    rw [abs_of_pos (by nlinarith), abs_of_neg (by nlinarith), max_eq_left (by nlinarith),
      max_eq_right (by nlinarith)]
    norm_num
    linear_combination b * hκ
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, dw w = (n : ℤ) + 1 := ⟨(dw w - 1).toNat, by omega⟩
    have hq : 2 ≤ (2 : ℝ) ^ dw w := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ dw w := zpow_le_zpow_right₀ (by norm_num) (by omega)
    set q := (2 : ℝ) ^ dw w
    rw [hAB]
    have e1 : (dw w).natAbs = n + 1 := by omega
    have e2 : (dw w + 1).natAbs = n + 2 := by omega
    have e3 : (dw w + -1).natAbs = n := by omega
    rw [e1, e2, e3, abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith),
      max_eq_left (by nlinarith), max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
    have hr' : 1 / 16 * ru ^ 2 + 1 / 32 = ru := by field_simp at hr ⊢; linarith
    have : κ * (b * q * ru ^ (n + 1)) =
        1 / 4 * (κ * (b * q * (1 / 4) * ru ^ (n + 2)) + κ * (b * q * (1 / 8) * ru ^ n)) := by
      rw [pow_succ, pow_add]; linear_combination (-(κ * b * q * ru ^ n)) * hr'
    linear_combination this

/-- `E|A(W) - B(W)| = 1/(29 √(127/128))`. -/
theorem fE_one : fE 1 = 1 / (29 * √(127 / 128)) := by
  obtain ⟨hr0, hr1, hr, hru⟩ := ru_facts
  set κ : ℝ := 2 / 29 / (1 - ru / 8) with hκ
  have hκ' : κ = 2 / 29 + κ * (ru / 8) := by
    have hne : (1 - ru / 8) ≠ 0 := by have : 0 < 1 - ru / 8 := by linarith
                                      exact this.ne'
    have : κ * (1 - ru / 8) = 2 / 29 := by rw [hκ, div_mul_cancel₀ _ hne]
    linarith
  have hκ0 : 0 < κ := by rw [hκ]; apply div_pos <;> linarith
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  have h := Eword_of_solution (g := fun w => |Aw w - Bw w|) (V := Vsol κ) (B := 5) (B' := 3)
    (fun w => by have := tA_abs (t := 1) ⟨by norm_num, by norm_num⟩ w; rwa [one_mul, ← abs_abs] at this)
    (fun w => by
      obtain ⟨h1, h2, h3, h4⟩ := AB_bounds w
      have h5 := pow4_le_one w.length
      have h6 : |Aw w - Bw w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h7 : max (Aw w) (Bw w) ≤ 1 := max_le (by linarith) (by linarith)
      have h8 : 0 < max (Aw w) (Bw w) := lt_max_of_lt_left h1
      have h9 : ru ^ (dw w).natAbs ≤ 1 := pow_le_one₀ hr0.le hr1.le
      have h10 : 0 < ru ^ (dw w).natAbs := by positivity
      have h11 : max (Aw w) (Bw w) * ru ^ (dw w).natAbs ≤ 1 := by nlinarith
      have h12 : κ * (max (Aw w) (Bw w) * ru ^ (dw w).natAbs) ≤ 1 := by nlinarith [mul_pos h8 h10]
      have h13 : 0 < κ * (max (Aw w) (Bw w) * ru ^ (dw w).natAbs) := by positivity
      unfold Vsol
      rw [abs_of_nonneg (by positivity)]
      linarith)
    (Vsol_step hκ')
  unfold fE
  simp only [one_mul]
  rw [h]
  have hV : Vsol κ [] = κ := by simp [Vsol, Aw, Bw, dw]
  rw [hV]
  have hs : √254 ^ 2 = 254 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √254 := Real.sqrt_pos.2 (by norm_num)
  have h1 : √(127 / 128 : ℝ) = √254 / 16 := by
    rw [show (127 / 128 : ℝ) = 254 / 16 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h1, hκ, hru]
  have h2 : √254 < 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : 0 < 1 - (16 - √254) / 2 / 8 := by linarith
  rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem one_mem : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by constructor <;> norm_num

/-- The channel `W_exog = W_exog(1)`. -/
noncomputable def Wex : FSC XA (YA Bool Bool) (Fin 3) := Wexog 1 one_mem

theorem Wex_capNoFb : Wex.capNoFb = 1 / 16 := by rw [Wex, capNoFb_exog]; norm_num

theorem Wex_capFb : Wex.capFb = 1 / 16 + 1 / (5568 * √(127 / 128)) := by
  rw [Wex, capFb_exog, fE_one]
  generalize √(127 / 128 : ℝ) = s
  rw [div_mul_div_comm, ← mul_assoc]; norm_num

theorem Wex_capFb_enclosure :
    (0.062680303392 : ℝ) ≤ Wex.capFb ∧ Wex.capFb ≤ 0.062680303393 := by
  rw [Wex_capFb]
  have h1 : (0.99608609 : ℝ) < √(127 / 128) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(127 / 128 : ℝ) < 0.996086092 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have : (0.000180303392 : ℝ) ≤ 1 / (5568 * √(127 / 128)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 1 / (5568 * √(127 / 128 : ℝ)) ≤ 0.000180303393 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
