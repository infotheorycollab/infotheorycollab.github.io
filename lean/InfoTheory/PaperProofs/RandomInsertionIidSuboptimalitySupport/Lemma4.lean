import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Step5
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Lemma3

/-! # Lemma 4 (meeting is likely). -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {m : ℕ}

/-- `u_m = 2 e^{-dρ/8} + 2^{1 - dρ/2}`, `d = ⌊m/4⌋`, `ρ = pq/2`. -/
def um (p : ℝ) (m : ℕ) : ℝ :=
  2 * Real.exp (-((m / 4 : ℕ) * (p * (1 - p) / 2) / 8)) +
    (2 : ℝ) ^ (1 - (m / 4 : ℕ) * (p * (1 - p) / 2) / 2)

/-- The prefix `ys(x, h)`. -/
abbrev pref (x : Fin m → Bool) (h : Fin m → Option Bool) : List Bool := (out x h).take m

theorem Zc_pos (hp : 0 < p) (hp1 : p < 1) (x : Fin m → Bool) (h : Fin m → Option Bool) :
    0 < Zc p x (pref x h) := by
  refine (hw_pos hp hp1 h).trans_le ?_
  unfold Zc
  have : cls p x (pref x h) h = hw p h := by unfold cls; rw [if_pos rfl]
  rw [← this]
  exact single_le_sum (fun h' _ => cls_nonneg hp hp1 x _ h') (mem_univ h)

/-- The conditional probability that a posterior draw `h'` does not meet `h`. -/
def psi (p : ℝ) (k : ℕ) (x : Fin m → Bool) (h : Fin m → Option Bool) : ℝ :=
  ∑ h', (if pref x h' = pref x h ∧ ¬ meets k h h' then hw p h' else 0) / Zc p x (pref x h)

/-- **Step 1**: `E[ν | x] = E[ψ | x]`. -/
theorem sum_nuH_eq (hp : 0 < p) (hp1 : p < 1) (x : Fin m → Bool) :
    ∑ h, hw p h * nuH p x h = ∑ h, hw p h * psi p (m / 2) x h := by
  have hμ := hw_nonneg (n := m) hp hp1
  rw [sum_tower hμ (fun h => pref x h) (psi p (m / 2) x)]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  rw [show mass (hw p) (fun h => pref x h) h = Zc p x (pref x h) from mass_take_eq x h]
  unfold nuH nu NM
  rw [sq, ← div_div]
  congr 1
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun h1 _ => ?_
  by_cases t : pref x h1 = pref x h
  · rw [if_pos t]
    unfold psi
    rw [t, mul_sum, sum_div]
    refine sum_congr rfl fun h2 _ => ?_
    unfold cls
    rw [if_pos t]
    by_cases t2 : pref x h2 = pref x h <;> by_cases mt : meets (m / 2) h1 h2 <;>
      simp [t2, mt, pref] at * <;> ring
  · rw [if_neg t]
    refine div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun h2 _ => ?_))
    unfold cls; rw [if_neg t]; split_ifs <;> ring

/-- Swapping the roles of the true and the posterior history. -/
theorem sum_swap_post (hp : 0 < p) (hp1 : p < 1) (x : Fin m → Bool)
    (F : (Fin m → Option Bool) → ℝ) :
    ∑ h, hw p h * ∑ h', (if pref x h' = pref x h then hw p h' else 0) / Zc p x (pref x h) * F h' =
      ∑ h', hw p h' * F h' := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h' _ => ?_
  have hZ := Zc_pos hp hp1 x h'
  have : ∀ h, hw p h * ((if pref x h' = pref x h then hw p h' else 0) / Zc p x (pref x h) * F h') =
      hw p h' * F h' * ((if pref x h = pref x h' then hw p h else 0) / Zc p x (pref x h')) := by
    intro h
    by_cases t : pref x h' = pref x h
    · rw [if_pos t, if_pos t.symm, t]; ring
    · rw [if_neg t, if_neg (Ne.symm t)]; ring
  simp_rw [this, ← mul_sum, ← sum_div]
  have hs : ∑ h, (if pref x h = pref x h' then hw p h else 0) = Zc p x (pref x h') := by
    unfold Zc cls; rfl
  rw [hs, div_self hZ.ne', mul_one]

theorem pat12_ne_pat21 : pat12 ≠ pat21 := by
  intro e
  have := congrFun (congrFun (congrFun e false) none) (some false)
  simp [pat12, pat21] at this

/-- **Lemma 4**: `E_U ν(X, ys) ≤ u_m` for `m ≥ 2`. -/
theorem lemma4 (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m) : Enu p m ≤ um p m := by
  set k := m / 2
  set d := m / 4
  have hk : 2 * k ≤ m := Nat.mul_div_le m 2
  have hk1 : 1 ≤ k := by omega
  have hd : 2 * d ≤ k := by omega
  set ρ := p * (1 - p) / 2
  set T : ℝ := d * ρ / 2
  set B : ℝ := Real.exp (T * Real.log 2)
  have hB : 0 < B := Real.exp_pos _
  have hw0 := hw_nonneg (n := m) hp hp1
  -- indicator bound
  set I12 : (Fin m → Bool) → (Fin m → Option Bool) → ℝ := fun x h =>
    if (cnt pat12 d x h : ℝ) < T then 1 else 0
  set I21 : (Fin m → Bool) → (Fin m → Option Bool) → ℝ := fun x h =>
    if (cnt pat21 d x h : ℝ) < T then 1 else 0
  set IN : (Fin m → Bool) → (Fin m → Option Bool) → ℝ := fun x h =>
    if B ≤ calN k x (pref x h) h then 1 else 0
  have pw : ∀ x h h', pref x h' = pref x h → ¬ meets k h h' → 1 ≤ I12 x h' + I21 x h' + IN x h := by
    intro x h h' hπ hnm
    have hn : ∀ j, 1 ≤ j → j ≤ k → Lc j h ≠ Lc j h' := fun j a b e => hnm ⟨j, a, b, e⟩
    have hpow : ∀ c : ℕ, T ≤ c → B ≤ (2 : ℝ) ^ c := by
      intro c hc
      rw [← Real.exp_log (show (0 : ℝ) < 2 ^ c by positivity), Real.log_pow]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (Real.log_pos one_lt_two).le)
    have hI : ∀ x h, 0 ≤ I12 x h ∧ 0 ≤ I21 x h ∧ 0 ≤ IN x h := fun x h => by
      simp only [I12, I21, IN]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
    rcases lt_or_gt_of_ne (hn 1 le_rfl hk1) with h1 | h1
    · have hs := const_sign (by omega) hn h1
      by_cases c : (cnt pat12 d x h' : ℝ) < T
      · have := (hI x h').2.1; have := (hI x h).2.2; simp only [I12, if_pos c]; linarith
      · have hge := calN_ge pat12 (Or.inl rfl) hk hd x h h' hπ
          (fun j a b => ⟨fun _ => hs j a b, fun e => absurd e pat12_ne_pat21⟩)
        have : IN x h = 1 := by
          simp only [IN]; rw [if_pos ((hpow _ (not_lt.1 c)).trans hge)]
        have := (hI x h').1; have := (hI x h').2.1; linarith
    · have hs := const_sign (g := h') (g' := h) (by omega) (fun j a b e => hn j a b e.symm) h1
      by_cases c : (cnt pat21 d x h' : ℝ) < T
      · have := (hI x h').1; have := (hI x h).2.2; simp only [I21, if_pos c]; linarith
      · have hge := calN_ge pat21 (Or.inr rfl) hk hd x h h' hπ
          (fun j a b => ⟨fun e => absurd e.symm pat12_ne_pat21, fun _ => hs j a b⟩)
        have : IN x h = 1 := by
          simp only [IN]; rw [if_pos ((hpow _ (not_lt.1 c)).trans hge)]
        have := (hI x h').1; have := (hI x h').2.1; linarith
  -- ψ ≤ ...
  have hpsi : ∀ x h, psi p k x h ≤
      ∑ h', (if pref x h' = pref x h then hw p h' else 0) / Zc p x (pref x h) *
        (I12 x h' + I21 x h') + IN x h := by
    intro x h
    have hZ := Zc_pos hp hp1 x h
    have hone : ∑ h', (if pref x h' = pref x h then hw p h' else 0) / Zc p x (pref x h) = 1 := by
      rw [← sum_div]; unfold Zc cls
      rw [div_self (by have := Zc_pos hp hp1 x h; unfold Zc cls at this; exact this.ne')]
    calc psi p k x h ≤ ∑ h', (if pref x h' = pref x h then hw p h' else 0) / Zc p x (pref x h) *
          (I12 x h' + I21 x h' + IN x h) := by
          unfold psi
          refine sum_le_sum fun h' _ => ?_
          by_cases t : pref x h' = pref x h
          · rw [if_pos t]
            by_cases mt : meets k h h'
            · simp only [mt, not_true_eq_false, and_false, ite_false, zero_div]
              have := pw x h h' t
              exact mul_nonneg (div_nonneg (hw0 h') hZ.le) (by
                simp only [I12, I21, IN]; split_ifs <;> norm_num)
            · rw [if_pos ⟨t, mt⟩]
              have := pw x h h' t mt
              have hq : 0 ≤ hw p h' / Zc p x (pref x h) := div_nonneg (hw0 h') hZ.le
              nlinarith
          · rw [if_neg (fun h => t h.1), if_neg t]; simp
      _ = _ := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, hone, one_mul]
  -- assemble
  have hE : Enu p m ≤ (∑ x : Fin m → Bool, ∑ h, hw p h * (I12 x h + I21 x h) +
      ∑ x : Fin m → Bool, ∑ h, hw p h * IN x h) / 2 ^ m := by
    unfold Enu
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [sum_nuH_eq hp hp1 x, ← sum_swap_post hp hp1 x (fun h' => I12 x h' + I21 x h'),
      ← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpsi x h) (hw0 h)
  refine hE.trans ?_
  have c12 := chernoff hp hp1 pat12 sum_pat12 (show 2 * d ≤ m by omega)
  have c21 := chernoff hp hp1 pat21 sum_pat21 (show 2 * d ≤ m by omega)
  have mk := exp_calN hp hp1 hk hk1
  have hmk : ∑ x : Fin m → Bool, ∑ h, (2 : ℝ)⁻¹ ^ m * hw p h * IN x h ≤ 2 / B := by
    rw [le_div_iff₀ hB]
    refine le_trans ?_ mk
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun h _ => ?_
    have hc0 : 0 ≤ calN k x (pref x h) h :=
      sum_nonneg fun α _ => by split_ifs <;> norm_num
    simp only [IN]
    split_ifs with hc
    · have := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m) (hw0 h)
      nlinarith
    · simp only [mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg (by positivity) (hw0 h)) hc0
  rw [add_div, sum_div, sum_div]
  have e1 : ∀ x : Fin m → Bool, (∑ h, hw p h * (I12 x h + I21 x h)) / 2 ^ m =
      ∑ h, (if (cnt pat12 d x h : ℝ) < T then (2 : ℝ)⁻¹ ^ m * hw p h else 0) +
      ∑ h, (if (cnt pat21 d x h : ℝ) < T then (2 : ℝ)⁻¹ ^ m * hw p h else 0) := by
    intro x
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    simp only [I12, I21]
    rw [inv_pow]
    split_ifs <;> field_simp <;> ring
  have e2 : ∀ x : Fin m → Bool, (∑ h, hw p h * IN x h) / 2 ^ m =
      ∑ h, (2 : ℝ)⁻¹ ^ m * hw p h * IN x h := by
    intro x; rw [sum_div]; refine sum_congr rfl fun h _ => ?_; rw [inv_pow]; field_simp
  simp_rw [e1, e2, sum_add_distrib]
  have hB2 : 2 / B = (2 : ℝ) ^ (1 - d * ρ / 2) := by
    rw [Real.rpow_def_of_pos two_pos, sub_eq_add_neg, mul_add, Real.exp_add, mul_one,
      Real.exp_log two_pos, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; simp only [T]; ring
  unfold um
  rw [← hB2]
  linarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
