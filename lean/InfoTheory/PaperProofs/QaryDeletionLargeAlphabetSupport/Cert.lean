import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Expansion

/-! A rational certificate checker for the finite-alphabet converse, and the proof of its
soundness: an accepted certificate bounds the high-deletion limit. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

/-! ### Rational arithmetic -/

/-- Round down to a multiple of `2⁻⁹⁶`. -/
def rdn (x : ℚ) : ℚ := (⌊x * 2 ^ 96⌋ : ℚ) / 2 ^ 96
/-- Round up to a multiple of `2⁻⁹⁶`. -/
def rup (x : ℚ) : ℚ := (⌈x * 2 ^ 96⌉ : ℚ) / 2 ^ 96

theorem rdn_le (x : ℚ) : rdn x ≤ x := by
  unfold rdn; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
theorem le_rup (x : ℚ) : x ≤ rup x := by
  unfold rup; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
theorem rdn_nonneg {x : ℚ} (h : 0 ≤ x) : 0 ≤ rdn x := by
  unfold rdn
  have : (0:ℤ) ≤ ⌊x * 2 ^ 96⌋ := Int.floor_nonneg.mpr (by positivity)
  have : (0:ℚ) ≤ (⌊x * 2 ^ 96⌋ : ℚ) := by exact_mod_cast this
  positivity

/-- Partial sums of the exponential series. -/
def tay (c : ℚ) : ℕ → ℕ → ℚ → ℚ
  | 0, _, _ => 0
  | n + 1, i, u => u + tay c n (i + 1) (u * c / (i + 1))

theorem tay_eq (c : ℚ) (n i : ℕ) :
    tay c n i (c ^ i / i !) = ∑ k ∈ Finset.range n, c ^ (i + k) / (i + k)! := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : c ^ i / (i ! : ℚ) * c / (i + 1) = c ^ (i + 1) / ((i + 1)! : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [tay, e, ih, Finset.sum_range_succ', add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [show i + 1 + k = i + (k + 1) by omega]

def sqLo : ℕ → ℚ → ℚ
  | 0, x => x
  | j + 1, x => sqLo j (rdn (x * x))
def sqUp : ℕ → ℚ → ℚ
  | 0, x => x
  | j + 1, x => sqUp j (rup (x * x))

/-- Lower bound for `exp c`, `c ≥ 0`. -/
def expLo (c : ℚ) : ℚ := sqLo 9 (rdn (tay (c / 512) 12 0 1))
/-- Upper bound for `exp c`, `0 ≤ c ≤ 512`. -/
def expUp (c : ℚ) : ℚ :=
  sqUp 9 (rup (tay (c / 512) 12 0 1 + (c / 512) ^ 12 * 13 / (479001600 * 12)))

theorem sqLo_le (j : ℕ) (x : ℚ) (y : ℝ) (h0 : 0 ≤ x) (h : (x:ℝ) ≤ exp y) :
    (sqLo j x : ℝ) ≤ exp (2 ^ j * y) := by
  induction j generalizing x y with
  | zero => simpa [sqLo] using h
  | succ j ih =>
    have h1 : ((rdn (x * x) : ℚ) : ℝ) ≤ exp (2 * y) := by
      have : ((rdn (x * x) : ℚ) : ℝ) ≤ ((x * x : ℚ) : ℝ) := by exact_mod_cast rdn_le _
      refine this.trans ?_
      push_cast
      rw [two_mul, exp_add]
      have hx : (0:ℝ) ≤ x := by exact_mod_cast h0
      exact mul_le_mul h h hx (exp_pos _).le
    have := ih _ _ (rdn_nonneg (mul_nonneg h0 h0)) h1
    rw [sqLo, pow_succ, mul_assoc]; exact this

theorem le_sqUp (j : ℕ) (x : ℚ) (y : ℝ) (h : exp y ≤ (x:ℝ)) :
    exp (2 ^ j * y) ≤ (sqUp j x : ℝ) := by
  induction j generalizing x y with
  | zero => simpa [sqUp] using h
  | succ j ih =>
    have h1 : exp (2 * y) ≤ ((rup (x * x) : ℚ) : ℝ) := by
      have : ((x * x : ℚ) : ℝ) ≤ ((rup (x * x) : ℚ) : ℝ) := by exact_mod_cast le_rup _
      refine le_trans ?_ this
      push_cast
      rw [two_mul, exp_add]
      exact mul_le_mul h h (exp_pos _).le ((exp_pos _).le.trans h)
    rw [sqUp, pow_succ, mul_assoc]; exact ih _ _ h1

theorem tay_cast (c : ℚ) : ((tay c 12 0 1 : ℚ) : ℝ) = ∑ k ∈ Finset.range 12, (c:ℝ) ^ k / k ! := by
  have h := tay_eq c 12 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at h
  rw [h]; push_cast; rfl

theorem expLo_le {c : ℚ} (hc : 0 ≤ c) : (expLo c : ℝ) ≤ exp c := by
  have h0 : (0:ℝ) ≤ ((c / 512 : ℚ) : ℝ) := by exact_mod_cast (by positivity : (0:ℚ) ≤ c / 512)
  have h1 : ((tay (c / 512) 12 0 1 : ℚ) : ℝ) ≤ exp ((c / 512 : ℚ) : ℝ) := by
    rw [tay_cast]; exact sum_le_exp_of_nonneg h0 12
  have h2 : (0:ℚ) ≤ tay (c / 512) 12 0 1 := by
    have : (0:ℝ) ≤ ((tay (c / 512) 12 0 1 : ℚ) : ℝ) := by
      rw [tay_cast]; exact Finset.sum_nonneg fun k _ => by positivity
    exact_mod_cast this
  have h3 : ((rdn (tay (c / 512) 12 0 1) : ℚ) : ℝ) ≤ exp ((c / 512 : ℚ) : ℝ) :=
    le_trans (by exact_mod_cast rdn_le _) h1
  have := sqLo_le 9 _ _ (rdn_nonneg h2) h3
  unfold expLo
  refine this.trans (le_of_eq ?_)
  congr 1; push_cast; ring

theorem le_expUp {c : ℚ} (hc : 0 ≤ c) (hc1 : c ≤ 512) : exp c ≤ (expUp c : ℝ) := by
  have h0 : (0:ℝ) ≤ ((c / 512 : ℚ) : ℝ) := by exact_mod_cast (by positivity : (0:ℚ) ≤ c / 512)
  have h1 : ((c / 512 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast (by rw [div_le_one (by norm_num)]; exact hc1 : c / 512 ≤ (1:ℚ))
  have h2 := exp_bound' h0 h1 (n := 12) (by norm_num)
  have h3 : exp ((c / 512 : ℚ) : ℝ) ≤ ((rup (tay (c / 512) 12 0 1 +
      (c / 512) ^ 12 * 13 / (479001600 * 12)) : ℚ) : ℝ) := by
    refine le_trans (h2.trans (le_of_eq ?_)) (by exact_mod_cast le_rup _ :
      ((tay (c / 512) 12 0 1 + (c / 512) ^ 12 * 13 / (479001600 * 12) : ℚ) : ℝ) ≤ _)
    rw [Rat.cast_add, tay_cast]
    push_cast
    norm_num [Nat.factorial]
  have := le_sqUp 9 _ _ h3
  unfold expUp
  refine le_trans (le_of_eq ?_) this
  congr 1; push_cast; ring

/-- Checks `ln y ≤ c`. -/
def geLog (c y : ℚ) : Bool :=
  if 0 ≤ c then decide (y ≤ expLo c) else decide (-c ≤ 512 ∧ y * expUp (-c) ≤ 1)
/-- Checks `c ≤ ln y`. -/
def leLog (c y : ℚ) : Bool :=
  if 0 ≤ c then decide (c ≤ 512 ∧ expUp c ≤ y) else decide (1 ≤ y * expLo (-c))

theorem geLog_sound {c y : ℚ} (h : geLog c y = true) {z : ℝ} (hz : 0 < z) (hzy : z ≤ y) :
    log z ≤ c := by
  rw [log_le_iff_le_exp hz]
  refine hzy.trans ?_
  unfold geLog at h
  split at h
  · rename_i hc
    exact le_trans (by exact_mod_cast of_decide_eq_true h) (expLo_le hc)
  · rename_i hc
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have hy : (0:ℝ) < y := hz.trans_le hzy
    have h3 := le_expUp (c := -c) (by linarith) h1
    have h4 : (y:ℝ) * expUp (-c) ≤ 1 := by exact_mod_cast h2
    have h5 := (mul_le_mul_of_nonneg_left h3 hy.le).trans h4
    push_cast at h5
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h5
    exact h5

theorem leLog_sound {c y : ℚ} (h : leLog c y = true) (hy : 0 < y) : (c:ℝ) ≤ log y := by
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  rw [le_log_iff_exp_le hy']
  unfold leLog at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    exact (le_expUp hc h1).trans (by exact_mod_cast h2)
  · rename_i hc
    have h2 := of_decide_eq_true h
    have h3 := expLo_le (c := -c) (by linarith)
    have h4 : (1:ℝ) ≤ y * expLo (-c) := by exact_mod_cast h2
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 hy'.le)
    push_cast at h5
    rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at h5
    exact h5

/-! ### The exponent on a grid -/

/-- Certificate data. `P` is the certified gap below `ln q`. -/
structure Par where
  s : ℚ
  w : ℚ
  t : ℚ
  b : ℚ
  lz : ℚ
  lw : ℚ
  tl : ℚ
  E : ℚ
  x0 : ℚ
  l0 : ℚ
  m : ℚ
  P : ℚ

/-- Upper bound for the exponent on an interval ending at `y`. -/
def cell (p : Par) (v ln y eLo eUp : ℚ) : ℚ :=
  ln - 1 + (p.lz + p.b) * v - p.b + max (p.lz - p.lw - eLo / (2 * y)) 0 * (1 - (1 - eUp) / y)

def gridOK (p : Par) (G : ℚ) : ℚ → ℚ → ℚ → ℚ → List ℕ → Bool
  | a, _, _, _, [] => decide (p.t ≤ a)
  | a, eLo, eUp, ln, n :: l =>
    let y := n / G
    let d := y - a
    let eLo' := rdn (eLo * (1 - d + d ^ 2 / 2 - d ^ 3 / 6))
    let eUp' := rup (eUp * (1 - d + d ^ 2 / 2 - d ^ 3 / 6 + d ^ 4 / 24))
    let ln' := rup (ln + (y / a - a / y) / 2)
    decide (0 < d ∧ d ≤ 1 ∧ cell p ((1 - eLo) / a) ln' y eLo' eUp' ≤ -p.m) &&
      gridOK p G y eLo' eUp' ln' l

theorem rdef_mono : MonotoneOn rdef (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy => (rdef_deriv (ne_of_gt hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) fun y hy => ?_ <;> rw [interior_Ioi] at hy
  · exact (rdef_deriv (ne_of_gt hy)).differentiableAt.differentiableWithinAt
  · have hy0 : 0 < y := hy
    rw [(rdef_deriv hy0.ne').deriv]
    refine div_nonneg (div_nonneg ?_ hy0.le) hy0.le
    have h1 : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-y)).le
    rw [← exp_add] at h2; simp at h2
    linarith

theorem cell_sound {p : Par} {B : ℝ} (hbB : (p.b:ℝ) ≤ B) (hlz : log (exp p.s - 1) ≤ p.lz)
    (hlw : (p.lw:ℝ) ≤ log p.w) (hAb : 0 ≤ p.lz + p.b) (hs : (0:ℝ) < p.s)
    {v ln y eLo eUp : ℚ} {x : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hv : 1 - rdef x ≤ v) (hln : log (y / p.s) ≤ ln) (h1 : (eLo:ℝ) ≤ exp (-y))
    (h2 : exp (-y) ≤ (eUp:ℝ)) (hc : cell p v ln y eLo eUp ≤ -p.m) :
    Phi B p.s p.w x ≤ B - p.m := by
  have hy : (0:ℝ) < y := hx.trans_le hxy
  have hc' : (cell p v ln y eLo eUp : ℝ) ≤ -p.m := by exact_mod_cast hc
  unfold cell at hc'
  push_cast at hc'
  have r0 := rdef_nonneg hx
  have r1 := rdef_le_one hx
  have r2 : rdef x ≤ rdef y := rdef_mono hx hy hxy
  have a1 : log (x / p.s) ≤ ln :=
    (log_le_log (div_pos hx hs) (div_le_div_of_nonneg_right hxy hs.le)).trans hln
  have hAb' : (0:ℝ) ≤ p.lz + p.b := by exact_mod_cast hAb
  have a2 : (B + log (exp p.s - 1)) * (1 - rdef x) - B ≤ (p.lz + p.b) * v - p.b := by
    have k1 : log (exp p.s - 1) * (1 - rdef x) ≤ p.lz * (1 - rdef x) :=
      mul_le_mul_of_nonneg_right hlz (by linarith)
    have k2 : (p.b:ℝ) * rdef x ≤ B * rdef x := mul_le_mul_of_nonneg_right hbB r0
    have k3 := mul_le_mul_of_nonneg_left hv hAb'
    linarith
  have a3 : max (-log p.w + log (exp p.s - 1) - exp (-x) / (2 * x)) 0 * rdef x ≤
      max ((p.lz:ℝ) - p.lw - eLo / (2 * y)) 0 * (1 - (1 - eUp) / y) := by
    have k1 : (eLo:ℝ) / (2 * y) ≤ exp (-x) / (2 * x) := by
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (by linarith)) (by positivity) (by linarith)
    have k2 : rdef x ≤ 1 - (1 - eUp) / y := by
      refine r2.trans ?_
      unfold rdef
      have := div_le_div_of_nonneg_right (sub_le_sub_left h2 1) hy.le
      linarith
    exact mul_le_mul (max_le_max (by linarith) le_rfl) k2 r0 (le_max_right _ _)
  unfold Phi
  linarith

theorem log_step {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) : log y ≤ log a + (y / a - a / y) / 2 := by
  have hy : 0 < y := ha.trans_le hay
  have hq : 0 < y / a := div_pos hy ha
  have h1 : 0 ≤ log (y / a) := log_nonneg ((one_le_div ha).mpr hay)
  have h2 := self_le_sinh_iff.mpr h1
  rw [sinh_log hq, inv_div, log_div hy.ne' ha.ne'] at h2
  linarith

theorem grid_sound {p : Par} {B : ℝ} (hbB : (p.b:ℝ) ≤ B) (hlz : log (exp p.s - 1) ≤ p.lz)
    (hlw : (p.lw:ℝ) ≤ log p.w) (hAb : 0 ≤ p.lz + p.b) (hs : (0:ℝ) < p.s) (G : ℚ) (l : List ℕ)
    {a eLo eUp ln : ℚ} (ha : (0:ℝ) < a) (hln : log (a / p.s) ≤ ln) (h0 : 0 ≤ eLo)
    (h1 : (eLo:ℝ) ≤ exp (-a)) (h2 : exp (-a) ≤ (eUp:ℝ)) (h : gridOK p G a eLo eUp ln l = true)
    {x : ℝ} (hx : a < x) (hxt : x ≤ p.t) : Phi B p.s p.w x ≤ B - p.m := by
  induction l generalizing a eLo eUp ln with
  | nil =>
    have := of_decide_eq_true h
    have : (p.t:ℝ) ≤ a := by exact_mod_cast this
    linarith
  | cons n l ih =>
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at h
    set y : ℚ := n / G with hy
    set d : ℚ := y - a with hd
    set eLo' := rdn (eLo * (1 - d + d ^ 2 / 2 - d ^ 3 / 6)) with e1
    set eUp' := rup (eUp * (1 - d + d ^ 2 / 2 - d ^ 3 / 6 + d ^ 4 / 24)) with e2
    set ln' := rup (ln + (y / a - a / y) / 2) with e3
    obtain ⟨⟨hd0, hd1, hc⟩, hrec⟩ := h
    have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
    have hyd : (y:ℝ) = a + d := by rw [hd]; push_cast; ring
    have hya : (a:ℝ) ≤ y := by linarith
    have hy0 : (0:ℝ) < y := by linarith
    have hf : (0:ℚ) ≤ 1 - d + d ^ 2 / 2 - d ^ 3 / 6 := by
      nlinarith [sq_nonneg d, mul_nonneg (sq_nonneg d) (by linarith : (0:ℚ) ≤ 1 - d)]
    have hE : exp (-(y:ℝ)) = exp (-a) * exp (-d) := by rw [← exp_add, hyd]; congr 1; ring
    have g0 : 0 ≤ eLo' := rdn_nonneg (mul_nonneg h0 hf)
    have g1 : (eLo':ℝ) ≤ exp (-y) := by
      have : (eLo':ℝ) ≤ ((eLo * (1 - d + d ^ 2 / 2 - d ^ 3 / 6) : ℚ) : ℝ) := by
        exact_mod_cast rdn_le _
      refine this.trans ?_
      rw [hE]; push_cast
      have hf' := (Rat.cast_nonneg (K := ℝ)).mpr hf
      push_cast at hf'
      exact mul_le_mul h1 (exp_neg_three hd0'.le) hf' (exp_pos _).le
    have g2 : exp (-y) ≤ (eUp':ℝ) := by
      have : ((eUp * (1 - d + d ^ 2 / 2 - d ^ 3 / 6 + d ^ 4 / 24) : ℚ) : ℝ) ≤ eUp' := by
        exact_mod_cast le_rup _
      refine le_trans ?_ this
      rw [hE]; push_cast
      exact mul_le_mul h2 (exp_neg_four hd0'.le) (exp_pos _).le ((exp_pos _).le.trans h2)
    have g3 : log (y / p.s) ≤ ln' := by
      have : ((ln + (y / a - a / y) / 2 : ℚ) : ℝ) ≤ ln' := by exact_mod_cast le_rup _
      refine le_trans ?_ this
      push_cast
      have k := log_step ha hya
      rw [log_div hy0.ne' hs.ne']
      rw [log_div ha.ne' hs.ne'] at hln
      linarith
    rcases le_or_gt x y with hxy | hxy
    · refine cell_sound hbB hlz hlw hAb hs (ha.trans hx) hxy ?_ g3 g1 g2 hc
      have k1 : rdef a ≤ rdef x := rdef_mono ha (ha.trans hx) hx.le
      have k2 : 1 - rdef a ≤ (1 - eLo) / a := by
        unfold rdef
        have := div_le_div_of_nonneg_right (sub_le_sub_left h1 1) ha.le
        linarith
      push_cast
      linarith
    · exact ih hy0 g3 g0 g1 g2 hrec hxy

/-! ### The Poisson terms -/

/-- One step of the letter-weight recursion on a row. -/
def rowStep (w : ℚ) (c : ℕ → ℚ) : ℕ → ℚ → List ℚ → List ℚ
  | i, u, [] => [rup (c i * u)]
  | i, u, y :: l => rup (i * w * y + c i * u) :: rowStep w c (i + 1) y l

def loopOK (p : Par) (c : ℕ → ℚ) (T : ℚ) : ℕ → List ℚ → ℚ → ℚ → ℚ → ℚ → List ℚ → Bool
  | _, _, _, _, _, acc, [] => decide (T ≤ acc)
  | k, row, M, u, F, acc, g :: l =>
    let z := (1 + p.w) * k ^ 2 - g
    let row' := rowStep p.w c 0 0 row
    decide (0 ≤ g ∧ F * M ≤ expLo g ∧ 0 ≤ z) &&
      loopOK p c T (k + 1) row' (max M row'.sum) (rdn (u * p.t / (k + 1))) (F * (k + 1))
        (rdn (acc + u * z)) l

theorem rowStep_length (w : ℚ) (c : ℕ → ℚ) (l : List ℚ) (i : ℕ) (u : ℚ) :
    (rowStep w c i u l).length = l.length + 1 := by
  induction l generalizing i u with
  | nil => rfl
  | cons y l ih => simp [rowStep, ih]

theorem rowStep_le (w : ℚ) (c : ℕ → ℚ) (l : List ℚ) (i : ℕ) (u : ℚ) (n : ℕ) (hn : n ≤ l.length) :
    ((i + n : ℕ) : ℚ) * w * l.getD n 0 + c (i + n) * (u :: l).getD n 0 ≤
      (rowStep w c i u l).getD n 0 := by
  induction l generalizing i u n with
  | nil =>
    obtain rfl : n = 0 := by simpa using hn
    simpa [rowStep] using le_rup (c i * u)
  | cons y l ih =>
    cases n with
    | zero => simpa [rowStep] using le_rup (i * w * y + c i * u)
    | succ n =>
      have := ih (i + 1) y n (by simpa using hn)
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      simpa [rowStep] using this

theorem list_sum (l : List ℚ) : l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]; rfl

/-- The rows dominate the exact recursion. -/
def RowOK (q : ℕ) (w : ℝ) (k : ℕ) (row : List ℚ) : Prop :=
  row.length = k ∧ ∀ i, 0 ≤ vrec q w k (i + 1) ∧ vrec q w k (i + 1) ≤ (row.getD i 0 : ℚ)

theorem RowOK.step {q : ℕ} (hq : 0 < q) {w : ℚ} (hw : 0 < w) {c : ℕ → ℚ}
    (hc : ∀ i, 0 ≤ c i ∧ ((q:ℝ) - i) / q ≤ c i) {m : ℕ} {row : List ℚ}
    (h : RowOK q w (m + 1) row) : RowOK q w (m + 2) (rowStep w c 0 0 row) := by
  obtain ⟨h1, h2⟩ := h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  refine ⟨by rw [rowStep_length, h1], fun i => ?_⟩
  rcases Nat.lt_or_ge (m + 1) i with hi | hi
  · rw [vrec_big _ _ _ _ (by omega), List.getD_eq_default _ _ (by rw [rowStep_length, h1]; omega)]
    simp
  have h3 := rowStep_le w c row 0 0 i (by rw [h1]; exact hi)
  rw [zero_add] at h3
  have h3' : ((i * w * row.getD i 0 + c i * (0 :: row).getD i 0 : ℚ) : ℝ) ≤
      ((rowStep w c 0 0 row).getD i 0 : ℚ) := by exact_mod_cast h3
  have h4 : 0 ≤ vrec q w (m + 1) i ∧ vrec q w (m + 1) i ≤ ((0 :: row).getD i 0 : ℚ) := by
    cases i with
    | zero => rw [vrec_zero]; simp
    | succ i => simpa using h2 i
  have hc' : (0:ℝ) ≤ c i := by exact_mod_cast (hc i).1
  have h5 : 0 ≤ ((q:ℝ) - i) / q * vrec q w (m + 1) i ∧
      ((q:ℝ) - i) / q * vrec q w (m + 1) i ≤ c i * ((0 :: row).getD i 0 : ℚ) := by
    rcases Nat.lt_or_ge q i with hqi | hqi
    · rw [vrec_card q hq _ _ _ hqi, mul_zero]
      exact ⟨le_rfl, mul_nonneg hc' (h4.1.trans h4.2)⟩
    · have : (i:ℝ) ≤ q := by exact_mod_cast hqi
      exact ⟨mul_nonneg (div_nonneg (by linarith) hq'.le) h4.1,
        mul_le_mul (hc i).2 h4.2 h4.1 hc'⟩
  have hiw : (0:ℝ) ≤ i * w := by positivity
  have h6 := mul_nonneg hiw (h2 i).1
  have h7 := mul_le_mul_of_nonneg_left (h2 i).2 hiw
  simp only [vrec]
  refine ⟨add_nonneg h6 h5.1, le_trans (add_le_add h7 h5.2) ?_⟩
  push_cast at h3'
  exact h3'

theorem RowOK.Wm_le {q : ℕ} {w : ℝ} {m : ℕ} {row : List ℚ}
    (h : RowOK q w (m + 1) row) : Wm q w (m + 1) ≤ (row.sum : ℚ) := by
  obtain ⟨h1, h2⟩ := h
  rw [Wm, ite_eq_right (Nat.succ_ne_zero m), list_sum, h1]
  push_cast
  have e : ∑ i ∈ Finset.range (m + 1), vrec q w (m + 1) (i + 1) =
      ∑ d ∈ Finset.Icc 1 (m + 1), vrec q w (m + 1) d := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun d => vrec q w (m + 1) d) 0 (m + 1) 1]
    rfl
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => (h2 i).2)
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (min_le_left _ _)) fun d hd _ => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hd; omega : d ≠ 0)
  exact (h2 d).1

/-- Slack of the quadratic majorant of `ln k! + G*(k)`. -/
noncomputable def zz (q : ℕ) (w : ℝ) (k : ℕ) : ℝ := (1 + w) * k ^ 2 - (log (k !) + Gst q w k)

theorem zz_nonneg {q : ℕ} (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) (k : ℕ) : 0 ≤ zz q w k := by
  have h1 := (log_fact_le k).2
  have h2 := Gst_le hq hw k
  unfold zz; linarith

theorem loop_sound {p : Par} {q : ℕ} (hq : 2 ≤ q) (hw : 0 < p.w) (ht : 0 < p.t) {c : ℕ → ℚ}
    (hc : ∀ i, 0 ≤ c i ∧ ((q:ℝ) - i) / q ≤ c i) (T : ℚ) (l : List ℚ) (m : ℕ) (row : List ℚ)
    (M u F acc : ℚ) (hr : RowOK q p.w (m + 1) row) (hM : 1 ≤ M)
    (hMW : ∀ j ≤ m + 1, Wm q p.w j ≤ M) (hu0 : 0 ≤ u)
    (hu : (u:ℝ) ≤ (p.t:ℝ) ^ (m + 1) / (m + 1)!) (hF : F = (m + 1)!)
    (hacc : (acc:ℝ) ≤ ∑ j ∈ Finset.range (m + 1), (p.t:ℝ) ^ j / j ! * zz q p.w j)
    (h : loopOK p c T (m + 1) row M u F acc l = true) :
    ∃ N, (T:ℝ) ≤ ∑ j ∈ Finset.range N, (p.t:ℝ) ^ j / j ! * zz q p.w j := by
  have hw' : (0:ℝ) < p.w := by exact_mod_cast hw
  have ht' : (0:ℝ) < p.t := by exact_mod_cast ht
  induction l generalizing m row M u F acc with
  | nil =>
    have h1 : T ≤ acc := of_decide_eq_true h
    exact ⟨m + 1, le_trans (by exact_mod_cast h1) hacc⟩
  | cons g l ih =>
    simp only [loopOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hFM, hz⟩, hrec⟩ := h
    have hr' := hr.step (by omega) hw hc
    have hM0 : (0:ℝ) < M := by exact_mod_cast (by linarith : (0:ℚ) < M)
    have hf0 : (0:ℝ) < ((m + 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
    have k1 : log ((m + 1)!) + Gst q p.w (m + 1) ≤ g := by
      have a1 : Gst q p.w (m + 1) ≤ log M := by
        refine Finset.sup'_le _ _ fun j hj => ?_
        exact log_le_log (Wm_pos hq hw' j) (hMW j (by simpa [Nat.lt_succ_iff] using hj))
      have a2 : log (((m + 1)! : ℕ) * M) ≤ g := by
        rw [log_le_iff_le_exp (mul_pos hf0 hM0)]
        have a3 : ((F * M : ℚ) : ℝ) ≤ expLo g := by exact_mod_cast hFM
        rw [hF] at a3
        push_cast at a3
        exact a3.trans (expLo_le hg)
      rw [log_mul hf0.ne' hM0.ne'] at a2
      linarith
    set z : ℚ := (1 + p.w) * ((m + 1 : ℕ) : ℚ) ^ 2 - g with hzd
    have k2 : (z:ℝ) ≤ zz q p.w (m + 1) := by rw [hzd, zz]; push_cast at k1 ⊢; linarith
    have hz' : (0:ℝ) ≤ z := by exact_mod_cast hz
    refine ih (m + 1) _ _ _ _ _ hr' (hM.trans (le_max_left _ _)) (fun j hj => ?_)
      (rdn_nonneg (by positivity)) ?_ ?_ ?_ hrec
    · rw [Rat.cast_max]
      rcases Nat.lt_or_ge j (m + 2) with hj2 | hj2
      · exact (hMW j (by omega)).trans (le_max_left _ _)
      · obtain rfl : j = m + 1 + 1 := by omega
        exact hr'.Wm_le.trans (le_max_right _ _)
    · have a1 : ((rdn (u * p.t / ((m + 1 : ℕ) + 1)) : ℚ) : ℝ) ≤
          ((u * p.t / ((m + 1 : ℕ) + 1) : ℚ) : ℝ) := by exact_mod_cast rdn_le _
      refine a1.trans ?_
      have a2 := mul_le_mul_of_nonneg_right hu ht'.le
      have a3 := div_le_div_of_nonneg_right a2 (by positivity : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1)
      push_cast at a3 ⊢
      refine a3.trans (le_of_eq ?_)
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      rw [pow_succ _ (m + 1)]
      field_simp
    · rw [hF, Nat.factorial_succ (m + 1)]; push_cast; ring
    · have a1 : ((rdn (acc + u * z) : ℚ) : ℝ) ≤ ((acc + u * z : ℚ) : ℝ) := by
        exact_mod_cast rdn_le _
      refine a1.trans ?_
      rw [Finset.sum_range_succ]
      push_cast
      exact add_le_add hacc (mul_le_mul hu k2 hz' (by positivity))

theorem pois_tail {q : ℕ} (hq : 2 ≤ q) {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (N : ℕ) :
    exp (-t) * ∑ j ∈ Finset.range N, t ^ j / j ! * zz q w j ≤
      (1 + w) * (t ^ 2 + t) - (∫ k : ℕ, log (k !) ∂(poissonMeasure t.toNNReal) +
        ∫ k, Gst q w k ∂(poissonMeasure t.toNNReal)) := by
  have hc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  obtain ⟨s1, s2⟩ := pois_sq t.toNNReal
  rw [hc] at s2
  have i1 : Integrable (fun k : ℕ => log (k !)) (poissonMeasure t.toNNReal) :=
    s1.mono' .of_discrete (.of_forall fun k => by
      rw [norm_eq_abs, abs_of_nonneg (log_fact_le k).1]; exact (log_fact_le k).2)
  have i2 : Integrable (fun k : ℕ => Gst q w k) (poissonMeasure t.toNNReal) :=
    (s1.mul_const w).mono' .of_discrete (.of_forall fun k => by
      rw [norm_eq_abs, abs_of_nonneg (Gst_nonneg _ _ _)]; exact Gst_le hq hw _)
  have i4 : Integrable (fun k : ℕ => log (k !) + Gst q w k) (poissonMeasure t.toNNReal) := i1.add i2
  have i5 : Integrable (fun k : ℕ => (1 + w) * (k:ℝ) ^ 2) (poissonMeasure t.toNNReal) :=
    s1.const_mul _
  have i3 : Integrable (fun k : ℕ => zz q w k) (poissonMeasure t.toNNReal) := i5.sub i4
  have e : ∫ k : ℕ, zz q w k ∂(poissonMeasure t.toNNReal) = (1 + w) * (t ^ 2 + t) -
      (∫ k : ℕ, log (k !) ∂(poissonMeasure t.toNNReal) +
        ∫ k, Gst q w k ∂(poissonMeasure t.toNNReal)) := by
    unfold zz
    rw [integral_sub i5 i4, integral_add i1 i2, integral_const_mul, s2]
  rw [← e]
  have f1 : ∫ k : ℕ, (∑ j ∈ Finset.range N, ({j} : Set ℕ).indicator (fun _ => zz q w j) k)
      ∂(poissonMeasure t.toNNReal) = exp (-t) * ∑ j ∈ Finset.range N, t ^ j / j ! * zz q w j := by
    rw [integral_finsetSum _ fun j _ => (integrable_const _).indicator (measurableSet_singleton j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton j), poissonMeasure_real_singleton, hc,
      smul_eq_mul]
    ring
  rw [← f1]
  refine integral_mono (integrable_finsetSum _ fun j _ =>
    (integrable_const _).indicator (measurableSet_singleton j)) i3 fun k => ?_
  have e2 : ∑ j ∈ Finset.range N, ({j} : Set ℕ).indicator (fun _ => zz q w j) k =
      if k ∈ Finset.range N then zz q w k else 0 := by
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
  show ∑ j ∈ Finset.range N, ({j} : Set ℕ).indicator (fun _ => zz q w j) k ≤ zz q w k
  rw [e2]
  split
  · exact le_rfl
  · exact zz_nonneg hq hw k

/-! ### The complete check -/

/-- Transition coefficient: exact for one alphabet, or `1` for a bound uniform in the alphabet. -/
def coef (uni : Bool) (q i : ℕ) : ℚ := if uni then 1 else ((q - i : ℕ) : ℚ) / q

def scalarOK (p : Par) (q : ℕ) : Bool :=
  decide (0 < p.s ∧ 0 < p.w ∧ 0 < p.t ∧ 0 < p.x0 ∧ 0 ≤ p.lz + p.b ∧ 0 < p.E ∧ p.t ≤ 512 ∧
    p.s ≤ 512 ∧ p.x0 ≤ 512) &&
  leLog p.b q && geLog p.lz (expUp p.s - 1) && leLog p.lw p.w && leLog p.tl p.t &&
  geLog p.l0 (p.x0 / p.s) && decide (p.E * expUp p.t ≤ 1) &&
  decide (cell p 1 p.l0 p.x0 (rdn (1 / expUp p.x0)) (rup (1 / expLo p.x0)) ≤ -p.m ∧
    0 < expLo p.x0 ∧ 0 < expUp p.x0)

def expOK (p : Par) (G : ℚ) (grid : List ℕ) : Bool :=
  gridOK p G p.x0 (rdn (1 / expUp p.x0)) (rup (1 / expLo p.x0)) p.l0 grid

def poisOK (p : Par) (uni : Bool) (q : ℕ) (gs : List ℚ) : Bool :=
  loopOK p (coef uni q) (((1 + p.w) * (p.t ^ 2 + p.t) - p.t * (p.m - 1 + p.tl - p.P)) / p.E)
    1 [1] 1 p.t 1 0 gs

/-- Soundness: an accepted certificate bounds the high-deletion limit. -/
theorem cert_sound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : Par) (uni : Bool) (q : ℕ) (G : ℚ) (grid : List ℕ)
    (gs : List ℚ) (h1 : scalarOK p q = true) (h2 : expOK p G grid = true)
    (h3 : poisOK p uni q gs = true) (hq0 : 2 ≤ q)
    (hq : if uni then q ≤ Fintype.card α else Fintype.card α = q) :
    ell α ≤ log (Fintype.card α) - p.P := by
  simp only [scalarOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hw, ht, hx0, hAb, hE, ht5, hs5, hx5⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7, c8, c9⟩ := h1
  have hs' : (0:ℝ) < p.s := by exact_mod_cast hs
  have hw' : (0:ℝ) < p.w := by exact_mod_cast hw
  have ht' : (0:ℝ) < p.t := by exact_mod_cast ht
  have hx' : (0:ℝ) < p.x0 := by exact_mod_cast hx0
  have hle : q ≤ Fintype.card α := by
    cases uni
    · exact (by simpa using hq : Fintype.card α = q).ge
    · simpa using hq
  have hcard : 2 ≤ Fintype.card α := hq0.trans hle
  set B := log (Fintype.card α : ℝ) with hB
  have hbB : (p.b:ℝ) ≤ B := by
    have := leLog_sound c1 (by exact_mod_cast (by omega : 0 < q))
    refine this.trans (log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hle))
  have hlz : log (exp p.s - 1) ≤ p.lz := by
    refine geLog_sound c2 (by linarith [add_one_lt_exp hs'.ne']) ?_
    push_cast
    linarith [le_expUp hs.le hs5]
  have hlw := leLog_sound c3 hw
  have htl := leLog_sound c4 ht
  have hl0 : log (p.x0 / p.s) ≤ p.l0 := geLog_sound c5 (div_pos hx' hs') (by push_cast; exact le_rfl)
  have hEe : (p.E:ℝ) ≤ exp (-p.t) := by
    have a1 : (p.E:ℝ) * expUp p.t ≤ 1 := by exact_mod_cast c6
    have a2 := (mul_le_mul_of_nonneg_left (le_expUp ht.le ht5) (by exact_mod_cast hE.le :
      (0:ℝ) ≤ p.E)).trans a1
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]; exact a2
  have e0 : 0 ≤ rdn (1 / expUp p.x0) := rdn_nonneg (by positivity)
  have e1 : ((rdn (1 / expUp p.x0) : ℚ) : ℝ) ≤ exp (-p.x0) := by
    have : ((rdn (1 / expUp p.x0) : ℚ) : ℝ) ≤ ((1 / expUp p.x0 : ℚ) : ℝ) := by
      exact_mod_cast rdn_le _
    refine this.trans ?_
    push_cast
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (le_expUp hx0.le hx5)
  have e2 : exp (-p.x0) ≤ ((rup (1 / expLo p.x0) : ℚ) : ℝ) := by
    have : ((1 / expLo p.x0 : ℚ) : ℝ) ≤ ((rup (1 / expLo p.x0) : ℚ) : ℝ) := by
      exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast c8) (expLo_le hx0.le)
  have hPhi : ∀ x : ℝ, 0 < x → x ≤ p.t → Phi B p.s p.w x ≤ B - p.m := by
    intro x hx hxt
    rcases le_or_gt x p.x0 with h | h
    · refine cell_sound hbB hlz hlw hAb hs' hx h ?_ hl0 e1 e2 c7
      push_cast; linarith [rdef_nonneg hx]
    · exact grid_sound hbB hlz hlw hAb hs' G grid hx' hl0 e0 e1 e2 h2 h hxt
  have hmain := converse_of_bound (α := α) hcard hs' hw' ht' hPhi
  have hc : ∀ i, 0 ≤ coef uni q i ∧ (((Fintype.card α : ℕ) : ℝ) - i) / (Fintype.card α : ℕ) ≤
      coef uni q i := by
    intro i
    have hp : (0:ℝ) < (Fintype.card α : ℕ) := by exact_mod_cast (by omega : 0 < Fintype.card α)
    cases uni
    · have hq' : Fintype.card α = q := by simpa using hq
      simp only [coef, Bool.false_eq_true, ite_false]
      refine ⟨by positivity, ?_⟩
      rw [hq'] at hp ⊢
      push_cast
      refine div_le_div_of_nonneg_right ?_ hp.le
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : q ≤ q - i + i)
    · simp only [coef, ite_true, Rat.cast_one]
      refine ⟨zero_le_one, ?_⟩
      rw [div_le_one hp]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hrow : RowOK (Fintype.card α) p.w 1 [1] := by
    refine ⟨rfl, fun i => ?_⟩
    cases i <;> simp [vrec]
  obtain ⟨N, hN⟩ := loop_sound hcard hw ht hc _ gs 0 [1] 1 p.t 1 0 hrow le_rfl
    (fun j hj => by
      interval_cases j
      · simp [Wm]
      · simpa using hrow.Wm_le) ht.le (by simp) (by simp)
    (by simp [zz, Gst, Wm]) h3
  have hT := pois_tail hcard hw' ht' N
  set S := ∑ j ∈ Finset.range N, (p.t:ℝ) ^ j / j ! * zz (Fintype.card α) p.w j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (zz_nonneg hcard hw' j)
  have hE' : (0:ℝ) < p.E := by exact_mod_cast hE
  push_cast at hN
  rw [div_le_iff₀ hE'] at hN
  have hN2 : S * p.E ≤ exp (-p.t) * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hEe hS0
  have hent := pois_ent (p.t:ℝ).toNNReal
  rw [Real.coe_toNNReal _ ht'.le] at hent
  rw [hent] at hmain
  refine hmain.trans ?_
  have hlast : ((p.t:ℝ) - p.t * log p.t + ∫ k : ℕ, log (k !) ∂(poissonMeasure (p.t:ℝ).toNNReal) +
      ∫ k, Gst (Fintype.card α) p.w k ∂(poissonMeasure (p.t:ℝ).toNNReal)) / p.t ≤ p.m - p.P := by
    rw [div_le_iff₀ ht']
    have := mul_le_mul_of_nonneg_left htl ht'.le
    linarith
  linarith

end InfoTheory.PaperProofs.QaryDeletion
