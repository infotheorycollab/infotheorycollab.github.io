import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Theorem2

/-!
# Theorem 3(3): comparison with the annealed exponent formula

`D_r(P_XY‖P_X P_Y) = log₂ Z_r(1)/(r-1)`, the annealed exponent formula
`Ē(R,α) = min(φ_2(1;R), φ_α(1;R))`, and the exact criterion for `E_iid = Ē`.
The criterion `max_s φ_r(s;R) = φ_r(1;R) ⇔ h_r(V_{r,1}) ≤ rR` is proved without derivatives:
`⇐` by complementary slackness at `s = 1`, `⇒` by a second-order bound on `Z_r(1-t)`.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `D_r(P_XY ‖ P_X P_Y) = log₂ Z_r(1)/(r-1)`. -/
noncomputable def Djoint (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) : ℝ :=
  Real.logb 2 (Zf P W r 1) / (r - 1)

/-- Annealed exponent formula `Ē(R,α) = min(φ_2(1;R), φ_α(1;R))`. -/
noncomputable def Eann (P : X → ℝ) (W : X → Y → ℝ) (α R : ℝ) : ℝ :=
  min (phi P W 2 R 1) (phi P W α R 1)

/-- Jensen for the logarithm, in a form that only needs positivity where the weight is positive. -/
theorem jensen_logb {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hv : ∀ i ∈ s, 0 < w i → 0 < v i) (hv0 : ∀ i ∈ s, 0 ≤ v i)
    (hS : 0 < ∑ i ∈ s, w i * v i) :
    ∑ i ∈ s, w i * Real.logb 2 (v i) ≤ Real.logb 2 (∑ i ∈ s, w i * v i) := by
  set S := ∑ i ∈ s, w i * v i with hSdef
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ i ∈ s, w i * (Real.log (v i) - Real.log S) ≤ w i * (v i / S - 1) := by
    intro i hi
    rcases (hw i hi).lt_or_eq with h | h
    · have hvi := hv i hi h
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      rw [← Real.log_div hvi.ne' hS.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hvi hS)
    · rw [← h]; simp
  have hsum := Finset.sum_le_sum hpt
  have e1 : ∑ i ∈ s, w i * (v i / S - 1) = 0 := by
    have : ∑ i ∈ s, w i * (v i / S - 1) = (∑ i ∈ s, w i * v i) / S - ∑ i ∈ s, w i := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, ← hSdef, div_self hS.ne', hw1, sub_self]
  have e2 : ∑ i ∈ s, w i * (Real.log (v i) - Real.log S) =
      ∑ i ∈ s, w i * Real.log (v i) - Real.log S := by
    have : ∑ i ∈ s, w i * (Real.log (v i) - Real.log S) =
        ∑ i ∈ s, w i * Real.log (v i) - (∑ i ∈ s, w i) * Real.log S := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, hw1, one_mul]
  rw [e1, e2] at hsum
  have e3 : ∑ i ∈ s, w i * Real.logb 2 (v i) = (∑ i ∈ s, w i * Real.log (v i)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Real.logb; ring
  rw [e3]
  unfold Real.logb
  exact div_le_div_of_nonneg_right (by linarith) hln.le

section Crit

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem phi_one {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    phi P W r R 1 = (r - 1) * (R - Djoint P W r) := by
  unfold phi Djoint
  have : r - 1 ≠ 0 := by linarith
  field_simp
  try ring

theorem Djoint_nonneg {r : ℝ} (hr : 2 ≤ r) : 0 ≤ Djoint P W r :=
  div_nonneg (Real.logb_nonneg (by norm_num) (Zf_ge_one P hP hP1 W hW hW1 hν hr zero_le_one))
    (by linarith)

/-- `ν L^r = W L^{r-1}`. -/
theorem nu_lr_rpow {r : ℝ} (hr : 1 < r) (x : X) (y : Y) :
    outLaw P W y * lr P W x y ^ r = W x y * lr P W x y ^ (r - 1) := by
  have hL := lr_nonneg P W hW hν x y
  have hWL : W x y = outLaw P W y * lr P W x y := by
    unfold lr; field_simp [(hν y).ne']
  rw [hWL, mul_assoc]
  congr 1
  rcases hL.lt_or_eq with h | h
  · rw [rpow_sub h, rpow_one]; field_simp
  · rw [← h, zero_rpow (by linarith), zero_rpow (by linarith), mul_zero]

/-- `Z_r(1) = ∑_{x,y} P(x)W(y|x) L(x,y)^{r-1}`. -/
theorem Zf_one_eq {r : ℝ} (hr : 2 ≤ r) :
    Zf P W r 1 = ∑ p : X × Y, P p.1 * W p.1 p.2 * lr P W p.1 p.2 ^ (r - 1) := by
  unfold Zf aMom lrMoment
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rpow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [nu_lr_rpow P hP hP1 W hW hW1 hν (by linarith) x y]
  ring

theorem joint_weights_sum : ∑ p : X × Y, P p.1 * W p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hW1, mul_one, hP1]

/-- Monotonicity of `D_r(P_XY‖P_XP_Y)` from `r = 2` to `r = α`. -/
theorem Djoint_mono {α : ℝ} (hα : 2 ≤ α) : Djoint P W 2 ≤ Djoint P W α := by
  have hZ2 := Zf_one_eq P hP hP1 W hW hW1 hν le_rfl
  have hZa := Zf_one_eq P hP hP1 W hW hW1 hν hα
  have hpm := arith_mean_le_rpow_mean Finset.univ (fun p : X × Y => P p.1 * W p.1 p.2)
    (fun p => lr P W p.1 p.2) (fun p _ => mul_nonneg (hP _).le (hW _ _))
    (joint_weights_sum P hP hP1 W hW hW1 hν) (fun p _ => lr_nonneg P W hW hν _ _)
    (p := α - 1) (by linarith)
  have e2 : Zf P W 2 1 = ∑ p : X × Y, P p.1 * W p.1 p.2 * lr P W p.1 p.2 := by
    rw [hZ2]; norm_num
  beta_reduce at hpm
  rw [← e2, ← hZa] at hpm
  have hZ1 := Zf_ge_one P hP hP1 W hW hW1 hν (le_refl (2:ℝ)) zero_le_one
  have hZa1 := Zf_ge_one P hP hP1 W hW hW1 hν hα zero_le_one
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hpm
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at hl
  unfold Djoint
  rw [show (2:ℝ) - 1 = 1 by norm_num, div_one]
  calc Real.logb 2 (Zf P W 2 1) ≤ 1 / (α - 1) * Real.logb 2 (Zf P W α 1) := hl
    _ = Real.logb 2 (Zf P W α 1) / (α - 1) := by ring

theorem Eann_pos {α R : ℝ} (hα : 2 ≤ α) (hR : Djoint P W α < R) : 0 < Eann P W α R := by
  unfold Eann
  rw [phi_one P hP hP1 W hW hW1 hν le_rfl, phi_one P hP hP1 W hW hW1 hν hα]
  have := Djoint_mono P hP hP1 W hW hW1 hν hα
  apply lt_min
  · nlinarith
  · have : 0 < α - 1 := by linarith
    nlinarith

theorem Eiid_ge_Eann {α R : ℝ} (hα : 2 ≤ α) : Eann P W α R ≤ Eiid P W α R := by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 := phi_le_Edual P hP hP1 W hW hW1 hν le_rfl R h1
  have ha := phi_le_Edual P hP hP1 W hW hW1 hν hα R h1
  unfold Eann Eiid
  exact le_trans (min_le_min h2 ha) (le_max_left _ _)

/-- Second-order upper bound on `log₂ Z_r(1-t)`. -/
theorem logbZ_second_order {r : ℝ} (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) t0,
      Real.logb 2 (Zf P W r (1 - t)) ≤
        Real.logb 2 (Zf P W r 1) - t * hfun P W r (tilt P W r 1) + C * t ^ 2 := by
  have ha := fun x => aMom_pos P hP hP1 W hW hW1 hν hr x
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set b : X → ℝ := fun x => Real.log (aMom P W r x)
  have hb0 : ∀ x, 0 ≤ b x := fun x => Real.log_nonneg (aMom_ge_one P hP hP1 W hW hW1 hν hr x)
  set Bs := ∑ x, b x
  have hbB : ∀ x, b x ≤ Bs := fun x =>
    Finset.single_le_sum (fun x _ => hb0 x) (Finset.mem_univ x)
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun x _ => hb0 x
  set Z1 := Zf P W r 1
  have hZ1 : 0 < Z1 := Zf_pos P hP hP1 W hW hW1 hν hr 1
  set Q := tilt P W r 1
  set m2 := ∑ x, Q x * b x ^ 2
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun x _ =>
    mul_nonneg (tilt_pos P hP hP1 W hW hW1 hν hr 1 x).le (sq_nonneg _)
  refine ⟨m2 / Real.log 2, div_nonneg hm2 hln.le, 1 / (1 + Bs), div_pos one_pos (by linarith),
    by rw [div_le_one (by linarith)]; linarith, fun t ht => ?_⟩
  have ht0 := ht.1
  have htB : t * Bs ≤ 1 := by
    have := ht.2
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  -- pointwise: a^{1-t} ≤ a (1 - t b + t² b²)
  have hpt : ∀ x, aMom P W r x ^ (1 - t) ≤
      aMom P W r x * (1 - t * b x + t ^ 2 * b x ^ 2) := by
    intro x
    have hax := ha x
    have e : aMom P W r x ^ (1 - t) = aMom P W r x * Real.exp (-(t * b x)) := by
      rw [rpow_sub hax, rpow_one, Real.rpow_def_of_pos hax, div_eq_mul_inv, ← Real.exp_neg,
        show -(Real.log (aMom P W r x) * t) = -(t * b x) by simp only [b]; ring]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hax.le
    have habs : |(-(t * b x))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg ht0 (hb0 x))]
      exact le_trans (mul_le_mul_of_nonneg_left (hbB x) ht0) htB
    have := Real.abs_exp_sub_one_sub_id_le habs
    have := (abs_le.mp this).2
    nlinarith
  have hZs : Zf P W r (1 - t) ≤ Z1 * (1 - t * (hfun P W r Q * Real.log 2) + t ^ 2 * m2) := by
    have hQ : ∀ x, P x * aMom P W r x = Z1 * Q x := by
      intro x
      have hZ1' : Zf P W r 1 ≠ 0 := hZ1.ne'
      simp only [Q, Z1, tilt, rpow_one]
      field_simp
      try ring
    have hh : hfun P W r Q * Real.log 2 = ∑ x, Q x * b x := by
      unfold hfun
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold Real.logb; simp only [b]
      rw [mul_assoc, div_mul_cancel₀ _ hln.ne']
    rw [hh]
    unfold Zf
    calc ∑ x, P x * aMom P W r x ^ (1 - t)
        ≤ ∑ x, P x * (aMom P W r x * (1 - t * b x + t ^ 2 * b x ^ 2)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hP x).le
      _ = ∑ x, Z1 * Q x * (1 - t * b x + t ^ 2 * b x ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, hQ x]
      _ = Z1 * (∑ x, Q x - t * ∑ x, Q x * b x + t ^ 2 * m2) := by
          simp only [m2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = _ := by rw [show ∑ x, Q x = 1 from tilt_sum P hP hP1 W hW hW1 hν hr 1]
  have hZs0 := Zf_pos P hP hP1 W hW hW1 hν hr (1 - t)
  -- logarithm
  have hlog : Real.log (Zf P W r (1 - t)) ≤
      Real.log Z1 - t * (hfun P W r Q * Real.log 2) + t ^ 2 * m2 := by
    have h1 : Zf P W r (1 - t) / Z1 ≤ 1 - t * (hfun P W r Q * Real.log 2) + t ^ 2 * m2 := by
      rw [div_le_iff₀ hZ1]; linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hZs0 hZ1)
    rw [Real.log_div hZs0.ne' hZ1.ne'] at h2
    linarith
  unfold Real.logb
  rw [div_le_iff₀ hln]
  have e1 : Real.log Z1 / Real.log 2 * Real.log 2 = Real.log Z1 := div_mul_cancel₀ _ hln.ne'
  have e2 : m2 / Real.log 2 * Real.log 2 = m2 := div_mul_cancel₀ _ hln.ne'
  have e3 : (Real.log Z1 / Real.log 2 - t * hfun P W r Q + m2 / Real.log 2 * t ^ 2) *
      Real.log 2 = Real.log Z1 - t * (hfun P W r Q * Real.log 2) + t ^ 2 * m2 := by
    linear_combination e1 + t ^ 2 * e2
  rw [e3]; exact hlog

/-- Exact criterion: `max_{s∈[0,1]} φ_r(s;R) = φ_r(1;R)` iff `h_r(V_{r,1}) ≤ rR`. -/
theorem Edual_eq_phi_one_iff {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    Edual P W r R = phi P W r R 1 ↔ hfun P W r (tilt P W r 1) ≤ r * R := by
  constructor
  · intro heq
    by_contra hlt
    push_neg at hlt
    obtain ⟨C, hC, t0, ht0, ht01, hbound⟩ := logbZ_second_order P hP hP1 W hW hW1 hν hr
    set g := hfun P W r (tilt P W r 1) - r * R
    have hg : 0 < g := by simp only [g]; linarith
    set t := min t0 (g / (2 * (C + 1)))
    have ht : 0 < t := lt_min ht0 (div_pos hg (by linarith))
    have htt0 : t ≤ t0 := min_le_left _ _
    have htg : t * (C + 1) ≤ g / 2 := by
      have : t ≤ g / (2 * (C + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    have hb := hbound t ⟨ht.le, htt0⟩
    have hs : (1 - t) ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hle := phi_le_Edual P hP hP1 W hW hW1 hν hr R hs
    rw [heq] at hle
    unfold phi at hle
    have hC2 : C * t ^ 2 ≤ t * g / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left htg ht.le, sq_nonneg t]
    have hgt : t * g = t * hfun P W r (tilt P W r 1) - t * r * R := by simp only [g]; ring
    have htg0 : 0 < t * g := mul_pos ht hg
    nlinarith
  · intro hle
    apply saddle_Edual P hP hP1 W hW hW1 hν hr R ⟨zero_le_one, le_rfl⟩
    rw [max_eq_left (by linarith), one_mul]

/-- Theorem 3(3): for `R > D_α(P_XY‖P_XP_Y)`, `E_iid ≥ Ē > 0`, with equality iff some
minimizing branch `r` satisfies `h_r(V_{r,1}) ≤ rR`. -/
theorem quenched_vs_annealed {α R : ℝ} (hα : 2 ≤ α) (hR : Djoint P W α < R) :
    0 < Eann P W α R ∧ Eann P W α R ≤ Eiid P W α R ∧
      (Eiid P W α R = Eann P W α R ↔ ∃ r, (r = 2 ∨ r = α) ∧ phi P W r R 1 = Eann P W α R ∧
        hfun P W r (tilt P W r 1) ≤ r * R) := by
  have hpos := Eann_pos P hP hP1 W hW hW1 hν hα hR
  have hge := Eiid_ge_Eann P hP hP1 W hW hW1 hν (R := R) hα
  refine ⟨hpos, hge, ?_⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 := phi_le_Edual P hP hP1 W hW hW1 hν le_rfl R h1
  have ha := phi_le_Edual P hP hP1 W hW hW1 hν hα R h1
  have hmin_pos : 0 ≤ min (Edual P W 2 R) (Edual P W α R) := by
    unfold Eann at hpos
    exact le_trans hpos.le (min_le_min h2 ha)
  have hE : Eiid P W α R = min (Edual P W 2 R) (Edual P W α R) := max_eq_left hmin_pos
  rw [hE]
  constructor
  · intro heq
    rcases min_choice (Edual P W 2 R) (Edual P W α R) with hm | hm
    · refine ⟨2, Or.inl rfl, ?_, ?_⟩
      · rw [hm] at heq
        have : Eann P W α R ≤ phi P W 2 R 1 := min_le_left _ _
        linarith
      · rw [← Edual_eq_phi_one_iff P hP hP1 W hW hW1 hν le_rfl R]
        rw [hm] at heq
        have : Eann P W α R ≤ phi P W 2 R 1 := min_le_left _ _
        linarith
    · refine ⟨α, Or.inr rfl, ?_, ?_⟩
      · rw [hm] at heq
        have : Eann P W α R ≤ phi P W α R 1 := min_le_right _ _
        linarith
      · rw [← Edual_eq_phi_one_iff P hP hP1 W hW hW1 hν hα R]
        rw [hm] at heq
        have : Eann P W α R ≤ phi P W α R 1 := min_le_right _ _
        linarith
  · rintro ⟨r, hr, hphi, hh⟩
    have hrr : 2 ≤ r := by rcases hr with h | h <;> linarith
    have hEr := (Edual_eq_phi_one_iff P hP hP1 W hW hW1 hν hrr R).2 hh
    have hle : min (Edual P W 2 R) (Edual P W α R) ≤ Eann P W α R := by
      rcases hr with h | h
      · subst h; rw [← hphi, ← hEr]; exact min_le_left _ _
      · subst h; rw [← hphi, ← hEr]; exact min_le_right _ _
    have := le_trans (Eiid_ge_Eann P hP hP1 W hW hW1 hν (R := R) hα) (le_of_eq hE)
    linarith

/-- Theorem 3(3), consequences: equality holds when `R ≥ max_r h_r(V_{r,1})/r`. -/
theorem quenched_eq_annealed_large_rate {α R : ℝ} (hα : 2 ≤ α) (hR : Djoint P W α < R)
    (h2 : hfun P W 2 (tilt P W 2 1) ≤ 2 * R) (ha : hfun P W α (tilt P W α 1) ≤ α * R) :
    Eiid P W α R = Eann P W α R := by
  refine ((quenched_vs_annealed P hP hP1 W hW hW1 hν hα hR).2.2).2 ?_
  rcases min_choice (phi P W 2 R 1) (phi P W α R 1) with hm | hm
  · exact ⟨2, Or.inl rfl, by unfold Eann; rw [hm], h2⟩
  · exact ⟨α, Or.inr rfl, by unfold Eann; rw [hm], ha⟩

/-- If `a_r` is constant, then `h_r(V_{r,1}) = (r-1) D_r ≤ rR` for `R ≥ D_r`. -/
theorem hfun_tilt_const {r : ℝ} (hr : 2 ≤ r) {c : ℝ} (hc : ∀ x, aMom P W r x = c) {R : ℝ}
    (hR : Djoint P W r ≤ R) : hfun P W r (tilt P W r 1) ≤ r * R := by
  have hD := Djoint_nonneg P hP hP1 W hW hW1 hν hr
  have hZ : Zf P W r 1 = c := by unfold Zf; simp [hc, ← Finset.sum_mul, hP1]
  have hh : hfun P W r (tilt P W r 1) = Real.logb 2 c := by
    unfold hfun; simp only [hc]; rw [← Finset.sum_mul, tilt_sum P hP hP1 W hW hW1 hν hr 1, one_mul]
  have hDj : Djoint P W r * (r - 1) = Real.logb 2 c := by
    unfold Djoint; rw [hZ]; field_simp [show r - 1 ≠ 0 by linarith]
  rw [hh, ← hDj]
  nlinarith

end Crit

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
