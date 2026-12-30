import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Product

/-!
# Single-letter moments, the dual objective and exact (Lagrange) duality

`a_r(x) ≥ 1`, the partition function `Z_r(s) = ∑ P a_r^s`, the dual objective
`φ_r(s;R) = (sr-1)R - log₂ Z_r(s)`, the tilted laws `V_{r,s}`, weak duality against the
primal functional `D(V‖P) + [rR - h_r(V)]_+ - R`, and attainment of equality at a tilted law
(by the intermediate value theorem, without differentiating).
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `(P,W)` is non-degenerate: some row differs from the output law. -/
def NonDegenerate (P : X → ℝ) (W : X → Y → ℝ) : Prop := ∃ x y, W x y ≠ outLaw P W y

/-- Partition function `Z_r(s) = ∑ₓ P(x) a_r(x)^s`. -/
noncomputable def Zf (P : X → ℝ) (W : X → Y → ℝ) (r s : ℝ) : ℝ := ∑ x, P x * aMom P W r x ^ s

/-- Dual objective `φ_r(s;R) = (sr-1)R - log₂ Z_r(s)`. -/
noncomputable def phi (P : X → ℝ) (W : X → Y → ℝ) (r R s : ℝ) : ℝ :=
  (s * r - 1) * R - Real.logb 2 (Zf P W r s)

/-- Tilted law `V_{r,s}(x) = P(x) a_r(x)^s / Z_r(s)`. -/
noncomputable def tilt (P : X → ℝ) (W : X → Y → ℝ) (r s : ℝ) (x : X) : ℝ :=
  P x * aMom P W r x ^ s / Zf P W r s

/-- Linear functional `h_r(V) = ∑ V(x) log₂ a_r(x)`. -/
noncomputable def hfun (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) (V : X → ℝ) : ℝ :=
  ∑ x, V x * Real.logb 2 (aMom P W r x)

/-- Relative entropy in bits, `D(V‖P) = ∑ V log₂(V/P)`. -/
noncomputable def klb (V P : X → ℝ) : ℝ := ∑ x, V x * Real.logb 2 (V x / P x)

/-- Primal objective `Φ_r(V) = D(V‖P) + [rR - h_r(V)]_+`. -/
noncomputable def primalObj (P : X → ℝ) (W : X → Y → ℝ) (r R : ℝ) (V : X → ℝ) : ℝ :=
  klb V P + max (r * R - hfun P W r V) 0

/-- Probability vectors on `X`. -/
def simplex (X : Type*) [Fintype X] : Set (X → ℝ) := {V | (∀ x, 0 ≤ V x) ∧ ∑ x, V x = 1}

/-- Primal exponent `F_r(R) = inf_V Φ_r(V)`. -/
noncomputable def Fprimal (P : X → ℝ) (W : X → Y → ℝ) (r R : ℝ) : ℝ :=
  sInf (primalObj P W r R '' simplex X)

/-- Dual exponent `max_{s ∈ [0,1]} φ_r(s;R)`. -/
noncomputable def Edual (P : X → ℝ) (W : X → Y → ℝ) (r R : ℝ) : ℝ :=
  sSup (phi P W r R '' Set.Icc 0 1)

section Facts

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

/-- `a_r(x) - 1 = ∫ f(L) dν` with `f` the Bregman remainder. -/
theorem aMom_sub_one (r : ℝ) (x : X) :
    aMom P W r x - 1 = ∑ y, outLaw P W y * breg r (lr P W x y) := by
  have h1 := lr_integral P W hW1 hν x
  have h2 := outLaw_sum P (fun x => (hP x).le) hP1 W hW hW1
  unfold aMom lrMoment breg
  have : ∑ y, outLaw P W y * (lr P W x y ^ r - 1 - r * (lr P W x y - 1)) =
      ∑ y, outLaw P W y * lr P W x y ^ r - ∑ y, outLaw P W y -
        r * (∑ y, outLaw P W y * lr P W x y - ∑ y, outLaw P W y) := by
    have e : ∀ y, outLaw P W y * (lr P W x y ^ r - 1 - r * (lr P W x y - 1)) =
        outLaw P W y * lr P W x y ^ r - outLaw P W y - r * (outLaw P W y * lr P W x y) +
          r * outLaw P W y := fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => e y]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [this, h1, h2]; ring

theorem aMom_ge_one {r : ℝ} (hr : 2 ≤ r) (x : X) : 1 ≤ aMom P W r x := by
  have := aMom_sub_one P hP hP1 W hW hW1 hν r x
  have h0 : 0 ≤ ∑ y, outLaw P W y * breg r (lr P W x y) := Finset.sum_nonneg fun y _ =>
    mul_nonneg (hν y).le (le_trans (mul_nonneg (by linarith) (sq_nonneg _))
      (breg_ge_sq hr (lr_nonneg P W hW hν x y)))
  linarith

theorem aMom_pos {r : ℝ} (hr : 2 ≤ r) (x : X) : 0 < aMom P W r x :=
  lt_of_lt_of_le one_pos (aMom_ge_one P hP hP1 W hW hW1 hν hr x)

/-- A row different from the output law has `a_r > 1`. -/
theorem aMom_gt_one {r : ℝ} (hr : 2 ≤ r) {x : X} {y : Y} (hxy : W x y ≠ outLaw P W y) :
    1 < aMom P W r x := by
  have e := aMom_sub_one P hP hP1 W hW hW1 hν r x
  have hpt : ∀ y', 0 ≤ outLaw P W y' * breg r (lr P W x y') := fun y' =>
    mul_nonneg (hν y').le (le_trans (mul_nonneg (by linarith) (sq_nonneg _))
      (breg_ge_sq hr (lr_nonneg P W hW hν x y')))
  have hL : lr P W x y ≠ 1 := by
    unfold lr; intro h
    rw [div_eq_one_iff_eq (hν y).ne'] at h
    exact hxy h
  have hpos : 0 < outLaw P W y * breg r (lr P W x y) := by
    apply mul_pos (hν y)
    have := breg_ge_sq hr (lr_nonneg P W hW hν x y)
    have : 0 < (r - 1) * (lr P W x y - 1) ^ 2 :=
      mul_pos (by linarith) (by positivity)
    linarith
  have : outLaw P W y * breg r (lr P W x y) ≤ ∑ y', outLaw P W y' * breg r (lr P W x y') :=
    Finset.single_le_sum (fun y' _ => hpt y') (Finset.mem_univ y)
  linarith

theorem Zf_pos {r : ℝ} (hr : 2 ≤ r) (s : ℝ) : 0 < Zf P W r s := by
  obtain ⟨x0⟩ : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hP1
  exact lt_of_lt_of_le (mul_pos (hP x0) (rpow_pos_of_pos (aMom_pos P hP hP1 W hW hW1 hν hr x0) s))
    (Finset.single_le_sum (fun x _ => mul_nonneg (hP x).le
      (rpow_nonneg (aMom_pos P hP hP1 W hW hW1 hν hr x).le s)) (Finset.mem_univ x0))

theorem Zf_ge_one {r : ℝ} (hr : 2 ≤ r) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ Zf P W r s := by
  rw [← hP1]
  exact Finset.sum_le_sum fun x _ => by
    have := one_le_rpow (aMom_ge_one P hP hP1 W hW hW1 hν hr x) hs
    nlinarith [hP x]

theorem Zf_zero {r : ℝ} : Zf P W r 0 = 1 := by
  unfold Zf; simp [hP1]

theorem tilt_pos {r : ℝ} (hr : 2 ≤ r) (s : ℝ) (x : X) : 0 < tilt P W r s x :=
  div_pos (mul_pos (hP x) (rpow_pos_of_pos (aMom_pos P hP hP1 W hW hW1 hν hr x) s))
    (Zf_pos P hP hP1 W hW hW1 hν hr s)

theorem tilt_sum {r : ℝ} (hr : 2 ≤ r) (s : ℝ) : ∑ x, tilt P W r s x = 1 := by
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self (Zf_pos P hP hP1 W hW hW1 hν hr s).ne'

theorem tilt_mem {r : ℝ} (hr : 2 ≤ r) (s : ℝ) : tilt P W r s ∈ simplex X :=
  ⟨fun x => (tilt_pos P hP hP1 W hW hW1 hν hr s x).le, tilt_sum P hP hP1 W hW hW1 hν hr s⟩

theorem tilt_zero {r : ℝ} (hr : 2 ≤ r) : tilt P W r 0 = P := by
  funext x; unfold tilt; rw [Zf_zero P hP hP1 W hW hW1 hν]; simp

/-- Relative entropy of a tilted law: `D(V_{r,s}‖P) = s h_r(V_{r,s}) - log₂ Z_r(s)`. -/
theorem klb_tilt {r : ℝ} (hr : 2 ≤ r) (s : ℝ) :
    klb (tilt P W r s) P = s * hfun P W r (tilt P W r s) - Real.logb 2 (Zf P W r s) := by
  have hZ := Zf_pos P hP hP1 W hW hW1 hν hr s
  unfold klb hfun
  have e : ∀ x, tilt P W r s x / P x = aMom P W r x ^ s / Zf P W r s := by
    intro x; unfold tilt; field_simp [(hP x).ne']
  simp_rw [e]
  have e2 : ∀ x, Real.logb 2 (aMom P W r x ^ s / Zf P W r s) =
      s * Real.logb 2 (aMom P W r x) - Real.logb 2 (Zf P W r s) := by
    intro x
    have ha := aMom_pos P hP hP1 W hW hW1 hν hr x
    rw [Real.logb_div (rpow_pos_of_pos ha s).ne' hZ.ne', Real.logb_rpow_eq_mul_logb_of_pos ha]
  simp_rw [e2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    tilt_sum P hP hP1 W hW hW1 hν hr s, one_mul, Finset.mul_sum]
  congr 1; congr 1; ext x; ring

/-- Gibbs variational inequality: `D(V‖P) - s h_r(V) ≥ -log₂ Z_r(s)`. -/
theorem gibbs {r : ℝ} (hr : 2 ≤ r) (s : ℝ) {V : X → ℝ} (hV : V ∈ simplex X) :
    -Real.logb 2 (Zf P W r s) ≤ klb V P - s * hfun P W r V := by
  have hZ := Zf_pos P hP hP1 W hW hW1 hν hr s
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set q := tilt P W r s
  have hq := tilt_pos P hP hP1 W hW hW1 hν hr s
  have hqs := tilt_sum P hP hP1 W hW hW1 hν hr s
  -- per-term: V log₂(V/q) ≥ (V - q)/ln 2
  have hterm : ∀ x, (V x - q x) / Real.log 2 ≤ V x * Real.logb 2 (V x / q x) := by
    intro x
    rcases (hV.1 x).lt_or_eq with h | h
    · have := Real.log_le_sub_one_of_pos (div_pos (hq x) h)
      rw [Real.log_div (hq x).ne' h.ne'] at this
      unfold Real.logb
      rw [Real.log_div h.ne' (hq x).ne', mul_div_assoc', div_le_div_iff_of_pos_right hln]
      have : 1 - q x / V x ≤ Real.log (V x) - Real.log (q x) := by linarith
      have h2 : V x * (1 - q x / V x) = V x - q x := by field_simp
      nlinarith
    · rw [← h]
      have : 0 ≤ q x / Real.log 2 := div_nonneg (hq x).le hln.le
      simp only [zero_sub, zero_mul, neg_div]
      linarith
  have hsum : 0 ≤ ∑ x, V x * Real.logb 2 (V x / q x) := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hV.2, hqs, sub_self, zero_div] at this
    exact this
  -- expand log₂(V/q) = log₂(V/P) - s log₂ a + log₂ Z
  have hexp : ∑ x, V x * Real.logb 2 (V x / q x) =
      klb V P - s * hfun P W r V + Real.logb 2 (Zf P W r s) := by
    unfold klb hfun
    have : ∀ x, V x * Real.logb 2 (V x / q x) =
        V x * Real.logb 2 (V x / P x) - s * (V x * Real.logb 2 (aMom P W r x)) +
          V x * Real.logb 2 (Zf P W r s) := by
      intro x
      rcases (hV.1 x).lt_or_eq with h | h
      · have ha := aMom_pos P hP hP1 W hW hW1 hν hr x
        have e : V x / q x = (V x / P x) / (aMom P W r x ^ s) * Zf P W r s := by
          simp only [q, tilt]; field_simp [(hP x).ne', (rpow_pos_of_pos ha s).ne']
        rw [e, Real.logb_mul (div_pos (div_pos h (hP x)) (rpow_pos_of_pos ha s)).ne' hZ.ne',
          Real.logb_div (div_pos h (hP x)).ne' (rpow_pos_of_pos ha s).ne',
          Real.logb_rpow_eq_mul_logb_of_pos ha]
        ring
      · rw [← h]; simp
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hV.2, one_mul]
  linarith

/-- Weak duality: `Φ_r(V) - R ≥ φ_r(s;R)` for every `V` and `s ∈ [0,1]`. -/
theorem weak_duality {r : ℝ} (hr : 2 ≤ r) {R : ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    {V : X → ℝ} (hV : V ∈ simplex X) :
    phi P W r R s ≤ primalObj P W r R V - R := by
  have hg := gibbs P hP hP1 W hW hW1 hν hr s hV
  have hmax : s * (r * R - hfun P W r V) ≤ max (r * R - hfun P W r V) 0 := by
    rcases le_total 0 (r * R - hfun P W r V) with h | h
    · rw [max_eq_left h]; nlinarith [hs.1, hs.2]
    · rw [max_eq_right h]; nlinarith [hs.1, hs.2]
  unfold phi primalObj
  nlinarith

theorem aMom_continuous_rpow {r : ℝ} (hr : 2 ≤ r) (x : X) :
    Continuous fun s : ℝ => aMom P W r x ^ s :=
  continuous_const.rpow continuous_id fun _ => Or.inl (aMom_pos P hP hP1 W hW hW1 hν hr x).ne'

theorem Zf_continuous {r : ℝ} (hr : 2 ≤ r) : Continuous fun s => Zf P W r s := by
  unfold Zf
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul (aMom_continuous_rpow P hP hP1 W hW hW1 hν hr x)

theorem phi_continuous {r R : ℝ} (hr : 2 ≤ r) : Continuous fun s => phi P W r R s := by
  unfold phi
  refine ((continuous_id.mul continuous_const).sub continuous_const).mul continuous_const |>.sub ?_
  exact (Zf_continuous P hP hP1 W hW hW1 hν hr).logb (fun s =>
    (Zf_pos P hP hP1 W hW hW1 hν hr s).ne')

theorem htilt_continuous {r : ℝ} (hr : 2 ≤ r) :
    Continuous fun s => hfun P W r (tilt P W r s) := by
  unfold hfun tilt
  refine continuous_finsetSum _ fun x _ => ?_
  refine Continuous.mul ?_ continuous_const
  exact (continuous_const.mul (aMom_continuous_rpow P hP hP1 W hW hW1 hν hr x)).div
    (Zf_continuous P hP hP1 W hW hW1 hν hr) fun s => (Zf_pos P hP hP1 W hW hW1 hν hr s).ne'

/-- Complementary slackness at a tilted law, obtained from the intermediate value theorem. -/
theorem exists_saddle {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, max (r * R - hfun P W r (tilt P W r s)) 0 =
      s * (r * R - hfun P W r (tilt P W r s)) := by
  set h := fun s => hfun P W r (tilt P W r s)
  rcases le_total (r * R) (h 0) with h0 | h0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [max_eq_right (by linarith)]; ring⟩
  rcases le_total (h 1) (r * R) with h1 | h1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [max_eq_left (by linarith)]; ring⟩
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (htilt_continuous P hP hP1 W hW hW1 hν hr).continuousOn ⟨h0, h1⟩
  refine ⟨s, hs, ?_⟩
  simp only [h] at hsv
  rw [hsv, sub_self, max_self, mul_zero]

/-- Exact duality, attained at a tilted law. -/
theorem strong_duality {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, primalObj P W r R (tilt P W r s) - R = phi P W r R s := by
  obtain ⟨s, hs, hsl⟩ := exists_saddle P hP hP1 W hW hW1 hν hr R
  refine ⟨s, hs, ?_⟩
  unfold primalObj phi
  rw [hsl, klb_tilt P hP hP1 W hW hW1 hν hr s]
  ring

/-- `φ_r` attains its maximum on `[0,1]` at the saddle point, and the dual value is a max. -/
theorem Edual_isGreatest {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, IsGreatest (phi P W r R '' Set.Icc 0 1) (phi P W r R s) ∧
      Edual P W r R = phi P W r R s ∧
      primalObj P W r R (tilt P W r s) - R = phi P W r R s := by
  obtain ⟨s, hs, he⟩ := strong_duality P hP hP1 W hW hW1 hν hr R
  have hG : IsGreatest (phi P W r R '' Set.Icc 0 1) (phi P W r R s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [← he]
    exact weak_duality P hP hP1 W hW hW1 hν hr ht (tilt_mem P hP hP1 W hW hW1 hν hr s)
  exact ⟨s, hs, hG, hG.csSup_eq, he⟩

theorem phi_le_Edual {r : ℝ} (hr : 2 ≤ r) (R : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    phi P W r R s ≤ Edual P W r R := by
  obtain ⟨s', _, hG, he, _⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν hr R
  rw [he]; exact hG.2 ⟨s, hs, rfl⟩

/-- Theorem 3(1): `F_r(R) - R = max_{s∈[0,1]} φ_r(s;R)`, with the infimum attained at a tilted law. -/
theorem primal_dual {r : ℝ} (hr : 2 ≤ r) (R : ℝ) :
    Fprimal P W r R - R = Edual P W r R ∧
      ∃ s ∈ Set.Icc (0:ℝ) 1, primalObj P W r R (tilt P W r s) = Fprimal P W r R := by
  obtain ⟨s, hs, hG, he, hp⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν hr R
  have hL : IsLeast (primalObj P W r R '' simplex X) (primalObj P W r R (tilt P W r s)) := by
    refine ⟨⟨_, tilt_mem P hP hP1 W hW hW1 hν hr s, rfl⟩, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    have := weak_duality P hP hP1 W hW hW1 hν hr (R := R) hs hV
    linarith
  have hF : Fprimal P W r R = primalObj P W r R (tilt P W r s) := hL.csInf_eq
  exact ⟨by rw [hF, hp, he], s, hs, hF.symm⟩

/-- Positivity of `h_r` at full-support laws for non-degenerate pairs. -/
theorem hfun_pos {r : ℝ} (hr : 2 ≤ r) (hnd : NonDegenerate P W) {V : X → ℝ}
    (hV : ∀ x, 0 < V x) : 0 < hfun P W r V := by
  obtain ⟨x0, y0, hxy⟩ := hnd
  unfold hfun
  have hpt : ∀ x, 0 ≤ V x * Real.logb 2 (aMom P W r x) := fun x =>
    mul_nonneg (hV x).le (Real.logb_nonneg (by norm_num) (aMom_ge_one P hP hP1 W hW hW1 hν hr x))
  have h0 : 0 < V x0 * Real.logb 2 (aMom P W r x0) :=
    mul_pos (hV x0) (Real.logb_pos (by norm_num) (aMom_gt_one P hP hP1 W hW hW1 hν hr hxy))
  exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun x _ => hpt x) (Finset.mem_univ x0))

end Facts

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
