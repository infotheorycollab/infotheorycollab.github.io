import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Binary

/-! A finite dual bound that every interleavable chain with middle pair BEC/BSC satisfies. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge Set Filter Topology

variable {X Y Z Y₁ Y₂ Y₃ Y₄ T D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype T] [Fintype D]

/-- Interleavability of four channels (Nair and Wang, Definition 3, with four receivers):
three virtual receivers `X → V₁ → V₂ → V₃` with `Y₁ ⪰ V₁ ⪰ Y₂ ⪰ V₂ ⪰ Y₃ ⪰ V₃ ⪰ Y₄`. -/
def IsInterleavable (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) (W₃ : DMC X Y₃) (W₄ : DMC X Y₄) : Prop :=
  ∃ (n₁ n₂ n₃ : ℕ) (V₁ : DMC X (Fin n₁)) (V₂ : DMC X (Fin n₂)) (V₃ : DMC X (Fin n₃)),
    IsDegraded V₁ V₂ ∧ IsDegraded V₂ V₃ ∧ IsLessNoisy W₁ V₁ ∧ IsLessNoisy V₁ W₂ ∧
    IsLessNoisy W₂ V₂ ∧ IsLessNoisy V₂ W₃ ∧ IsLessNoisy W₃ V₃ ∧ IsLessNoisy V₃ W₄

/-- Output probability under the uniform input. -/
def Mu (A : DMC Bool Y) (y : Y) : ℝ := (A.trans false y + A.trans true y) / 2
/-- Posterior bias under the uniform input. -/
def del (A : DMC Bool Y) (y : Y) : ℝ :=
  (A.trans false y - A.trans true y) / (A.trans false y + A.trans true y)
/-- `E[δ² / (1 - (1-s)δ²)]` for the posterior bias `δ`; the value at `s = 1` is `E δ²`. -/
def Phi (A : DMC Bool Y) (s : ℝ) : ℝ := ∑ y, Mu A y * (del A y ^ 2 / (1 - (1 - s) * del A y ^ 2))

lemma Mu_nonneg (A : DMC Bool Y) (y : Y) : 0 ≤ Mu A y := by
  have a := A.nonneg false y
  have b := A.nonneg true y
  unfold Mu; linarith

lemma del_sq (A : DMC Bool Y) (y : Y) : del A y ^ 2 ≤ 1 := by
  have a := A.nonneg false y
  have b := A.nonneg true y
  unfold del
  rw [div_pow]
  exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)

lemma Mu_del (A : DMC Bool Y) (y : Y) : 2 * (Mu A y * del A y) = A.trans false y - A.trans true y := by
  have a := A.nonneg false y
  have b := A.nonneg true y
  unfold Mu del
  rcases (add_nonneg a b).eq_or_lt with e | e
  · have : A.trans false y = 0 ∧ A.trans true y = 0 := by constructor <;> linarith
    simp [this.1, this.2]
  · field_simp

/-- Minus the second derivative of the mutual information in the input law. -/
def curv (A : DMC Bool Y) (q : ℝ) : ℝ :=
  ∑ y, (A.trans true y - A.trans false y)^2 / ((1 - q) * A.trans false y + q * A.trans true y)

lemma out_bv (A : DMC Bool Y) (q : ℝ) (y : Y) :
    out A (bv q) y = (1 - q) * A.trans false y + q * A.trans true y := by
  simp [out, bv]; ring

lemma pos_or_zero (A : DMC Bool Y) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (y : Y) :
    0 < (1 - q) * A.trans false y + q * A.trans true y ∨
      (A.trans false y = 0 ∧ A.trans true y = 0) := by
  have a := A.nonneg false y
  have b := A.nonneg true y
  have q1 : 0 < 1 - q := by linarith [hq.2]
  rcases a.eq_or_lt with e | e
  · rcases b.eq_or_lt with f | f
    · exact Or.inr ⟨e.symm, f.symm⟩
    · left; have := mul_pos hq.1 f; have := mul_nonneg q1.le a; linarith
  · left; have := mul_pos q1 e; have := mul_nonneg hq.1.le b; linarith

/-- First derivative of the mutual information, in nats. -/
def slope (A : DMC Bool Y) (q : ℝ) : ℝ :=
  ∑ y, (-Real.log ((1 - q) * A.trans false y + q * A.trans true y) - 1) *
      (A.trans true y - A.trans false y) -
    (∑ y, Real.negMulLog (A.trans true y) - ∑ y, Real.negMulLog (A.trans false y))

lemma prof_nat (A : DMC Bool Y) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.log 2 * prof A (bv q) =
      ∑ y, Real.negMulLog ((1 - q) * A.trans false y + q * A.trans true y) -
        (q * ∑ y, Real.negMulLog (A.trans true y) +
          (1 - q) * ∑ y, Real.negMulLog (A.trans false y)) := by
  have k {x : ℝ} (hx : 0 ≤ x) : Real.log 2 * negPLogP x = Real.negMulLog x := by
    rw [Known.negPLogP_eq_negMulLog hx, mul_div_cancel₀ _ log2_pos.ne']
  have o : negPLogP 1 = 0 := by simp [negPLogP, log2]
  have hA : Real.log 2 * ∑ y, negPLogP (out A (bv q) y) =
      ∑ y, Real.negMulLog ((1 - q) * A.trans false y + q * A.trans true y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [k (out_nonneg A (bv_nonneg h0 h1) y), out_bv]
  have hB (x : Bool) : Real.log 2 * ∑ y, negPLogP (A.trans x y) =
      ∑ y, Real.negMulLog (A.trans x y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => k (A.nonneg x y)
  unfold prof
  rw [bv_mass, o, Fintype.sum_bool]
  simp only [bv, if_true, Bool.false_eq_true, if_false]
  linear_combination hA - q * hB true - (1 - q) * hB false

/-- Derivative of an affine interpolation. -/
lemma lin_deriv (a b q : ℝ) : HasDerivAt (fun q => (1 - q) * a + q * b) (b - a) q :=
  ((((hasDerivAt_id' q).const_sub 1).mul_const a).fun_add
    ((hasDerivAt_id' q).mul_const b)).congr_deriv (by ring)

lemma frac_id {S D₁ D₂ d : ℝ} (h0 : S ≠ 0) (h1 : D₁ ≠ 0) (h2 : D₂ ≠ 0) (h : D₁ + D₂ = 2 * S) :
    8 * (S/2 * ((d/S)^2 / (D₁ * D₂ / S^2))) = d^2 / (D₁/2) + d^2 / (D₂/2) := by
  have e : d^2 / (D₁/2) + d^2 / (D₂/2) = 2 * d^2 * (D₁ + D₂) / (D₁ * D₂) := by
    field_simp
    ring
  rw [e, h]
  field_simp
  ring

lemma slope_deriv (A : DMC Bool Y) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => Real.log 2 * prof A (bv q)) (slope A q) q := by
  have l (y : Y) : HasDerivAt (fun q => (1 - q) * A.trans false y + q * A.trans true y)
      (A.trans true y - A.trans false y) q := lin_deriv _ _ q
  have m (y : Y) : HasDerivAt
      (fun q => Real.negMulLog ((1 - q) * A.trans false y + q * A.trans true y))
      ((-Real.log ((1 - q) * A.trans false y + q * A.trans true y) - 1) *
        (A.trans true y - A.trans false y)) q := by
    rcases pos_or_zero A hq y with h | ⟨h, h'⟩
    · exact (Real.hasDerivAt_negMulLog h.ne').comp q (l y)
    · simp only [h, h', mul_zero, add_zero, sub_zero]
      exact hasDerivAt_const _ _
  have s : HasDerivAt (fun q : ℝ => q * ∑ y, Real.negMulLog (A.trans true y) +
      (1 - q) * ∑ y, Real.negMulLog (A.trans false y))
      (∑ y, Real.negMulLog (A.trans true y) - ∑ y, Real.negMulLog (A.trans false y)) q :=
    (((hasDerivAt_id' q).mul_const _).fun_add
      (((hasDerivAt_id' q).const_sub 1).mul_const _)).congr_deriv (by ring)
  have t := (HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => m y).sub s
  refine t.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with z hz
  exact prof_nat A hz.1.le hz.2.le

lemma curv_deriv (A : DMC Bool Y) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slope A) (-curv A q) q := by
  have l (y : Y) : HasDerivAt (fun q => (1 - q) * A.trans false y + q * A.trans true y)
      (A.trans true y - A.trans false y) q := lin_deriv _ _ q
  have m (y : Y) : HasDerivAt
      (fun q => (-Real.log ((1 - q) * A.trans false y + q * A.trans true y) - 1) *
        (A.trans true y - A.trans false y))
      (-((A.trans true y - A.trans false y)^2 /
        ((1 - q) * A.trans false y + q * A.trans true y))) q := by
    rcases pos_or_zero A hq y with h | ⟨h, h'⟩
    · have := (((l y).log h.ne').neg.sub_const 1).mul_const (A.trans true y - A.trans false y)
      convert this using 1; ring
    · simp only [h, h', sub_zero, mul_zero]
      simpa using hasDerivAt_const q (0:ℝ)
  have t := (HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => m y).sub_const
    (∑ y, Real.negMulLog (A.trans true y) - ∑ y, Real.negMulLog (A.trans false y))
  unfold slope curv
  rw [← Finset.sum_neg_distrib]
  exact t

/-- **Second-order consequence of the less-noisy order.** -/
lemma curv_mono {A : DMC Bool Y} {B : DMC Bool Z} (h : IsLessNoisy A B) {q : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) : curv B q ≤ curv A q := by
  let f (q : ℝ) : ℝ := Real.log 2 * prof A (bv q) - Real.log 2 * prof B (bv q)
  have conc : ConcaveOn ℝ (Icc 0 1) f := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    let u : Bool → Bool → ℝ := fun d => if d then a • bv x else b • bv y
    have hu (d) : 0 ≤ u d := by
      cases d
      · exact smul_nonneg hb (bv_nonneg hy.1 hy.2)
      · exact smul_nonneg ha (bv_nonneg hx.1 hx.2)
    have k := ln_mi h u hu
    have e : ∑ d, u d = bv (a * x + b * y) := by
      funext z
      simp only [Finset.sum_apply, Fintype.sum_bool, u, if_true, Bool.false_eq_true, if_false,
        Pi.smul_apply, smul_eq_mul]
      cases z
      · simp only [bv, Bool.false_eq_true, if_false]; linear_combination hab
      · simp only [bv, if_true]
    rw [← gap_prof, ← gap_prof] at k
    unfold gap at k
    rw [e] at k
    simp only [Fintype.sum_bool, u, if_true, Bool.false_eq_true, if_false,
      prof_hom _ _ _ ha (bv_nonneg hx.1 hx.2), prof_hom _ _ _ hb (bv_nonneg hy.1 hy.2)] at k
    have := mul_le_mul_of_nonneg_left k log2_pos.le
    simp only [f, smul_eq_mul]
    linarith
  have d1 {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt f (slope A z - slope B z) z :=
    (slope_deriv A hz).sub (slope_deriv B hz)
  have anti := (conc.subset Ioo_subset_Icc_self (convex_Ioo 0 1)).antitoneOn_deriv
    fun z hz => (d1 hz).differentiableAt
  have anti' : AntitoneOn (fun z => slope A z - slope B z) (Ioo 0 1) := by
    intro x hx y hy hxy
    have := anti hx hy hxy
    rwa [(d1 hx).deriv, (d1 hy).deriv] at this
  have := anti'.derivWithin_nonpos (x := q)
  rw [derivWithin_of_isOpen isOpen_Ioo hq,
    ((curv_deriv A hq).fun_sub (curv_deriv B hq)).deriv] at this
  linarith

lemma phi_curv (A : DMC Bool Y) {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) :
    8 * Phi A (1 - t^2) = curv A ((1 - t)/2) + curv A ((1 + t)/2) := by
  unfold Phi curv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have a := A.nonneg false y
  have b := A.nonneg true y
  unfold Mu del
  set u := A.trans false y
  set v := A.trans true y
  rcases (add_nonneg a b).eq_or_lt with e | e
  · have : u = 0 ∧ v = 0 := by constructor <;> linarith
    simp [this.1, this.2]
  · have p1 : 0 < (1 + t) * u + (1 - t) * v := by
      nlinarith [mul_nonneg t0 a, mul_nonneg (by linarith : 0 ≤ 1 - t) b,
        mul_pos (by linarith : 0 < 1 - t) e]
    have p2 : 0 < (1 - t) * u + (1 + t) * v := by
      nlinarith [mul_nonneg t0 b, mul_pos (by linarith : 0 < 1 - t) e]
    have q1 : (1 - (1 - t)/2) * u + (1 - t)/2 * v = ((1 + t) * u + (1 - t) * v)/2 := by ring
    have q2 : (1 - (1 + t)/2) * u + (1 + t)/2 * v = ((1 - t) * u + (1 + t) * v)/2 := by ring
    have q3 : 1 - (1 - (1 - t^2)) * ((u - v)/(u + v))^2 =
        ((1 + t) * u + (1 - t) * v) * ((1 - t) * u + (1 + t) * v) / (u + v)^2 := by
      field_simp; ring
    rw [q1, q2, q3, show (v - u)^2 = (u - v)^2 by ring]
    exact frac_id e.ne' p1.ne' p2.ne' (by ring)

lemma phi_mono {A : DMC Bool Y} {B : DMC Bool Z} (h : IsLessNoisy A B) {s : ℝ} (s0 : 0 < s)
    (s1 : s ≤ 1) : Phi B s ≤ Phi A s := by
  let t := Real.sqrt (1 - s)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = 1 - s := Real.sq_sqrt (by linarith)
  have t1 : t < 1 := by nlinarith
  have e : s = 1 - t^2 := by linarith
  have a := phi_curv A t0 t1
  have b := phi_curv B t0 t1
  have c := curv_mono h (q := (1 - t)/2) ⟨by linarith, by linarith⟩
  have d := curv_mono h (q := (1 + t)/2) ⟨by linarith, by linarith⟩
  rw [e]
  linarith

lemma phi_erasure {A : DMC Bool Y} {m : ℝ} (h : IsErasure A m) {s : ℝ} (hs : 0 < s) :
    Phi A s = m / s := by
  obtain ⟨i, h1, h2⟩ := h
  have a : A.trans true (i (some false)) = 0 := by rw [h2]; simp
  have b : A.trans false (i (some true)) = 0 := by rw [h2]; simp
  have a' : A.trans false (i (some false)) = m := by rw [h2]; simp
  have b' : A.trans true (i (some true)) = m := by rw [h2]; simp
  unfold Phi Mu del
  rw [← i.sum_comp, Fintype.sum_option, Fintype.sum_bool]
  simp only [h1, a, b, a', b', sub_self, zero_div]
  rcases eq_or_ne m 0 with e | e
  · simp [e]
  · have : (0 - m) / (0 + m) = -1 := by
      rw [zero_sub, zero_add, neg_div, div_self e]
    have k : (m - 0) / (m + 0) = 1 := by rw [sub_zero, add_zero, div_self e]
    rw [this, k]
    have := hs.ne'
    norm_num
    field_simp
    ring

lemma phi_bsc {A : DMC Bool Y} {p : ℝ} (h : IsBSC A p) (s : ℝ) :
    Phi A s = (1 - 2*p)^2 / (1 - (1 - s) * (1 - 2*p)^2) := by
  obtain ⟨_, _, i, hi⟩ := h
  unfold Phi Mu del
  rw [← i.sum_comp, Fintype.sum_bool]
  simp only [hi, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  have e1 : (p - (1 - p)) / (p + (1 - p)) = -(1 - 2*p) := by
    rw [show p + (1 - p) = 1 by ring, div_one]; ring
  have e2 : (1 - p - p) / (1 - p + p) = 1 - 2*p := by
    rw [show 1 - p + p = 1 by ring, div_one]; ring
  rw [e1, e2, neg_sq]
  ring

/-- Huber function: quadratic up to `τ`, then linear. -/
def hub (τ d : ℝ) : ℝ := if d < τ then d^2 else 2*d*τ - τ^2

lemma hub_le_sq (τ d : ℝ) : hub τ d ≤ d^2 := by
  unfold hub; split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (d - τ)]

lemma hub_ge {τ d s : ℝ} (hs : |s| ≤ τ) : 2 * s * d - s^2 ≤ hub τ |d| := by
  have a : s * d ≤ |s| * |d| := by rw [← abs_mul]; exact le_abs_self _
  have b := abs_nonneg s
  have c : s^2 = |s|^2 := (sq_abs s).symm
  unfold hub; split_ifs with h
  · nlinarith [sq_nonneg (|s| - |d|)]
  · rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h), sq_nonneg (τ - |s|)]

lemma hub_attained {τ : ℝ} (hτ : 0 ≤ τ) (d : ℝ) : ∃ s, |s| ≤ τ ∧ hub τ |d| = 2 * s * d - s^2 := by
  unfold hub; split_ifs with h
  · exact ⟨d, h.le, by rw [sq_abs]; ring⟩
  · rcases le_total 0 d with k | k
    · exact ⟨τ, by rw [abs_of_nonneg hτ], by rw [abs_of_nonneg k]; ring⟩
    · exact ⟨-τ, by rw [abs_neg, abs_of_nonneg hτ], by rw [abs_of_nonpos k]; ring⟩

/-- Mean Huber functional of the posterior bias. -/
def Hub (A : DMC Bool Y) (τ : ℝ) : ℝ := ∑ y, Mu A y * hub τ |del A y|

lemma hub_degraded {A : DMC Bool Y} {B : DMC Bool Z} (h : IsDegraded A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    Hub B τ ≤ Hub A τ := by
  obtain ⟨Q, hQ⟩ := h
  choose s hs he using fun z => hub_attained hτ (del B z)
  have lin {V : Type} [Fintype V] (C : DMC Bool V) (v : V) (s : ℝ) :
      Mu C v * (2 * s * del C v - s^2) =
        s * (C.trans false v - C.trans true v) - s^2 * ((C.trans false v + C.trans true v)/2) := by
    rw [← Mu_del]; unfold Mu; ring
  have a (z : Z) : Mu B z * hub τ |del B z| ≤ ∑ y, Q.trans y z * (Mu A y * hub τ |del A y|) := by
    rw [he, lin, hQ, hQ]
    have : s z * (∑ y, A.trans false y * Q.trans y z - ∑ y, A.trans true y * Q.trans y z) -
        s z^2 * ((∑ y, A.trans false y * Q.trans y z + ∑ y, A.trans true y * Q.trans y z)/2) =
        ∑ y, Q.trans y z * (Mu A y * (2 * s z * del A y - s z^2)) := by
      simp only [lin]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hub_ge (hs z)) (Mu_nonneg A y)) (Q.nonneg y z)
  refine (Finset.sum_le_sum fun z _ => a z).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Q.sum_one, one_mul]
  rfl

/-- Being less noisy than an erasure channel forces an atom of the posterior bias at `±1`. -/
lemma atom_ge {A : DMC Bool Y} {B : DMC Bool Z} {m : ℝ} (hB : IsErasure B m)
    (h : IsLessNoisy A B) : m ≤ ∑ y, Mu A y * (if del A y ^ 2 = 1 then 1 else 0) := by
  let C := ∑ y, Mu A y * (if del A y ^ 2 = 1 then 0 else del A y ^ 2 / (1 - del A y ^ 2))
  have C0 : 0 ≤ C := Finset.sum_nonneg fun y _ => mul_nonneg (Mu_nonneg A y) (by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (by linarith [del_sq A y]))
  have key (s : ℝ) (s0 : 0 < s) (s1 : s ≤ 1) :
      m ≤ ∑ y, Mu A y * (if del A y ^ 2 = 1 then 1 else 0) + s * C := by
    have a := phi_mono h s0 s1
    rw [phi_erasure hB s0, div_le_iff₀ s0] at a
    refine a.trans ?_
    rw [Phi, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have M := Mu_nonneg A y
    have k : del A y ^ 2 / (1 - (1 - s) * del A y ^ 2) * s ≤ (if del A y ^ 2 = 1 then 1 else 0) +
        s * (if del A y ^ 2 = 1 then 0 else del A y ^ 2 / (1 - del A y ^ 2)) := by
      split_ifs with e
      · rw [e]; simp [s0.ne']
      · have l : 0 < 1 - del A y ^ 2 := by
          have := lt_of_le_of_ne (del_sq A y) e; linarith
        have : del A y ^ 2 / (1 - (1 - s) * del A y ^ 2) ≤ del A y ^ 2 / (1 - del A y ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) l (by nlinarith [sq_nonneg (del A y)])
        rw [zero_add, mul_comm]
        exact mul_le_mul_of_nonneg_left this s0.le
    have := mul_le_mul_of_nonneg_left k M
    linarith
  apply le_of_forall_pos_le_add
  intro ε he
  have p : 0 < ε / (ε + C + 1) := by positivity
  have q : ε / (ε + C + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine (key _ p q).trans ?_
  have : ε / (ε + C + 1) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma cont_frac {d : ℝ} (h : d < 1) : ContinuousAt (fun s : ℝ => d / (1 - (1 - s) * d)) 0 := by
  have : 0 < 1 - (1 - (0:ℝ)) * d := by linarith
  have c : Continuous fun s : ℝ => 1 - (1 - s) * d :=
    continuous_const.sub ((continuous_const.sub continuous_id').mul continuous_const)
  exact ContinuousAt.div continuousAt_const c.continuousAt this.ne'

/-- Being noisier than a noisy BSC keeps the posterior bias away from `±1` and bounds a
chi-square type moment. -/
lemma chi_le {A : DMC Bool Y} {B : DMC Bool Z} {p : ℝ} (hB : IsBSC B p) (hp : 0 < p)
    (h : IsLessNoisy B A) : (∀ y, Mu A y = 0 ∨ del A y ^ 2 < 1) ∧
      Phi A 0 ≤ (1 - 2*p)^2 / (1 - (1 - 2*p)^2) := by
  set c := (1 - 2*p)^2 with hc
  have c1 : 0 < 1 - c := by have := hB.2.1; simp only [hc]; nlinarith
  have c0 : 0 ≤ c := sq_nonneg _
  have U (s : ℝ) (s0 : 0 < s) (s1 : s ≤ 1) : Phi A s ≤ c / (1 - c) := by
    refine (phi_mono h s0 s1).trans ?_
    rw [phi_bsc hB, ← hc]
    exact div_le_div_of_nonneg_left c0 c1 (by nlinarith)
  have tn (y : Y) (s : ℝ) (s0 : 0 ≤ s) :
      0 ≤ Mu A y * (del A y ^ 2 / (1 - (1 - s) * del A y ^ 2)) :=
    mul_nonneg (Mu_nonneg A y) (div_nonneg (sq_nonneg _) (by
      nlinarith [del_sq A y, sq_nonneg (del A y)]))
  have small (y : Y) : Mu A y = 0 ∨ del A y ^ 2 < 1 := by
    by_contra hn
    rw [not_or, not_lt] at hn
    have e : del A y ^ 2 = 1 := le_antisymm (del_sq A y) hn.2
    have M : 0 < Mu A y := lt_of_le_of_ne (Mu_nonneg A y) (Ne.symm hn.1)
    let K := c / (1 - c)
    have K0 : 0 ≤ K := div_nonneg c0 c1.le
    let s := Mu A y / (Mu A y + K + 1)
    have s0 : 0 < s := by positivity
    have s1 : s ≤ 1 := by simp only [s]; rw [div_le_one (by positivity)]; linarith
    have a := (Finset.single_le_sum (f := fun y => Mu A y * (del A y ^ 2 / (1 - (1 - s) * del A y ^ 2)))
      (fun y _ => tn y s s0.le) (Finset.mem_univ y)).trans (U s s0 s1)
    rw [e, show 1 - (1 - s) * 1 = s by ring] at a
    have : Mu A y * (1 / s) = Mu A y + K + 1 := by simp only [s]; field_simp
    rw [this] at a
    change _ ≤ K at a
    linarith
  refine ⟨small, ?_⟩
  have cont : Tendsto (Phi A) (𝓝[>] 0) (𝓝 (Phi A 0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_finsetSum _ fun y _ => ?_
    rcases small y with e | e
    · simp only [e, zero_mul]; exact tendsto_const_nhds
    · refine Tendsto.const_mul _ ?_
      exact cont_frac e
  refine le_of_tendsto cont ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact U s hs.1 hs.2

/-- **Dual bound for interleavable chains.** If the middle receivers are an erasure channel and a
BSC and the last one is a BSC, then interleavability forces a lower bound on the second moment of
the posterior bias at the first receiver, for every admissible dual triple `(τ, l, k)`. -/
theorem interleavable_bound {W₁ : DMC Bool Y₁} {W₂ : DMC Bool Y₂} {W₃ : DMC Bool Y₃}
    {W₄ : DMC Bool Y₄} {m p₃ p₄ : ℝ} (e2 : IsErasure W₂ m) (b3 : IsBSC W₃ p₃) (h3 : 0 < p₃)
    (b4 : IsBSC W₄ p₄) (hI : IsInterleavable W₁ W₂ W₃ W₄) {τ l k : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (l0 : 0 ≤ l) (k0 : 0 ≤ k)
    (dual : ∀ d, 0 ≤ d → d < 1 → 0 ≤ hub τ d - l * d^2 + k * d^2 / (1 - d^2)) :
    m * (1 - τ)^2 + l * (1 - 2*p₄)^2 - k * ((1 - 2*p₃)^2 / (1 - (1 - 2*p₃)^2)) ≤ Phi W₁ 1 := by
  obtain ⟨_, _, _, V₁, V₂, V₃, d12, d23, o1, o2, _, _, o5, o6⟩ := hI
  have A := phi_mono o1 one_pos le_rfl
  have B := atom_ge e2 o2
  obtain ⟨C1, C2⟩ := chi_le b3 h3 o5
  have D := phi_mono o6 one_pos le_rfl
  rw [phi_bsc b4, sub_self, zero_mul, sub_zero, div_one] at D
  have E := (hub_degraded d23 t0).trans (hub_degraded d12 t0)
  have F : (1 - τ)^2 * (∑ y, Mu V₁ y * (if del V₁ y ^ 2 = 1 then 1 else 0)) + Hub V₁ τ ≤
      Phi V₁ 1 := by
    rw [Phi, Hub, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have M := Mu_nonneg V₁ y
    have : (1 - τ)^2 * (if del V₁ y ^ 2 = 1 then 1 else 0) + hub τ |del V₁ y| ≤ del V₁ y ^ 2 := by
      split_ifs with e
      · have a1 : |del V₁ y| = 1 := by
          have := sq_abs (del V₁ y)
          rw [e] at this
          nlinarith [abs_nonneg (del V₁ y)]
        rw [a1, e, hub, if_neg (not_lt.mpr t1)]
        nlinarith
      · rw [mul_zero, zero_add, ← sq_abs (del V₁ y)]
        exact hub_le_sq _ _
    have := mul_le_mul_of_nonneg_left this M
    simp only [sub_self, zero_mul, sub_zero, div_one]
    linarith
  have G : l * Phi V₃ 1 - k * Phi V₃ 0 ≤ Hub V₃ τ := by
    rw [Phi, Phi, Hub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases C1 y with e | e
    · simp [e]
    · have a1 : |del V₃ y| < 1 := by
        rw [← sq_abs] at e
        nlinarith [abs_nonneg (del V₃ y)]
      have := mul_le_mul_of_nonneg_left (dual _ (abs_nonneg _) a1) (Mu_nonneg V₃ y)
      rw [sq_abs, mul_zero, mul_div_assoc] at this
      simp only [sub_self, zero_mul, sub_zero, div_one, one_mul]
      linarith
  have B' := mul_le_mul_of_nonneg_left B (sq_nonneg (1 - τ))
  have C' := mul_le_mul_of_nonneg_left C2 k0
  have D' := mul_le_mul_of_nonneg_left D l0
  linarith

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
