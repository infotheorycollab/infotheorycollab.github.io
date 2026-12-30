import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.MapDecoder
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Theorem 2: Scaled-Additive Group Sources and Complete Binary Characterization

Formalizes:
- **Theorem 2(a)** (`thm2a_scaled_additive_deficit`, `thm2a_corner_lower_bound`):
  For every prime `p`, group `G = Fin m → ZMod p`, scaled-additive source
  `P(x, y) = u_x v_y t(y - x)` with `∏ u_x = ∏ v_y = 1`, and nontrivial additive
  subgroup `H ≤ G` of order `h ≥ 2`:
  `E_SW(P, log₂ q - r₁, log₂ q - r₂) ≥ min(E₁(P; H), E₂(P; H)) - s - (4 q h + h) L_P √s`
  for all `r₁, r₂ > 0` with `s = r₁ + r₂ < log₂ h`.
- **Theorem 2(b)** (`thm2b_binary_exact`):
  For every strictly positive binary source `P` on `X × Y` (`|X| = |Y| = 2`),
  `E_↗(P) = min(E₁*(P), E₂*(P))` unconditionally, with the closed-form formula
  `E₁*(P) = -(1/2) log₂(4 √(P_X(0) P_X(1)) K_X(0, 1))` (and symmetric for `E₂*(P)`).
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

section ScaledAdditive

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

/-- Elementary Abelian group `G = 𝔽_p^m`. -/
abbrev ElemAbelian (p m : ℕ) := Fin m → ZMod p

/-- Every additive subgroup of `𝔽_p^m` is closed under `ZMod p`-scalar multiplication. -/
lemma smul_mem_addSubgroup (H : AddSubgroup (ElemAbelian p m)) (c : ZMod p)
    {a : ElemAbelian p m} (ha : a ∈ H) : c • a ∈ H := by
  have heq : c • a = c.val • a := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [heq]
  exact H.nsmul_mem ha c.val

/-- Subgroup Bhattacharyya exponent `E₁(P; H)`. -/
noncomputable def E1Group (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (H : AddSubgroup (ElemAbelian p m)) [Fintype H] : ℝ :=
  -log2 (Fintype.card (ElemAbelian p m) : ℝ) -
    (1 / ((Fintype.card (ElemAbelian p m) : ℝ) * (Fintype.card H : ℝ))) *
      ∑ x : ElemAbelian p m, ∑ a : H, log2 (bhattKernelX P x (x + a.val))

/-- Symmetric subgroup Bhattacharyya exponent `E₂(P; H)`. -/
noncomputable def E2Group (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (H : AddSubgroup (ElemAbelian p m)) [Fintype H] : ℝ :=
  -log2 (Fintype.card (ElemAbelian p m) : ℝ) -
    (1 / ((Fintype.card (ElemAbelian p m) : ℝ) * (Fintype.card H : ℝ))) *
      ∑ y : ElemAbelian p m, ∑ b : H, log2 (bhattKernelY P y (y + b.val))

/-- Kernel Bhattacharyya factor `C(a) = q ∑_z √(t(z) t(z + a))`. -/
noncomputable def kernelC (t : ElemAbelian p m → ℝ) (a : ElemAbelian p m) : ℝ :=
  (Fintype.card (ElemAbelian p m) : ℝ) * ∑ z : ElemAbelian p m, Real.sqrt (t z * t (z + a))

/-- Simultaneous-shift exponent `J(H) = -h⁻¹ ∑_{a ∈ H} log₂ C(a)`. -/
noncomputable def groupJ (t : ElemAbelian p m → ℝ) (H : AddSubgroup (ElemAbelian p m))
    [Fintype H] : ℝ :=
  -(1 / (Fintype.card H : ℝ)) * ∑ a : H, log2 (kernelC t a.val)

/-- Lipschitz constant `L_P` in Theorem 2(a). -/
noncomputable def groupLP (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (u v t : ElemAbelian p m → ℝ) (H : AddSubgroup (ElemAbelian p m)) [Fintype H] : ℝ :=
  let m1 := Finset.univ.sup' Finset.univ_nonempty (fun x : ElemAbelian p m => |log2 (u x)|)
  let m2 := Finset.univ.sup' Finset.univ_nonempty (fun y : ElemAbelian p m => |log2 (v y)|)
  let m3 := Finset.univ.sup' (⟨⟨0, H.zero_mem⟩, Finset.mem_univ _⟩)
    (fun a : H => |log2 (kernelC t a.val)|)
  let m4 := Finset.univ.sup' Finset.univ_nonempty
    (fun xx : ElemAbelian p m × ElemAbelian p m => |log2 (bhattKernelX P xx.1 xx.2)|)
  let m5 := Finset.univ.sup' Finset.univ_nonempty
    (fun yy : ElemAbelian p m × ElemAbelian p m => |log2 (bhattKernelY P yy.1 yy.2)|)
  max m1 (max m2 (max m3 (max m4 m5)))

/-- Elementary Jensen inequality for `log2`: `∑_z w(z) log₂ v(z) ≤ log₂(∑_z w(z) v(z))`. -/
lemma sum_mul_log2_le_log2_sum {α : Type*} [Fintype α]
    (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (hv : ∀ a, 0 < v a) :
    ∑ a : α, w a * log2 (v a) ≤ log2 (∑ a : α, w a * v a) := by
  set S := ∑ a : α, w a * v a
  have hS_pos : 0 < S := by
    by_contra hle; push Not at hle
    have hnn : ∀ a : α, 0 ≤ w a * v a := fun a => mul_nonneg (hw a) (hv a).le
    have h0 : S = 0 := le_antisymm hle (Finset.sum_nonneg fun a _ => hnn a)
    have hall : ∀ a : α, w a * v a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn b).mp h0 a (Finset.mem_univ a)
    have hw0 : ∀ a : α, w a = 0 := fun a => (mul_eq_zero.mp (hall a)).resolve_right (hv a).ne'
    have : ∑ a : α, w a = 0 := Finset.sum_eq_zero fun a _ => hw0 a
    linarith
  have hlog_le : ∑ a : α, w a * Real.log (v a / S) ≤ 0 := by
    calc ∑ a : α, w a * Real.log (v a / S)
        ≤ ∑ a : α, w a * (v a / S - 1) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hv a) hS_pos)) (hw a)
      _ = (∑ a : α, w a * v a) / S - ∑ a : α, w a := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
      _ = 0 := by rw [hw1, div_self hS_pos.ne', sub_self]
  have hlog_split : ∑ a : α, w a * Real.log (v a / S) =
      (∑ a : α, w a * Real.log (v a)) - Real.log S := by
    have h1 : ∀ a : α, w a * Real.log (v a / S) = w a * Real.log (v a) - w a * Real.log S := fun a => by
      rw [Real.log_div (hv a).ne' hS_pos.ne', mul_sub]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold log2
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right hln2]
  linarith

/-- **Jensen dominance (Part of Theorem 2(a)):** `E₁(P; H) ≤ J(H)` and `E₂(P; H) ≤ J(H)`. -/
theorem E1Group_le_groupJ (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (u v t : ElemAbelian p m → ℝ)
    (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y) (ht : ∀ z, 0 < t z)
    (hsum_logu : ∑ x : ElemAbelian p m, log2 (u x) = 0)
    (hsum_logv : ∑ y : ElemAbelian p m, log2 (v y) = 0)
    (hform : ∀ x y : ElemAbelian p m, P.pmf (x, y) = u x * v y * t (y - x))
    (H : AddSubgroup (ElemAbelian p m)) [Fintype H] :
    E1Group P H ≤ groupJ t H ∧ E2Group P H ≤ groupJ t H := by
  let G := ElemAbelian p m
  set q := (Fintype.card G : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hh_pos : (0 : ℝ) < (Fintype.card H : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
  -- Helper: `kernelC t a > 0` and `kernelC t (-a) = kernelC t a`
  have hC_pos : ∀ a : G, 0 < kernelC t a := fun a =>
    mul_pos hq_pos (Finset.sum_pos (fun z _ => Real.sqrt_pos.mpr (mul_pos (ht z) (ht (z + a)))) Finset.univ_nonempty)
  have hC_neg : ∀ a : G, kernelC t (-a) = kernelC t a := fun a => by
    unfold kernelC; congr 1
    exact Fintype.sum_equiv (Equiv.addRight (-a))
      (fun z => Real.sqrt (t z * t (z + -a))) (fun w => Real.sqrt (t w * t (w + a)))
      (fun z => by simp [mul_comm, sub_eq_add_neg])
  -- Prove `q⁻¹ ∑_x log₂ K_X(x, x + a) ≥ log₂ C(a) - log₂ q`
  have hX_ineq : ∀ a : G, log2 (kernelC t a) - log2 q ≤
      (1 / q) * ∑ x : G, log2 (bhattKernelX P x (x + a)) := by
    intro a
    let w : G → ℝ := fun z => q * Real.sqrt (t z * t (z - a)) / kernelC t a
    have hw_nn : ∀ z, 0 ≤ w z := fun z => div_nonneg (mul_nonneg hq_pos.le (Real.sqrt_nonneg _)) (hC_pos a).le
    have hw_sum : ∑ z : G, w z = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, ← Finset.mul_sum]
      have heq : q * ∑ z : G, Real.sqrt (t z * t (z - a)) = kernelC t a := by
        rw [← hC_neg a]; unfold kernelC; simp only [sub_eq_add_neg]; rfl
      rw [heq, div_self (hC_pos a).ne']
    have hK_eq : ∀ x : G, bhattKernelX P x (x + a) =
        Real.sqrt (u x * u (x + a)) * (kernelC t a / q) * ∑ z : G, w z * v (x + z) := by
      intro x
      unfold bhattKernelX
      rw [Fintype.sum_equiv (Equiv.addLeft x).symm
        (fun y => Real.sqrt (P.pmf (x, y) * P.pmf (x + a, y)))
        (fun z => Real.sqrt (P.pmf (x, x + z) * P.pmf (x + a, x + z)))
        (fun y => by simp [Equiv.addLeft])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hform x (x + z), hform (x + a) (x + z)]
      have h1 : x + z - x = z := by abel
      have h2 : x + z - (x + a) = z - a := by abel
      rw [h1, h2]
      have hrearr : u x * v (x + z) * t z * (u (x + a) * v (x + z) * t (z - a)) =
          (u x * u (x + a)) * ((v (x + z)) ^ 2 * (t z * t (z - a))) := by ring
      rw [hrearr, Real.sqrt_mul (mul_nonneg (hu x).le (hu (x + a)).le),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hv (x + z)).le]
      dsimp only [w]
      field_simp [hq_pos.ne', (hC_pos a).ne']
    have hlogK : ∀ x : G,
        (1 / 2) * log2 (u x) + (1 / 2) * log2 (u (x + a)) + log2 (kernelC t a) - log2 q +
          ∑ z : G, w z * log2 (v (x + z)) ≤ log2 (bhattKernelX P x (x + a)) := by
      intro x
      rw [hK_eq x]
      have hsum_pos : 0 < ∑ z : G, w z * v (x + z) := by
        have := sum_mul_log2_le_log2_sum w (fun z => v (x + z)) hw_nn hw_sum (fun z => hv (x + z))
        by_contra hle; push Not at hle
        have h0 : ∑ z : G, w z * v (x + z) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun z _ => mul_nonneg (hw_nn z) (hv _).le)
        have hall : ∀ z, w z = 0 := fun z =>
          (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            mul_nonneg (hw_nn b) (hv _).le).mp h0 z (Finset.mem_univ z))).resolve_right (hv _).ne'
        have : ∑ z : G, w z = 0 := Finset.sum_eq_zero fun z _ => hall z
        linarith
      rw [log2_mul (mul_pos (Real.sqrt_pos.mpr (mul_pos (hu x) (hu (x + a)))) (div_pos (hC_pos a) hq_pos)) hsum_pos,
        log2_mul (Real.sqrt_pos.mpr (mul_pos (hu x) (hu (x + a)))) (div_pos (hC_pos a) hq_pos),
        log2_sqrt (mul_nonneg (hu x).le (hu (x + a)).le), log2_mul (hu x) (hu (x + a)),
        log2_div (hC_pos a) hq_pos]
      have hj := sum_mul_log2_le_log2_sum w (fun z => v (x + z)) hw_nn hw_sum (fun z => hv (x + z))
      linarith
    have havg := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hlogK x
    have hshift_u : ∑ x : G, log2 (u (x + a)) = 0 := by
      rw [Fintype.sum_equiv (Equiv.addRight a) (fun x => log2 (u (x + a))) (fun y => log2 (u y)) (fun _ => rfl)]
      exact hsum_logu
    have hshift_v : ∀ z : G, ∑ x : G, log2 (v (x + z)) = 0 := fun z => by
      rw [Fintype.sum_equiv (Equiv.addRight z) (fun x => log2 (v (x + z))) (fun y => log2 (v y)) (fun _ => rfl)]
      exact hsum_logv
    have hlhs : ∑ x : G, ((1 / 2) * log2 (u x) + (1 / 2) * log2 (u (x + a)) + log2 (kernelC t a) - log2 q +
        ∑ z : G, w z * log2 (v (x + z))) = q * (log2 (kernelC t a) - log2 q) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_logu, hshift_u]
      have hv0 : ∑ x : G, ∑ z : G, w z * log2 (v (x + z)) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun z _ => by rw [← Finset.mul_sum, hshift_v z, mul_zero]
      rw [hv0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hlhs] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / q)
    field_simp [hq_pos.ne'] at hmul ⊢
    linarith
  -- Symmetric inequality for `Y`: note `P(x, y) = u_x v_y t(y - x) = v_y u_x t(-(x - y))`
  have hY_ineq : ∀ b : G, log2 (kernelC t b) - log2 q ≤
      (1 / q) * ∑ y : G, log2 (bhattKernelY P y (y + b)) := by
    intro b
    let w : G → ℝ := fun z => q * Real.sqrt (t z * t (z + b)) / kernelC t b
    have hw_nn : ∀ z, 0 ≤ w z := fun z => div_nonneg (mul_nonneg hq_pos.le (Real.sqrt_nonneg _)) (hC_pos b).le
    have hw_sum : ∑ z : G, w z = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_self (hC_pos b).ne'
    have hK_eq : ∀ y : G, bhattKernelY P y (y + b) =
        Real.sqrt (v y * v (y + b)) * (kernelC t b / q) * ∑ z : G, w z * u (y - z) := by
      intro y
      unfold bhattKernelY bhattKernelX swapDist
      dsimp only
      let e : G ≃ G :=
        { toFun := fun x => y - x
          invFun := fun z => y - z
          left_inv := fun x => sub_sub_cancel y x
          right_inv := fun z => sub_sub_cancel y z }
      rw [Fintype.sum_equiv e
        (fun x => Real.sqrt (P.pmf (x, y) * P.pmf (x, y + b)))
        (fun z => Real.sqrt (P.pmf (y - z, y) * P.pmf (y - z, y + b)))
        (fun x => by simp [e])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hform (y - z) y, hform (y - z) (y + b)]
      have h1 : y - (y - z) = z := by abel
      have h2 : y + b - (y - z) = z + b := by abel
      rw [h1, h2]
      have hrearr : u (y - z) * v y * t z * (u (y - z) * v (y + b) * t (z + b)) =
          (v y * v (y + b)) * ((u (y - z)) ^ 2 * (t z * t (z + b))) := by ring
      rw [hrearr, Real.sqrt_mul (mul_nonneg (hv y).le (hv (y + b)).le),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hu (y - z)).le]
      dsimp only [w]
      field_simp [hq_pos.ne', (hC_pos b).ne']
    have hlogK : ∀ y : G,
        (1 / 2) * log2 (v y) + (1 / 2) * log2 (v (y + b)) + log2 (kernelC t b) - log2 q +
          ∑ z : G, w z * log2 (u (y - z)) ≤ log2 (bhattKernelY P y (y + b)) := by
      intro y
      rw [hK_eq y]
      have hsum_pos : 0 < ∑ z : G, w z * u (y - z) := by
        by_contra hle; push Not at hle
        have h0 : ∑ z : G, w z * u (y - z) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun z _ => mul_nonneg (hw_nn z) (hu _).le)
        have hall : ∀ z, w z = 0 := fun z =>
          (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
            mul_nonneg (hw_nn c) (hu _).le).mp h0 z (Finset.mem_univ z))).resolve_right (hu _).ne'
        have : ∑ z : G, w z = 0 := Finset.sum_eq_zero fun z _ => hall z
        linarith
      rw [log2_mul (mul_pos (Real.sqrt_pos.mpr (mul_pos (hv y) (hv (y + b)))) (div_pos (hC_pos b) hq_pos)) hsum_pos,
        log2_mul (Real.sqrt_pos.mpr (mul_pos (hv y) (hv (y + b)))) (div_pos (hC_pos b) hq_pos),
        log2_sqrt (mul_nonneg (hv y).le (hv (y + b)).le), log2_mul (hv y) (hv (y + b)),
        log2_div (hC_pos b) hq_pos]
      have hj := sum_mul_log2_le_log2_sum w (fun z => u (y - z)) hw_nn hw_sum (fun z => hu (y - z))
      linarith
    have havg := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hlogK y
    have hshift_v : ∑ y : G, log2 (v (y + b)) = 0 := by
      rw [Fintype.sum_equiv (Equiv.addRight b) (fun y => log2 (v (y + b))) (fun y => log2 (v y)) (fun _ => rfl)]
      exact hsum_logv
    have hshift_u : ∀ z : G, ∑ y : G, log2 (u (y - z)) = 0 := fun z => by
      rw [Fintype.sum_equiv (Equiv.subRight z) (fun y => log2 (u (y - z))) (fun y => log2 (u y)) (fun _ => rfl)]
      exact hsum_logu
    have hlhs : ∑ y : G, ((1 / 2) * log2 (v y) + (1 / 2) * log2 (v (y + b)) + log2 (kernelC t b) - log2 q +
        ∑ z : G, w z * log2 (u (y - z))) = q * (log2 (kernelC t b) - log2 q) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_logv, hshift_v]
      have hu0 : ∑ y : G, ∑ z : G, w z * log2 (u (y - z)) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun z _ => by rw [← Finset.mul_sum, hshift_u z, mul_zero]
      rw [hu0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hlhs] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / q)
    field_simp [hq_pos.ne'] at hmul ⊢
    linarith
  -- Average over `a ∈ H`
  constructor
  · unfold E1Group groupJ
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset H)) => hX_ineq a.val
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card H : ℝ))
    field_simp [hh_pos.ne', hq_pos.ne'] at hmul ⊢
    linarith
  · unfold E2Group groupJ
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset H)) => hY_ineq b.val
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card H : ℝ))
    field_simp [hh_pos.ne', hq_pos.ne'] at hmul ⊢
    linarith

/-! ### Random `𝔽_p`-linear map `Φ : 𝔽_p^K → H^n` -/

/-- Evaluate a generator matrix `M : Fin K → Fin n → H` at `u : Fin K → ZMod p`. -/
def evalMat {H : AddSubgroup (ElemAbelian p m)} {K n : ℕ}
    (M : Fin K → Fin n → H) (u : Fin K → ZMod p) (j : Fin n) : H :=
  ⟨∑ i : Fin K, u i • (M i j).val,
    H.sum_mem fun i _ => smul_mem_addSubgroup H (u i) (M i j).2⟩

lemma evalMat_add {H : AddSubgroup (ElemAbelian p m)} {K n : ℕ}
    (M : Fin K → Fin n → H) (u v : Fin K → ZMod p) :
    evalMat M (u + v) = evalMat M u + evalMat M v := by
  ext j i
  simp [evalMat, add_smul, Finset.sum_add_distrib]

lemma evalMat_zero {H : AddSubgroup (ElemAbelian p m)} {K n : ℕ}
    (M : Fin K → Fin n → H) : evalMat M 0 = 0 := by
  ext j i; simp [evalMat]

/-- Uniform fiber lemma: for any nonzero `u : Fin K → ZMod p` and any predicate `Bad` on `H^n`,
    the number of generator matrices `M` with `Bad (evalMat M u)` equals
    `|H|^(n * (K - 1)) * |{c : Fin n → H | Bad c}|`. -/
lemma card_evalMat_eq {H : AddSubgroup (ElemAbelian p m)} [Fintype H] [DecidableEq H]
    {K n : ℕ} (u : Fin K → ZMod p) (hu : u ≠ 0) (Bad : (Fin n → H) → Prop) [DecidablePred Bad] :
    (Finset.univ.filter (fun M : Fin K → Fin n → H => Bad (evalMat M u))).card * (Fintype.card H) ^ n =
      Fintype.card (Fin K → Fin n → H) * (Finset.univ.filter Bad).card := by
  -- Find `i₀` with `u i₀ ≠ 0`; since `p` is prime, `u i₀` has an inverse `inv_u` in `ZMod p`.
  have hex : ∃ i₀ : Fin K, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hK : 0 < K := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i₀))
  let inv_u : ZMod p := (u i₀)⁻¹
  have hinv : inv_u * u i₀ = 1 := ZMod.inv_mul_of_unit (u i₀) (isUnit_iff_ne_zero.mpr hi₀)
  -- Bijection `(M : Fin K → Fin n → H) ≃ (Fin n → H) × ({i : Fin K // i ≠ i₀} → Fin n → H)`
  -- sending `M ↦ (evalMat M u, fun i => M i.val)`!
  let Φ : (Fin K → Fin n → H) → (Fin n → H) × ({i : Fin K // i ≠ i₀} → Fin n → H) :=
    fun M => (evalMat M u, fun i => M i.val)
  let Ψ : (Fin n → H) × ({i : Fin K // i ≠ i₀} → Fin n → H) → (Fin K → Fin n → H) :=
    fun ⟨c, rest⟩ i j =>
      if h : i = i₀ then
        ⟨inv_u • ((c j).val - ∑ k : {k : Fin K // k ≠ i₀}, u k.val • (rest k j).val),
          smul_mem_addSubgroup H inv_u (H.sub_mem (c j).2
            (H.sum_mem fun k _ => smul_mem_addSubgroup H (u k.val) (rest k j).2))⟩
      else rest ⟨i, h⟩ j
  have hsum_split : ∀ (f : Fin K → ElemAbelian p m),
      ∑ k : Fin K, f k = f i₀ + ∑ k : {k : Fin K // k ≠ i₀}, f k.val := fun f => by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
    congr 1
    let eSub : {k : Fin K // k ≠ i₀} ≃ {k : Fin K // k ∈ Finset.univ.erase i₀} :=
      { toFun := fun ⟨k, hk⟩ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
        invFun := fun ⟨k, hk⟩ => ⟨k, (Finset.mem_erase.mp hk).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.erase i₀) f]
    exact (Fintype.sum_equiv eSub (fun k => f k.val) (fun k => f k.val) (fun _ => rfl)).symm
  have hleft : Function.LeftInverse Ψ Φ := by
    intro M
    funext i j
    dsimp only [Φ, Ψ]
    split_ifs with h
    · subst h
      apply Subtype.ext
      dsimp only [evalMat]
      rw [hsum_split (fun k => u k • (M k j).val)]
      have hsub : (u i • (M i j).val + ∑ k : {k : Fin K // k ≠ i}, u k.val • (M k.val j).val) -
          ∑ k : {k : Fin K // k ≠ i}, u k.val • (M k.val j).val = u i • (M i j).val :=
        add_sub_cancel_right _ _
      rw [hsub, ← mul_smul, hinv, one_smul]
    · rfl
  have hright : Function.RightInverse Ψ Φ := by
    rintro ⟨c, rest⟩
    apply Prod.ext
    · funext j
      apply Subtype.ext
      dsimp only [Φ, evalMat]
      rw [hsum_split]
      have h1 : ∀ k : {k : Fin K // k ≠ i₀},
          u k.val • (Ψ (c, rest) k.val j).val = u k.val • (rest k j).val := fun k => by
        dsimp only [Ψ]; rw [dif_neg k.2]
      have h0 : (Ψ (c, rest) i₀ j).val =
          inv_u • ((c j).val - ∑ k' : {k' : Fin K // k' ≠ i₀}, u k'.val • (rest k' j).val) := by
        dsimp only [Ψ]; rw [dif_pos rfl]
      simp_rw [h1, h0]
      have hmul : u i₀ • inv_u • ((c j).val - ∑ k : {k : Fin K // k ≠ i₀}, u k.val • (rest k j).val) =
          (c j).val - ∑ k : {k : Fin K // k ≠ i₀}, u k.val • (rest k j).val := by
        rw [← mul_smul, mul_comm (u i₀) inv_u, hinv, one_smul]
      rw [hmul, sub_add_cancel]
    · funext ⟨k, hk⟩ j
      dsimp only [Φ, Ψ]
      rw [dif_neg hk]
  let eMat : (Fin K → Fin n → H) ≃ (Fin n → H) × ({i : Fin K // i ≠ i₀} → Fin n → H) :=
    ⟨Φ, Ψ, hleft, hright⟩
  have hcard_prod : Fintype.card (Fin K → Fin n → H) =
      (Fintype.card H) ^ n * Fintype.card ({i : Fin K // i ≠ i₀} → Fin n → H) := by
    rw [Fintype.card_congr eMat, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcard_filt : (Finset.univ.filter (fun M : Fin K → Fin n → H => Bad (evalMat M u))).card =
      (Finset.univ.filter Bad).card * Fintype.card ({i : Fin K // i ≠ i₀} → Fin n → H) := by
    have hbij : (Finset.univ.filter (fun M : Fin K → Fin n → H => Bad (evalMat M u))).card =
        ((Finset.univ.filter Bad) ×ˢ (Finset.univ : Finset ({i : Fin K // i ≠ i₀} → Fin n → H))).card := by
      refine Finset.card_bij (fun M _ => eMat M)
        (fun M hM => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hM).2⟩, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => eMat.injective h)
        (fun p hp => ⟨eMat.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have h2 : evalMat (eMat.symm p) u = p.1 := congrArg Prod.fst (eMat.apply_symm_apply p)
          rwa [h2]⟩, eMat.apply_symm_apply p⟩)
    rw [hbij, Finset.card_product, Finset.card_univ]
  rw [hcard_filt, hcard_prod]
  ring

/-- Existence of an injective `𝔽_p`-linear map `Φ : 𝔽_p^K → H^n` whose every nonzero image
    has empirical frequencies within `δ` of `1 / |H|`. -/
lemma exists_good_linear_map (H : AddSubgroup (ElemAbelian p m)) [Fintype H] [DecidableEq H]
    (hH : 2 ≤ Fintype.card H) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < log2 (Fintype.card H : ℝ))
    (k₁ k₂ : ℕ → ℕ)
    (hk_bound : ∃ C : ℝ, ∀ n : ℕ, ((p : ℝ) ^ (k₁ n + k₂ n)) ≤ C * (2 : ℝ) ^ ((n : ℝ) * s)) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      ∃ M : Fin (k₁ n + k₂ n) → Fin n → H,
        Function.Injective (evalMat M) ∧
        ∀ u : Fin (k₁ n + k₂ n) → ZMod p, u ≠ 0 → ∀ α : H,
          |((typeCount (evalMat M u) α : ℝ) / (n : ℝ)) - 1 / (Fintype.card H : ℝ)| ≤ Real.sqrt s := by
  haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  set h := (Fintype.card H : ℝ)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (by omega)
  rcases hk_bound with ⟨C, hC⟩
  have hC_nn : 0 ≤ C := by
    have h0 := hC 0
    have hp0 : (0 : ℝ) < (p : ℝ) ^ (k₁ 0 + k₂ 0) := pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos) _
    simp at h0; linarith
  -- Two exponentially decaying error terms:
  -- (1) `C * 2^{n(s - log₂ h)} → 0`
  -- (2) `2 * h * C * 2^{n(s - (2/ln 2) s)} → 0` (since `ln 2 < 1 < 2`, `s < (2/ln 2) s`)
  have hln2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_log two_pos h2e).trans_eq (Real.log_exp 1)
  have hexp1 : 0 < log2 h - s := by linarith
  have hexp2 : 0 < (2 / Real.log 2 - 1) * s := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 1 < 2 / Real.log 2 := by rw [one_lt_div hln2_pos]; linarith
    nlinarith
  have ht1 : Filter.Tendsto (fun n : ℕ => C * (2 : ℝ) ^ (-(n : ℝ) * (log2 h - s))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-(log2 h - s)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(log2 h - s) < 0)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb
    simpa [mul_zero] using (hpow.congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul C
  have ht2 : Filter.Tendsto (fun n : ℕ => 2 * h * C * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2 - 1) * s)))
      Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-((2 / Real.log 2 - 1) * s)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -((2 / Real.log 2 - 1) * s) < 0)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb
    simpa [mul_zero] using (hpow.congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul (2 * h * C)
  have hev1 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht1 (1 / 3) (by norm_num))).mono fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev2 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht2 (1 / 3) (by norm_num))).mono fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  rcases Filter.eventually_atTop.mp (hev1.and (hev2.and (Filter.eventually_ge_atTop 1))) with ⟨N, hN⟩
  refine ⟨N, fun n hnN => ?_⟩
  rcases hN n hnN with ⟨h1_lt, h2_lt, hn1⟩
  have hn_pos : 0 < n := by omega
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  refine ⟨hn_pos, ?_⟩
  set K := k₁ n + k₂ n
  set δ := Real.sqrt s
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hs0
  -- Bad matrices: either `evalMat M u = 0` for some `u ≠ 0` or `|count(evalMat M u, α)/n - 1/h| > δ`
  let U0 : Finset (Fin K → ZMod p) := Finset.univ.filter (· ≠ 0)
  let badZero : (Fin K → ZMod p) → Finset (Fin K → Fin n → H) := fun u =>
    Finset.univ.filter (fun M => evalMat M u = 0)
  let badFreq : (Fin K → ZMod p) → H → Finset (Fin K → Fin n → H) := fun u α =>
    Finset.univ.filter (fun M => δ < |((typeCount (evalMat M u) α : ℝ) / (n : ℝ)) - 1 / h|)
  let totalBad : Finset (Fin K → Fin n → H) :=
    (U0.biUnion badZero) ∪ (U0.biUnion fun u => Finset.univ.biUnion fun α => badFreq u α)
  set totCard := (Fintype.card (Fin K → Fin n → H) : ℝ)
  have htot_pos : 0 < totCard := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound `|(badZero u)| / totCard = h^{-n}`
  have hbz_le : ∀ u ∈ U0, ((badZero u).card : ℝ) ≤ totCard * (h ^ n)⁻¹ := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hcard := card_evalMat_eq (H := H) u hu0 (fun c : Fin n → H => c = 0)
    have hfilt1 : (Finset.univ.filter (fun c : Fin n → H => c = 0)).card = 1 := by
      rw [Finset.filter_eq']; simp
    rw [hfilt1, mul_one] at hcard
    have hreal : ((badZero u).card : ℝ) * h ^ n = totCard := by
      simpa [badZero, h, totCard] using congrArg (Nat.cast (R := ℝ)) hcard
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hh_pos n)]
    linarith
  -- Bound `|(badFreq u α)| / totCard ≤ 2 * exp(-2 n s)` via `hoeffding_bernoulli_prod`
  have hbf_le : ∀ u ∈ U0, ∀ α : H, ((badFreq u α).card : ℝ) ≤ totCard * (2 * Real.exp (-2 * (n : ℝ) * s)) := by
    intro u hu α
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    let BadC : (Fin n → H) → Prop := fun c => δ < |((typeCount c α : ℝ) / (n : ℝ)) - 1 / h|
    have hcard := card_evalMat_eq (H := H) u hu0 BadC
    have hreal : ((badFreq u α).card : ℝ) * h ^ n = totCard * ((Finset.univ.filter BadC).card : ℝ) := by
      simpa [badFreq, BadC, h, totCard] using congrArg (Nat.cast (R := ℝ)) hcard
    -- Apply `hoeffding_bernoulli_prod` with uniform `p_j = ProbDist.uniform` on `H` and `I j a = decide (a = α)`
    have hhoeff := hoeffding_bernoulli_prod hn_pos (fun _ : Fin n => (ProbDist.uniform : ProbDist H))
      (fun _ a => decide (a = α)) hδ_pos
    dsimp only at hhoeff
    have hq_eq : ∀ _j : Fin n, (∑ a : H, (ProbDist.uniform : ProbDist H).pmf a *
        (if decide (a = α) = true then (1 : ℝ) else 0)) = 1 / h := fun _ => by
      simp [ProbDist.uniform, h]
    have hμ_eq : ∀ c : Fin n → H, (∏ _j : Fin n, (ProbDist.uniform : ProbDist H).pmf (c _j)) = (h ^ n)⁻¹ := fun _ => by
      simp [ProbDist.uniform, h, inv_pow]
    have hS_eq : ∀ c : Fin n → H,
        (∑ j : Fin n, ((if decide (c j = α) = true then (1 : ℝ) else 0) - 1 / h)) =
        (n : ℝ) * (((typeCount c α : ℝ) / (n : ℝ)) - 1 / h) := fun c => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcnt : ∑ j : Fin n, (if decide (c j = α) = true then (1 : ℝ) else 0) = (typeCount c α : ℝ) := by
        unfold typeCount
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ => by by_cases h' : c j = α <;> simp [h']
      rw [hcnt]; field_simp [hn_pos_real.ne']
    have hfilt_eq : Finset.univ.filter (fun c : Fin n → H =>
        (n : ℝ) * δ < |∑ j : Fin n, ((if decide (c j = α) = true then (1 : ℝ) else 0) -
          ∑ a : H, (ProbDist.uniform : ProbDist H).pmf a * (if decide (a = α) = true then 1 else 0))|) =
        Finset.univ.filter BadC := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadC]
      have hEq : (∑ j : Fin n, ((if decide (c j = α) = true then (1 : ℝ) else 0) -
          ∑ a : H, (ProbDist.uniform : ProbDist H).pmf a * (if decide (a = α) = true then 1 else 0))) =
          (n : ℝ) * (((typeCount c α : ℝ) / (n : ℝ)) - 1 / h) := by
        calc _ = ∑ j : Fin n, ((if decide (c j = α) = true then (1 : ℝ) else 0) - 1 / h) :=
              Finset.sum_congr rfl fun j _ => by rw [hq_eq j]
          _ = _ := hS_eq c
      rw [hEq, abs_mul, abs_of_pos hn_pos_real]
      exact mul_lt_mul_iff_right₀ hn_pos_real
    rw [hfilt_eq] at hhoeff
    have hsum_eq : ∑ c ∈ Finset.univ.filter BadC, ∏ j : Fin n, (ProbDist.uniform : ProbDist H).pmf (c j) =
        ((Finset.univ.filter BadC).card : ℝ) / h ^ n := by
      simp_rw [hμ_eq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum_eq, Real.sq_sqrt hs0.le] at hhoeff
    have hdiv_le : ((badFreq u α).card : ℝ) / totCard = ((Finset.univ.filter BadC).card : ℝ) / h ^ n := by
      rw [div_eq_div_iff htot_pos.ne' (pow_pos hh_pos n).ne']; linarith
    rw [← div_le_iff₀' htot_pos, hdiv_le]
    exact hhoeff
  -- Total bad count `< totCard`
  have hU0_card : (U0.card : ℝ) ≤ (p : ℝ) ^ K := by
    have h1 : U0.card ≤ Fintype.card (Fin K → ZMod p) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin K → ZMod p) = p ^ K := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have : U0.card ≤ p ^ K := h2 ▸ h1
    exact_mod_cast this
  have hbad_lt : (totalBad.card : ℝ) < totCard := by
    have hcard_nat : totalBad.card ≤
        (∑ u ∈ U0, (badZero u).card) + ∑ u ∈ U0, ∑ α : H, (badFreq u α).card := by
      calc totalBad.card
          ≤ (U0.biUnion badZero).card + (U0.biUnion fun u => Finset.univ.biUnion fun α => badFreq u α).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ u ∈ U0, (badZero u).card) +
              ∑ u ∈ U0, (Finset.univ.biUnion fun α => badFreq u α).card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ u ∈ U0, (badZero u).card) + ∑ u ∈ U0, ∑ α : H, (badFreq u α).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun u _ => Finset.card_biUnion_le) _
    have hcast : (totalBad.card : ℝ) ≤
        (∑ u ∈ U0, ((badZero u).card : ℝ)) + ∑ u ∈ U0, ∑ α : H, ((badFreq u α).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum1 : ∑ u ∈ U0, ((badZero u).card : ℝ) ≤ totCard * (C * (2 : ℝ) ^ (-(n : ℝ) * (log2 h - s))) := by
      calc ∑ u ∈ U0, ((badZero u).card : ℝ)
          ≤ ∑ _u ∈ U0, totCard * (h ^ n)⁻¹ := Finset.sum_le_sum hbz_le
        _ = (U0.card : ℝ) * (totCard * (h ^ n)⁻¹) := by simp
        _ ≤ (p : ℝ) ^ K * (totCard * (h ^ n)⁻¹) := mul_le_mul_of_nonneg_right hU0_card (by positivity)
        _ ≤ (C * (2 : ℝ) ^ ((n : ℝ) * s)) * (totCard * (h ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = totCard * (C * (2 : ℝ) ^ (-(n : ℝ) * (log2 h - s))) := by
            have hh_pow : (h ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℝ) * log2 h) := by
              conv_lhs => rw [← Real.rpow_natCast h n, ← Real.rpow_neg hh_pos.le, ← two_rpow_log2 hh_pos,
                ← Real.rpow_mul two_pos.le]
              congr 1; ring
            rw [hh_pow]
            calc (C * (2 : ℝ) ^ ((n : ℝ) * s)) * (totCard * (2 : ℝ) ^ (-(n : ℝ) * log2 h))
                = totCard * (C * ((2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ (-(n : ℝ) * log2 h))) := by ring
              _ = totCard * (C * (2 : ℝ) ^ (-(n : ℝ) * (log2 h - s))) := by
                  rw [← Real.rpow_add two_pos]; congr 2; ring
    have hsum2 : ∑ u ∈ U0, ∑ α : H, ((badFreq u α).card : ℝ) ≤
        totCard * (2 * h * C * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2 - 1) * s))) := by
      calc ∑ u ∈ U0, ∑ α : H, ((badFreq u α).card : ℝ)
          ≤ ∑ _u ∈ U0, ∑ _α : H, totCard * (2 * Real.exp (-2 * (n : ℝ) * s)) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun α _ => hbf_le u hu α
        _ = (U0.card : ℝ) * (h * (totCard * (2 * Real.exp (-2 * (n : ℝ) * s)))) := by
            simp [Finset.sum_const, nsmul_eq_mul, h]
        _ ≤ (p : ℝ) ^ K * (h * (totCard * (2 * Real.exp (-2 * (n : ℝ) * s)))) :=
            mul_le_mul_of_nonneg_right hU0_card (by positivity)
        _ ≤ (C * (2 : ℝ) ^ ((n : ℝ) * s)) * (h * (totCard * (2 * Real.exp (-2 * (n : ℝ) * s)))) :=
            mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = totCard * (2 * h * C * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2 - 1) * s))) := by
            have hexp_eq : Real.exp (-2 * (n : ℝ) * s) = (2 : ℝ) ^ (-2 * (n : ℝ) * s / Real.log 2) := by
              rw [Real.rpow_def_of_pos two_pos]
              congr 1; field_simp [(Real.log_pos one_lt_two).ne']
            rw [hexp_eq]
            have hmul : (2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ (-2 * (n : ℝ) * s / Real.log 2) =
                (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2 - 1) * s)) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            calc (C * (2 : ℝ) ^ ((n : ℝ) * s)) * (h * (totCard * (2 * (2 : ℝ) ^ (-2 * (n : ℝ) * s / Real.log 2))))
                = totCard * (2 * h * C * ((2 : ℝ) ^ ((n : ℝ) * s) * (2 : ℝ) ^ (-2 * (n : ℝ) * s / Real.log 2))) := by ring
              _ = _ := by rw [hmul]
    nlinarith
  -- Pick `M ∉ totalBad`
  have hexM : ∃ M : Fin K → Fin n → H, M ∉ totalBad := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ ⊆ totalBad := fun M _ => hall M
    have hle : Fintype.card (Fin K → Fin n → H) ≤ totalBad.card := by
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    have : totCard ≤ (totalBad.card : ℝ) := Nat.cast_le.mpr hle
    linarith
  obtain ⟨M, hM⟩ := hexM
  refine ⟨M, ?_, ?_⟩
  · -- Injectivity of `evalMat M`: `evalMat M u = evalMat M v → evalMat M (u - v) = 0 → u = v`
    intro u v heq
    by_contra hne
    have hsub0 : u - v ≠ 0 := sub_ne_zero.mpr hne
    have heval0 : evalMat M (u - v) = 0 := by
      have h1 : evalMat M ((u - v) + v) = evalMat M (u - v) + evalMat M v := evalMat_add M (u - v) v
      rw [sub_add_cancel, heq] at h1
      exact add_right_cancel (h1.symm.trans (zero_add _).symm)
    exact hM (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨u - v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub0⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, heval0⟩⟩))
  · intro u hu α
    by_contra hgt; push Not at hgt
    exact hM (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
       Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩⟩))

/-! ### Bad-word singleton isolation and coset encoder -/

/-- Joint empirical count of `(g, α)` in `(x, a) : (Fin n → G) × (Fin n → H)`. -/
noncomputable def jointCount {G H : Type*} {n : ℕ} (x : Fin n → G) (a : Fin n → H) (g : G) (α : H) : ℕ :=
  (Finset.univ.filter fun j : Fin n => x j = g ∧ a j = α).card

/-- A word `x : Fin n → G` is `δ`-good with respect to a set of nonzero shifts `D ⊆ H^n` if
    every joint frequency `jointCount x a g α / n` lies within `2δ` of `1 / (|G| · |H|)`. -/
def isGoodWord {H : AddSubgroup (ElemAbelian p m)} [Fintype H] {n : ℕ}
    (D : Finset (Fin n → H)) (δ : ℝ) (x : Fin n → ElemAbelian p m) : Prop :=
  ∀ a ∈ D, ∀ g : ElemAbelian p m, ∀ α : H,
    |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / ((Fintype.card (ElemAbelian p m) : ℝ) * (Fintype.card H : ℝ))| ≤ 2 * δ

/-- Upper bound on the number of bad words via Hoeffding's inequality. -/
lemma card_bad_words_le {H : AddSubgroup (ElemAbelian p m)} [Fintype H] [DecidableEq H]
    {n : ℕ} (hn : 0 < n) (D : Finset (Fin n → H)) {δ : ℝ} (hδ : 0 < δ)
    (hD_freq : ∀ a ∈ D, ∀ α : H, |((typeCount a α : ℝ) / (n : ℝ)) - 1 / (Fintype.card H : ℝ)| ≤ δ) :
    ((Finset.univ.filter (fun x : Fin n → ElemAbelian p m => ¬ isGoodWord D δ x)).card : ℝ) ≤
      (D.card : ℝ) * (Fintype.card (ElemAbelian p m) : ℝ) * (Fintype.card H : ℝ) *
        (Fintype.card (ElemAbelian p m) : ℝ) ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
  let G := ElemAbelian p m
  haveI : Nonempty G := ⟨0⟩
  set q := (Fintype.card G : ℝ)
  set h := (Fintype.card H : ℝ)
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.cast_le.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := G)))
  have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < h := by
    haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let badAt : (Fin n → H) → G → H → Finset (Fin n → G) := fun a g α =>
    Finset.univ.filter fun x : Fin n → G =>
      2 * δ < |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / (q * h)|
  have hsub : Finset.univ.filter (fun x : Fin n → G => ¬ isGoodWord D δ x) ⊆
      D.biUnion fun a => Finset.univ.biUnion fun g => Finset.univ.biUnion fun α => badAt a g α := by
    intro x hx
    have hnot : ¬ isGoodWord D δ x := (Finset.mem_filter.mp hx).2
    unfold isGoodWord at hnot
    push Not at hnot
    rcases hnot with ⟨a, ha, g, α, hgt⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩⟩⟩
  have hbad_single : ∀ a ∈ D, ∀ g : G, ∀ α : H,
      ((badAt a g α).card : ℝ) ≤ q ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
    intro a ha g α
    let I : Fin n → G → Bool := fun j xj => decide (xj = g ∧ a j = α)
    have hhoeff := hoeffding_bernoulli_prod hn (fun _ : Fin n => (ProbDist.uniform : ProbDist G)) I hδ
    have hq_j : ∀ j : Fin n,
        (∑ xj : G, (ProbDist.uniform : ProbDist G).pmf xj * (if I j xj = true then (1 : ℝ) else 0)) =
        if a j = α then 1 / q else 0 := fun j => by
      by_cases haj : a j = α
      · simp [I, haj, ProbDist.uniform, q]
      · simp [I, haj]
    have hsum_q : ∑ j : Fin n, (∑ xj : G, (ProbDist.uniform : ProbDist G).pmf xj *
        (if I j xj = true then (1 : ℝ) else 0)) = (typeCount a α : ℝ) / q := by
      simp_rw [hq_j]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
      congr 1
      exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
    have hsum_I : ∀ x : Fin n → G,
        (∑ j : Fin n, (if I j (x j) = true then (1 : ℝ) else 0)) = (jointCount x a g α : ℝ) := fun x => by
      unfold jointCount
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ => by
        by_cases h' : x j = g ∧ a j = α <;> simp [I, h']
    have hsub_hoeff : badAt a g α ⊆ Finset.univ.filter (fun x : Fin n → G =>
        (n : ℝ) * δ < |∑ j : Fin n, ((if I j (x j) = true then (1 : ℝ) else 0) -
          ∑ xj : G, (ProbDist.uniform : ProbDist G).pmf xj * (if I j xj = true then 1 else 0))|) := by
      intro x hx
      have hgt : 2 * δ < |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / (q * h)| := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.sum_sub_distrib, hsum_I x, hsum_q]
      have hfreq := hD_freq a ha α
      have hdiff_q : |(typeCount a α : ℝ) / q / (n : ℝ) - 1 / (q * h)| ≤ δ := by
        have h1 : (typeCount a α : ℝ) / q / (n : ℝ) - 1 / (q * h) =
            ((typeCount a α : ℝ) / (n : ℝ) - 1 / h) / q := by
          field_simp [hq_pos.ne', hn_pos.ne', hh_pos.ne']
        rw [h1, abs_div, abs_of_pos hq_pos]
        calc |(typeCount a α : ℝ) / (n : ℝ) - 1 / h| / q ≤ δ / q := div_le_div_of_nonneg_right hfreq hq_pos.le
          _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ.le zero_lt_one hq_ge1
          _ = δ := div_one δ
      have htri : |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / (q * h)| ≤
          |((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ)| +
          |(typeCount a α : ℝ) / q / (n : ℝ) - 1 / (q * h)| := abs_sub_le _ _ _
      have hgt2 : δ < |((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ)| := by linarith
      have hmul := mul_lt_mul_of_pos_left hgt2 hn_pos
      have heq : (n : ℝ) * |((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ)| =
          |(jointCount x a g α : ℝ) - (typeCount a α : ℝ) / q| := by
        calc (n : ℝ) * |((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ)|
            = |(n : ℝ)| * |((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ)| := by
                rw [abs_of_pos hn_pos]
          _ = |(n : ℝ) * (((jointCount x a g α : ℝ) / (n : ℝ)) - (typeCount a α : ℝ) / q / (n : ℝ))| :=
                (abs_mul _ _).symm
          _ = |(jointCount x a g α : ℝ) - (typeCount a α : ℝ) / q| := by
                congr 1; rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne']
      linarith
    have hprob_le : ((badAt a g α).card : ℝ) / q ^ n ≤ 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
      calc ((badAt a g α).card : ℝ) / q ^ n
          = ∑ _x ∈ badAt a g α, (q ^ n)⁻¹ := by simp [div_eq_mul_inv]
        _ = ∑ x ∈ badAt a g α, ∏ j : Fin n, (ProbDist.uniform : ProbDist G).pmf (x j) := by
            refine Finset.sum_congr rfl fun x _ => by simp [ProbDist.uniform, q, inv_pow]
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → G =>
              (n : ℝ) * δ < |∑ j : Fin n, ((if I j (x j) = true then (1 : ℝ) else 0) -
                ∑ xj : G, (ProbDist.uniform : ProbDist G).pmf xj * (if I j xj = true then 1 else 0))|),
              ∏ j : Fin n, (ProbDist.uniform : ProbDist G).pmf (x j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hoeff fun x _ _ =>
              Finset.prod_nonneg fun j _ => ProbDist.uniform.nonneg (x j)
        _ ≤ 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := hhoeff
    rwa [div_le_iff₀ (pow_pos hq_pos n), mul_comm] at hprob_le
  have hcard_nat : (Finset.univ.filter (fun x : Fin n → G => ¬ isGoodWord D δ x)).card ≤
      ∑ a ∈ D, ∑ g : G, ∑ α : H, (badAt a g α).card := by
    calc (Finset.univ.filter (fun x : Fin n → G => ¬ isGoodWord D δ x)).card
        ≤ (D.biUnion fun a => Finset.univ.biUnion fun g => Finset.univ.biUnion fun α => badAt a g α).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ D, (Finset.univ.biUnion fun g => Finset.univ.biUnion fun α => badAt a g α).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ D, ∑ g : G, (Finset.univ.biUnion fun α => badAt a g α).card :=
          Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      _ ≤ ∑ a ∈ D, ∑ g : G, ∑ α : H, (badAt a g α).card :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun g _ => Finset.card_biUnion_le
  have hcast : ((Finset.univ.filter (fun x : Fin n → G => ¬ isGoodWord D δ x)).card : ℝ) ≤
      ∑ a ∈ D, ∑ g : G, ∑ α : H, ((badAt a g α).card : ℝ) := by exact_mod_cast hcard_nat
  calc ((Finset.univ.filter (fun x : Fin n → G => ¬ isGoodWord D δ x)).card : ℝ)
      ≤ ∑ a ∈ D, ∑ g : G, ∑ α : H, ((badAt a g α).card : ℝ) := hcast
    _ ≤ ∑ _a ∈ D, ∑ _g : G, ∑ _α : H, q ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun α _ =>
          hbad_single a ha g α
    _ = (D.card : ℝ) * q * h * q ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, q, h]; ring

/-- Coset encoder with singleton isolation of bad words. -/
lemma exists_coset_encoder {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (Dsub : AddSubgroup A) [Fintype Dsub] [DecidablePred (· ∈ Dsub)]
    (GoodSet : Finset A) {M : ℕ}
    (hM : (Finset.univ \ GoodSet).card + Fintype.card A / Fintype.card Dsub ≤ M) :
    ∃ f : A → Fin M, ∀ x x' : A, f x = f x' → x ≠ x' →
      x ∈ GoodSet ∧ x' ∈ GoodSet ∧ x' - x ∈ Dsub := by
  let BadSet := Finset.univ \ GoodSet
  have hcard_quot : Fintype.card (A ⧸ Dsub) = Fintype.card A / Fintype.card Dsub := by
    have hmul : Fintype.card (A ⧸ Dsub) * Fintype.card Dsub = Fintype.card A := by
      have h1 := AddSubgroup.card_mul_index Dsub
      have h2 : Dsub.index = Fintype.card (A ⧸ Dsub) := by
        rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2] at h1
      linarith
    have hD_pos : 0 < Fintype.card Dsub := Fintype.card_pos_iff.mpr ⟨⟨0, Dsub.zero_mem⟩⟩
    exact Nat.eq_div_of_mul_eq_left hD_pos.ne' hmul
  let eBad : {x : A // x ∈ BadSet} ≃ Fin BadSet.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe BadSet)
  let eQuot : (A ⧸ Dsub) ≃ Fin (Fintype.card (A ⧸ Dsub)) := Fintype.equivFin _
  let f : A → Fin M := fun x =>
    if hx : x ∈ GoodSet then
      ⟨BadSet.card + (eQuot (QuotientAddGroup.mk x)).val, by
        have hlt : (eQuot (QuotientAddGroup.mk x)).val < Fintype.card A / Fintype.card Dsub :=
          hcard_quot ▸ (eQuot (QuotientAddGroup.mk x)).isLt
        dsimp only [BadSet]; omega⟩
    else
      ⟨(eBad ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val, by
        have hlt := (eBad ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).isLt
        dsimp only [BadSet] at hlt ⊢; omega⟩
  refine ⟨f, fun x x' hfx hne => ?_⟩
  by_cases hx : x ∈ GoodSet <;> by_cases hx' : x' ∈ GoodSet
  · refine ⟨hx, hx', ?_⟩
    simp only [f, dif_pos hx, dif_pos hx', Fin.mk.injEq, add_right_inj] at hfx
    have hq : eQuot (QuotientAddGroup.mk x) = eQuot (QuotientAddGroup.mk x') := Fin.ext hfx
    have hq' : (QuotientAddGroup.mk x : A ⧸ Dsub) = QuotientAddGroup.mk x' := eQuot.injective hq
    rw [QuotientAddGroup.eq] at hq'
    simpa [sub_eq_add_neg, add_comm] using hq'
  · exfalso
    simp only [f, dif_pos hx, dif_neg hx', Fin.mk.injEq] at hfx
    have hlt := (eBad ⟨x', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'⟩⟩).isLt
    omega
  · exfalso
    simp only [f, dif_neg hx, dif_pos hx', Fin.mk.injEq] at hfx
    have hlt := (eBad ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).isLt
    omega
  · exfalso
    simp only [f, dif_neg hx, dif_neg hx', Fin.mk.injEq] at hfx
    have heq := eBad.injective (Fin.ext hfx)
    exact hne (congrArg Subtype.val heq)

/-- If a word `x` is `δ`-good with respect to a nonempty shift set `D ⊆ H^n`, then its marginal
    symbol frequencies lie within `2 * |H| * δ` of `1 / |G|`. -/
lemma marginal_freq_of_isGoodWord {H : AddSubgroup (ElemAbelian p m)} [Fintype H]
    {n : ℕ} (hn : 0 < n) {D : Finset (Fin n → H)} (hDne : D.Nonempty) {δ : ℝ}
    {x : Fin n → ElemAbelian p m} (hx : isGoodWord D δ x) (g : ElemAbelian p m) :
    |((typeCount x g : ℝ) / (n : ℝ)) - 1 / (Fintype.card (ElemAbelian p m) : ℝ)| ≤
      2 * (Fintype.card H : ℝ) * δ := by
  obtain ⟨a, ha⟩ := hDne
  haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  set q := (Fintype.card (ElemAbelian p m) : ℝ)
  set h := (Fintype.card H : ℝ)
  have hh_pos : 0 < h := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : (typeCount x g : ℝ) = ∑ α : H, (jointCount x a g α : ℝ) := by
    have hnat : typeCount x g = ∑ α : H, jointCount x a g α := by
      unfold typeCount jointCount
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card (by ext j; simp)
      · intro α₁ _ α₂ _ hne
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hne (hj₁.2.symm.trans hj₂.2)
    exact_mod_cast hnat
  have h1q : 1 / q = ∑ _α : H, 1 / (q * h) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]
    field_simp [hh_pos.ne']
  rw [hsplit, Finset.sum_div, h1q, ← Finset.sum_sub_distrib]
  calc |∑ α : H, ((jointCount x a g α : ℝ) / (n : ℝ) - 1 / (q * h))|
      ≤ ∑ α : H, |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / (q * h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : H, 2 * δ := Finset.sum_le_sum fun α _ => hx a ha g α
    _ = 2 * h * δ := by simp [Finset.sum_const, nsmul_eq_mul, h]; ring

set_option maxHeartbeats 1200000 in
/-- **Theorem 2(a) (Finite-deficit subgroup lower bound for scaled-additive group sources).** -/
theorem thm2a_scaled_additive_deficit
    (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (u v t : ElemAbelian p m → ℝ)
    (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y) (ht : ∀ z, 0 < t z)
    (hsum_logu : ∑ x : ElemAbelian p m, log2 (u x) = 0)
    (hsum_logv : ∑ y : ElemAbelian p m, log2 (v y) = 0)
    (hP : ∀ x y, P.pmf (x, y) = u x * v y * t (y - x))
    (H : AddSubgroup (ElemAbelian p m)) [Fintype H] [DecidableEq H]
    (hH : 2 ≤ Fintype.card H)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs_lt : r₁ + r₂ < log2 (Fintype.card H : ℝ)) :
    min (E1Group P H) (E2Group P H) - (r₁ + r₂) -
        (4 * (Fintype.card (ElemAbelian p m) : ℝ) * (Fintype.card H : ℝ) + (Fintype.card H : ℝ)) *
          groupLP P u v t H * Real.sqrt (r₁ + r₂) ≤
      slepianWolfErrorExponent P
        (log2 (Fintype.card (ElemAbelian p m) : ℝ) - r₁)
        (log2 (Fintype.card (ElemAbelian p m) : ℝ) - r₂) := by
  let G := ElemAbelian p m
  haveI : Nonempty G := ⟨0⟩
  haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  set q := (Fintype.card G : ℝ)
  set h := (Fintype.card H : ℝ)
  set s := r₁ + r₂
  set δ := Real.sqrt s
  set L := groupLP P u v t H
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hh_pos : 0 < h := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by linarith
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hs_pos
  have hp_gt1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < log2 (p : ℝ) := by
    unfold log2; exact div_pos (Real.log_pos hp_gt1) (Real.log_pos one_lt_two)
  have hL_nn : 0 ≤ L := by
    unfold L groupLP
    exact le_trans (abs_nonneg _) (le_trans (Finset.le_sup' (fun x : G => |log2 (u x)|) (Finset.mem_univ 0))
      (le_max_left _ _))
  have hLu : ∀ x : G, |log2 (u x)| ≤ L := fun x =>
    le_trans (Finset.le_sup' (fun g : G => |log2 (u g)|) (Finset.mem_univ x)) (le_max_left _ _)
  have hLv : ∀ y : G, |log2 (v y)| ≤ L := fun y =>
    le_trans (Finset.le_sup' (fun g : G => |log2 (v g)|) (Finset.mem_univ y))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hLC : ∀ a : H, |log2 (kernelC t a.val)| ≤ L := fun a =>
    le_trans (Finset.le_sup' (fun b : H => |log2 (kernelC t b.val)|) (Finset.mem_univ a))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hLKX : ∀ x x' : G, |log2 (bhattKernelX P x x')| ≤ L := fun x x' =>
    le_trans (Finset.le_sup' (fun pair : G × G => |log2 (bhattKernelX P pair.1 pair.2)|) (Finset.mem_univ (x, x')))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hLKY : ∀ y y' : G, |log2 (bhattKernelY P y y')| ≤ L := fun y y' =>
    le_trans (Finset.le_sup' (fun pair : G × G => |log2 (bhattKernelY P pair.1 pair.2)|) (Finset.mem_univ (y, y')))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hP_pos : ∀ x y : G, 0 < P.pmf (x, y) := fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _)
  have hKX_pos : ∀ x x' : G, 0 < bhattKernelX P x x' := fun x x' =>
    Finset.sum_pos (fun y _ => Real.sqrt_pos.mpr (mul_pos (hP_pos x y) (hP_pos x' y))) Finset.univ_nonempty
  have hKY_pos : ∀ y y' : G, 0 < bhattKernelY P y y' := fun y y' =>
    Finset.sum_pos (fun x _ => Real.sqrt_pos.mpr (mul_pos (hP_pos x y) (hP_pos x y'))) Finset.univ_nonempty
  have hC_pos : ∀ a : G, 0 < kernelC t a := fun a =>
    mul_pos hq_pos (Finset.sum_pos (fun z _ => Real.sqrt_pos.mpr (mul_pos (ht z) (ht (z + a)))) Finset.univ_nonempty)
  -- Jensen dominance: `E1Group P H ≤ groupJ t H` and `E2Group P H ≤ groupJ t H`
  have ⟨hE1_le_J, hE2_le_J⟩ := E1Group_le_groupJ P u v t hu hv ht hsum_logu hsum_logv hP H
  -- Dimensions `k₁ n = ⌈(n r₁ + 2) / log₂ p⌉`, `k₂ n = ⌈(n r₂ + 2) / log₂ p⌉`
  let k₁ : ℕ → ℕ := fun n => Nat.ceil (((n : ℝ) * r₁ + 2) / log2 (p : ℝ))
  let k₂ : ℕ → ℕ := fun n => Nat.ceil (((n : ℝ) * r₂ + 2) / log2 (p : ℝ))
  have hk₁_ge : ∀ n : ℕ, 4 * (2 : ℝ) ^ ((n : ℝ) * r₁) ≤ (p : ℝ) ^ (k₁ n) := fun n => by
    have hceil : ((n : ℝ) * r₁ + 2) / log2 (p : ℝ) ≤ (k₁ n : ℝ) := Nat.le_ceil _
    have hmul : (n : ℝ) * r₁ + 2 ≤ (k₁ n : ℝ) * log2 (p : ℝ) := (div_le_iff₀ hlogp_pos).mp hceil
    calc 4 * (2 : ℝ) ^ ((n : ℝ) * r₁)
        = (2 : ℝ) ^ ((n : ℝ) * r₁ + 2) := by
            rw [Real.rpow_add two_pos]; norm_num; ring
      _ ≤ (2 : ℝ) ^ ((k₁ n : ℝ) * log2 (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hmul
      _ = (p : ℝ) ^ (k₁ n) := by
            rw [mul_comm, Real.rpow_mul two_pos.le, two_rpow_log2 hp_pos, Real.rpow_natCast]
  have hk₂_ge : ∀ n : ℕ, 4 * (2 : ℝ) ^ ((n : ℝ) * r₂) ≤ (p : ℝ) ^ (k₂ n) := fun n => by
    have hceil : ((n : ℝ) * r₂ + 2) / log2 (p : ℝ) ≤ (k₂ n : ℝ) := Nat.le_ceil _
    have hmul : (n : ℝ) * r₂ + 2 ≤ (k₂ n : ℝ) * log2 (p : ℝ) := (div_le_iff₀ hlogp_pos).mp hceil
    calc 4 * (2 : ℝ) ^ ((n : ℝ) * r₂)
        = (2 : ℝ) ^ ((n : ℝ) * r₂ + 2) := by
            rw [Real.rpow_add two_pos]; norm_num; ring
      _ ≤ (2 : ℝ) ^ ((k₂ n : ℝ) * log2 (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hmul
      _ = (p : ℝ) ^ (k₂ n) := by
            rw [mul_comm, Real.rpow_mul two_pos.le, two_rpow_log2 hp_pos, Real.rpow_natCast]
  have hk₁_le : ∀ n : ℕ, (p : ℝ) ^ (k₁ n) ≤ 4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁) := fun n => by
    have hlt : (k₁ n : ℝ) < ((n : ℝ) * r₁ + 2) / log2 (p : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (k₁ n : ℝ) * log2 (p : ℝ) ≤ (n : ℝ) * r₁ + 2 + log2 (p : ℝ) := by
      have := (mul_lt_mul_of_pos_right hlt hlogp_pos).le
      rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at this
      exact this
    calc (p : ℝ) ^ (k₁ n)
        = (2 : ℝ) ^ ((k₁ n : ℝ) * log2 (p : ℝ)) := by
            rw [mul_comm, Real.rpow_mul two_pos.le, two_rpow_log2 hp_pos, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * r₁ + 2 + log2 (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hmul
      _ = 4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos, two_rpow_log2 hp_pos]; norm_num; ring
  have hk₂_le : ∀ n : ℕ, (p : ℝ) ^ (k₂ n) ≤ 4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂) := fun n => by
    have hlt : (k₂ n : ℝ) < ((n : ℝ) * r₂ + 2) / log2 (p : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (k₂ n : ℝ) * log2 (p : ℝ) ≤ (n : ℝ) * r₂ + 2 + log2 (p : ℝ) := by
      have := (mul_lt_mul_of_pos_right hlt hlogp_pos).le
      rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at this
      exact this
    calc (p : ℝ) ^ (k₂ n)
        = (2 : ℝ) ^ ((k₂ n : ℝ) * log2 (p : ℝ)) := by
            rw [mul_comm, Real.rpow_mul two_pos.le, two_rpow_log2 hp_pos, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * r₂ + 2 + log2 (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hmul
      _ = 4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos, two_rpow_log2 hp_pos]; norm_num; ring
  have hk_sum_le : ∃ C : ℝ, ∀ n : ℕ, (p : ℝ) ^ (k₁ n + k₂ n) ≤ C * (2 : ℝ) ^ ((n : ℝ) * s) := by
    refine ⟨16 * (p : ℝ) ^ 2, fun n => ?_⟩
    rw [pow_add]
    calc (p : ℝ) ^ (k₁ n) * (p : ℝ) ^ (k₂ n)
        ≤ (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) :=
          mul_le_mul (hk₁_le n) (hk₂_le n) (by positivity) (by positivity)
      _ = 16 * (p : ℝ) ^ 2 * ((2 : ℝ) ^ ((n : ℝ) * r₁) * (2 : ℝ) ^ ((n : ℝ) * r₂)) := by ring
      _ = 16 * (p : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * s) := by
          rw [← Real.rpow_add two_pos]; congr 2; ring
  -- Obtain good linear map `M` for all `n ≥ N₁`
  obtain ⟨N₁, hN₁⟩ := exists_good_linear_map H hH hs_pos hs_lt k₁ k₂ hk_sum_le
  -- Also ensure bad-word count `≤ (1/4) * 2^{n R_i}` and `2^{n R_i} ≥ 4` for all `n ≥ N₂`
  -- Note `R_1 = log₂ q - r₁ > 0` because `r₁ < s < log₂ h ≤ log₂ q`
  have hh_le_q : h ≤ q := Nat.cast_le.mpr (Fintype.card_subtype_le (· ∈ H))
  have hlogh_le_logq : log2 h ≤ log2 q := log2_le_log2 hh_pos hh_le_q
  have hR₁_pos : 0 < log2 q - r₁ := by linarith
  have hR₂_pos : 0 < log2 q - r₂ := by linarith
  have hln2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_log two_pos h2e).trans_eq (Real.log_exp 1)
  have hbad_exp1 : 0 < (2 / Real.log 2) * s - 2 * r₁ := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 2 < 2 / Real.log 2 := by rw [lt_div_iff₀ hln2_pos]; linarith
    nlinarith
  have hbad_exp2 : 0 < (2 / Real.log 2) * s - 2 * r₂ := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 2 < 2 / Real.log 2 := by rw [lt_div_iff₀ hln2_pos]; linarith
    nlinarith
  -- Eventual decay of the two bad-word ratios and `2^{-n R_i}`
  have ht_bad1 : Filter.Tendsto (fun n : ℕ =>
      8 * (p : ℝ) * q * h * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₁))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-((2 / Real.log 2) * s - 2 * r₁)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -((2 / Real.log 2) * s - 2 * r₁) < 0)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb
    simpa [mul_zero] using (hpow.congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul (8 * (p : ℝ) * q * h)
  have ht_bad2 : Filter.Tendsto (fun n : ℕ =>
      8 * (p : ℝ) * q * h * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₂))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-((2 / Real.log 2) * s - 2 * r₂)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -((2 / Real.log 2) * s - 2 * r₂) < 0)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb
    simpa [mul_zero] using (hpow.congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul (8 * (p : ℝ) * q * h)
  have ht_R1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * (log2 q - r₁))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-(log2 q - r₁)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(log2 q - r₁) < 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have ht_R2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * (log2 q - r₂))) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-(log2 q - r₂)) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(log2 q - r₂) < 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hev_b1 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_bad1 (1 / 4) (by norm_num))).mono
    fun n hn => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev_b2 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_bad2 (1 / 4) (by norm_num))).mono
    fun n hn => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev_r1 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_R1 (1 / 4) (by norm_num))).mono
    fun n hn => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  have hev_r2 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_R2 (1 / 4) (by norm_num))).mono
    fun n hn => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
  -- Target exponent `E_tgt`
  set E_tgt := min (E1Group P H) (E2Group P H) - s - (4 * q * h + h) * L * δ
  set C_pre := 8 * (p : ℝ) + 16 * (p : ℝ) ^ 2
  have hCpre_pos : 0 < C_pre := by positivity
  -- Key per-`n` error bound for all sufficiently large `n`:
  -- `swMinError P n M₁ M₂ ≤ C_pre * 2^(-n * E_tgt)`
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧
      swMinError P n (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)))))
        (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂))))) ≤
        C_pre * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
    refine ((Filter.eventually_ge_atTop N₁).and (hev_b1.and (hev_b2.and (hev_r1.and hev_r2)))).mono ?_
    rintro n ⟨hnN1, hb1, hb2, hr1_lt, hr2_lt⟩
    obtain ⟨hn_pos, M, hM_inj, hM_freq⟩ := hN₁ n hnN1
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    refine ⟨hn_pos, ?_⟩
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁))))
    set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂))))
    -- Embeddings `ι₁ : Fin (k₁ n) → Fin (k₁ n + k₂ n)` and `ι₂ : Fin (k₂ n) → Fin (k₁ n + k₂ n)`
    let emb1 : (Fin (k₁ n) → ZMod p) → (Fin (k₁ n + k₂ n) → ZMod p) := fun u₁ i =>
      if h' : i.val < k₁ n then u₁ ⟨i.val, h'⟩ else 0
    let emb2 : (Fin (k₂ n) → ZMod p) → (Fin (k₁ n + k₂ n) → ZMod p) := fun u₂ i =>
      if h' : k₁ n ≤ i.val then u₂ ⟨i.val - k₁ n, by omega⟩ else 0
    have hemb1_add : ∀ u v, emb1 (u + v) = emb1 u + emb1 v := fun u v => by
      funext i; dsimp [emb1]; split_ifs <;> simp
    have hemb2_add : ∀ u v, emb2 (u + v) = emb2 u + emb2 v := fun u v => by
      funext i; dsimp [emb2]; split_ifs <;> simp
    have hemb1_inj : Function.Injective emb1 := fun u v heq => by
      funext j
      have := congrFun heq ⟨j.val, by omega⟩
      simpa [emb1, j.isLt] using this
    have hemb2_inj : Function.Injective emb2 := fun u v heq => by
      funext j
      have := congrFun heq ⟨k₁ n + j.val, by omega⟩
      simpa [emb2, Nat.le_add_right] using this
    -- Additive subgroups `D₁_sub, D₂_sub ≤ (Fin n → G)` via `evalMat M ∘ emb_i`
    let map1 : (Fin (k₁ n) → ZMod p) → (Fin n → G) := fun u₁ j => (evalMat M (emb1 u₁) j).val
    let map2 : (Fin (k₂ n) → ZMod p) → (Fin n → G) := fun u₂ j => (evalMat M (emb2 u₂) j).val
    have hmap1_inj : Function.Injective map1 := fun u v heq => by
      apply hemb1_inj; apply hM_inj; funext j; exact Subtype.ext (congrFun heq j)
    have hmap2_inj : Function.Injective map2 := fun u v heq => by
      apply hemb2_inj; apply hM_inj; funext j; exact Subtype.ext (congrFun heq j)
    let D1_sub : AddSubgroup (Fin n → G) :=
      { carrier := Set.range map1
        zero_mem' := ⟨0, by funext j; simp [map1, emb1, evalMat]⟩
        add_mem' := by
          rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, by funext j; simp [map1, hemb1_add, evalMat_add]⟩
        neg_mem' := by
          rintro _ ⟨u, rfl⟩
          refine ⟨-u, by
            funext j
            have h0 : evalMat M (emb1 (-u) + emb1 u) j = 0 := by
              rw [← hemb1_add, neg_add_cancel]; simp [emb1, evalMat]
            rw [evalMat_add] at h0
            have hval : (evalMat M (emb1 (-u)) j).val + (evalMat M (emb1 u) j).val = 0 :=
              congrArg Subtype.val h0
            exact eq_neg_of_add_eq_zero_left hval⟩ }
    let D2_sub : AddSubgroup (Fin n → G) :=
      { carrier := Set.range map2
        zero_mem' := ⟨0, by funext j; simp [map2, emb2, evalMat]⟩
        add_mem' := by
          rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, by funext j; simp [map2, hemb2_add, evalMat_add]⟩
        neg_mem' := by
          rintro _ ⟨u, rfl⟩
          refine ⟨-u, by
            funext j
            have h0 : evalMat M (emb2 (-u) + emb2 u) j = 0 := by
              rw [← hemb2_add, neg_add_cancel]; simp [emb2, evalMat]
            rw [evalMat_add] at h0
            have hval : (evalMat M (emb2 (-u)) j).val + (evalMat M (emb2 u) j).val = 0 :=
              congrArg Subtype.val h0
            exact eq_neg_of_add_eq_zero_left hval⟩ }
    have hcard_D1 : Fintype.card D1_sub = p ^ (k₁ n) := by
      have heq : Fintype.card D1_sub = Fintype.card (Fin (k₁ n) → ZMod p) :=
        (Fintype.card_congr (Equiv.ofBijective (fun w : Fin (k₁ n) → ZMod p => (⟨map1 w, ⟨w, rfl⟩⟩ : D1_sub))
          ⟨fun w₁ w₂ h => hmap1_inj (congrArg Subtype.val h), fun y => by rcases y.2 with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩⟩)).symm
      rw [heq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hcard_D2 : Fintype.card D2_sub = p ^ (k₂ n) := by
      have heq : Fintype.card D2_sub = Fintype.card (Fin (k₂ n) → ZMod p) :=
        (Fintype.card_congr (Equiv.ofBijective (fun w : Fin (k₂ n) → ZMod p => (⟨map2 w, ⟨w, rfl⟩⟩ : D2_sub))
          ⟨fun w₁ w₂ h => hmap2_inj (congrArg Subtype.val h), fun y => by rcases y.2 with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩⟩)).symm
      rw [heq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    -- Nonzero shift sets in `Fin n → H`
    let D1_nz : Finset (Fin n → H) := (Finset.univ.filter (fun u : Fin (k₁ n) → ZMod p => u ≠ 0)).image
      (fun u => evalMat M (emb1 u))
    let D2_nz : Finset (Fin n → H) := (Finset.univ.filter (fun u : Fin (k₂ n) → ZMod p => u ≠ 0)).image
      (fun u => evalMat M (emb2 u))
    have hD1_card : (D1_nz.card : ℝ) ≤ (p : ℝ) ^ (k₁ n) := by
      have h1 : D1_nz.card ≤ Fintype.card (Fin (k₁ n) → ZMod p) :=
        le_trans Finset.card_image_le (Finset.card_le_univ _)
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
      exact_mod_cast h1
    have hD2_card : (D2_nz.card : ℝ) ≤ (p : ℝ) ^ (k₂ n) := by
      have h1 : D2_nz.card ≤ Fintype.card (Fin (k₂ n) → ZMod p) :=
        le_trans Finset.card_image_le (Finset.card_le_univ _)
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
      exact_mod_cast h1
    have hD1_ne : D1_nz.Nonempty := by
      have hk1_pos : 0 < k₁ n := Nat.ceil_pos.mpr (by positivity)
      let u0 : Fin (k₁ n) → ZMod p := fun i => if i = ⟨0, hk1_pos⟩ then 1 else 0
      have hu0 : u0 ≠ 0 := fun h => by
        have := congrFun h ⟨0, hk1_pos⟩
        simp [u0] at this
      exact ⟨evalMat M (emb1 u0), Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, rfl⟩⟩
    have hD2_ne : D2_nz.Nonempty := by
      have hk2_pos : 0 < k₂ n := Nat.ceil_pos.mpr (by positivity)
      let u0 : Fin (k₂ n) → ZMod p := fun i => if i = ⟨0, hk2_pos⟩ then 1 else 0
      have hu0 : u0 ≠ 0 := fun h => by
        have := congrFun h ⟨0, hk2_pos⟩
        simp [u0] at this
      exact ⟨evalMat M (emb2 u0), Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, rfl⟩⟩
    have hD1_freq : ∀ a ∈ D1_nz, ∀ α : H, |((typeCount a α : ℝ) / (n : ℝ)) - 1 / h| ≤ δ := by
      intro a ha α
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hemb0 : emb1 u ≠ 0 := fun h0 => hu0 (hemb1_inj (h0.trans (by funext i; simp [emb1])))
      exact hM_freq (emb1 u) hemb0 α
    have hD2_freq : ∀ b ∈ D2_nz, ∀ α : H, |((typeCount b α : ℝ) / (n : ℝ)) - 1 / h| ≤ δ := by
      intro b hb α
      rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hemb0 : emb2 u ≠ 0 := fun h0 => hu0 (hemb2_inj (h0.trans (by funext i; simp [emb2])))
      exact hM_freq (emb2 u) hemb0 α
    -- Good sets and coset encoders
    let Good1 : Finset (Fin n → G) := Finset.univ.filter (isGoodWord D1_nz δ)
    let Good2 : Finset (Fin n → G) := Finset.univ.filter (isGoodWord D2_nz δ)
    have hBad1_eq : Finset.univ \ Good1 = Finset.univ.filter (fun x => ¬ isGoodWord D1_nz δ x) := by
      ext x; simp [Good1]
    have hBad2_eq : Finset.univ \ Good2 = Finset.univ.filter (fun x => ¬ isGoodWord D2_nz δ x) := by
      ext x; simp [Good2]
    -- Show `|Bad1| + q^n / p^{k₁} ≤ M₁` and `|Bad2| + q^n / p^{k₂} ≤ M₂`
    have hqn_eq : q ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 q) := by
      conv_lhs => rw [← Real.rpow_natCast q n, ← two_rpow_log2 hq_pos, ← Real.rpow_mul two_pos.le, mul_comm]
    have hexp_eq : Real.exp (-2 * (n : ℝ) * δ ^ 2) = (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s)) := by
      rw [Real.sq_sqrt hs_pos.le, Real.rpow_def_of_pos two_pos]
      congr 1; field_simp [(Real.log_pos one_lt_two).ne']
    have hM1_ok : (Finset.univ \ Good1).card + Fintype.card (Fin n → G) / Fintype.card D1_sub ≤ M₁ := by
      have hbad_real : ((Finset.univ \ Good1).card : ℝ) ≤ (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
        rw [hBad1_eq]
        calc ((Finset.univ.filter (fun x => ¬ isGoodWord D1_nz δ x)).card : ℝ)
            ≤ (D1_nz.card : ℝ) * q * h * q ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
              card_bad_words_le hn_pos D1_nz hδ_pos hD1_freq
          _ ≤ (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) * q * h * q ^ n *
                (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
              gcongr; exact le_trans hD1_card (hk₁_le n)
          _ = (8 * (p : ℝ) * q * h * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₁))) *
                (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
              rw [hqn_eq, hexp_eq]
              have hrp : (2 : ℝ) ^ ((n : ℝ) * r₁) * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                  (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s)) =
                  (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₁)) *
                  (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                congr 1; ring
              calc (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) * q * h * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                    (2 * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s)))
                  = 8 * (p : ℝ) * q * h * ((2 : ℝ) ^ ((n : ℝ) * r₁) * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                      (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s))) := by ring
                _ = _ := by rw [hrp]; ring
          _ ≤ (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) :=
              mul_le_mul_of_nonneg_right hb1.le (by positivity)
      have hquot_real : ((Fintype.card (Fin n → G) / Fintype.card D1_sub : ℕ) : ℝ) ≤
          (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
        have hdiv : ((Fintype.card (Fin n → G) / Fintype.card D1_sub : ℕ) : ℝ) ≤
            (Fintype.card (Fin n → G) : ℝ) / (Fintype.card D1_sub : ℝ) := Nat.cast_div_le
        have hnum : (Fintype.card (Fin n → G) : ℝ) = q ^ n := by
          simp [Fintype.card_fun, Fintype.card_fin, q]
        have hden : (Fintype.card D1_sub : ℝ) = (p : ℝ) ^ (k₁ n) := by exact_mod_cast hcard_D1
        rw [hnum, hden] at hdiv
        calc ((Fintype.card (Fin n → G) / Fintype.card D1_sub : ℕ) : ℝ)
            ≤ q ^ n / (p : ℝ) ^ (k₁ n) := hdiv
          _ ≤ q ^ n / (4 * (2 : ℝ) ^ ((n : ℝ) * r₁)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hk₁_ge n)
          _ = (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
              rw [hqn_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg two_pos.le]
              calc (2 : ℝ) ^ ((n : ℝ) * log2 q) * ((4 : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * r₁)))
                  = (1 / 4) * ((2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ (-((n : ℝ) * r₁))) := by ring
                _ = (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
                    rw [← Real.rpow_add two_pos]; congr 2; ring
      have h2R1_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by
        have hinv : ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)))⁻¹ < (1 / 4 : ℝ) := by
          simpa [Real.rpow_neg two_pos.le] using hr1_lt
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) := by positivity
        rw [inv_lt_comm₀ hpos (by norm_num)] at hinv; norm_num at hinv; linarith
      have hsum_le_floor : (((Finset.univ \ Good1).card + Fintype.card (Fin n → G) / Fintype.card D1_sub : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁)) - 1 := by
        push_cast; linarith
      have hle_fl : (Finset.univ \ Good1).card + Fintype.card (Fin n → G) / Fintype.card D1_sub ≤
          Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₁))) :=
        Nat.le_floor (by linarith)
      exact le_trans hle_fl (le_max_right _ _)
    have hM2_ok : (Finset.univ \ Good2).card + Fintype.card (Fin n → G) / Fintype.card D2_sub ≤ M₂ := by
      have hbad_real : ((Finset.univ \ Good2).card : ℝ) ≤ (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
        rw [hBad2_eq]
        calc ((Finset.univ.filter (fun x => ¬ isGoodWord D2_nz δ x)).card : ℝ)
            ≤ (D2_nz.card : ℝ) * q * h * q ^ n * (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
              card_bad_words_le hn_pos D2_nz hδ_pos hD2_freq
          _ ≤ (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) * q * h * q ^ n *
                (2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) := by
              gcongr; exact le_trans hD2_card (hk₂_le n)
          _ = (8 * (p : ℝ) * q * h * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₂))) *
                (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
              rw [hqn_eq, hexp_eq]
              have hrp : (2 : ℝ) ^ ((n : ℝ) * r₂) * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                  (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s)) =
                  (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s - 2 * r₂)) *
                  (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                congr 1; ring
              calc (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) * q * h * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                    (2 * (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s)))
                  = 8 * (p : ℝ) * q * h * ((2 : ℝ) ^ ((n : ℝ) * r₂) * (2 : ℝ) ^ ((n : ℝ) * log2 q) *
                      (2 : ℝ) ^ (-(n : ℝ) * ((2 / Real.log 2) * s))) := by ring
                _ = _ := by rw [hrp]; ring
          _ ≤ (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) :=
              mul_le_mul_of_nonneg_right hb2.le (by positivity)
      have hquot_real : ((Fintype.card (Fin n → G) / Fintype.card D2_sub : ℕ) : ℝ) ≤
          (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
        have hdiv : ((Fintype.card (Fin n → G) / Fintype.card D2_sub : ℕ) : ℝ) ≤
            (Fintype.card (Fin n → G) : ℝ) / (Fintype.card D2_sub : ℝ) := Nat.cast_div_le
        have hnum : (Fintype.card (Fin n → G) : ℝ) = q ^ n := by
          simp [Fintype.card_fun, Fintype.card_fin, q]
        have hden : (Fintype.card D2_sub : ℝ) = (p : ℝ) ^ (k₂ n) := by exact_mod_cast hcard_D2
        rw [hnum, hden] at hdiv
        calc ((Fintype.card (Fin n → G) / Fintype.card D2_sub : ℕ) : ℝ)
            ≤ q ^ n / (p : ℝ) ^ (k₂ n) := hdiv
          _ ≤ q ^ n / (4 * (2 : ℝ) ^ ((n : ℝ) * r₂)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hk₂_ge n)
          _ = (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
              rw [hqn_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg two_pos.le]
              calc (2 : ℝ) ^ ((n : ℝ) * log2 q) * ((4 : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * r₂)))
                  = (1 / 4) * ((2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ (-((n : ℝ) * r₂))) := by ring
                _ = (1 / 4) * (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
                    rw [← Real.rpow_add two_pos]; congr 2; ring
      have h2R2_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by
        have hinv : ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)))⁻¹ < (1 / 4 : ℝ) := by
          simpa [Real.rpow_neg two_pos.le] using hr2_lt
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) := by positivity
        rw [inv_lt_comm₀ hpos (by norm_num)] at hinv; norm_num at hinv; linarith
      have hsum_le_floor : (((Finset.univ \ Good2).card + Fintype.card (Fin n → G) / Fintype.card D2_sub : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂)) - 1 := by
        push_cast; linarith
      have hle_fl : (Finset.univ \ Good2).card + Fintype.card (Fin n → G) / Fintype.card D2_sub ≤
          Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (log2 q - r₂))) :=
        Nat.le_floor (by linarith)
      exact le_trans hle_fl (le_max_right _ _)
    obtain ⟨f₁, hf₁⟩ := exists_coset_encoder D1_sub Good1 hM1_ok
    obtain ⟨f₂, hf₂⟩ := exists_coset_encoder D2_sub Good2 hM2_ok
    -- Apply MAP decoder union bound (already split into X-only, Y-only, and simultaneous!)
    have hmap_le : swMinError P n M₁ M₂ ≤
        (∑ x : Fin n → G, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
          ∏ i : Fin n, bhattKernelX P (x i) (x' i)) +
        (∑ y : Fin n → G, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
          ∏ i : Fin n, bhattKernelY P (y i) (y' i)) +
        (∑ x : Fin n → G, ∑ y : Fin n → G,
          ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
          ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
            Real.sqrt (prodProb P x y * prodProb P x' y')) := by
      have hle_min : swMinError P n M₁ M₂ ≤ swCodeError P n M₁ M₂ f₁ f₂ (swMapDecoder P f₁ f₂) := by
        unfold swMinError
        refine csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact swCodeError_nonneg P n M₁ M₂ _ _ _⟩
          ⟨f₁, f₂, swMapDecoder P f₁ f₂, rfl⟩
      exact le_trans hle_min (swCodeError_mapDecoder_le P f₁ f₂)
    -- Helper: if `f₁ x' = f₁ x ∧ x' ≠ x`, then `x, x' ∈ Good1` and `∃ a ∈ D1_nz, x' = x + a`
    have hmem_D1 : ∀ x x' : Fin n → G, f₁ x' = f₁ x → x' ≠ x → x ∈ Good1 ∧ x' ∈ Good1 ∧
        ∃ a ∈ D1_nz, x' = fun j => x j + (a j).val := by
      intro x x' hfx hne
      obtain ⟨hxG, hx'G, hdiff⟩ := hf₁ x x' hfx.symm hne.symm
      rcases hdiff with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        apply hne; funext j
        have := congrFun hu j
        simp [map1, emb1, evalMat] at this
        exact sub_eq_zero.mp this.symm
      refine ⟨hxG, hx'G, evalMat M (emb1 u),
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, rfl⟩, ?_⟩
      funext j
      have := congrFun hu j
      dsimp [map1] at this
      rw [this]; abel
    have hmem_D2 : ∀ y y' : Fin n → G, f₂ y' = f₂ y → y' ≠ y → y ∈ Good2 ∧ y' ∈ Good2 ∧
        ∃ b ∈ D2_nz, y' = fun j => y j + (b j).val := by
      intro y y' hfy hne
      obtain ⟨hyG, hy'G, hdiff⟩ := hf₂ y y' hfy.symm hne.symm
      rcases hdiff with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        apply hne; funext j
        have := congrFun hu j
        simp [map2, emb2, evalMat] at this
        exact sub_eq_zero.mp this.symm
      refine ⟨hyG, hy'G, evalMat M (emb2 u),
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, rfl⟩, ?_⟩
      funext j
      have := congrFun hu j
      dsimp [map2] at this
      rw [this]; abel
    let S1 : ℝ := ∑ x ∈ Good1, ∑ a ∈ D1_nz, ∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val)
    let S2 : ℝ := ∑ y ∈ Good2, ∑ b ∈ D2_nz, ∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val)
    let S3 : ℝ := ∑ x ∈ Good1, ∑ y ∈ Good2, ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
      if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
        Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
      else 0
    have hT1_le : (∑ x : Fin n → G, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i)) ≤ S1 := by
      dsimp only [S1]
      have hterm : ∀ x : Fin n → G,
          (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x), ∏ i : Fin n, bhattKernelX P (x i) (x' i)) ≤
          if x ∈ Good1 then ∑ a ∈ D1_nz, ∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val) else 0 := by
        intro x
        by_cases hxG : x ∈ Good1
        · rw [if_pos hxG]
          have hsub1 : Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x) ⊆
              D1_nz.image (fun a => fun j => x j + (a j).val) := by
            intro x' hx'
            rcases Finset.mem_filter.mp hx' with ⟨_, hne, hfx⟩
            rcases hmem_D1 x x' hfx hne with ⟨_, _, a, ha, rfl⟩
            exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
          calc _ ≤ ∑ x' ∈ D1_nz.image (fun a => fun j => x j + (a j).val), ∏ j : Fin n, bhattKernelX P (x j) (x' j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.prod_nonneg fun _ _ => (hKX_pos _ _).le
            _ = ∑ a ∈ D1_nz, ∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val) := by
                rw [Finset.sum_image]
                intro a₁ _ a₂ _ heq; funext j; exact Subtype.ext (add_left_cancel (congrFun heq j))
        · rw [if_neg hxG]
          refine le_of_eq (Finset.sum_eq_zero fun x' hx' => ?_)
          rcases Finset.mem_filter.mp hx' with ⟨_, hne, hfx⟩
          exact absurd (hmem_D1 x x' hfx hne).1 hxG
      calc _ ≤ ∑ x : Fin n → G, if x ∈ Good1 then ∑ a ∈ D1_nz, ∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val) else 0 :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = _ := by
            rw [← Finset.sum_filter (p := (· ∈ Good1))]
            congr 1; ext x; simp
    have hT2_le : (∑ y : Fin n → G, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
        ∏ i : Fin n, bhattKernelY P (y i) (y' i)) ≤ S2 := by
      dsimp only [S2]
      have hterm : ∀ y : Fin n → G,
          (∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y), ∏ i : Fin n, bhattKernelY P (y i) (y' i)) ≤
          if y ∈ Good2 then ∑ b ∈ D2_nz, ∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val) else 0 := by
        intro y
        by_cases hyG : y ∈ Good2
        · rw [if_pos hyG]
          have hsub2 : Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y) ⊆
              D2_nz.image (fun b => fun j => y j + (b j).val) := by
            intro y' hy'
            rcases Finset.mem_filter.mp hy' with ⟨_, hne, hfy⟩
            rcases hmem_D2 y y' hfy hne with ⟨_, _, b, hb, rfl⟩
            exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
          calc _ ≤ ∑ y' ∈ D2_nz.image (fun b => fun j => y j + (b j).val), ∏ j : Fin n, bhattKernelY P (y j) (y' j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Finset.prod_nonneg fun _ _ => (hKY_pos _ _).le
            _ = ∑ b ∈ D2_nz, ∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val) := by
                rw [Finset.sum_image]
                intro b₁ _ b₂ _ heq; funext j; exact Subtype.ext (add_left_cancel (congrFun heq j))
        · rw [if_neg hyG]
          refine le_of_eq (Finset.sum_eq_zero fun y' hy' => ?_)
          rcases Finset.mem_filter.mp hy' with ⟨_, hne, hfy⟩
          exact absurd (hmem_D2 y y' hfy hne).1 hyG
      calc _ ≤ ∑ y : Fin n → G, if y ∈ Good2 then ∑ b ∈ D2_nz, ∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val) else 0 :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = _ := by
            rw [← Finset.sum_filter (p := (· ∈ Good2))]
            congr 1; ext y; simp
    have hT3_le : (∑ x : Fin n → G, ∑ y : Fin n → G,
        ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
        ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
          Real.sqrt (prodProb P x y * prodProb P x' y')) ≤ S3 := by
      dsimp only [S3]
      have hterm : ∀ x y : Fin n → G,
          (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
           ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
             Real.sqrt (prodProb P x y * prodProb P x' y')) ≤
          if x ∈ Good1 ∧ y ∈ Good2 then ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
            if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
              Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
            else 0 else 0 := by
        intro x y
        by_cases hxyG : x ∈ Good1 ∧ y ∈ Good2
        · rw [if_pos hxyG]
          have hsub1 : Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x) ⊆
              D1_nz.image (fun a => fun j => x j + (a j).val) := by
            intro x' hx'
            rcases Finset.mem_filter.mp hx' with ⟨_, hne, hfx⟩
            rcases hmem_D1 x x' hfx hne with ⟨_, _, a, ha, rfl⟩
            exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
          have hsub2 : Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y) ⊆
              D2_nz.image (fun b => fun j => y j + (b j).val) := by
            intro y' hy'
            rcases Finset.mem_filter.mp hy' with ⟨_, hne, hfy⟩
            rcases hmem_D2 y y' hfy hne with ⟨_, _, b, hb, rfl⟩
            exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
          calc (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
                ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
                  Real.sqrt (prodProb P x y * prodProb P x' y'))
              = ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f₁ x' = f₁ x),
                ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ f₂ y' = f₂ y),
                  if x' ∈ Good1 ∧ y' ∈ Good2 then Real.sqrt (prodProb P x y * prodProb P x' y') else 0 := by
                refine Finset.sum_congr rfl fun x' hx' => Finset.sum_congr rfl fun y' hy' => ?_
                have hx'G := (hmem_D1 x x' (Finset.mem_filter.mp hx').2.2 (Finset.mem_filter.mp hx').2.1).2.1
                have hy'G := (hmem_D2 y y' (Finset.mem_filter.mp hy').2.2 (Finset.mem_filter.mp hy').2.1).2.1
                simp [hx'G, hy'G]
            _ ≤ ∑ x' ∈ D1_nz.image (fun a => fun j => x j + (a j).val),
                ∑ y' ∈ D2_nz.image (fun b => fun j => y j + (b j).val),
                  if x' ∈ Good1 ∧ y' ∈ Good2 then Real.sqrt (prodProb P x y * prodProb P x' y') else 0 := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]).trans ?_
                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by
                  split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
            _ = _ := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_image]
                  intro b₁ _ b₂ _ heq; funext j; exact Subtype.ext (add_left_cancel (congrFun heq j))
                · intro a₁ _ a₂ _ heq; funext j; exact Subtype.ext (add_left_cancel (congrFun heq j))
        · rw [if_neg hxyG]
          refine le_of_eq (Finset.sum_eq_zero fun x' hx' => Finset.sum_eq_zero fun y' hy' => ?_)
          have hxG := (hmem_D1 x x' (Finset.mem_filter.mp hx').2.2 (Finset.mem_filter.mp hx').2.1).1
          have hyG := (hmem_D2 y y' (Finset.mem_filter.mp hy').2.2 (Finset.mem_filter.mp hy').2.1).1
          exact absurd ⟨hxG, hyG⟩ hxyG
      calc _ ≤ ∑ x : Fin n → G, ∑ y : Fin n → G,
              if x ∈ Good1 ∧ y ∈ Good2 then ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
                  Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
                else 0 else 0 :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
        _ = _ := by
            have h1 : (∑ x : Fin n → G, ∑ y : Fin n → G,
                if x ∈ Good1 ∧ y ∈ Good2 then ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                  if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
                    Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
                  else 0 else 0) =
                ∑ x : Fin n → G, if x ∈ Good1 then ∑ y : Fin n → G, if y ∈ Good2 then ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                  if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
                    Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
                  else 0 else 0 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ Good1
              · rw [if_pos hx]; refine Finset.sum_congr rfl fun y _ => by simp [hx]
              · rw [if_neg hx]; refine Finset.sum_eq_zero fun y _ => by simp [hx]
            rw [h1, ← Finset.sum_filter (p := (· ∈ Good1))]
            have hf1 : Finset.univ.filter (· ∈ Good1) = Good1 := by ext x; simp
            rw [hf1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter (p := (· ∈ Good2))]
            have hf2 : Finset.univ.filter (· ∈ Good2) = Good2 := by ext y; simp
            rw [hf2]
    -- Now bound `S1`, `S2`, `S3`!
    -- Bound `S1 ≤ 4 p * 2^(-n * E_tgt)`
    have hS1_le : S1 ≤ 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
      have hinner : ∀ x ∈ Good1, ∀ a ∈ D1_nz,
          (∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val)) ≤
          (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ)) := by
        intro x hx a ha
        have hprod_pos : 0 < ∏ j : Fin n, bhattKernelX P (x j) (x j + (a j).val) :=
          Finset.prod_pos fun j _ => hKX_pos _ _
        rw [← two_rpow_log2 hprod_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [log2_prod Finset.univ (fun j => bhattKernelX P (x j) (x j + (a j).val)) (fun j _ => hKX_pos _ _)]
        -- Group by `(g, α) ∈ G × H`
        have hgroup : ∑ j : Fin n, log2 (bhattKernelX P (x j) (x j + (a j).val)) =
            ∑ g : G, ∑ α : H, (jointCount x a g α : ℝ) * log2 (bhattKernelX P g (g + α.val)) := by
          have hpart : ∀ j : Fin n, log2 (bhattKernelX P (x j) (x j + (a j).val)) =
              ∑ g : G, ∑ α : H, if x j = g ∧ a j = α then log2 (bhattKernelX P g (g + α.val)) else 0 := fun j => by
            rw [Finset.sum_eq_single (x j)]
            · rw [Finset.sum_eq_single (a j)]
              · simp
              · intro α _ hne; simp [hne.symm]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro g _ hne
              exact Finset.sum_eq_zero fun α _ => by simp [hne.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hpart]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
        rw [hgroup]
        have hx_good : isGoodWord D1_nz δ x := (Finset.mem_filter.mp hx).2
        have hdiff : ∑ g : G, ∑ α : H, ((jointCount x a g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
            log2 (bhattKernelX P g (g + α.val)) ≤ 2 * q * h * L * δ := by
          calc ∑ g : G, ∑ α : H, ((jointCount x a g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
                  log2 (bhattKernelX P g (g + α.val))
              ≤ ∑ g : G, ∑ α : H, |((jointCount x a g α : ℝ) / (n : ℝ)) - 1 / (q * h)| *
                  |log2 (bhattKernelX P g (g + α.val))| :=
                Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun α _ => by
                  rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ _g : G, ∑ _α : H, (2 * δ) * L :=
                Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun α _ =>
                  mul_le_mul (hx_good a ha g α) (hLKX g (g + α.val)) (abs_nonneg _) (by positivity)
            _ = 2 * q * h * L * δ := by simp [Finset.sum_const, nsmul_eq_mul, q, h]; ring
        have hE1_sum : ∑ g : G, ∑ α : H, (1 / (q * h)) * log2 (bhattKernelX P g (g + α.val)) =
            -E1Group P H - log2 q := by
          unfold E1Group; simp_rw [← Finset.mul_sum]; ring
        have hscaled := mul_le_mul_of_nonneg_left hdiff hn_pos_real.le
        have hEq_lhs : (n : ℝ) * ∑ g : G, ∑ α : H, ((jointCount x a g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
            log2 (bhattKernelX P g (g + α.val)) =
            (∑ g : G, ∑ α : H, (jointCount x a g α : ℝ) * log2 (bhattKernelX P g (g + α.val))) -
            (n : ℝ) * (-E1Group P H - log2 q) := by
          rw [← hE1_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          field_simp [hn_pos_real.ne']
        linarith
      calc S1 ≤ ∑ _x ∈ Good1, ∑ _a ∈ D1_nz, (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ)) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun a ha => hinner x hx a ha
        _ = (Good1.card : ℝ) * (D1_nz.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ q ^ n * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) *
              (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ)) := by
              have hG1 : (Good1.card : ℝ) ≤ q ^ n := by
                have : Good1.card ≤ Fintype.card (Fin n → G) := Finset.card_le_univ _
                simpa [Fintype.card_fun, Fintype.card_fin, q] using (Nat.cast_le (α := ℝ)).mpr this
              gcongr
              exact le_trans hD1_card (hk₁_le n)
        _ = 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (E1Group P H - r₁ - 2 * q * h * L * δ)) := by
              rw [hqn_eq]
              have hrp : (2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ ((n : ℝ) * r₁) *
                  (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ)) =
                  (2 : ℝ) ^ (-(n : ℝ) * (E1Group P H - r₁ - 2 * q * h * L * δ)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
              calc (2 : ℝ) ^ ((n : ℝ) * log2 q) * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) *
                    (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ))
                  = 4 * (p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ ((n : ℝ) * r₁) *
                      (2 : ℝ) ^ ((n : ℝ) * (-E1Group P H - log2 q + 2 * q * h * L * δ))) := by ring
                _ = _ := by rw [hrp]
        _ ≤ 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
              have hmin : min (E1Group P H) (E2Group P H) ≤ E1Group P H := min_le_left _ _
              have : E_tgt ≤ E1Group P H - r₁ - 2 * q * h * L * δ := by
                dsimp only [E_tgt]
                have h0 : 0 ≤ (2 * q * h + h) * L * δ := by positivity
                linarith
              nlinarith
    -- Bound `S2 ≤ 4 p * 2^(-n * E_tgt)` symmetrically
    have hS2_le : S2 ≤ 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
      have hinner : ∀ y ∈ Good2, ∀ b ∈ D2_nz,
          (∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val)) ≤
          (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ)) := by
        intro y hy b hb
        have hprod_pos : 0 < ∏ j : Fin n, bhattKernelY P (y j) (y j + (b j).val) :=
          Finset.prod_pos fun j _ => hKY_pos _ _
        rw [← two_rpow_log2 hprod_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [log2_prod Finset.univ (fun j => bhattKernelY P (y j) (y j + (b j).val)) (fun j _ => hKY_pos _ _)]
        have hgroup : ∑ j : Fin n, log2 (bhattKernelY P (y j) (y j + (b j).val)) =
            ∑ g : G, ∑ α : H, (jointCount y b g α : ℝ) * log2 (bhattKernelY P g (g + α.val)) := by
          have hpart : ∀ j : Fin n, log2 (bhattKernelY P (y j) (y j + (b j).val)) =
              ∑ g : G, ∑ α : H, if y j = g ∧ b j = α then log2 (bhattKernelY P g (g + α.val)) else 0 := fun j => by
            rw [Finset.sum_eq_single (y j)]
            · rw [Finset.sum_eq_single (b j)]
              · simp
              · intro α _ hne; simp [hne.symm]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro g _ hne
              exact Finset.sum_eq_zero fun α _ => by simp [hne.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hpart]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
        rw [hgroup]
        have hy_good : isGoodWord D2_nz δ y := (Finset.mem_filter.mp hy).2
        have hdiff : ∑ g : G, ∑ α : H, ((jointCount y b g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
            log2 (bhattKernelY P g (g + α.val)) ≤ 2 * q * h * L * δ := by
          calc ∑ g : G, ∑ α : H, ((jointCount y b g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
                  log2 (bhattKernelY P g (g + α.val))
              ≤ ∑ g : G, ∑ α : H, |((jointCount y b g α : ℝ) / (n : ℝ)) - 1 / (q * h)| *
                  |log2 (bhattKernelY P g (g + α.val))| :=
                Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun α _ => by
                  rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ _g : G, ∑ _α : H, (2 * δ) * L :=
                Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun α _ =>
                  mul_le_mul (hy_good b hb g α) (hLKY g (g + α.val)) (abs_nonneg _) (by positivity)
            _ = 2 * q * h * L * δ := by simp [Finset.sum_const, nsmul_eq_mul, q, h]; ring
        have hE2_sum : ∑ g : G, ∑ α : H, (1 / (q * h)) * log2 (bhattKernelY P g (g + α.val)) =
            -E2Group P H - log2 q := by
          unfold E2Group; simp_rw [← Finset.mul_sum]; ring
        have hscaled := mul_le_mul_of_nonneg_left hdiff hn_pos_real.le
        have hEq_lhs : (n : ℝ) * ∑ g : G, ∑ α : H, ((jointCount y b g α : ℝ) / (n : ℝ) - 1 / (q * h)) *
            log2 (bhattKernelY P g (g + α.val)) =
            (∑ g : G, ∑ α : H, (jointCount y b g α : ℝ) * log2 (bhattKernelY P g (g + α.val))) -
            (n : ℝ) * (-E2Group P H - log2 q) := by
          rw [← hE2_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          field_simp [hn_pos_real.ne']
        linarith
      calc S2 ≤ ∑ _y ∈ Good2, ∑ _b ∈ D2_nz, (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ)) :=
              Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun b hb => hinner y hy b hb
        _ = (Good2.card : ℝ) * (D2_nz.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ q ^ n * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) *
              (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ)) := by
              have hG2 : (Good2.card : ℝ) ≤ q ^ n := by
                have : Good2.card ≤ Fintype.card (Fin n → G) := Finset.card_le_univ _
                simpa [Fintype.card_fun, Fintype.card_fin, q] using (Nat.cast_le (α := ℝ)).mpr this
              gcongr
              exact le_trans hD2_card (hk₂_le n)
        _ = 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (E2Group P H - r₂ - 2 * q * h * L * δ)) := by
              rw [hqn_eq]
              have hrp : (2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ ((n : ℝ) * r₂) *
                  (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ)) =
                  (2 : ℝ) ^ (-(n : ℝ) * (E2Group P H - r₂ - 2 * q * h * L * δ)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
              calc (2 : ℝ) ^ ((n : ℝ) * log2 q) * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) *
                    (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ))
                  = 4 * (p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * log2 q) * (2 : ℝ) ^ ((n : ℝ) * r₂) *
                      (2 : ℝ) ^ ((n : ℝ) * (-E2Group P H - log2 q + 2 * q * h * L * δ))) := by ring
                _ = _ := by rw [hrp]
        _ ≤ 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
              have hmin : min (E1Group P H) (E2Group P H) ≤ E2Group P H := min_le_right _ _
              have : E_tgt ≤ E2Group P H - r₂ - 2 * q * h * L * δ := by
                dsimp only [E_tgt]
                have h0 : 0 ≤ (2 * q * h + h) * L * δ := by positivity
                linarith
              nlinarith
    -- Bound `S3 ≤ 16 p^2 * 2^(-n * E_tgt)`
    have hS3_le : S3 ≤ 16 * (p : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
      -- Helper: for any `w` with `|typeCount w g / n - 1/q| ≤ 2 h δ`, `∏ j, u (w j) ≤ 2^(2 n q h L δ)`
      have hprod_u_le : ∀ x ∈ Good1, (∏ j : Fin n, u (x j)) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * q * h * L * δ) := by
        intro x hx
        have hpos_p : 0 < ∏ j : Fin n, u (x j) := Finset.prod_pos fun j _ => hu (x j)
        rw [← two_rpow_log2 hpos_p]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [log2_prod Finset.univ (fun j => u (x j)) (fun j _ => hu (x j))]
        have hgrp : ∑ j : Fin n, log2 (u (x j)) = ∑ g : G, (typeCount x g : ℝ) * log2 (u g) := by
          have hp : ∀ j : Fin n, log2 (u (x j)) = ∑ g : G, if x j = g then log2 (u g) else 0 := fun j => by
            rw [Finset.sum_eq_single (x j)]
            · simp
            · intro g _ hne; simp [hne.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hp]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
        rw [hgrp]
        have hxG : isGoodWord D1_nz δ x := (Finset.mem_filter.mp hx).2
        have hsub0 : ∑ g : G, ((typeCount x g : ℝ) / (n : ℝ) - 1 / q) * log2 (u g) ≤ 2 * q * h * L * δ := by
          calc ∑ g : G, ((typeCount x g : ℝ) / (n : ℝ) - 1 / q) * log2 (u g)
              ≤ ∑ g : G, |((typeCount x g : ℝ) / (n : ℝ)) - 1 / q| * |log2 (u g)| :=
                Finset.sum_le_sum fun g _ => by rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ _g : G, (2 * h * δ) * L :=
                Finset.sum_le_sum fun g _ =>
                  mul_le_mul (marginal_freq_of_isGoodWord hn_pos hD1_ne hxG g) (hLu g) (abs_nonneg _) (by positivity)
            _ = 2 * q * h * L * δ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change q * (2 * h * δ * L) = _; ring
        have heq_sub : (n : ℝ) * ∑ g : G, ((typeCount x g : ℝ) / (n : ℝ) - 1 / q) * log2 (u g) =
            ∑ g : G, (typeCount x g : ℝ) * log2 (u g) := by
          rw [Finset.mul_sum]
          have hzero : ∑ g : G, (n : ℝ) * (1 / q * log2 (u g)) = 0 := by
            simp_rw [← mul_assoc]; rw [← Finset.mul_sum, hsum_logu, mul_zero]
          calc ∑ g : G, (n : ℝ) * (((typeCount x g : ℝ) / (n : ℝ) - 1 / q) * log2 (u g))
              = (∑ g : G, (typeCount x g : ℝ) * log2 (u g)) - ∑ g : G, (n : ℝ) * (1 / q * log2 (u g)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun g _ => by field_simp [hn_pos_real.ne']
            _ = _ := by rw [hzero, sub_zero]
        nlinarith
      have hprod_v_le : ∀ y ∈ Good2, (∏ j : Fin n, v (y j)) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * q * h * L * δ) := by
        intro y hy
        have hpos_p : 0 < ∏ j : Fin n, v (y j) := Finset.prod_pos fun j _ => hv (y j)
        rw [← two_rpow_log2 hpos_p]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [log2_prod Finset.univ (fun j => v (y j)) (fun j _ => hv (y j))]
        have hgrp : ∑ j : Fin n, log2 (v (y j)) = ∑ g : G, (typeCount y g : ℝ) * log2 (v g) := by
          have hp : ∀ j : Fin n, log2 (v (y j)) = ∑ g : G, if y j = g then log2 (v g) else 0 := fun j => by
            rw [Finset.sum_eq_single (y j)]
            · simp
            · intro g _ hne; simp [hne.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hp]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
        rw [hgrp]
        have hyG : isGoodWord D2_nz δ y := (Finset.mem_filter.mp hy).2
        have hsub0 : ∑ g : G, ((typeCount y g : ℝ) / (n : ℝ) - 1 / q) * log2 (v g) ≤ 2 * q * h * L * δ := by
          calc ∑ g : G, ((typeCount y g : ℝ) / (n : ℝ) - 1 / q) * log2 (v g)
              ≤ ∑ g : G, |((typeCount y g : ℝ) / (n : ℝ)) - 1 / q| * |log2 (v g)| :=
                Finset.sum_le_sum fun g _ => by rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ _g : G, (2 * h * δ) * L :=
                Finset.sum_le_sum fun g _ =>
                  mul_le_mul (marginal_freq_of_isGoodWord hn_pos hD2_ne hyG g) (hLv g) (abs_nonneg _) (by positivity)
            _ = 2 * q * h * L * δ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change q * (2 * h * δ * L) = _; ring
        have heq_sub : (n : ℝ) * ∑ g : G, ((typeCount y g : ℝ) / (n : ℝ) - 1 / q) * log2 (v g) =
            ∑ g : G, (typeCount y g : ℝ) * log2 (v g) := by
          rw [Finset.mul_sum]
          have hzero : ∑ g : G, (n : ℝ) * (1 / q * log2 (v g)) = 0 := by
            simp_rw [← mul_assoc]; rw [← Finset.mul_sum, hsum_logv, mul_zero]
          calc ∑ g : G, (n : ℝ) * (((typeCount y g : ℝ) / (n : ℝ) - 1 / q) * log2 (v g))
              = (∑ g : G, (typeCount y g : ℝ) * log2 (v g)) - ∑ g : G, (n : ℝ) * (1 / q * log2 (v g)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun g _ => by field_simp [hn_pos_real.ne']
            _ = _ := by rw [hzero, sub_zero]
        nlinarith
      -- Reorder `S3` to sum over `a ∈ D1_nz, b ∈ D2_nz` outside and `x, y` inside
      have hS3_reord : S3 ≤ ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
          (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
          ∑ x : Fin n → G, ∑ y : Fin n → G,
            ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val))) := by
        -- First bound each summand in `S3`
        have hterm_le : ∀ x ∈ Good1, ∀ y ∈ Good2, ∀ a ∈ D1_nz, ∀ b ∈ D2_nz,
            (if (fun j => x j + (a j).val) ∈ Good1 ∧ (fun j => y j + (b j).val) ∈ Good2 then
              Real.sqrt (prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val))
            else 0) ≤
            (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
              ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val))) := by
          intro x hx y hy a _ b _
          split_ifs with hgood'
          · have hfac_P : prodProb P x y * prodProb P (fun j => x j + (a j).val) (fun j => y j + (b j).val) =
                ((∏ j, u (x j)) * (∏ j, u (x j + (a j).val)) * (∏ j, v (y j)) * (∏ j, v (y j + (b j).val))) *
                (∏ j : Fin n, (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))) := by
              unfold prodProb
              simp_rw [hP, Finset.prod_mul_distrib]
              have ht_eq : (∏ j : Fin n, t (y j + (b j).val - (x j + (a j).val))) =
                  ∏ j : Fin n, t (y j - x j + ((b j).val - (a j).val)) :=
                Finset.prod_congr rfl fun j _ => by congr 1; abel
              rw [ht_eq]; ring
            rw [hfac_P, Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (hu _).le)
                  (Finset.prod_nonneg fun _ _ => (hu _).le)) (Finset.prod_nonneg fun _ _ => (hv _).le))
                  (Finset.prod_nonneg fun _ _ => (hv _).le)),
              Real.sqrt_prod Finset.univ (fun j _ => mul_nonneg (ht _).le (ht _).le)]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
            have huv4 : (∏ j, u (x j)) * (∏ j, u (x j + (a j).val)) * (∏ j, v (y j)) * (∏ j, v (y j + (b j).val)) ≤
                ((2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ)) ^ 2 := by
              have h1 := hprod_u_le x hx
              have h2 := hprod_u_le (fun j => x j + (a j).val) hgood'.1
              have h3 := hprod_v_le y hy
              have h4 := hprod_v_le (fun j => y j + (b j).val) hgood'.2
              have hmul4 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => (hu _).le) (by positivity))
                h3 (Finset.prod_nonneg fun _ _ => (hv _).le) (by positivity))
                h4 (Finset.prod_nonneg fun _ _ => (hv _).le) (by positivity)
              refine le_trans hmul4 (le_of_eq ?_)
              rw [sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 1; ring
            exact Real.sqrt_le_iff.mpr ⟨by positivity, huv4⟩
          · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
        calc S3 ≤ ∑ x ∈ Good1, ∑ y ∈ Good2, ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                  ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val))) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
                Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm_le x hx y hy a ha b hb
          _ ≤ ∑ x : Fin n → G, ∑ y : Fin n → G, ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                  ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) |>.trans ?_
              refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
          _ = ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
                (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                ∑ x : Fin n → G, ∑ y : Fin n → G,
                  ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val))) := by
              simp_rw [Finset.mul_sum]
              trans ∑ a ∈ D1_nz, ∑ x : Fin n → G, ∑ y : Fin n → G, ∑ b ∈ D2_nz,
                (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                  ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))
              · trans ∑ x : Fin n → G, ∑ a ∈ D1_nz, ∑ y : Fin n → G, ∑ b ∈ D2_nz,
                  (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                    ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))
                · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                · exact Finset.sum_comm
              · refine Finset.sum_congr rfl fun a _ => ?_
                trans ∑ x : Fin n → G, ∑ b ∈ D2_nz, ∑ y : Fin n → G,
                  (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) *
                    ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))
                · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                · exact Finset.sum_comm
      -- Evaluate inner sum over `x, y` as `∏ j, kernelC t ((b j).val - (a j).val)`
      have hC_prod_bound : ∀ a ∈ D1_nz, ∀ b ∈ D2_nz,
          (∑ x : Fin n → G, ∑ y : Fin n → G,
            ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - h * L * δ)) := by
        intro a ha b hb
        have hfac_C : (∑ x : Fin n → G, ∑ y : Fin n → G,
            ∏ j : Fin n, Real.sqrt (t (y j - x j) * t (y j - x j + ((b j).val - (a j).val)))) =
            ∏ j : Fin n, kernelC t ((b j).val - (a j).val) := by
          rw [← Fintype.sum_prod_type']
          let fpair : Fin n → (G × G) → ℝ := fun j p =>
            Real.sqrt (t (p.2 - p.1) * t (p.2 - p.1 + ((b j).val - (a j).val)))
          let ePair : (Fin n → G) × (Fin n → G) ≃ (Fin n → G × G) :=
            { toFun := fun xy j => (xy.1 j, xy.2 j)
              invFun := fun p => (fun j => (p j).1, fun j => (p j).2)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          have hequiv : (∑ xy : (Fin n → G) × (Fin n → G),
              ∏ j : Fin n, Real.sqrt (t (xy.2 j - xy.1 j) * t (xy.2 j - xy.1 j + ((b j).val - (a j).val)))) =
              ∑ p : Fin n → (G × G), ∏ j : Fin n, fpair j (p j) :=
            Fintype.sum_equiv ePair _ _ (fun _ => rfl)
          rw [hequiv, (Fintype.prod_sum fpair).symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [fpair, kernelC]
          rw [Fintype.sum_prod_type]
          have hshift : ∀ xj : G,
              (∑ yj : G, Real.sqrt (t (yj - xj) * t (yj - xj + ((b j).val - (a j).val)))) =
              ∑ z : G, Real.sqrt (t z * t (z + ((b j).val - (a j).val))) := fun xj =>
            Fintype.sum_equiv (Equiv.subRight xj) _ _ (fun _ => rfl)
          simp_rw [hshift]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hfac_C]
        -- `b - a = evalMat M (emb2 u₂ - emb1 u₁)` is a nonzero image of `evalMat M`
        rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
        have hu₁0 : u₁ ≠ 0 := (Finset.mem_filter.mp hu₁).2
        let u_diff : Fin (k₁ n + k₂ n) → ZMod p := emb2 u₂ - emb1 u₁
        have hu_diff_ne : u_diff ≠ 0 := by
          intro h0
          have hsub : emb2 u₂ = emb1 u₁ := sub_eq_zero.mp h0
          apply hu₁0; funext j
          have := congrFun hsub ⟨j.val, by omega⟩
          have hnot : ¬ (k₁ n ≤ j.val) := not_le.mpr j.isLt
          simp [emb1, emb2, j.isLt, hnot] at this
          exact this.symm
        have hba_eq : (fun j : Fin n => evalMat M (emb2 u₂) j - evalMat M (emb1 u₁) j) =
            evalMat M u_diff := by
          have h1 : evalMat M (u_diff + emb1 u₁) = evalMat M u_diff + evalMat M (emb1 u₁) :=
            evalMat_add M u_diff (emb1 u₁)
          rw [sub_add_cancel] at h1
          funext j
          have hj := congrFun h1 j
          exact (eq_sub_of_add_eq hj.symm).symm
        have hprod_pos : 0 < ∏ j : Fin n, kernelC t ((evalMat M (emb2 u₂) j).val - (evalMat M (emb1 u₁) j).val) :=
          Finset.prod_pos fun j _ => hC_pos _
        rw [← two_rpow_log2 hprod_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [log2_prod Finset.univ (fun j => kernelC t ((evalMat M (emb2 u₂) j).val - (evalMat M (emb1 u₁) j).val)) (fun j _ => hC_pos _)]
        have hsum_eq : ∑ j : Fin n, log2 (kernelC t ((evalMat M (emb2 u₂) j).val - (evalMat M (emb1 u₁) j).val)) =
            ∑ α : H, (typeCount (evalMat M u_diff) α : ℝ) * log2 (kernelC t α.val) := by
          have hpt : ∀ j : Fin n, log2 (kernelC t ((evalMat M (emb2 u₂) j).val - (evalMat M (emb1 u₁) j).val)) =
              ∑ α : H, if evalMat M u_diff j = α then log2 (kernelC t α.val) else 0 := fun j => by
            have hval : (evalMat M u_diff j).val = (evalMat M (emb2 u₂) j).val - (evalMat M (emb1 u₁) j).val := by
              rw [← congrFun hba_eq j]; rfl
            rw [Finset.sum_eq_single (evalMat M u_diff j)]
            · simp [hval]
            · intro α _ hne; simp [hne.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hpt]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
        rw [hsum_eq]
        have hdiff : ∑ α : H, ((typeCount (evalMat M u_diff) α : ℝ) / (n : ℝ) - 1 / h) *
            log2 (kernelC t α.val) ≤ h * L * δ := by
          calc ∑ α : H, ((typeCount (evalMat M u_diff) α : ℝ) / (n : ℝ) - 1 / h) * log2 (kernelC t α.val)
              ≤ ∑ α : H, |((typeCount (evalMat M u_diff) α : ℝ) / (n : ℝ)) - 1 / h| * |log2 (kernelC t α.val)| :=
                Finset.sum_le_sum fun α _ => by rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ _α : H, δ * L :=
                Finset.sum_le_sum fun α _ =>
                  mul_le_mul (hM_freq u_diff hu_diff_ne α) (hLC α) (abs_nonneg _) hδ_pos.le
            _ = h * L * δ := by simp [Finset.sum_const, nsmul_eq_mul, h]; ring
        have hJ_sum : ∑ α : H, (1 / h) * log2 (kernelC t α.val) = -groupJ t H := by
          unfold groupJ; rw [← Finset.mul_sum]; ring
        have heq_s : (n : ℝ) * ∑ α : H, ((typeCount (evalMat M u_diff) α : ℝ) / (n : ℝ) - 1 / h) *
            log2 (kernelC t α.val) =
            (∑ α : H, (typeCount (evalMat M u_diff) α : ℝ) * log2 (kernelC t α.val)) -
            (n : ℝ) * (-groupJ t H) := by
          rw [← hJ_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => by field_simp [hn_pos_real.ne']
        nlinarith
      calc S3 ≤ ∑ a ∈ D1_nz, ∑ b ∈ D2_nz,
              (2 : ℝ) ^ (4 * (n : ℝ) * q * h * L * δ) * (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - h * L * δ)) :=
            le_trans hS3_reord (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_left (hC_prod_bound a ha b hb) (by positivity))
        _ = (D1_nz.card : ℝ) * (D2_nz.card : ℝ) *
              (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [← Real.rpow_add two_pos]
            have hexp : 4 * (n : ℝ) * q * h * L * δ + -(n : ℝ) * (groupJ t H - h * L * δ) =
                -(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ) := by ring
            rw [hexp]; ring
        _ ≤ (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) *
              (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ)) := by
            gcongr
            · exact le_trans hD1_card (hk₁_le n)
            · exact le_trans hD2_card (hk₂_le n)
        _ = 16 * (p : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - s - (4 * q * h + h) * L * δ)) := by
            have hrp : (2 : ℝ) ^ ((n : ℝ) * r₁) * (2 : ℝ) ^ ((n : ℝ) * r₂) *
                (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ)) =
                (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - s - (4 * q * h + h) * L * δ)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
            calc (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₁)) * (4 * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r₂)) *
                  (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ))
                = 16 * (p : ℝ) ^ 2 * ((2 : ℝ) ^ ((n : ℝ) * r₁) * (2 : ℝ) ^ ((n : ℝ) * r₂) *
                    (2 : ℝ) ^ (-(n : ℝ) * (groupJ t H - (4 * q * h + h) * L * δ))) := by ring
              _ = _ := by rw [hrp]
        _ ≤ 16 * (p : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
            have hminJ : min (E1Group P H) (E2Group P H) ≤ groupJ t H := le_trans (min_le_left _ _) hE1_le_J
            have : E_tgt ≤ groupJ t H - s - (4 * q * h + h) * L * δ := by
              dsimp only [E_tgt]; linarith
            nlinarith
    -- Combine `S1 + S2 + S3 ≤ C_pre * 2^(-n * E_tgt)`
    calc swMinError P n M₁ M₂ ≤ S1 + S2 + S3 := le_trans hmap_le (by linarith)
      _ ≤ 4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) +
          4 * (p : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) +
          16 * (p : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by linarith
      _ = C_pre * (2 : ℝ) ^ (-(n : ℝ) * E_tgt) := by dsimp only [C_pre]; ring
  -- Convert `∀ᶠ n, swMinError ≤ C_pre * 2^(-n * E_tgt)` to `E_tgt ≤ slepianWolfErrorExponent`
  exact slepianWolfErrorExponent_ge_of_eventually_le P hP_pos hR₁_pos.le hR₂_pos.le
    (by linarith) hCpre_pos (hbound_ev.mono fun _ h => h.2)

/-- **Theorem 2(a) corner corollary:** for any nontrivial subgroup `H ≤ G`,
    `min (E1Group P H) (E2Group P H) ≤ swCornerLimit P`. -/
theorem thm2a_corner_lower_bound
    (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (u v t : ElemAbelian p m → ℝ)
    (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y) (ht : ∀ z, 0 < t z)
    (hsum_logu : ∑ x : ElemAbelian p m, log2 (u x) = 0)
    (hsum_logv : ∑ y : ElemAbelian p m, log2 (v y) = 0)
    (hP : ∀ x y, P.pmf (x, y) = u x * v y * t (y - x))
    (H : AddSubgroup (ElemAbelian p m)) [Fintype H] [DecidableEq H]
    (hH : 2 ≤ Fintype.card H) :
    min (E1Group P H) (E2Group P H) ≤ swCornerLimit P := by
  let G := ElemAbelian p m
  haveI : Nonempty G := ⟨0⟩
  haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  set q := (Fintype.card G : ℝ)
  set h := (Fintype.card H : ℝ)
  set L := groupLP P u v t H
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hh_ge2 : (2 : ℝ) ≤ h := Nat.cast_le.mpr hH
  have hlogh_pos : 0 < log2 h := by
    unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  have hh_le_q : h ≤ q := Nat.cast_le.mpr (Fintype.card_subtype_le (· ∈ H))
  have hlogh_le_logq : log2 h ≤ log2 q := log2_le_log2 (by linarith) hh_le_q
  have hP_pos : ∀ x y : G, 0 < P.pmf (x, y) := fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _)
  have hL_nn : 0 ≤ L := by
    unfold L groupLP
    exact le_trans (abs_nonneg _) (le_trans (Finset.le_sup' (fun x : G => |log2 (u x)|) (Finset.mem_univ 0))
      (le_max_left _ _))
  -- For every `ε > 0`, pick `r > 0` small enough that `2r + (4qh + h) L √(2r) ≤ ε` and `2r < log2 h`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := (4 * q * h + h) * L
  have hc_nn : 0 ≤ c := by positivity
  set s0 := min (log2 h / 2) (min (ε / 2) ((ε / (2 * (c + 1))) ^ 2))
  have hs0_pos : 0 < s0 := by
    refine lt_min (by linarith) (lt_min (by linarith) (sq_pos_of_pos (div_pos hε (by positivity))))
  have hs0_lt : s0 < log2 h := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_pos : 0 < s0 / 2 := by linarith
  have hdef := thm2a_scaled_additive_deficit P u v t hu hv ht hsum_logu hsum_logv hP H hH hr_pos hr_pos
    (by linarith : s0 / 2 + s0 / 2 < log2 h)
  have hsub_le : s0 / 2 + s0 / 2 + c * Real.sqrt (s0 / 2 + s0 / 2) ≤ ε := by
    have hs_eq : s0 / 2 + s0 / 2 = s0 := by ring
    rw [hs_eq]
    have h1 : s0 ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : Real.sqrt s0 ≤ ε / (2 * (c + 1)) := by
      have hsq : s0 ≤ (ε / (2 * (c + 1))) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have h3 : c * Real.sqrt s0 ≤ ε / 2 := by
      calc c * Real.sqrt s0 ≤ c * (ε / (2 * (c + 1))) := mul_le_mul_of_nonneg_left h2 hc_nn
        _ ≤ (c + 1) * (ε / (2 * (c + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < c + 1).ne']
    linarith
  have hle_cor : slepianWolfErrorExponent P (log2 q - s0 / 2) (log2 q - s0 / 2) ≤ swCornerLimit P := by
    unfold swCornerLimit
    have hbdd : BddAbove {v : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ R₁ < log2 (Fintype.card G : ℝ) ∧
        0 ≤ R₂ ∧ R₂ < log2 (Fintype.card G : ℝ) ∧ v = slepianWolfErrorExponent P R₁ R₂} := by
      set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : G × G => P.pmf p)
      refine ⟨-log2 pmin, ?_⟩
      rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
      exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hP_pos hR₁0 hR₁lt)
        (siErrorExponent_le_neg_log_min P hP_pos hR₁0 hR₁lt)
    refine le_csSup hbdd ?_
    exact ⟨log2 q - s0 / 2, log2 q - s0 / 2, by linarith, by linarith, by linarith, by linarith, rfl⟩
  linarith

/-- **Theorem 2(a) `H = G` equality clause:** for a scaled-additive source on `G = 𝔽_p^m`
    with `|G| ≥ 2`, if both conditional channels satisfy `C[f](U_G) = f(U_G)` (with
    `ZeroRateCCConverse` on both channels), then `swCornerLimit P = min (E1Star P) (E2Star P)`. -/
theorem thm2a_corner_exact_full_group
    (P : ProbDist (ElemAbelian p m × ElemAbelian p m))
    (u v t : ElemAbelian p m → ℝ)
    (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y) (ht : ∀ z, 0 < t z)
    (hsum_logu : ∑ x : ElemAbelian p m, log2 (u x) = 0)
    (hsum_logv : ∑ y : ElemAbelian p m, log2 (v y) = 0)
    (hP : ∀ x y, P.pmf (x, y) = u x * v y * t (y - x))
    (hG : 2 ≤ Fintype.card (ElemAbelian p m))
    (hccX : ZeroRateCCConverse
      (condChannelYgivenX P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _))
      ProbDist.uniform)
    (hccY : ZeroRateCCConverse
      (condChannelXgivenY P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _))
      ProbDist.uniform)
    (hconcX : concaveEnvelope
      (channelQuadForm (condChannelYgivenX P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _)))
      ProbDist.uniform =
      channelQuadForm (condChannelYgivenX P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _))
      ProbDist.uniform)
    (hconcY : concaveEnvelope
      (channelQuadForm (condChannelXgivenY P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _)))
      ProbDist.uniform =
      channelQuadForm (condChannelXgivenY P fun x y => by rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _))
      ProbDist.uniform) :
    swCornerLimit P = min (E1Star P) (E2Star P) := by
  let G := ElemAbelian p m
  haveI : Nonempty G := ⟨0⟩
  have hP_pos : ∀ x y : G, 0 < P.pmf (x, y) := fun x y => by
    rw [hP]; exact mul_pos (mul_pos (hu x) (hv y)) (ht _)
  have htop_card_eq : Fintype.card (⊤ : AddSubgroup G) = Fintype.card G :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have htop_card : 2 ≤ Fintype.card (⊤ : AddSubgroup G) := by rw [htop_card_eq]; exact hG
  have hq_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE1_eq : E1Group P ⊤ = E1Star P := by
    unfold E1Group E1Star sourceQuadFormX sourceBhattDistX
    rw [htop_card_eq]
    have hsum_eq : (∑ x : G, ∑ a : (⊤ : AddSubgroup G), log2 (bhattKernelX P x (x + a.val))) =
        ∑ x : G, ∑ x' : G, log2 (bhattKernelX P x x') := by
      refine Finset.sum_congr rfl fun x _ => ?_
      let eShift : (⊤ : AddSubgroup G) ≃ G :=
        (Equiv.subtypeUnivEquiv (fun g : G => AddSubgroup.mem_top g)).trans (Equiv.addLeft x)
      exact Fintype.sum_equiv eShift _ _ (fun _ => rfl)
    rw [hsum_eq]
    simp only [ProbDist.uniform]
    have hpush : (∑ x : G, ∑ x' : G, (1 / (Fintype.card G : ℝ)) * (1 / (Fintype.card G : ℝ)) *
        -log2 (bhattKernelX P x x')) =
        -(1 / ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))) *
          ∑ x : G, ∑ x' : G, log2 (bhattKernelX P x x') := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; field_simp [hq_pos.ne']
    linarith
  have hE2_eq : E2Group P ⊤ = E2Star P := by
    unfold E2Group E2Star E1Star sourceQuadFormX sourceBhattDistX
    rw [htop_card_eq]
    have hsum_eq : (∑ y : G, ∑ b : (⊤ : AddSubgroup G), log2 (bhattKernelY P y (y + b.val))) =
        ∑ y : G, ∑ y' : G, log2 (bhattKernelX (swapDist P) y y') := by
      refine Finset.sum_congr rfl fun y _ => ?_
      let eShift : (⊤ : AddSubgroup G) ≃ G :=
        (Equiv.subtypeUnivEquiv (fun g : G => AddSubgroup.mem_top g)).trans (Equiv.addLeft y)
      exact Fintype.sum_equiv eShift _ _ (fun _ => rfl)
    rw [hsum_eq]
    simp only [ProbDist.uniform]
    have hpush : (∑ y : G, ∑ y' : G, (1 / (Fintype.card G : ℝ)) * (1 / (Fintype.card G : ℝ)) *
        -log2 (bhattKernelX (swapDist P) y y')) =
        -(1 / ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))) *
          ∑ y : G, ∑ y' : G, log2 (bhattKernelX (swapDist P) y y') := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; field_simp [hq_pos.ne']
    linarith
  have hlb : min (E1Star P) (E2Star P) ≤ swCornerLimit P := by
    rw [← hE1_eq, ← hE2_eq]
    exact thm2a_corner_lower_bound P u v t hu hv ht hsum_logu hsum_logv hP ⊤ htop_card
  have hhat1 : hatE1 P = E1Star P := by
    have h := lem_envelope_equiv P hP_pos
    rw [h.1, h.2, hconcX]
  have hhat2 : hatE2 P = E2Star P := by
    have h := lem_envelope_equiv (swapDist P) (fun y x => hP_pos x y)
    unfold hatE2 E2Star
    rw [h.1, h.2]; exact congrArg (klDivergence ProbDist.uniform (swapDist P).fst + ·) hconcY
  have hlogG_pos : 0 < log2 (Fintype.card G : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hG
    unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  have hub : swCornerLimit P ≤ min (E1Star P) (E2Star P) := by
    rw [← hhat1, ← hhat2]
    unfold swCornerLimit
    refine csSup_le ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, hlogG_pos, le_rfl, hlogG_pos, rfl⟩ ?_
    rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, hR₂lt, rfl⟩
    refine le_min ?_ ?_
    · exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hP_pos hR₁0 hR₁lt)
        (thm1a_general_si P hP_pos hccX hR₁0 hR₁lt)
    · have h2 := le_trans
        (slepianWolfErrorExponent_le_siErrorExponent (swapDist P) (fun y x => hP_pos x y) (R₂ := R₁) hR₂0 hR₂lt)
        (thm1a_general_si (swapDist P) (fun y x => hP_pos x y) hccY hR₂0 hR₂lt)
      rwa [slepianWolfErrorExponent_swap] at h2
  exact le_antisymm hub hlb

end ScaledAdditive

/-! ### Theorem 2(b): Complete Binary Characterization -/

/-- Closed-form formula for `E1Star P` on a strictly positive binary source `Fin 2 × Fin 2`. -/
lemma E1Star_binary_formula (P : ProbDist (Fin 2 × Fin 2))
    (hP_pos : ∀ x y, 0 < P.pmf (x, y)) :
    E1Star P = -(1 / 2) * log2 (4 * Real.sqrt (P.fst.pmf 0 * P.fst.pmf 1) * bhattKernelX P 0 1) := by
  have hPX0 : 0 < P.fst.pmf 0 := by
    unfold ProbDist.fst; exact Finset.sum_pos (fun y _ => hP_pos 0 y) Finset.univ_nonempty
  have hPX1 : 0 < P.fst.pmf 1 := by
    unfold ProbDist.fst; exact Finset.sum_pos (fun y _ => hP_pos 1 y) Finset.univ_nonempty
  have hKX01 : 0 < bhattKernelX P 0 1 :=
    Finset.sum_pos (fun y _ => Real.sqrt_pos.mpr (mul_pos (hP_pos 0 y) (hP_pos 1 y))) Finset.univ_nonempty
  have hKX00 : bhattKernelX P 0 0 = P.fst.pmf 0 := by
    unfold bhattKernelX ProbDist.fst
    refine Finset.sum_congr rfl fun y _ => Real.sqrt_mul_self (P.nonneg _)
  have hKX11 : bhattKernelX P 1 1 = P.fst.pmf 1 := by
    unfold bhattKernelX ProbDist.fst
    refine Finset.sum_congr rfl fun y _ => Real.sqrt_mul_self (P.nonneg _)
  have hKX10 : bhattKernelX P 1 0 = bhattKernelX P 0 1 := by
    unfold bhattKernelX; refine Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  unfold E1Star sourceQuadFormX sourceBhattDistX
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, ProbDist.uniform,
    log2_two, hKX00, hKX11, hKX10]
  have hprod_pos : 0 < 4 * Real.sqrt (P.fst.pmf 0 * P.fst.pmf 1) * bhattKernelX P 0 1 := by positivity
  rw [log2_mul (by positivity) hKX01, log2_mul (by norm_num) (Real.sqrt_pos.mpr (mul_pos hPX0 hPX1)),
    log2_sqrt (mul_nonneg hPX0.le hPX1.le), log2_mul hPX0 hPX1]
  have hlog4 : log2 4 = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, log2_two_rpow]
  rw [hlog4]
  ring

/-- Closed-form formula for `E2Star P` on a strictly positive binary source `Fin 2 × Fin 2`. -/
lemma E2Star_binary_formula (P : ProbDist (Fin 2 × Fin 2))
    (hP_pos : ∀ x y, 0 < P.pmf (x, y)) :
    E2Star P = -(1 / 2) * log2 (4 * Real.sqrt (P.snd.pmf 0 * P.snd.pmf 1) * bhattKernelY P 0 1) := by
  have hswap := E1Star_binary_formula (swapDist P) (fun y x => hP_pos x y)
  have hE : E2Star P = E1Star (swapDist P) := rfl
  have hfst : (swapDist P).fst.pmf 0 = P.snd.pmf 0 ∧ (swapDist P).fst.pmf 1 = P.snd.pmf 1 :=
    ⟨rfl, rfl⟩
  have hK : bhattKernelX (swapDist P) 0 1 = bhattKernelY P 0 1 := rfl
  rw [hE, hswap, hfst.1, hfst.2, hK]

/-- **Theorem 2(b) (Exact high-rate corner for every strictly positive binary source).** -/
theorem thm2b_binary_exact (P : ProbDist (Fin 2 × Fin 2))
    (hP_pos : ∀ x y, 0 < P.pmf (x, y)) :
    swCornerLimit P = min (E1Star P) (E2Star P) := by
  -- Upper bound from Theorem 1(a) binary converse
  have h_ub : swCornerLimit P ≤ min (E1Star P) (E2Star P) := by
    unfold swCornerLimit
    refine csSup_le ?_ ?_
    · exact ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, by simp [log2_two], le_rfl, by simp [log2_two], rfl⟩
    · rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, hR₂lt, rfl⟩
      refine le_min (thm1a_binary_sw P hP_pos (Fintype.card_fin 2) hR₁0 hR₁lt) ?_
      have h2 := thm1a_binary_sw (swapDist P) (fun y x => hP_pos x y) (Fintype.card_fin 2) (R₂ := R₁) hR₂0 hR₂lt
      rwa [slepianWolfErrorExponent_swap] at h2
  -- Lower bound: transport `P` to `ElemAbelian 2 1` (`Fin 1 → ZMod 2`) and factor as `u x * v y * t (y - x)`
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := ElemAbelian 2 1
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    rcases z with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  let eG : Fin 2 ≃ G :=
    { toFun := fun i _ => if i = 0 then 0 else 1
      invFun := fun g => if g 0 = 0 then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := fun g => by
        funext j; fin_cases j
        rcases hz2 (g 0) with h0 | h1
        · simp [h0]
        · simp [h1] }
  let PG : ProbDist (G × G) :=
    { pmf := fun xy => P.pmf (eG.symm xy.1, eG.symm xy.2)
      nonneg := fun xy => P.nonneg _
      sum_one := by
        rw [Fintype.sum_equiv (Equiv.prodCongr eG.symm eG.symm)
          (fun xy => P.pmf (eG.symm xy.1, eG.symm xy.2)) P.pmf (fun _ => rfl)]
        exact P.sum_one }
  -- Explicit scaled-additive factorization on `G`:
  set p00 := P.pmf (0, 0); set p01 := P.pmf (0, 1); set p10 := P.pmf (1, 0); set p11 := P.pmf (1, 1)
  have hp00 : 0 < p00 := hP_pos 0 0
  have hp01 : 0 < p01 := hP_pos 0 1
  have hp10 : 0 < p10 := hP_pos 1 0
  have hp11 : 0 < p11 := hP_pos 1 1
  set u0 := ((p00 * p01) / (p10 * p11)) ^ ((1 : ℝ) / 4)
  set v0 := ((p00 * p10) / (p01 * p11)) ^ ((1 : ℝ) / 4)
  let u : G → ℝ := fun x => if eG.symm x = 0 then u0 else u0⁻¹
  let v : G → ℝ := fun y => if eG.symm y = 0 then v0 else v0⁻¹
  let t : G → ℝ := fun z => if eG.symm z = 0 then Real.sqrt (p00 * p11) else Real.sqrt (p01 * p10)
  have hu0 : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
  have hv0 : 0 < v0 := Real.rpow_pos_of_pos (by positivity) _
  have hu : ∀ x : G, 0 < u x := fun x => by dsimp [u]; split_ifs <;> positivity
  have hv : ∀ y : G, 0 < v y := fun y => by dsimp [v]; split_ifs <;> positivity
  have ht : ∀ z : G, 0 < t z := fun z => by dsimp [t]; split_ifs <;> positivity
  have hlog2_inv : ∀ a : ℝ, log2 a⁻¹ = -log2 a := fun a => by unfold log2; rw [Real.log_inv, neg_div]
  have hsum_u : ∑ x : G, log2 (u x) = 0 := by
    rw [Fintype.sum_equiv eG.symm _ (fun i : Fin 2 => log2 (if i = 0 then u0 else u0⁻¹)) (fun _ => rfl)]
    rw [Fin.sum_univ_two]
    change log2 (if (0 : Fin 2) = 0 then u0 else u0⁻¹) + log2 (if (1 : Fin 2) = 0 then u0 else u0⁻¹) = 0
    rw [if_pos rfl, if_neg (by decide), hlog2_inv]; ring
  have hsum_v : ∑ y : G, log2 (v y) = 0 := by
    rw [Fintype.sum_equiv eG.symm _ (fun i : Fin 2 => log2 (if i = 0 then v0 else v0⁻¹)) (fun _ => rfl)]
    rw [Fin.sum_univ_two]
    change log2 (if (0 : Fin 2) = 0 then v0 else v0⁻¹) + log2 (if (1 : Fin 2) = 0 then v0 else v0⁻¹) = 0
    rw [if_pos rfl, if_neg (by decide), hlog2_inv]; ring
  have hPG_fac : ∀ x y : G, PG.pmf (x, y) = u x * v y * t (y - x) := by
    intro x y
    obtain ⟨i, rfl⟩ := eG.surjective x
    obtain ⟨j, rfl⟩ := eG.surjective y
    have hsym_e : ∀ a : Fin 2, eG.symm (eG a) = a := eG.symm_apply_apply
    have hdiff0 : eG.symm (eG j - eG i) = 0 ↔ i = j := by
      have h00 : eG.symm (eG 0 - eG 0) = 0 := by
        change (if (0 - 0 : ZMod 2) = 0 then (0 : Fin 2) else 1) = 0; simp
      have h01 : eG.symm (eG 1 - eG 0) ≠ 0 := by
        change (if (1 - 0 : ZMod 2) = 0 then (0 : Fin 2) else 1) ≠ 0; simp
      have h10 : eG.symm (eG 0 - eG 1) ≠ 0 := by
        change (if (0 - 1 : ZMod 2) = 0 then (0 : Fin 2) else 1) ≠ 0; simp
      have h11 : eG.symm (eG 1 - eG 1) = 0 := by
        change (if (1 - 1 : ZMod 2) = 0 then (0 : Fin 2) else 1) = 0; simp
      fin_cases i <;> fin_cases j
      · exact ⟨fun _ => rfl, fun _ => h00⟩
      · exact ⟨fun h => absurd h h01, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h h10, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ => h11⟩
    fin_cases i <;> fin_cases j
    · -- (0, 0)
      have hd : eG.symm (eG 0 - eG 0) = 0 := hdiff0.mpr rfl
      change P.pmf (eG.symm (eG 0), eG.symm (eG 0)) =
        (if eG.symm (eG 0) = 0 then u0 else u0⁻¹) * (if eG.symm (eG 0) = 0 then v0 else v0⁻¹) *
        (if eG.symm (eG 0 - eG 0) = 0 then Real.sqrt (p00 * p11) else Real.sqrt (p01 * p10))
      rw [hsym_e 0, hd]; simp only [↓reduceIte]
      have huv : u0 * v0 = (p00 / p11) ^ ((1 : ℝ) / 2) := by
        dsimp only [u0, v0]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hfrac : p00 * p01 / (p10 * p11) * (p00 * p10 / (p01 * p11)) = (p00 / p11) ^ 2 := by
          field_simp [hp01.ne', hp10.ne', hp11.ne']
        rw [hfrac, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [huv, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
      have h2 : p00 / p11 * (p00 * p11) = p00 ^ 2 := by field_simp [hp11.ne']
      rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp00.le]
    · -- (0, 1)
      have hd : eG.symm (eG 1 - eG 0) ≠ 0 := by intro h; exact absurd (hdiff0.mp h) (by decide)
      change P.pmf (eG.symm (eG 0), eG.symm (eG 1)) =
        (if eG.symm (eG 0) = 0 then u0 else u0⁻¹) * (if eG.symm (eG 1) = 0 then v0 else v0⁻¹) *
        (if eG.symm (eG 1 - eG 0) = 0 then Real.sqrt (p00 * p11) else Real.sqrt (p01 * p10))
      rw [hsym_e 0, hsym_e 1, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg hd]
      have huv : u0 * v0⁻¹ = (p01 / p10) ^ ((1 : ℝ) / 2) := by
        dsimp only [u0, v0]
        rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
        have hfrac : p00 * p01 / (p10 * p11) * (p00 * p10 / (p01 * p11))⁻¹ = (p01 / p10) ^ 2 := by
          field_simp [hp00.ne', hp01.ne', hp10.ne', hp11.ne']
        rw [hfrac, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [huv, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
      have h2 : p01 / p10 * (p01 * p10) = p01 ^ 2 := by field_simp [hp10.ne']
      rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp01.le]
    · -- (1, 0)
      have hd : eG.symm (eG 0 - eG 1) ≠ 0 := by intro h; exact absurd (hdiff0.mp h) (by decide)
      change P.pmf (eG.symm (eG 1), eG.symm (eG 0)) =
        (if eG.symm (eG 1) = 0 then u0 else u0⁻¹) * (if eG.symm (eG 0) = 0 then v0 else v0⁻¹) *
        (if eG.symm (eG 0 - eG 1) = 0 then Real.sqrt (p00 * p11) else Real.sqrt (p01 * p10))
      rw [hsym_e 1, hsym_e 0, if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos rfl, if_neg hd]
      have huv : u0⁻¹ * v0 = (p10 / p01) ^ ((1 : ℝ) / 2) := by
        dsimp only [u0, v0]
        rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
        have hfrac : (p00 * p01 / (p10 * p11))⁻¹ * (p00 * p10 / (p01 * p11)) = (p10 / p01) ^ 2 := by
          field_simp [hp00.ne', hp01.ne', hp10.ne', hp11.ne']
        rw [hfrac, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [huv, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
      have h2 : p10 / p01 * (p01 * p10) = p10 ^ 2 := by field_simp [hp01.ne']
      rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp10.le]
    · -- (1, 1)
      have hd : eG.symm (eG 1 - eG 1) = 0 := hdiff0.mpr rfl
      change P.pmf (eG.symm (eG 1), eG.symm (eG 1)) =
        (if eG.symm (eG 1) = 0 then u0 else u0⁻¹) * (if eG.symm (eG 1) = 0 then v0 else v0⁻¹) *
        (if eG.symm (eG 1 - eG 1) = 0 then Real.sqrt (p00 * p11) else Real.sqrt (p01 * p10))
      rw [hsym_e 1, if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos hd]
      have huv : u0⁻¹ * v0⁻¹ = (p11 / p00) ^ ((1 : ℝ) / 2) := by
        dsimp only [u0, v0]
        rw [← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        have hfrac : (p00 * p01 / (p10 * p11))⁻¹ * (p00 * p10 / (p01 * p11))⁻¹ = (p11 / p00) ^ 2 := by
          field_simp [hp00.ne', hp01.ne', hp10.ne', hp11.ne']
        rw [hfrac, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [huv, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
      have h2 : p11 / p00 * (p00 * p11) = p11 ^ 2 := by field_simp [hp00.ne']
      rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp11.le]
  -- Apply Theorem 2(a) with `H = ⊤` on `PG`
  have htop_card : 2 ≤ Fintype.card (⊤ : AddSubgroup G) := by
    have : Fintype.card (⊤ : AddSubgroup G) = Fintype.card G :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
    rw [this]; simp [G, ElemAbelian]
  have hlb_G := thm2a_corner_lower_bound PG u v t hu hv ht hsum_u hsum_v hPG_fac ⊤ htop_card
  -- Relate `E1Group PG ⊤ = E1Star P`, `E2Group PG ⊤ = E2Star P`, and `swCornerLimit PG = swCornerLimit P`
  have hE1_eq : E1Group PG ⊤ = E1Star P := by
    unfold E1Group E1Star sourceQuadFormX sourceBhattDistX
    have hcardG : Fintype.card G = 2 := by simp [G, ElemAbelian]
    have hcardT : Fintype.card (⊤ : AddSubgroup G) = 2 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x : G => AddSubgroup.mem_top x))]; exact hcardG
    rw [hcardG, hcardT, Fintype.card_fin]
    have hsum_eq : (∑ x : G, ∑ a : (⊤ : AddSubgroup G), log2 (bhattKernelX PG x (x + a.val))) =
        ∑ i : Fin 2, ∑ j : Fin 2, log2 (bhattKernelX P i j) := by
      rw [Fintype.sum_equiv eG.symm
        (fun x => ∑ a : (⊤ : AddSubgroup G), log2 (bhattKernelX PG x (x + a.val)))
        (fun i : Fin 2 => ∑ a : (⊤ : AddSubgroup G), log2 (bhattKernelX PG (eG i) (eG i + a.val)))
        (fun x => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      let eShift : (⊤ : AddSubgroup G) ≃ Fin 2 :=
        (Equiv.subtypeUnivEquiv (fun x : G => AddSubgroup.mem_top x)).trans ((Equiv.addLeft (eG i)).trans eG.symm)
      rw [Fintype.sum_equiv eShift
        (fun a : (⊤ : AddSubgroup G) => log2 (bhattKernelX PG (eG i) (eG i + a.val)))
        (fun j : Fin 2 => log2 (bhattKernelX P i j)) ?_]
      intro a
      congr 1
      unfold bhattKernelX
      rw [Fintype.sum_equiv eG.symm
        (fun y : G => Real.sqrt (PG.pmf (eG i, y) * PG.pmf (eG i + a.val, y)))
        (fun y : Fin 2 => Real.sqrt (P.pmf (i, y) * P.pmf (eShift a, y))) ?_]
      intro y
      simp [PG, eShift]
    rw [hsum_eq]
    simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
    have hsum_push : (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * ((1 / 2 : ℝ) * -log2 (bhattKernelX P i j))) =
        -(1 / (2 * 2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2, log2 (bhattKernelX P i j) := by
      simp_rw [← mul_assoc, ← Finset.mul_sum, Finset.sum_neg_distrib]; ring
    have hsum_push' : (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) * -log2 (bhattKernelX P i j)) =
        -(1 / (2 * 2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2, log2 (bhattKernelX P i j) := by
      simpa [mul_assoc] using hsum_push
    linarith
  have hE2_eq : E2Group PG ⊤ = E2Star P := by
    unfold E2Group E2Star E1Star sourceQuadFormX sourceBhattDistX
    have hcardG : Fintype.card G = 2 := by simp [G, ElemAbelian]
    have hcardT : Fintype.card (⊤ : AddSubgroup G) = 2 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x : G => AddSubgroup.mem_top x))]; exact hcardG
    rw [hcardG, hcardT, Fintype.card_fin]
    have hsum_eq : (∑ y : G, ∑ b : (⊤ : AddSubgroup G), log2 (bhattKernelY PG y (y + b.val))) =
        ∑ i : Fin 2, ∑ j : Fin 2, log2 (bhattKernelX (swapDist P) i j) := by
      rw [Fintype.sum_equiv eG.symm
        (fun y => ∑ b : (⊤ : AddSubgroup G), log2 (bhattKernelY PG y (y + b.val)))
        (fun i : Fin 2 => ∑ b : (⊤ : AddSubgroup G), log2 (bhattKernelY PG (eG i) (eG i + b.val)))
        (fun y => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      let eShift : (⊤ : AddSubgroup G) ≃ Fin 2 :=
        (Equiv.subtypeUnivEquiv (fun x : G => AddSubgroup.mem_top x)).trans ((Equiv.addLeft (eG i)).trans eG.symm)
      rw [Fintype.sum_equiv eShift
        (fun b : (⊤ : AddSubgroup G) => log2 (bhattKernelY PG (eG i) (eG i + b.val)))
        (fun j : Fin 2 => log2 (bhattKernelX (swapDist P) i j)) ?_]
      intro b
      congr 1
      unfold bhattKernelY bhattKernelX swapDist
      rw [Fintype.sum_equiv eG.symm
        (fun x : G => Real.sqrt (PG.pmf (x, eG i) * PG.pmf (x, eG i + b.val)))
        (fun x : Fin 2 => Real.sqrt (P.pmf (x, i) * P.pmf (x, eShift b))) ?_]
      intro x
      simp [PG, eShift]
    rw [hsum_eq]
    simp only [ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
    have hsum_push' : (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) * -log2 (bhattKernelX (swapDist P) i j)) =
        -(1 / (2 * 2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2, log2 (bhattKernelX (swapDist P) i j) := by
      simp_rw [← Finset.mul_sum, Finset.sum_neg_distrib]; ring
    linarith
  have hcor_eq : swCornerLimit PG = swCornerLimit P := by
    -- `swMinError PG n M₁ M₂ = swMinError P n M₁ M₂` by relabeling along `eG`
    have hmin_eq : ∀ n M₁ M₂, swMinError PG n M₁ M₂ = swMinError P n M₁ M₂ := fun n M₁ M₂ => by
      unfold swMinError
      congr 1; ext v; constructor
      · rintro ⟨f, g, d, rfl⟩
        refine ⟨fun x => f (eG ∘ x), fun y => g (eG ∘ y),
          fun m => (eG.symm ∘ (d m).1, eG.symm ∘ (d m).2), ?_⟩
        unfold swCodeError
        rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ => eG.symm) _ _ ?_]
        intro xG
        rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ => eG.symm) _ _ ?_]
        intro yG
        have hcomp_x : (eG ∘ fun i => eG.symm (xG i)) = xG := by funext i; simp
        have hcomp_y : (eG ∘ fun i => eG.symm (yG i)) = yG := by funext i; simp
        have hprob : (∏ i : Fin n, PG.pmf (xG i, yG i)) = ∏ i : Fin n, P.pmf (eG.symm (xG i), eG.symm (yG i)) := rfl
        have hneq : (d (f xG, g yG) ≠ (xG, yG)) ↔
            ((eG.symm ∘ (d (f (eG ∘ fun i => eG.symm (xG i)), g (eG ∘ fun i => eG.symm (yG i)))).1,
              eG.symm ∘ (d (f (eG ∘ fun i => eG.symm (xG i)), g (eG ∘ fun i => eG.symm (yG i)))).2) ≠
              (fun i => eG.symm (xG i), fun i => eG.symm (yG i))) := by
          rw [hcomp_x, hcomp_y]; constructor
          · intro h heq; apply h; apply Prod.ext <;> funext i
            · exact eG.symm.injective (congrFun (congrArg Prod.fst heq) i)
            · exact eG.symm.injective (congrFun (congrArg Prod.snd heq) i)
          · intro h heq; apply h; rw [heq]; rfl
        change (if d (f xG, g yG) ≠ (xG, yG) then ∏ i, PG.pmf (xG i, yG i) else 0) =
          (if (eG.symm ∘ (d (f (eG ∘ fun i => eG.symm (xG i)), g (eG ∘ fun i => eG.symm (yG i)))).1,
              eG.symm ∘ (d (f (eG ∘ fun i => eG.symm (xG i)), g (eG ∘ fun i => eG.symm (yG i)))).2) ≠
              (fun i => eG.symm (xG i), fun i => eG.symm (yG i)) then
            ∏ i, P.pmf (eG.symm (xG i), eG.symm (yG i)) else 0)
        by_cases hc : d (f xG, g yG) ≠ (xG, yG)
        · rw [if_pos hc, if_pos (hneq.mp hc)]
        · rw [if_neg hc, if_neg (mt hneq.mpr hc)]
      · rintro ⟨f, g, d, rfl⟩
        refine ⟨fun x => f (eG.symm ∘ x), fun y => g (eG.symm ∘ y),
          fun m => (eG ∘ (d m).1, eG ∘ (d m).2), ?_⟩
        unfold swCodeError
        rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ => eG.symm) _ _ ?_]
        intro xG
        rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ => eG.symm) _ _ ?_]
        intro yG
        have hprob : (∏ i : Fin n, PG.pmf (xG i, yG i)) = ∏ i : Fin n, P.pmf (eG.symm (xG i), eG.symm (yG i)) := rfl
        have hneq : ((eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).1,
              eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).2) ≠ (xG, yG)) ↔
            (d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i))) ≠
              (fun i => eG.symm (xG i), fun i => eG.symm (yG i))) := by
          constructor
          · intro h heq; apply h; apply Prod.ext <;> funext i
            · have hi := congrFun (congrArg Prod.fst heq) i
              change eG ((d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i)))).1 i) = xG i
              rw [hi, eG.apply_symm_apply]
            · have hi := congrFun (congrArg Prod.snd heq) i
              change eG ((d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i)))).2 i) = yG i
              rw [hi, eG.apply_symm_apply]
          · intro h heq; apply h; apply Prod.ext <;> funext i
            · have hi : eG ((d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i)))).1 i) = xG i :=
                congrFun (congrArg Prod.fst heq) i
              exact eG.injective (hi.trans (eG.apply_symm_apply (xG i)).symm)
            · have hi : eG ((d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i)))).2 i) = yG i :=
                congrFun (congrArg Prod.snd heq) i
              exact eG.injective (hi.trans (eG.apply_symm_apply (yG i)).symm)
        change (if (eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).1,
              eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).2) ≠ (xG, yG) then
            ∏ i, PG.pmf (xG i, yG i) else 0) =
          (if d (f (fun i => eG.symm (xG i)), g (fun i => eG.symm (yG i))) ≠
              (fun i => eG.symm (xG i), fun i => eG.symm (yG i)) then
            ∏ i, P.pmf (eG.symm (xG i), eG.symm (yG i)) else 0)
        by_cases hc : (eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).1,
            eG ∘ (d (f (eG.symm ∘ xG), g (eG.symm ∘ yG))).2) ≠ (xG, yG)
        · rw [if_pos hc, if_pos (hneq.mp hc)]
        · rw [if_neg hc, if_neg (mt hneq.mpr hc)]
    unfold swCornerLimit slepianWolfErrorExponent
    have hcardG : Fintype.card G = 2 := by simp [G, ElemAbelian]
    simp_rw [hmin_eq, hcardG, Fintype.card_fin]
  rw [hE1_eq, hE2_eq, hcor_eq] at hlb_G
  exact le_antisymm h_ub hlb_G

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner

