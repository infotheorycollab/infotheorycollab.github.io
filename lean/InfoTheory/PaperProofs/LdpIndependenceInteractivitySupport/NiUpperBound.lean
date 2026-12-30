import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.LdpProtocols
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Feasibility
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Public-Coin Non-Interactive Upper Bound (Upper Bound of Theorem 1)

Formalizes the public-coin non-interactive Rademacher Frobenius tester of Subsection III-A:
- Sharp Rademacher fourth-moment bound `E[(xᵀ D y)⁴] ≤ 9 ‖D‖_F⁴`
- Paley–Zygmund lower bound `P(|xᵀ D y| ≥ √(‖D‖_F² / 2)) ≥ 1 / 36`
- Warner's binary randomized response `ε`-LDP channel with `E[W̃ | W] = tanh(ε / 2) W`
- Clipped empirical mean concentration via Chebyshev's inequality across 300 disjoint groups
- Universal NI upper bound: `∃ C₁ > 0, ∀ k ≥ 2, ∀ feasible α ∈ (0, 1), ∀ ε ∈ (0, 1],
    ∃ n ≥ 1, AchievableNI k n α ε ∧ (n : ℝ) ≤ C₁ / (ε² R(k, α))`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Rademacher Fourth-Moment Bound and Paley–Zygmund -/

/-- Sign map `Bool → {-1, +1}`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by
  cases b <;> simp [radSign]

lemma sum_radSign : ∑ b : Bool, radSign b = 0 := by
  simp [radSign]

lemma sum_radSign_pow_three : ∑ b : Bool, (radSign b) ^ 3 = 0 := by
  rw [Fintype.sum_bool]; norm_num [radSign]

/-- 1D Rademacher second-moment identity:
    `∑_{x : Fin k → Bool} (∑_i u_i x_i)² = 2^k * ∑_i u_i²`. -/
lemma rademacher_second_moment {k : ℕ} (u : Fin k → ℝ) :
    ∑ x : Fin k → Bool, (∑ i : Fin k, u i * radSign (x i)) ^ 2 =
      (2 : ℝ) ^ k * ∑ i : Fin k, (u i) ^ 2 := by
  have hexp (x : Fin k → Bool) :
      (∑ i : Fin k, u i * radSign (x i)) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, u i * u j * (radSign (x i) * radSign (x j)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner (i : Fin k) :
      ∑ x : Fin k → Bool, ∑ j : Fin k, u i * u j * (radSign (x i) * radSign (x j)) =
        (2 : ℝ) ^ k * (u i) ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp_rw [← Finset.mul_sum, ← sq, radSign_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · intro j _ hne
      rw [← Finset.mul_sum]
      -- Flip coordinate i to show ∑_x radSign (x i) * radSign (x j) = 0
      let flip : Equiv.Perm (Fin k → Bool) :=
        { toFun := fun x => Function.update x i !(x i)
          invFun := fun x => Function.update x i !(x i)
          left_inv := fun x => by ext m; by_cases hm : m = i <;> simp [hm]
          right_inv := fun x => by ext m; by_cases hm : m = i <;> simp [hm] }
      have hneg : ∑ x : Fin k → Bool, radSign (x i) * radSign (x j) =
          -(∑ x : Fin k → Bool, radSign (x i) * radSign (x j)) := by
        conv_lhs => rw [← Equiv.sum_comp flip (fun x => radSign (x i) * radSign (x j))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
        cases x i <;> cases x j <;> simp [radSign]
      have h0 : ∑ x : Fin k → Bool, radSign (x i) * radSign (x j) = 0 := by linarith
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner, ← Finset.mul_sum]

/-- 1D Rademacher fourth-moment bound:
    `∑_{x : Fin k → Bool} (∑_i u_i x_i)⁴ ≤ 3 * 2^k * (∑_i u_i²)²`. -/
lemma rademacher_fourth_moment_1d {k : ℕ} (u : Fin k → ℝ) :
    ∑ x : Fin k → Bool, (∑ i : Fin k, u i * radSign (x i)) ^ 4 ≤
      3 * (2 : ℝ) ^ k * (∑ i : Fin k, (u i) ^ 2) ^ 2 := by
  classical
  -- Induction on k! Even cleaner than expanding 4-fold sums!
  induction k with
  | zero => simp
  | succ k ih =>
    -- Split Fin (k + 1) → Bool into (Bool × (Fin k → Bool)) via Fin.consEquiv
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨b, f⟩ => by ext <;> simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let a : ℝ := u 0
    let v : Fin k → ℝ := fun i => u i.succ
    have hsplit (b : Bool) (f : Fin k → Bool) :
        ∑ i : Fin (k + 1), u i * radSign (e (b, f) i) =
          a * radSign b + ∑ i : Fin k, v i * radSign (f i) := by
      rw [Fin.sum_univ_succ]; rfl
    simp_rw [hsplit]
    -- Sum over b : Bool cancels odd powers of (a * radSign b)!
    have hsum_b (f : Fin k → Bool) :
        ∑ b : Bool, (a * radSign b + ∑ i : Fin k, v i * radSign (f i)) ^ 4 =
          2 * a ^ 4 + 12 * a ^ 2 * (∑ i : Fin k, v i * radSign (f i)) ^ 2 +
            2 * (∑ i : Fin k, v i * radSign (f i)) ^ 4 := by
      simp only [Fintype.sum_bool, radSign, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [Finset.sum_comm]
    simp_rw [hsum_b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, rademacher_second_moment v]
    have hih := ih v
    have hsum_u : ∑ i : Fin (k + 1), (u i) ^ 2 = a ^ 2 + ∑ i : Fin k, (v i) ^ 2 :=
      Fin.sum_univ_succ _
    rw [hsum_u, pow_succ (2 : ℝ) k]
    have ha4 : 0 ≤ a ^ 4 := by positivity
    have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have h4 : 0 ≤ (2 : ℝ) ^ k * a ^ 4 := mul_nonneg h2k ha4
    nlinarith only [hih, h4]

/-- 2D Rademacher second-moment identity:
    `∑_{x, y : Fin k → Bool} (∑_{i, j} D_{ij} x_i y_j)² = 4^k * ∑_{i, j} D_{ij}²`. -/
lemma rademacher_bilinear_second_moment {k : ℕ} (D : Fin k × Fin k → ℝ) :
    ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 2 =
      (2 : ℝ) ^ k * (2 : ℝ) ^ k * ∑ p : Fin k × Fin k, (D p) ^ 2 := by
  rw [Finset.sum_comm]
  have hinner (y : Fin k → Bool) :
      ∑ x : Fin k → Bool,
          (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 2 =
        (2 : ℝ) ^ k * ∑ i : Fin k, (∑ j : Fin k, D (i, j) * radSign (y j)) ^ 2 := by
    have hrew (x : Fin k → Bool) :
        ∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j) =
          ∑ i : Fin k, (∑ j : Fin k, D (i, j) * radSign (y j)) * radSign (x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    exact rademacher_second_moment (fun i => ∑ j : Fin k, D (i, j) * radSign (y j))
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [rademacher_second_moment, ← Finset.mul_sum, Fintype.sum_prod_type]
  ring

/-- 2D Rademacher fourth-moment bound (eq. `eq:fourth-moment`):
    `∑_{x, y} (xᵀ D y)⁴ ≤ 9 * 4^k * (‖D‖_F²)²`. -/
lemma rademacher_bilinear_fourth_moment {k : ℕ} (D : Fin k × Fin k → ℝ) :
    ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 4 ≤
      9 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (∑ p : Fin k × Fin k, (D p) ^ 2) ^ 2 := by
  rw [Finset.sum_comm]
  let u (y : Fin k → Bool) (i : Fin k) : ℝ := ∑ j : Fin k, D (i, j) * radSign (y j)
  have hstep1 (y : Fin k → Bool) :
      ∑ x : Fin k → Bool,
          (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 4 ≤
        3 * (2 : ℝ) ^ k * (∑ i : Fin k, (u y i) ^ 2) ^ 2 := by
    have hrew (x : Fin k → Bool) :
        ∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j) =
          ∑ i : Fin k, u y i * radSign (x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    exact rademacher_fourth_moment_1d (u y)
  calc ∑ y : Fin k → Bool, ∑ x : Fin k → Bool,
          (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 4
      ≤ ∑ y : Fin k → Bool, 3 * (2 : ℝ) ^ k * (∑ i : Fin k, (u y i) ^ 2) ^ 2 :=
        Finset.sum_le_sum fun y _ => hstep1 y
    _ = 3 * (2 : ℝ) ^ k * ∑ y : Fin k → Bool, (∑ i : Fin k, (u y i) ^ 2) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ ≤ 3 * (2 : ℝ) ^ k * (3 * (2 : ℝ) ^ k * (∑ p : Fin k × Fin k, (D p) ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- Expand (∑_i u_i²)² = ∑_{i, i'} u_i² u_{i'}², apply Cauchy–Schwarz over y
        have hexp (y : Fin k → Bool) :
            (∑ i : Fin k, (u y i) ^ 2) ^ 2 = ∑ i : Fin k, ∑ i' : Fin k, (u y i) ^ 2 * (u y i') ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hswap : ∀ i : Fin k,
            ∑ y : Fin k → Bool, ∑ i' : Fin k, (u y i) ^ 2 * (u y i') ^ 2 =
              ∑ i' : Fin k, ∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2 := fun _ => Finset.sum_comm
        simp_rw [hswap]
        have hcs_pair (i i' : Fin k) :
            ∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2 ≤
              3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) * (∑ j : Fin k, (D (i', j)) ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
            (fun y => (u y i) ^ 2) (fun y => (u y i') ^ 2)
          have h4i : ∑ y : Fin k → Bool, ((u y i) ^ 2) ^ 2 ≤
              3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) ^ 2 := by
            have heq : ∀ y, ((u y i) ^ 2) ^ 2 = (u y i) ^ 4 := fun y => by ring
            simp_rw [heq]; exact rademacher_fourth_moment_1d (fun j => D (i, j))
          have h4i' : ∑ y : Fin k → Bool, ((u y i') ^ 2) ^ 2 ≤
              3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i', j)) ^ 2) ^ 2 := by
            have heq : ∀ y, ((u y i') ^ 2) ^ 2 = (u y i') ^ 4 := fun y => by ring
            simp_rw [heq]; exact rademacher_fourth_moment_1d (fun j => D (i', j))
          have hprod : (∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2) ^ 2 ≤
              (3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) *
                (∑ j : Fin k, (D (i', j)) ^ 2)) ^ 2 := by
            have hmul := mul_le_mul h4i h4i'
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            have hrhs : (3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) ^ 2) *
                (3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i', j)) ^ 2) ^ 2) =
                (3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) *
                  (∑ j : Fin k, (D (i', j)) ^ 2)) ^ 2 := by ring
            linarith
          have hnn1 : 0 ≤ ∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2 :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have hnn2 : 0 ≤ 3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) *
              (∑ j : Fin k, (D (i', j)) ^ 2) :=
            mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          nlinarith [sq_nonneg ((∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2) -
            3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) * (∑ j : Fin k, (D (i', j)) ^ 2))]
        calc ∑ i : Fin k, ∑ i' : Fin k, ∑ y : Fin k → Bool, (u y i) ^ 2 * (u y i') ^ 2
            ≤ ∑ i : Fin k, ∑ i' : Fin k,
                3 * (2 : ℝ) ^ k * (∑ j : Fin k, (D (i, j)) ^ 2) * (∑ j : Fin k, (D (i', j)) ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hcs_pair i i'
          _ = 3 * (2 : ℝ) ^ k * (∑ p : Fin k × Fin k, (D p) ^ 2) ^ 2 := by
              rw [Fintype.sum_prod_type, sq]
              symm
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => by ring
    _ = 9 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (∑ p : Fin k × Fin k, (D p) ^ 2) ^ 2 := by ring

/-- Paley–Zygmund lower bound (eq. `eq:pz`): for any `D` with `‖D‖_F² > 0`,
    at least `(1 / 36) * 4^k` pairs `(x, y) ∈ Bool^k × Bool^k` satisfy
    `(xᵀ D y)² ≥ ‖D‖_F² / 2`. -/
theorem paley_zygmund_rademacher {k : ℕ} (D : Fin k × Fin k → ℝ)
    (hD : 0 < ∑ p : Fin k × Fin k, (D p) ^ 2) :
    let S : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
      Finset.univ.filter (fun xy =>
        (∑ p : Fin k × Fin k, (D p) ^ 2) / 2 ≤
          (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (xy.1 i) * radSign (xy.2 j)) ^ 2)
    ((2 : ℝ) ^ k * (2 : ℝ) ^ k) / 36 ≤ (S.card : ℝ) := by
  classical
  intro S
  let W (xy : (Fin k → Bool) × (Fin k → Bool)) : ℝ :=
    (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (xy.1 i) * radSign (xy.2 j)) ^ 2
  let N : ℝ := (2 : ℝ) ^ k * (2 : ℝ) ^ k
  let F2 : ℝ := ∑ p : Fin k × Fin k, (D p) ^ 2
  have hN_pos : 0 < N := by positivity
  have hsumW : ∑ xy : (Fin k → Bool) × (Fin k → Bool), W xy = N * F2 := by
    rw [Fintype.sum_prod_type]
    exact rademacher_bilinear_second_moment D
  have hsumW2 : ∑ xy : (Fin k → Bool) × (Fin k → Bool), (W xy) ^ 2 ≤ 9 * N * F2 ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h4 : ∀ x y, (W (x, y)) ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, D (i, j) * radSign (x i) * radSign (y j)) ^ 4 := fun x y => by
      dsimp [W]; ring
    simp_rw [h4]
    exact rademacher_bilinear_fourth_moment D
  -- Split ∑ W = ∑_{S} W + ∑_{Sᶜ} W
  have hsplit : ∑ xy, W xy = (∑ xy ∈ S, W xy) + ∑ xy ∈ Finset.univ \ S, W xy :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hcomp_le : ∑ xy ∈ Finset.univ \ S, W xy ≤ N * (F2 / 2) := by
    calc ∑ xy ∈ Finset.univ \ S, W xy
        ≤ ∑ _xy ∈ Finset.univ \ S, (F2 / 2) := by
          refine Finset.sum_le_sum fun xy hxy => ?_
          have hnot : xy ∉ S := (Finset.mem_sdiff.mp hxy).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le
      _ ≤ ∑ _xy : (Fin k → Bool) × (Fin k → Bool), (F2 / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = N * (F2 / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
            Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, N]
  have hS_ge : N * F2 / 2 ≤ ∑ xy ∈ S, W xy := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) W
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hS_sq_le : ∑ xy ∈ S, (W xy) ^ 2 ≤ 9 * N * F2 ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hsumW2
  have hsq_ge : (N * F2 / 2) ^ 2 ≤ (S.card : ℝ) * (9 * N * F2 ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hS_ge 2
    have h2 := mul_le_mul_of_nonneg_left hS_sq_le (Nat.cast_nonneg S.card)
    linarith
  have hF2_pos : 0 < F2 := hD
  have hpos : 0 < 9 * N * F2 ^ 2 := by positivity
  have hrew : (N * F2 / 2) ^ 2 = (N / 36) * (9 * N * F2 ^ 2) := by ring
  rw [hrew] at hsq_ge
  nlinarith only [hsq_ge, hpos]

/-! ### Warner's Binary Randomized Response Channel -/

/-- Warner's `ε`-LDP binary randomized response channel for a boolean feature `w : α → Bool`. -/
noncomputable def warnerChannel {α : Type*} [Fintype α] (ε : ℝ) (w : α → Bool) : DMC α Bool where
  trans := fun x b =>
    if b = w x then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1)
  nonneg := fun x b => by split_ifs <;> positivity
  sum_one := fun x => by
    have hpos : (0 : ℝ) < Real.exp ε + 1 := by positivity
    rw [Fintype.sum_bool]
    cases w x <;> simp <;> field_simp [hpos.ne'] <;> ring

lemma warnerChannel_isLDP {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 ≤ ε) (w : α → Bool) :
    IsEpsLDP ε (warnerChannel ε w) := by
  intro x x' b
  have hpos : (0 : ℝ) < Real.exp ε + 1 := by positivity
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  simp only [warnerChannel]
  split_ifs
  · exact le_mul_of_one_le_left (by positivity) hexp1
  · rw [mul_div_assoc', mul_one]
  · calc 1 / (Real.exp ε + 1) ≤ Real.exp ε / (Real.exp ε + 1) :=
          div_le_div_of_nonneg_right hexp1 hpos.le
      _ ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + 1)) :=
          le_mul_of_one_le_left (by positivity) hexp1
  · exact le_mul_of_one_le_left (by positivity) hexp1

/-- Expected signed output of Warner's channel:
    `∑_b radSign(b) * Q(b | x) = ((e^ε - 1) / (e^ε + 1)) * radSign(w x)`. -/
lemma warnerChannel_expectation {α : Type*} [Fintype α] (ε : ℝ) (w : α → Bool) (x : α) :
    ∑ b : Bool, radSign b * (warnerChannel ε w).trans x b =
      ((Real.exp ε - 1) / (Real.exp ε + 1)) * radSign (w x) := by
  have hpos : (0 : ℝ) < Real.exp ε + 1 := by positivity
  rw [Fintype.sum_bool]
  cases hw : w x <;> simp [warnerChannel, radSign, hw] <;> field_simp [hpos.ne'] <;> ring

/-! ### Independent Product Expectation & Chebyshev Concentration -/

/-- For a non-interactive protocol, `prefixProb` factors as a product over `t : Fin n`. -/
lemma prefixProb_nonInteractive {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (hni : proto.IsNonInteractive)
    (P : ProbDist (Fin k × Fin k)) (u : U) :
    ∀ (r : ℕ) (hr : r ≤ n) (z : Fin r → Z),
      prefixProb proto P u r hr z =
        ∏ t : Fin r, (stepOutputDist proto P ⟨t.1, lt_of_lt_of_le t.2 hr⟩ u
          (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).pmf (z t)
  | 0, _, _ => by simp [prefixProb]
  | r + 1, hr, z => by
      simp only [prefixProb]
      rw [prefixProb_nonInteractive proto hni P u r (Nat.le_of_succ_le hr), Fin.prod_univ_castSucc]
      rfl

/-- Product-of-marginals expectation of a function depending on a single block of coordinates. -/
private lemma prod_dist_block_sum {n : ℕ} {Z : Type} [Fintype Z]
    (q : Fin n → ProbDist Z) (B : Finset (Fin n)) (g : (Fin n → Z) → ℝ)
    (hdep : ∀ z₁ z₂ : Fin n → Z, (∀ t ∈ B, z₁ t = z₂ t) → g z₁ = g z₂) :
    ∀ (z₀ : Fin n → Z),
      ∑ z : Fin n → Z, (∏ t : Fin n, (q t).pmf (z t)) * g z =
        ∑ z : (B → Z), (∏ t : B, (q t.1).pmf (z t)) *
          g (fun t => if h : t ∈ B then z ⟨t, h⟩ else z₀ t) := by
  classical
  intro z₀
  let e : (Fin n → Z) ≃ (B → Z) × ({ t : Fin n // t ∉ B } → Z) :=
    { toFun := fun z => (fun t => z t.1, fun t => z t.1)
      invFun := fun p t => if h : t ∈ B then p.1 ⟨t, h⟩ else p.2 ⟨t, h⟩
      left_inv := fun z => by funext t; by_cases h : t ∈ B <;> simp [h]
      right_inv := fun ⟨f, h⟩ => by
        ext ⟨t, ht⟩
        · simp [ht]
        · simp [ht] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun zB _ => ?_
  have hg (zC : { t : Fin n // t ∉ B } → Z) :
      g (e.symm (zB, zC)) = g (fun t => if h : t ∈ B then zB ⟨t, h⟩ else z₀ t) := by
    apply hdep; intro t ht; simp [e, ht]
  have hprod (zC : { t : Fin n // t ∉ B } → Z) :
      ∏ t : Fin n, (q t).pmf (e.symm (zB, zC) t) =
        (∏ t : B, (q t.1).pmf (zB t)) * ∏ t : { t : Fin n // t ∉ B }, (q t.1).pmf (zC t) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => t ∈ B)]
    congr 1
    · refine Finset.prod_nbij (fun t : B => t.1) ?_ ?_ ?_ ?_ |> Eq.symm
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro t₁ _ t₂ _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; simp [e, t.2]
    · refine Finset.prod_nbij (fun t : { t : Fin n // t ∉ B } => t.1) ?_ ?_ ?_ ?_ |> Eq.symm
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro t₁ _ t₂ _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; simp [e, t.2]
  simp_rw [hg, hprod, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsumC : ∑ zC : { t : Fin n // t ∉ B } → Z,
      ∏ t : { t : Fin n // t ∉ B }, (q t.1).pmf (zC t) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun t _ => (q t.1).sum_one
  rw [hsumC, one_mul]

/-- MSE of the empirical mean of `m` i.i.d. `{-1, +1}`-valued random variables is `≤ 1 / m`. -/
private lemma iid_rad_mean_mse_le {m : ℕ} (hm : 0 < m) (q : ProbDist Bool) :
    let μ : ℝ := ∑ b : Bool, radSign b * q.pmf b
    ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
        ((1 / (m : ℝ)) * (∑ s : Fin m, radSign (z s)) - μ) ^ 2 ≤ 1 / (m : ℝ) := by
  intro μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrew (z : Fin m → Bool) :
      ((1 / (m : ℝ)) * (∑ s : Fin m, radSign (z s)) - μ) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
          (radSign (z s₁) - μ) * (radSign (z s₂) - μ) := by
    have h1 : (1 / (m : ℝ)) * (∑ s : Fin m, radSign (z s)) - μ =
        (1 / (m : ℝ)) * ∑ s : Fin m, (radSign (z s) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hmR.ne']
    rw [h1, mul_pow, sq (∑ s : Fin m, (radSign (z s) - μ)), Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun s₁ _ => Finset.mul_sum ..
  have hrew2 : ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
        ((1 / (m : ℝ)) * (∑ s : Fin m, radSign (z s)) - μ) ^ 2 =
      (1 / (m : ℝ) ^ 2) * ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
        ∑ s₁ : Fin m, ∑ s₂ : Fin m, (radSign (z s₁) - μ) * (radSign (z s₂) - μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [hrew z]; ring
  rw [hrew2]
  -- Swap sum over z with sum over (s₁, s₂)
  have hswap : ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
        ∑ s₁ : Fin m, ∑ s₂ : Fin m, (radSign (z s₁) - μ) * (radSign (z s₂) - μ) =
      ∑ s₁ : Fin m, ∑ s₂ : Fin m,
        ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
          ((radSign (z s₁) - μ) * (radSign (z s₂) - μ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
  rw [hswap]
  -- Cross terms s₁ ≠ s₂ vanish; diagonal terms s₁ = s₂ are ≤ 1
  have hpair (s₁ s₂ : Fin m) :
      ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
          ((radSign (z s₁) - μ) * (radSign (z s₂) - μ)) ≤
        if s₁ = s₂ then 1 else 0 := by
    have hmean0 : ∑ b : Bool, q.pmf b * (radSign b - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_one, one_mul]
      have : ∑ b : Bool, q.pmf b * radSign b = μ :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      linarith
    by_cases heq : s₁ = s₂
    · subst heq
      rw [if_pos rfl]
      have h1 : ∑ z : Fin m → Bool, (∏ s : Fin m, q.pmf (z s)) *
            ((radSign (z s₁) - μ) * (radSign (z s₁) - μ)) =
          ∑ b : Bool, q.pmf b * (radSign b - μ) ^ 2 := by
        have hblock := prod_dist_block_sum (fun _ : Fin m => q) {s₁}
          (fun z => (radSign (z s₁) - μ) * (radSign (z s₁) - μ))
          (fun z₁ z₂ h => by rw [h s₁ (Finset.mem_singleton_self s₁)]) (fun _ => false)
        rw [hblock]
        let e1 : (({s₁} : Finset (Fin m)) → Bool) ≃ Bool :=
          { toFun := fun f => f ⟨s₁, Finset.mem_singleton_self s₁⟩
            invFun := fun b _ => b
            left_inv := fun f => by
              funext ⟨x, hx⟩; have hxs := Finset.mem_singleton.mp hx; subst hxs; rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp e1.symm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hprod1 : ∏ t : ({s₁} : Finset (Fin m)), q.pmf (e1.symm b t) = q.pmf b := by
          haveI : Unique ({s₁} : Finset (Fin m)) :=
            ⟨⟨⟨s₁, Finset.mem_singleton_self s₁⟩⟩, fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx)⟩
          simp [e1]
        rw [hprod1]
        simp [e1, sq]
      rw [h1]
      have hvar : ∑ b : Bool, q.pmf b * (radSign b - μ) ^ 2 = 1 - μ ^ 2 := by
        have hexp (b : Bool) : q.pmf b * (radSign b - μ) ^ 2 =
            q.pmf b - 2 * μ * (radSign b * q.pmf b) + μ ^ 2 * q.pmf b := by
          have hsq : (radSign b - μ) ^ 2 = 1 - 2 * μ * radSign b + μ ^ 2 := by
            have := radSign_sq b; linarith [show (radSign b - μ) ^ 2 = (radSign b) ^ 2 - 2 * μ * radSign b + μ ^ 2 by ring]
          rw [hsq]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          q.sum_one, mul_one]
        change 1 - 2 * μ * μ + μ ^ 2 = 1 - μ ^ 2; ring
      rw [hvar]; nlinarith [sq_nonneg μ]
    · rw [if_neg heq]
      have hblock := prod_dist_block_sum (fun _ : Fin m => q) {s₁, s₂}
        (fun z => (radSign (z s₁) - μ) * (radSign (z s₂) - μ))
        (fun z₁ z₂ h => by rw [h s₁ (by simp), h s₂ (by simp)]) (fun _ => false)
      rw [hblock]
      let e2 : (({s₁, s₂} : Finset (Fin m)) → Bool) ≃ Bool × Bool :=
        { toFun := fun f => (f ⟨s₁, by simp⟩, f ⟨s₂, by simp⟩)
          invFun := fun p t => if t.1 = s₁ then p.1 else p.2
          left_inv := fun f => by
            funext ⟨x, hx⟩
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · simp
            · have hxs2 : x = s₂ := Finset.mem_singleton.mp hx2
              subst hxs2; simp [Ne.symm heq]
          right_inv := fun ⟨b₁, b₂⟩ => by simp [Ne.symm heq] }
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      have hzero : ∑ b₁ : Bool, ∑ b₂ : Bool,
          (∏ t : ({s₁, s₂} : Finset (Fin m)), q.pmf (e2.symm (b₁, b₂) t)) *
            ((radSign (if h : s₁ ∈ ({s₁, s₂} : Finset (Fin m)) then e2.symm (b₁, b₂) ⟨s₁, h⟩ else false) - μ) *
             (radSign (if h : s₂ ∈ ({s₁, s₂} : Finset (Fin m)) then e2.symm (b₁, b₂) ⟨s₂, h⟩ else false) - μ)) = 0 := by
        have hterm (b₁ b₂ : Bool) :
            (∏ t : ({s₁, s₂} : Finset (Fin m)), q.pmf (e2.symm (b₁, b₂) t)) = q.pmf b₁ * q.pmf b₂ := by
          have huniv : (Finset.univ : Finset ({s₁, s₂} : Finset (Fin m))) =
              {⟨s₁, by simp⟩, ⟨s₂, by simp⟩} := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
              true_iff]
            exact Finset.mem_insert.mp hx |> fun h => h.imp id Finset.mem_singleton.mp
          rw [huniv, Finset.prod_pair (fun h => heq (congrArg Subtype.val h))]
          simp [e2, Ne.symm heq]
        simp_rw [hterm]
        have hsimp (b₁ b₂ : Bool) :
            (q.pmf b₁ * q.pmf b₂) *
              ((radSign (if h : s₁ ∈ ({s₁, s₂} : Finset (Fin m)) then e2.symm (b₁, b₂) ⟨s₁, h⟩ else false) - μ) *
               (radSign (if h : s₂ ∈ ({s₁, s₂} : Finset (Fin m)) then e2.symm (b₁, b₂) ⟨s₂, h⟩ else false) - μ)) =
            (q.pmf b₁ * (radSign b₁ - μ)) * (q.pmf b₂ * (radSign b₂ - μ)) := by
          simp [e2, Ne.symm heq]; ring
        simp_rw [hsimp, ← Finset.mul_sum, hmean0, mul_zero, Finset.sum_const_zero]
      linarith
  calc (1 / (m : ℝ) ^ 2) * ∑ s₁ : Fin m, ∑ s₂ : Fin m, _
      ≤ (1 / (m : ℝ) ^ 2) * ∑ s₁ : Fin m, ∑ s₂ : Fin m, (if s₁ = s₂ then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => hpair s₁ s₂) (by positivity)
    _ = (1 / (m : ℝ) ^ 2) * (m : ℝ) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = 1 / (m : ℝ) := by field_simp [hmR.ne']

/-- Clipping to `[-1, 1]` never increases distance to any `μ ∈ [-1, 1]`. -/
lemma abs_clip_sub_le {x μ : ℝ} (hμ1 : -1 ≤ μ) (hμ2 : μ ≤ 1) :
    |max (-1) (min 1 x) - μ| ≤ |x - μ| := by
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-1) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h1, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith

/-- Transport `SolvesIndependenceTesting` across equivalences on `U` and `Z`. -/
lemma achievableNI_of_equiv {k n : ℕ} {α ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hni : proto.IsNonInteractive) (hsol : SolvesIndependenceTesting proto α) :
    AchievableNI k n α ε := by
  classical
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let proto' : PublicCoinSIProtocol k n ε (Fin (Fintype.card U)) (Fin (Fintype.card Z)) :=
    { pubLaw := proto.pubLaw.map eU
      channel := fun t u h =>
        { trans := fun x z => (proto.channel t (eU.symm u) (fun i => eZ.symm (h i))).trans x (eZ.symm z)
          nonneg := fun x z => (proto.channel t _ _).nonneg x _
          sum_one := fun x => by
            rw [Equiv.sum_comp eZ.symm]; exact (proto.channel t _ _).sum_one x }
      isLDP := fun t u h x x' z => proto.isLDP t (eU.symm u) (fun i => eZ.symm (h i)) x x' (eZ.symm z)
      decide := fun u z => proto.decide (eU.symm u) (fun t => eZ.symm (z t)) }
  have hni' : proto'.IsNonInteractive := by
    intro t u h₁ h₂
    have heq := hni t (eU.symm u) (fun i => eZ.symm (h₁ i)) (fun i => eZ.symm (h₂ i))
    simp only [proto', heq]
  have hpub (u : U) : proto'.pubLaw.pmf (eU u) = proto.pubLaw.pmf u := by
    unfold proto' ProbDist.map; dsimp only
    rw [Finset.sum_eq_single u]
    · simp
    · intro a _ hne; simp [eU.injective.ne hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hpref (P : ProbDist (Fin k × Fin k)) (u : U) :
      ∀ (r : ℕ) (hr : r ≤ n) (z : Fin r → Z),
        prefixProb proto' P (eU u) r hr (fun i => eZ (z i)) = prefixProb proto P u r hr z := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro hr z
      simp only [prefixProb]
      congr 1
      · exact ih (Nat.le_of_succ_le hr) (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      · simp only [stepOutputDist, proto', Equiv.symm_apply_apply]
  have hout (P : ProbDist (Fin k × Fin k)) (b : Bool) :
      outputProb proto' P b = outputProb proto P b := by
    unfold outputProb
    let eAll : U × (Fin n → Z) ≃ Fin (Fintype.card U) × (Fin n → Fin (Fintype.card Z)) :=
      Equiv.prodCongr eU (Equiv.arrowCongr (Equiv.refl (Fin n)) eZ)
    rw [← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun ⟨u, z⟩ _ => ?_
    have hd : proto'.decide (eU u) (fun i => eZ (z i)) = proto.decide u z := by
      simp only [proto', Equiv.symm_apply_apply]
    have htr : (transcriptDist proto' P).pmf (eU u, fun i => eZ (z i)) =
        (transcriptDist proto P).pmf (u, z) := by
      simp only [transcriptDist, prefixDist]
      exact congrArg₂ (· * ·) (hpub u) (hpref P u n le_rfl z)
    change (if proto'.decide (eU u) (fun i => eZ (z i)) = b then
        (transcriptDist proto' P).pmf (eU u, fun i => eZ (z i)) else 0) =
      if proto.decide u z = b then (transcriptDist proto P).pmf (u, z) else 0
    rw [hd, htr]
  refine ⟨Fintype.card U, Fintype.card Z, proto', hni', ?_, ?_⟩
  · intro a b; rw [hout]; exact hsol.1 a b
  · intro P hP; rw [hout]; exact hsol.2 P hP

private lemma hatZ_err_bound {a b c a' b' c' τ : ℝ}
    (ha : |a - a'| ≤ τ / 8) (hb : |b - b'| ≤ τ / 8) (hc : |c - c'| ≤ τ / 8)
    (hb1 : |b| ≤ 1) (hc1 : |c'| ≤ 1) :
    |(a - b * c) - (a' - b' * c')| ≤ 3 * τ / 8 := by
  have hid : (a - b * c) - (a' - b' * c') = (a - a') - b * (c - c') - (b - b') * c' := by ring
  rw [hid]
  have htri : |(a - a') - b * (c - c') - (b - b') * c'| ≤
      |a - a'| + |b| * |c - c'| + |b - b'| * |c'| := by
    have h1 : |(a - a') - b * (c - c') - (b - b') * c'| ≤
        |(a - a') - b * (c - c')| + |(b - b') * c'| := abs_sub _ _
    have h2 : |(a - a') - b * (c - c')| ≤ |a - a'| + |b * (c - c')| := abs_sub _ _
    rw [abs_mul] at h1
    rw [abs_mul] at h2
    linarith only [h1, h2]
  have hm1 : |b| * |c - c'| ≤ τ / 8 := by nlinarith only [hb1, hc, abs_nonneg (c - c')]
  have hm2 : |b - b'| * |c'| ≤ τ / 8 := by nlinarith only [hb, hc1, abs_nonneg (b - b')]
  linarith only [htri, ha, hm1, hm2]

private lemma outputProb_eq_sum_pubLaw {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (b : Bool) :
    outputProb proto P b =
      ∑ u : U, proto.pubLaw.pmf u *
        ∑ z : Fin n → Z, (if proto.decide u z = b then prefixProb proto P u n le_rfl z else 0) := by
  unfold outputProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : proto.decide u z = b
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, mul_zero]

set_option maxHeartbeats 1200000 in
/-- **Upper Bound of Theorem 1 (Public-Coin NI Rademacher Frobenius Tester)**:
    There exists a universal constant `C₁ > 0` (`C₁ = 2 * 10^9`) such that for every `k ≥ 2`,
    every feasible `α ∈ (0, 1)` (`h(k) ≤ F(k, α)`), and every `ε ∈ (0, 1]`, there exists
    `n ≥ 1` with `AchievableNI k n α ε` and `(n : ℝ) ≤ C₁ / (ε² R(k, α))`. -/
theorem ni_upper_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (k : ℕ) (_hk : 2 ≤ k) (α ε : ℝ) (_hα0 : 0 < α) (_hα1 : α < 1)
        (_hF : hParam k ≤ FParam k α) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
        ∃ n : ℕ, 1 ≤ n ∧ AchievableNI k n α ε ∧
          (n : ℝ) ≤ C₁ / (ε ^ 2 * variationalK k α) := by
  refine ⟨2000000000, by norm_num, ?_⟩
  intro k hk α ε hα0 hα1 hF hε0 hε1
  have hkpos : 0 < k := by omega
  have hR_env := variational_attainment_and_envelope hk hα0 hF
  set R := variationalK k α
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_env.2.1
  have hR_lt_half : R < 1 / 2 := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1k : 1 / (k : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk2R
    linarith [hR_env.2.2.1, hR_env.2.2.2]
  set th : ℝ := (Real.exp ε - 1) / (Real.exp ε + 1)
  have hth_pos : 0 < th := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)) (by positivity)
  have hth_ge : ε / 4 ≤ th := by
    have h1 : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
    have h2 : Real.exp ε + 1 ≤ 4 := by
      have he1 : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    dsimp [th]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  let m : ℕ := Nat.ceil (384000 / (R * th ^ 2))
  have hm_ge : 384000 / (R * th ^ 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
    exact Nat.cast_pos.mp this
  have hm_lt : (m : ℝ) < 384000 / (R * th ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  let n : ℕ := 300 * m
  have hn1 : 1 ≤ n := by omega
  -- Construct the public-coin NI protocol with U = Fin 100 → ((Fin k → Bool) × (Fin k → Bool)), Z = Bool
  let U := Fin 100 → ((Fin k → Bool) × (Fin k → Bool))
  let feat (u : U) (t : Fin n) (x : Fin k × Fin k) : Bool :=
    let gIdx := t.1 / m
    let r : Fin 100 := ⟨gIdx / 3, by
      have : gIdx < 300 := Nat.div_lt_of_lt_mul (by omega)
      omega⟩
    let l := gIdx % 3
    if l = 0 then ((u r).1 x.1 == (u r).2 x.2)
    else if l = 1 then (u r).1 x.1
    else (u r).2 x.2
  let τ : ℝ := Real.sqrt (R / 2)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
  let hatMu (z : Fin n → Bool) (r : Fin 100) (l : Fin 3) : ℝ :=
    let raw := (1 / ((m : ℝ) * th)) *
      ∑ s : Fin m, radSign (z ⟨(3 * r.1 + l.1) * m + s.1, by
        have hlt1 : 3 * r.1 + l.1 < 300 := by omega
        have hlt2 : (3 * r.1 + l.1 + 1) * m ≤ 300 * m := Nat.mul_le_mul_right m (by omega)
        have hlt3 : (3 * r.1 + l.1) * m + s.1 < (3 * r.1 + l.1) * m + m := Nat.add_lt_add_left s.2 _
        have hlt4 : (3 * r.1 + l.1) * m + m = (3 * r.1 + l.1 + 1) * m := by ring
        omega⟩)
    max (-1) (min 1 raw)
  let hatZ (z : Fin n → Bool) (r : Fin 100) : ℝ :=
    hatMu z r 0 - hatMu z r 1 * hatMu z r 2
  classical
  let proto : PublicCoinSIProtocol k n ε U Bool :=
    { pubLaw := ProbDist.uniform
      channel := fun t u _ => warnerChannel ε (feat u t)
      isLDP := fun t u _ => warnerChannel_isLDP hε0.le (feat u t)
      decide := fun _ z => decide (∃ r : Fin 100, τ / 2 ≤ |hatZ z r|) }
  have hni : proto.IsNonInteractive := fun _ _ _ _ => rfl
  -- Exact true means μ_{r, l}(u, P)
  let trueMu (P : ProbDist (Fin k × Fin k)) (u : U) (r : Fin 100) (l : Fin 3) : ℝ :=
    if l.1 = 0 then ∑ x : Fin k × Fin k, P.pmf x * (radSign ((u r).1 x.1) * radSign ((u r).2 x.2))
    else if l.1 = 1 then ∑ x : Fin k × Fin k, P.pmf x * radSign ((u r).1 x.1)
    else ∑ x : Fin k × Fin k, P.pmf x * radSign ((u r).2 x.2)
  let trueZ (P : ProbDist (Fin k × Fin k)) (u : U) (r : Fin 100) : ℝ :=
    trueMu P u r 0 - trueMu P u r 1 * trueMu P u r 2
  -- Key algebraic identity: trueZ P u r = xᵀ D(P) y
  have htrueZ_eq (P : ProbDist (Fin k × Fin k)) (u : U) (r : Fin 100) :
      trueZ P u r =
        ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * radSign ((u r).1 i) * radSign ((u r).2 j) := by
    dsimp [trueZ, trueMu]
    have h1 : ∑ x : Fin k × Fin k, P.pmf x * radSign ((u r).1 x.1) =
        ∑ i : Fin k, P.fst.pmf i * radSign ((u r).1 i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [← Finset.sum_mul]; rfl
    have h2 : ∑ x : Fin k × Fin k, P.pmf x * radSign ((u r).2 x.2) =
        ∑ j : Fin k, P.snd.pmf j * radSign ((u r).2 j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [← Finset.sum_mul]; rfl
    rw [h1, h2, Fintype.sum_prod_type, Finset.sum_mul]
    have hprod : ∑ i : Fin k, P.fst.pmf i * radSign ((u r).1 i) *
          (∑ j : Fin k, P.snd.pmf j * radSign ((u r).2 j)) =
        ∑ i : Fin k, ∑ j : Fin k,
          (P.fst.prod P.snd).pmf (i, j) * radSign ((u r).1 i) * radSign ((u r).2 j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [ProbDist.prod]; ring
    rw [hprod, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by unfold covMatrix; ring
  have htrueMu_bd (P : ProbDist (Fin k × Fin k)) (u : U) (r : Fin 100) (l : Fin 3) :
      -1 ≤ trueMu P u r l ∧ trueMu P u r l ≤ 1 := by
    have hrad_bd (b : Bool) : -1 ≤ radSign b ∧ radSign b ≤ 1 := by cases b <;> norm_num [radSign]
    dsimp [trueMu]
    split_ifs
    · constructor
      · calc (-1 : ℝ) = ∑ x, P.pmf x * (-1) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by cases (u r).1 x.1 <;> cases (u r).2 x.2 <;> norm_num [radSign]) (P.nonneg x)
      · calc _ ≤ ∑ x, P.pmf x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by cases (u r).1 x.1 <;> cases (u r).2 x.2 <;> norm_num [radSign]) (P.nonneg x)
          _ = 1 := by simp [P.sum_one]
    · constructor
      · calc (-1 : ℝ) = ∑ x, P.pmf x * (-1) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrad_bd _).1 (P.nonneg x)
      · calc _ ≤ ∑ x, P.pmf x * 1 := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hrad_bd _).2 (P.nonneg x)
          _ = 1 := by simp [P.sum_one]
    · constructor
      · calc (-1 : ℝ) = ∑ x, P.pmf x * (-1) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrad_bd _).1 (P.nonneg x)
      · calc _ ≤ ∑ x, P.pmf x * 1 := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hrad_bd _).2 (P.nonneg x)
          _ = 1 := by simp [P.sum_one]
  -- Conditional Chebyshev bound for each group (r, l): P(|hatMu - trueMu| > τ / 8 | u) ≤ 1 / 3000
  have hgroup_fail (P : ProbDist (Fin k × Fin k)) (u : U) (r : Fin 100) (l : Fin 3) :
      ∑ z : Fin n → Bool,
          (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) ≤
        1 / 3000 := by
    let idx (s : Fin m) : Fin n := ⟨(3 * r.1 + l.1) * m + s.1, by
      have hlt1 : 3 * r.1 + l.1 < 300 := by omega
      have hlt2 : (3 * r.1 + l.1 + 1) * m ≤ 300 * m := Nat.mul_le_mul_right m (by omega)
      have hlt3 : (3 * r.1 + l.1) * m + s.1 < (3 * r.1 + l.1) * m + m := Nat.add_lt_add_left s.2 _
      have hlt4 : (3 * r.1 + l.1) * m + m = (3 * r.1 + l.1 + 1) * m := by ring
      omega⟩
    have hidx_inj : Function.Injective idx := fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp [idx] at hv; exact Fin.ext (by omega)
    let B : Finset (Fin n) := Finset.univ.map ⟨idx, hidx_inj⟩
    -- All t ∈ B have the same feature bit and therefore the same stepOutputDist q_rl
    let w_rl (x : Fin k × Fin k) : Bool :=
      if l.1 = 0 then ((u r).1 x.1 == (u r).2 x.2)
      else if l.1 = 1 then (u r).1 x.1
      else (u r).2 x.2
    let q_rl : ProbDist Bool :=
      { pmf := fun b => ∑ x : Fin k × Fin k, P.pmf x * (warnerChannel ε w_rl).trans x b
        nonneg := fun b => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((warnerChannel ε w_rl).nonneg x b)
        sum_one := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (warnerChannel ε w_rl).sum_one, mul_one]
          exact P.sum_one }
    have hfeat_eq (s : Fin m) : feat u (idx s) = w_rl := by
      funext x
      have hdiv : ((3 * r.1 + l.1) * m + s.1) / m = 3 * r.1 + l.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt s.2, zero_add]
      have hr_eq : (3 * r.1 + l.1) / 3 = r.1 := by omega
      have hl_eq : (3 * r.1 + l.1) % 3 = l.1 := by omega
      simp only [feat, idx, w_rl, hdiv, hr_eq, hl_eq, Fin.eta]
    have hmean_q : ∑ b : Bool, radSign b * q_rl.pmf b = th * trueMu P u r l := by
      simp only [q_rl, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm (x : Fin k × Fin k) :
          ∑ b : Bool, radSign b * (P.pmf x * (warnerChannel ε w_rl).trans x b) =
            th * (P.pmf x * radSign (w_rl x)) := by
        have h1 : ∑ b : Bool, radSign b * (P.pmf x * (warnerChannel ε w_rl).trans x b) =
            P.pmf x * ∑ b : Bool, radSign b * (warnerChannel ε w_rl).trans x b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, warnerChannel_expectation]; dsimp [th]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      dsimp [trueMu, w_rl]
      split_ifs with h0 h1
      · refine Finset.sum_congr rfl fun x _ => ?_
        cases (u r).1 x.1 <;> cases (u r).2 x.2 <;> simp [radSign]
      · rfl
      · rfl
    -- Chebyshev: (τ / 8)² * P(|hatMu - trueMu| > τ / 8) ≤ E[(raw - trueMu)²] ≤ 1 / (m * th²)
    let raw (z : Fin n → Bool) : ℝ :=
      (1 / ((m : ℝ) * th)) * ∑ s : Fin m, radSign (z (idx s))
    have hcheb : (τ / 8) ^ 2 * ∑ z : Fin n → Bool,
          (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) ≤
        ∑ z : Fin n → Bool, prefixProb proto P u n le_rfl z * (raw z - trueMu P u r l) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hp_nn : 0 ≤ prefixProb proto P u n le_rfl z := prefixProb_nonneg proto P u n le_rfl z
      split_ifs with hgt
      · have hclip : |hatMu z r l - trueMu P u r l| ≤ |raw z - trueMu P u r l| :=
          abs_clip_sub_le (htrueMu_bd P u r l).1 (htrueMu_bd P u r l).2
        have hsq : (τ / 8) ^ 2 ≤ (raw z - trueMu P u r l) ^ 2 := by
          rw [← sq_abs (raw z - trueMu P u r l)]
          exact pow_le_pow_left₀ (by positivity) (hgt.le.trans hclip) 2
        nlinarith
      · rw [mul_zero]; exact mul_nonneg hp_nn (sq_nonneg _)
    -- Evaluate E[(raw z - trueMu)²] via prod_dist_block_sum and iid_rad_mean_mse_le
    have hmse : ∑ z : Fin n → Bool, prefixProb proto P u n le_rfl z * (raw z - trueMu P u r l) ^ 2 ≤
        1 / ((m : ℝ) * th ^ 2) := by
      let q_all : Fin n → ProbDist Bool := fun t =>
        stepOutputDist proto P t u (fun _ => false)
      have hpref_eq (z : Fin n → Bool) :
          prefixProb proto P u n le_rfl z = ∏ t : Fin n, (q_all t).pmf (z t) := by
        rw [prefixProb_nonInteractive proto hni P u n le_rfl z]
        refine Finset.prod_congr rfl fun t _ => rfl
      simp_rw [hpref_eq]
      have hblock := prod_dist_block_sum q_all B (fun z => (raw z - trueMu P u r l) ^ 2)
        (fun z₁ z₂ h => by
          congr 2; dsimp [raw]; congr 1
          refine Finset.sum_congr rfl fun s _ => by
            rw [h (idx s) (Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩)])
        (fun _ => false)
      rw [hblock]
      let eB : (B → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun f s => f ⟨idx s, Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
          invFun := fun g t => g (Classical.choose (Finset.mem_map.mp t.2))
          left_inv := fun f => by
            funext ⟨x, hx⟩
            have hspec := Classical.choose_spec (Finset.mem_map.mp hx)
            have hval : idx (Classical.choose (Finset.mem_map.mp hx)) = x := hspec.2
            exact congrArg f (Subtype.ext hval)
          right_inv := fun g => by
            funext s
            dsimp only
            have hspec := Classical.choose_spec (Finset.mem_map.mp
              (Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩ : idx s ∈ B))
            have hval : Classical.choose (Finset.mem_map.mp
                (Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩ : idx s ∈ B)) = s :=
              hidx_inj hspec.2
            rw [hval] }
      rw [← Equiv.sum_comp eB.symm]
      have hterm_eq (g : Fin m → Bool) :
          (∏ t : B, (q_all t.1).pmf (eB.symm g t)) *
              (raw (fun t => if h : t ∈ B then eB.symm g ⟨t, h⟩ else false) - trueMu P u r l) ^ 2 =
            (1 / th ^ 2) * ((∏ s : Fin m, q_rl.pmf (g s)) *
              ((1 / (m : ℝ)) * (∑ s : Fin m, radSign (g s)) - th * trueMu P u r l) ^ 2) := by
        have hprodB : ∏ t : B, (q_all t.1).pmf (eB.symm g t) = ∏ s : Fin m, q_rl.pmf (g s) := by
          symm
          refine Finset.prod_nbij (fun s : Fin m =>
            (⟨idx s, Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩ : B)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s₁ _ s₂ _ h; exact hidx_inj (congrArg Subtype.val h)
          · intro ⟨x, hx⟩ _
            obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hx
            exact ⟨s, Finset.mem_univ _, Subtype.ext hs⟩
          · intro s _
            have hg_eq : eB.symm g ⟨idx s, Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩ = g s :=
              congrFun (eB.apply_symm_apply g) s
            rw [hg_eq]
            simp only [q_all, stepOutputDist, proto, hfeat_eq s, q_rl]
        have hraw_eq : raw (fun t => if h : t ∈ B then eB.symm g ⟨t, h⟩ else false) - trueMu P u r l =
            (1 / th) * ((1 / (m : ℝ)) * (∑ s : Fin m, radSign (g s)) - th * trueMu P u r l) := by
          dsimp [raw]
          have hsum_g : ∑ s : Fin m, radSign (if h : idx s ∈ B then eB.symm g ⟨idx s, h⟩ else false) =
              ∑ s : Fin m, radSign (g s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hmB : idx s ∈ B := Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
            simp only [hmB, ↓reduceDIte]
            exact congrArg radSign (congrFun (eB.apply_symm_apply g) s)
          rw [hsum_g]; field_simp [hth_pos.ne']
        rw [hprodB, hraw_eq]; ring
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hmse1 := iid_rad_mean_mse_le hm_pos q_rl
      rw [hmean_q] at hmse1
      calc (1 / th ^ 2) * _ ≤ (1 / th ^ 2) * (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hmse1 (by positivity)
        _ = 1 / ((m : ℝ) * th ^ 2) := by ring
    have hτ8_pos : 0 < (τ / 8) ^ 2 := by positivity
    have h1 : ∑ z : Fin n → Bool,
          (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) ≤
        1 / ((m : ℝ) * th ^ 2) / (τ / 8) ^ 2 := (le_div_iff₀' hτ8_pos).mpr (hcheb.trans hmse)
    have h2 : 1 / ((m : ℝ) * th ^ 2) / (τ / 8) ^ 2 ≤ 1 / 3000 := by
      have hrew : 1 / ((m : ℝ) * th ^ 2) / (τ / 8) ^ 2 = 128 / ((m : ℝ) * R * th ^ 2) := by
        rw [show (τ / 8) ^ 2 = R / 128 by rw [div_pow, hτ_sq]; ring]
        field_simp [hth_pos.ne', hR_pos.ne', (Nat.cast_pos.mpr hm_pos).ne']
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm_mul : 384000 ≤ (m : ℝ) * R * th ^ 2 := by
        have := (div_le_iff₀ (by positivity : 0 < R * th ^ 2)).mp hm_ge
        linarith
      linarith
    exact h1.trans h2
  -- Conditional good event probability ≥ 9 / 10 for every P and u
  have hgood_prob (P : ProbDist (Fin k × Fin k)) (u : U) :
      (9 / 10 : ℝ) ≤ ∑ z : Fin n → Bool,
        (if ∀ (r : Fin 100) (l : Fin 3), |hatMu z r l - trueMu P u r l| ≤ τ / 8
         then prefixProb proto P u n le_rfl z else 0) := by
    have hbad : ∑ z : Fin n → Bool,
          (if ∃ (r : Fin 100) (l : Fin 3), τ / 8 < |hatMu z r l - trueMu P u r l|
           then prefixProb proto P u n le_rfl z else 0) ≤ 1 / 10 := by
      have hpoint (z : Fin n → Bool) :
          (if ∃ (r : Fin 100) (l : Fin 3), τ / 8 < |hatMu z r l - trueMu P u r l|
           then prefixProb proto P u n le_rfl z else 0) ≤
          ∑ r : Fin 100, ∑ l : Fin 3,
            (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) := by
        split_ifs with hex
        · obtain ⟨r₀, l₀, hgt⟩ := hex
          have h1 : prefixProb proto P u n le_rfl z ≤
              ∑ l : Fin 3, (if τ / 8 < |hatMu z r₀ l - trueMu P u r₀ l|
                then prefixProb proto P u n le_rfl z else 0) := by
            have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
              (f := fun l => if τ / 8 < |hatMu z r₀ l - trueMu P u r₀ l|
                then prefixProb proto P u n le_rfl z else 0)
              (fun l _ => by split_ifs; exact prefixProb_nonneg ..; exact le_rfl)
              (Finset.mem_univ l₀)
            simpa [hgt] using hle
          exact h1.trans (Finset.single_le_sum (s := (Finset.univ : Finset (Fin 100)))
            (f := fun r => ∑ l : Fin 3, if τ / 8 < |hatMu z r l - trueMu P u r l|
              then prefixProb proto P u n le_rfl z else 0)
            (fun r _ => Finset.sum_nonneg fun l _ => by
              split_ifs; exact prefixProb_nonneg ..; exact le_rfl) (Finset.mem_univ r₀))
        · exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => by
            split_ifs; exact prefixProb_nonneg ..; exact le_rfl
      calc ∑ z : Fin n → Bool, _
          ≤ ∑ z : Fin n → Bool, ∑ r : Fin 100, ∑ l : Fin 3,
              (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) :=
            Finset.sum_le_sum fun z _ => hpoint z
        _ = ∑ r : Fin 100, ∑ l : Fin 3, ∑ z : Fin n → Bool,
              (if τ / 8 < |hatMu z r l - trueMu P u r l| then prefixProb proto P u n le_rfl z else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ ≤ ∑ _r : Fin 100, ∑ _l : Fin 3, (1 / 3000 : ℝ) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun l _ => hgroup_fail P u r l
        _ = 1 / 10 := by norm_num
    have hsplit : (∑ z : Fin n → Bool,
          (if ∀ (r : Fin 100) (l : Fin 3), |hatMu z r l - trueMu P u r l| ≤ τ / 8
           then prefixProb proto P u n le_rfl z else 0)) +
        (∑ z : Fin n → Bool,
          (if ∃ (r : Fin 100) (l : Fin 3), τ / 8 < |hatMu z r l - trueMu P u r l|
           then prefixProb proto P u n le_rfl z else 0)) = 1 := by
      rw [← Finset.sum_add_distrib, ← prefixProb_sum_one proto P u n le_rfl]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : ∀ (r : Fin 100) (l : Fin 3), |hatMu z r l - trueMu P u r l| ≤ τ / 8
      · have hnot : ¬ ∃ (r : Fin 100) (l : Fin 3), τ / 8 < |hatMu z r l - trueMu P u r l| := by
          push Not; exact h
        simp [h, hnot]
      · have hex : ∃ (r : Fin 100) (l : Fin 3), τ / 8 < |hatMu z r l - trueMu P u r l| := by
          by_contra hnot; push Not at hnot; exact h hnot
        simp [h, hex]
    linarith
  -- Error bound on hatZ - trueZ on the good event
  have hhatZ_err (P : ProbDist (Fin k × Fin k)) (u : U) (z : Fin n → Bool) (r : Fin 100)
      (hgood : ∀ (r' : Fin 100) (l : Fin 3), |hatMu z r' l - trueMu P u r' l| ≤ τ / 8) :
      |hatZ z r - trueZ P u r| ≤ 3 * τ / 8 := by
    have hhat1 : |hatMu z r 1| ≤ 1 := by
      dsimp [hatMu]; rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have htrue2 : |trueMu P u r 2| ≤ 1 := abs_le.mpr (htrueMu_bd P u r 2)
    exact hatZ_err_bound (hgood r 0) (hgood r 1) (hgood r 2) hhat1 htrue2
  -- Verify SolvesIndependenceTesting proto α
  have hsol : SolvesIndependenceTesting proto α := by
    constructor
    · -- Null H₀: P = a ⊗ b
      intro a b
      let P := a.prod b
      have hcov0 : ∀ x, covMatrix P x = 0 := by
        intro ⟨i, j⟩
        unfold covMatrix
        have hfst : P.fst.pmf i = a.pmf i := by
          simp [P, ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, b.sum_one]
        have hsnd : P.snd.pmf j = b.pmf j := by
          simp [P, ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, a.sum_one]
        rw [show (P.fst.prod P.snd).pmf (i, j) = P.fst.pmf i * P.snd.pmf j from rfl, hfst, hsnd]
        exact sub_self _
      have htrueZ0 (u : U) (r : Fin 100) : trueZ P u r = 0 := by
        rw [htrueZ_eq]; simp [hcov0]
      rw [outputProb_eq_sum_pubLaw proto P false]
      have hstep1 : (9 / 10 : ℝ) = ∑ u : U, proto.pubLaw.pmf u * (9 / 10 : ℝ) := by
        rw [← Finset.sum_mul, proto.pubLaw.sum_one, one_mul]
      have hstep2 : ∑ u : U, proto.pubLaw.pmf u * (9 / 10 : ℝ) ≤
          ∑ u : U, proto.pubLaw.pmf u * ∑ z : Fin n → Bool,
            (if proto.decide u z = false then prefixProb proto P u n le_rfl z else 0) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (proto.pubLaw.nonneg u)
        refine (hgood_prob P u).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs with hgood hdec
        · exact le_rfl
        · exfalso
          have hex : ∃ r : Fin 100, τ / 2 ≤ |hatZ z r| := by
            simp only [proto, decide_eq_false_iff_not, not_not] at hdec
            exact hdec
          obtain ⟨r, hr⟩ := hex
          have herr := hhatZ_err P u z r hgood
          rw [htrueZ0 u r, sub_zero] at herr
          linarith only [hr, herr, hτ_pos]
        · exact prefixProb_nonneg ..
        · exact le_rfl
      linarith only [hstep1, hstep2]
    · -- Alternative H₁: P ∈ ℱ(k, α)
      intro P hP
      have hD_ge : R ≤ frobeniusSqK P := by
        unfold R variationalK
        refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
        rintro _ ⟨Q, _, rfl⟩; exact frobeniusSqK_nonneg Q
      have hD_pos : 0 < frobeniusSqK P := hR_pos.trans_le hD_ge
      -- For each u with ∃ r, |trueZ P u r| ≥ τ, P(decide = true | u) ≥ 9/10
      let goodU : Finset U := Finset.univ.filter (fun u : U => ∃ r : Fin 100, τ ≤ |trueZ P u r|)
      -- Fraction of goodU is ≥ 1 - (35/36)^100
      have hgoodU_prob : 1 - (35 / 36 : ℝ) ^ 100 ≤ ∑ u ∈ goodU, proto.pubLaw.pmf u := by
        let singleBad : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
          Finset.univ.filter (fun xy =>
            |∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * radSign (xy.1 i) * radSign (xy.2 j)| < τ)
        have hS := paley_zygmund_rademacher (covMatrix P) hD_pos
        let N4 : ℝ := (2 : ℝ) ^ k * (2 : ℝ) ^ k
        have hN4_card : (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = N4 := by
          simp [N4]
        have hN4_pos : 0 < N4 := by positivity
        have hbad_single : (singleBad.card : ℝ) ≤ (35 / 36 : ℝ) * N4 := by
          -- singleBad is disjoint from S (where (xᵀ D y)² ≥ frobeniusSqK P / 2 ≥ R / 2 = τ²)
          let S := Finset.univ.filter (fun xy : (Fin k → Bool) × (Fin k → Bool) =>
            frobeniusSqK P / 2 ≤
              (∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * radSign (xy.1 i) * radSign (xy.2 j)) ^ 2)
          have hdisj : Disjoint singleBad S := by
            rw [Finset.disjoint_left]
            intro xy h1 h2
            have hlt := (Finset.mem_filter.mp h1).2
            have hge := (Finset.mem_filter.mp h2).2
            have hsq_lt : (∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * radSign (xy.1 i) * radSign (xy.2 j)) ^ 2 < τ ^ 2 := by
              rw [← sq_abs]
              exact pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
            linarith [hτ_sq, hD_ge]
          have hcard_le : singleBad.card + S.card ≤ Fintype.card ((Fin k → Bool) × (Fin k → Bool)) := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_univ _
          have hcast : (singleBad.card : ℝ) + (S.card : ℝ) ≤ N4 := by
            rw [← hN4_card]; exact_mod_cast hcard_le
          have hS' : N4 / 36 ≤ (S.card : ℝ) := hS
          linarith only [hcast, hS']
        -- Complement of goodU is {u | ∀ r, u r ∈ singleBad}, of card singleBad.card ^ 100
        have hbadU_card : ((Finset.univ \ goodU).card : ℝ) = (singleBad.card : ℝ) ^ 100 := by
          have hbij : Finset.univ \ goodU =
              (Finset.univ : Finset (Fin 100 → singleBad)).map
                ⟨fun f r => (f r).1, fun f g h => by
                  funext r; exact Subtype.ext (congrFun h r)⟩ := by
            ext u
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, goodU, Finset.mem_filter,
              not_exists, not_le, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro h
              refine ⟨fun r => ⟨u r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
              simpa [htrueZ_eq] using h r
            · rintro ⟨f, rfl⟩ r
              have hmem := (Finset.mem_filter.mp (f r).2).2
              rw [htrueZ_eq]; exact hmem
          rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
        have hUcard : (Fintype.card U : ℝ) = N4 ^ 100 := by
          simp [U, N4]
        have hbadU_prob : ∑ u ∈ Finset.univ \ goodU, proto.pubLaw.pmf u ≤ (35 / 36 : ℝ) ^ 100 := by
          simp only [proto, ProbDist.uniform, Finset.sum_const, nsmul_eq_mul, hbadU_card, hUcard]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          calc (singleBad.card : ℝ) ^ 100
              ≤ ((35 / 36 : ℝ) * N4) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbad_single 100
            _ = (35 / 36 : ℝ) ^ 100 * N4 ^ 100 := mul_pow _ _ _
        have htot : (∑ u ∈ goodU, proto.pubLaw.pmf u) + ∑ u ∈ Finset.univ \ goodU, proto.pubLaw.pmf u = 1 := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ goodU)]; exact proto.pubLaw.sum_one
        linarith only [htot, hbadU_prob]
      -- Now lower-bound outputProb proto P true
      rw [outputProb_eq_sum_pubLaw proto P true]
      have h100 : (2 / 3 : ℝ) ≤ (1 - (35 / 36 : ℝ) ^ 100) * (9 / 10 : ℝ) := by
        have hpow : (35 / 36 : ℝ) ^ 100 ≤ 1 / 10 := by norm_num
        linarith
      have hstep1 : (1 - (35 / 36 : ℝ) ^ 100) * (9 / 10 : ℝ) ≤
          ∑ u ∈ goodU, proto.pubLaw.pmf u * (9 / 10 : ℝ) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hgoodU_prob (by norm_num)
      have hstep2 : ∑ u ∈ goodU, proto.pubLaw.pmf u * (9 / 10 : ℝ) ≤
          ∑ u ∈ goodU, proto.pubLaw.pmf u * ∑ z : Fin n → Bool,
            (if proto.decide u z = true then prefixProb proto P u n le_rfl z else 0) := by
        refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (proto.pubLaw.nonneg u)
        obtain ⟨r₀, hr₀⟩ := (Finset.mem_filter.mp hu).2
        refine (hgood_prob P u).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs with hgood hdec
        · exact le_rfl
        · exfalso
          have hnot : ¬ ∃ r : Fin 100, τ / 2 ≤ |hatZ z r| := by
            simpa [proto] using hdec
          have hlt : |hatZ z r₀| < τ / 2 := not_le.mp (fun h => hnot ⟨r₀, h⟩)
          have herr := hhatZ_err P u z r₀ hgood
          have htri : |trueZ P u r₀| - |hatZ z r₀| ≤ |hatZ z r₀ - trueZ P u r₀| := by
            rw [abs_sub_comm (hatZ z r₀) (trueZ P u r₀)]
            exact abs_sub_abs_le_abs_sub (trueZ P u r₀) (hatZ z r₀)
          linarith only [hr₀, hlt, herr, htri, hτ_pos]
        · exact prefixProb_nonneg ..
        · exact le_rfl
      have hstep3 : ∑ u ∈ goodU, proto.pubLaw.pmf u * ∑ z : Fin n → Bool,
            (if proto.decide u z = true then prefixProb proto P u n le_rfl z else 0) ≤
          ∑ u : U, proto.pubLaw.pmf u * ∑ z : Fin n → Bool,
            (if proto.decide u z = true then prefixProb proto P u n le_rfl z else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodU) (fun u _ _ =>
          mul_nonneg (proto.pubLaw.nonneg u) (Finset.sum_nonneg fun z _ => by
            split_ifs; exact prefixProb_nonneg ..; exact le_rfl))
      linarith only [h100, hstep1, hstep2, hstep3]
  -- Sample complexity bound n ≤ 2 * 10^9 / (ε² R)
  have hn_le : (n : ℝ) ≤ 2000000000 / (ε ^ 2 * R) := by
    have hth2 : ε ^ 2 / 16 ≤ th ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hth_ge 2; linarith
    have hdiv : 384000 / (R * th ^ 2) ≤ 384000 * 16 / (ε ^ 2 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1_le : (1 : ℝ) ≤ 1 / (ε ^ 2 * R) := by
      rw [one_le_div (by positivity)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hnR : (n : ℝ) = 300 * (m : ℝ) := by dsimp [n]; push_cast; ring
    rw [hnR]
    have hstep : 300 * (m : ℝ) ≤ 300 * (384000 * 16 / (ε ^ 2 * R) + 1 / (ε ^ 2 * R)) := by
      linarith
    have hnum : 300 * (384000 * 16 / (ε ^ 2 * R) + 1 / (ε ^ 2 * R)) ≤ 2000000000 / (ε ^ 2 * R) := by
      have : 300 * (384000 * 16 / (ε ^ 2 * R) + 1 / (ε ^ 2 * R)) =
          (300 * (384000 * 16 + 1)) / (ε ^ 2 * R) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  exact ⟨n, hn1, achievableNI_of_equiv proto hni hsol, hn_le⟩

end InfoTheory.PaperProofs.LdpIndependenceInteractivity

