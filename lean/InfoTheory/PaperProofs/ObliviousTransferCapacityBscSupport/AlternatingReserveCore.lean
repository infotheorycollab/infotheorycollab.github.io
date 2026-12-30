import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveTree

/-!
# Alternating-Reserve Core Toolkit (Theorem 1, Steps 1–2 Infrastructure)

Provides the self-contained probabilistic, algebraic, and single-block ideal tree
execution infrastructure for Theorem 1 (`thm:achiev`):
1. Elementary finite-space Chernoff/Hoeffding concentration (`iid_sum_tail_le`,
   `iid_sum_lower_tail_le`) via `exp u ≤ 1 + u + u^2` on `[-1, 1]`.
2. Two-universal linear hash family `linHash` over `𝔽₂` (`linHash_two_universal`).
3. Single-block finite-randomness ideal tree execution (`RBTree`, `rbTreeDist`,
   `TreeSignal`, `idealBlockExec`) with:
   - exact public-signal matching between tester and simulator (`idealBlockExec_tester_dist`,
     `idealBlockExec_sim_dist`),
   - deterministic zero-error on `L_b` (`idealBlockExec_zero_error`),
   - exact drop probability `= treeDropProb ≤ (2 d)^K`,
   - per-check reach probability `w_{v,j}` and conditional `Bern(q_{v,j})` parity law.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-! ### Part 1: Elementary Finite-Space Concentration (`iid_sum_tail_le`) -/

/-- `N`-fold i.i.d. product distribution of `P : ProbDist α` on `Fin N → α`. -/
def iidDist {α : Type} [Fintype α] (P : ProbDist α) (N : ℕ) : ProbDist (Fin N → α) where
  pmf := fun x => ∏ i : Fin N, P.pmf (x i)
  nonneg := fun x => Finset.prod_nonneg fun i _ => P.nonneg (x i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => P.sum_one

/-- Elementary quadratic upper bound `e^u ≤ 1 + u + u^2` for `|u| ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 + t + t ^ 2) * Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (1 - t) * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2) (1 + 2 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        have hfn : ((fun _ : ℝ => (1 : ℝ)) + id) = (fun s : ℝ => 1 + s) := by ext; simp
        rw [hfn] at h; simpa using h
      have hb : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h := ha.add hb
      have hfn : ((fun s : ℝ => 1 + s) + (fun s : ℝ => s ^ 2)) = (fun s : ℝ => 1 + s + s ^ 2) := by ext; simp
      rw [hfn] at h; exact h
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := by
        have h := (hasDerivAt_id t).neg
        have hfn : (-(id : ℝ → ℝ)) = (fun s : ℝ => -s) := by ext; simp
        rw [hfn] at h; exact h
      have h := (Real.hasDerivAt_exp (-t)).comp t hneg
      have hfn : (Real.exp ∘ fun s : ℝ => -s) = (fun s : ℝ => Real.exp (-s)) := rfl
      rw [hfn] at h
      convert h using 1; ring
    have hprod := h1.mul h2
    convert hprod using 1; ring
  have hg_cont : Continuous g := by
    dsimp only [g]; fun_prop
  have hg_ge1 : 1 ≤ g u := by
    have hg0 : g 0 = 1 := by simp [g]
    have hub : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
    by_cases hu0 : 0 ≤ u
    · have hmono : MonotoneOn g (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont.continuousOn
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have he : 0 < Real.exp (-t) := Real.exp_pos _
        have h1 : 0 ≤ t * (1 - t) := mul_nonneg (le_of_lt ht.1) (by linarith [ht.2])
        exact mul_nonneg h1 (le_of_lt he)
      rw [← hg0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hub.2⟩ hu0
    · have hanti : AntitoneOn g (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) hg_cont.continuousOn
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have he : 0 < Real.exp (-t) := Real.exp_pos _
        have h1 : t * (1 - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht.2) (by linarith [ht.2])
        exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt he)
      rw [← hg0]
      exact hanti ⟨hub.1, le_of_not_ge hu0⟩ ⟨by norm_num, le_rfl⟩ (le_of_not_ge hu0)
  have hmul := mul_le_mul_of_nonneg_right hg_ge1 (le_of_lt (Real.exp_pos u))
  dsimp only [g] at hmul
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Elementary finite-space upper-tail concentration (Hoeffding/Chernoff):
    for `0 ≤ f a ≤ B` (`B > 0`) and `μ = E_P[f]`,
    `Pr_{P^N}(∑ f(X_i) > N (μ + η)) ≤ exp(-N (min η B)^2 / (4 B^2))`. -/
theorem iid_sum_tail_le {α : Type} [Fintype α] (P : ProbDist α)
    (f : α → ℝ) {B : ℝ} (hB : 0 < B) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ B)
    (N : ℕ) {η : ℝ} (hη : 0 < η) :
    let μ := ∑ a : α, P.pmf a * f a
    (∑ x : Fin N → α,
      if (N : ℝ) * (μ + η) < ∑ i : Fin N, f (x i) then (iidDist P N).pmf x else 0) ≤
      Real.exp (-(N : ℝ) * (min η B) ^ 2 / (4 * B ^ 2)) := by
  dsimp only
  set μ := ∑ a : α, P.pmf a * f a
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hf a).1
  have hμ_le : μ ≤ B := by
    calc μ ≤ ∑ a : α, P.pmf a * B :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a).2 (P.nonneg a)
      _ = (∑ a : α, P.pmf a) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [P.sum_one, one_mul]
  set t : ℝ := min (η / (2 * B ^ 2)) (1 / B)
  have ht_pos : 0 < t := lt_min (div_pos hη (by positivity)) (div_pos one_pos hB)
  have ht_le : t ≤ 1 / B := min_le_right _ _
  -- Step 1: Single-coordinate MGF bound E[exp(t (f - μ))] ≤ exp(t^2 B^2)
  have hmgf1 : ∑ a : α, P.pmf a * Real.exp (t * (f a - μ)) ≤ Real.exp (t ^ 2 * B ^ 2) := by
    have hpt : ∀ a : α, P.pmf a * Real.exp (t * (f a - μ)) ≤
        P.pmf a * (1 + t * (f a - μ) + (t * (f a - μ)) ^ 2) := by
      intro a
      refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) (P.nonneg a)
      rw [abs_mul, abs_of_pos ht_pos]
      have hfa : |f a - μ| ≤ B := abs_le.mpr ⟨by linarith [(hf a).1], by linarith [(hf a).2]⟩
      calc t * |f a - μ| ≤ (1 / B) * B := mul_le_mul ht_le hfa (abs_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hB)
    have hsum1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    have hmean0 : ∑ a : α, P.pmf a * (f a - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
      dsimp only [μ]; ring
    have hsq_le : ∑ a : α, P.pmf a * (t * (f a - μ)) ^ 2 ≤ t ^ 2 * B ^ 2 := by
      calc ∑ a : α, P.pmf a * (t * (f a - μ)) ^ 2
          ≤ ∑ a : α, P.pmf a * (t ^ 2 * B ^ 2) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg a)
            rw [mul_pow]
            have hfa : (f a - μ) ^ 2 ≤ B ^ 2 := by
              rw [← sq_abs (f a - μ)]
              exact sq_le_sq' (by linarith [abs_nonneg (f a - μ)])
                (abs_le.mpr ⟨by linarith [(hf a).1], by linarith [(hf a).2]⟩)
            exact mul_le_mul_of_nonneg_left hfa (sq_nonneg t)
        _ = (∑ a : α, P.pmf a) * (t ^ 2 * B ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = t ^ 2 * B ^ 2 := by rw [P.sum_one, one_mul]
    have hexpand : ∑ a : α, P.pmf a * (1 + t * (f a - μ) + (t * (f a - μ)) ^ 2) =
        1 + t * (∑ a : α, P.pmf a * (f a - μ)) + ∑ a : α, P.pmf a * (t * (f a - μ)) ^ 2 := by
      have h1 : ∀ a : α, P.pmf a * (1 + t * (f a - μ) + (t * (f a - μ)) ^ 2) =
          P.pmf a + t * (P.pmf a * (f a - μ)) + P.pmf a * (t * (f a - μ)) ^ 2 := fun a => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one]
    have hlin : 1 + t ^ 2 * B ^ 2 ≤ Real.exp (t ^ 2 * B ^ 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 * B ^ 2)]
    rw [hmean0, mul_zero, add_zero] at hexpand
    linarith
  -- Step 2: Product MGF over N i.i.d. coordinates
  have hmgfN : ∑ x : Fin N → α, (iidDist P N).pmf x * Real.exp (t * ∑ i : Fin N, (f (x i) - μ)) ≤
      Real.exp ((N : ℝ) * (t ^ 2 * B ^ 2)) := by
    have hprod : ∑ x : Fin N → α, (iidDist P N).pmf x * Real.exp (t * ∑ i : Fin N, (f (x i) - μ)) =
        (∑ a : α, P.pmf a * Real.exp (t * (f a - μ))) ^ N := by
      have hterm : ∀ x : Fin N → α,
          (iidDist P N).pmf x * Real.exp (t * ∑ i : Fin N, (f (x i) - μ)) =
          ∏ i : Fin N, (P.pmf (x i) * Real.exp (t * (f (x i) - μ))) := by
        intro x
        unfold iidDist; dsimp only
        rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin N) a => P.pmf a * Real.exp (t * (f a - μ))),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hbase_nn : 0 ≤ ∑ a : α, P.pmf a * Real.exp (t * (f a - μ)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (le_of_lt (Real.exp_pos _))
    calc (∑ a : α, P.pmf a * Real.exp (t * (f a - μ))) ^ N
        ≤ (Real.exp (t ^ 2 * B ^ 2)) ^ N := pow_le_pow_left₀ hbase_nn hmgf1 N
      _ = Real.exp ((N : ℝ) * (t ^ 2 * B ^ 2)) := by rw [← Real.exp_nat_mul]
  -- Step 3: Markov inequality
  have hmarkov : (∑ x : Fin N → α,
      if (N : ℝ) * (μ + η) < ∑ i : Fin N, f (x i) then (iidDist P N).pmf x else 0) *
      Real.exp (t * ((N : ℝ) * η)) ≤ Real.exp ((N : ℝ) * (t ^ 2 * B ^ 2)) := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hmgfN
    split_ifs with hgt
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ((iidDist P N).nonneg x)
      have hsum_sub : ∑ i : Fin N, (f (x i) - μ) = (∑ i : Fin N, f (x i)) - (N : ℝ) * μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_sub]
      have : (N : ℝ) * η < (∑ i : Fin N, f (x i)) - (N : ℝ) * μ := by linarith
      exact mul_le_mul_of_nonneg_left (le_of_lt this) (le_of_lt ht_pos)
    · rw [zero_mul]
      exact mul_nonneg ((iidDist P N).nonneg x) (le_of_lt (Real.exp_pos _))
  -- Step 4: Divide by exp(t N η) and lower-bound t η - t^2 B^2 ≥ (min η B)^2 / (4 B^2)
  have hprob_le : (∑ x : Fin N → α,
      if (N : ℝ) * (μ + η) < ∑ i : Fin N, f (x i) then (iidDist P N).pmf x else 0) ≤
      Real.exp (-(N : ℝ) * (t * η - t ^ 2 * B ^ 2)) := by
    have hdiv := (le_div_iff₀ (Real.exp_pos (t * ((N : ℝ) * η)))).mpr hmarkov
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : (N : ℝ) * (t ^ 2 * B ^ 2) - t * ((N : ℝ) * η) =
        -(N : ℝ) * (t * η - t ^ 2 * B ^ 2) := by ring
    rwa [hexp_eq] at hdiv
  refine le_trans hprob_le (Real.exp_le_exp.mpr ?_)
  have hrate : (min η B) ^ 2 / (4 * B ^ 2) ≤ t * η - t ^ 2 * B ^ 2 := by
    by_cases hcase : η ≤ 2 * B
    · have ht_eq : t = η / (2 * B ^ 2) := min_eq_left (by
        rw [div_le_div_iff₀ (by positivity) hB]; nlinarith)
      rw [ht_eq]
      have hmin_le : (min η B) ^ 2 ≤ η ^ 2 :=
        sq_le_sq' (by linarith [le_min (le_of_lt hη) (le_of_lt hB)]) (min_le_left _ _)
      have hsimp : η / (2 * B ^ 2) * η - (η / (2 * B ^ 2)) ^ 2 * B ^ 2 = η ^ 2 / (4 * B ^ 2) := by
        field_simp [ne_of_gt hB]; ring
      rw [hsimp]
      exact div_le_div_of_nonneg_right hmin_le (by positivity)
    · have hgt : 2 * B < η := lt_of_not_ge hcase
      have ht_eq : t = 1 / B := min_eq_right (by
        rw [div_le_div_iff₀ hB (by positivity)]; nlinarith)
      rw [ht_eq, min_eq_right (by linarith)]
      have h1 : B ^ 2 / (4 * B ^ 2) = 1 / 4 := by field_simp [ne_of_gt hB]
      have h2 : 1 / B * η - (1 / B) ^ 2 * B ^ 2 = η / B - 1 := by
        field_simp [ne_of_gt hB]
      rw [h1, h2]
      have h3 : 2 < η / B := (lt_div_iff₀ hB).mpr (by linarith)
      linarith
  have hmul := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg N)
  have hsimp : -(N : ℝ) * (min η B) ^ 2 / (4 * B ^ 2) = -((N : ℝ) * ((min η B) ^ 2 / (4 * B ^ 2))) := by ring
  rw [hsimp]
  linarith

/-- Lower-tail corollary of `iid_sum_tail_le`:
    `Pr_{P^N}(∑ f(X_i) < N (μ - η)) ≤ exp(-N (min η B)^2 / (4 B^2))`. -/
theorem iid_sum_lower_tail_le {α : Type} [Fintype α] (P : ProbDist α)
    (f : α → ℝ) {B : ℝ} (hB : 0 < B) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ B)
    (N : ℕ) {η : ℝ} (hη : 0 < η) :
    let μ := ∑ a : α, P.pmf a * f a
    (∑ x : Fin N → α,
      if ∑ i : Fin N, f (x i) < (N : ℝ) * (μ - η) then (iidDist P N).pmf x else 0) ≤
      Real.exp (-(N : ℝ) * (min η B) ^ 2 / (4 * B ^ 2)) := by
  dsimp only
  have h := iid_sum_tail_le P (fun a => B - f a) hB (fun a => ⟨by linarith [(hf a).2], by linarith [(hf a).1]⟩) N hη
  dsimp only at h
  have hμ' : ∑ a : α, P.pmf a * (B - f a) = B - ∑ a : α, P.pmf a * f a := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  rw [hμ'] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsum : ∑ i : Fin N, (B - f (x i)) = (N : ℝ) * B - ∑ i : Fin N, f (x i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hiff : ∑ i : Fin N, f (x i) < (N : ℝ) * ((∑ a : α, P.pmf a * f a) - η) ↔
      (N : ℝ) * (B - (∑ a : α, P.pmf a * f a) + η) < (N : ℝ) * B - ∑ i : Fin N, f (x i) := by
    constructor <;> intro hh <;> linarith
  simp only [hiff]

/-! ### Part 2: Two-Universal Linear Hash Family over `𝔽₂` -/

local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Linearity of `dotF2` in its second argument. -/
lemma dotF2_xor_right {m : ℕ} (c e₁ e₂ : Fin m → Bool) :
    dotF2 c (fun i => xor (e₁ i) (e₂ i)) = xor (dotF2 c e₁) (dotF2 c e₂) := by
  unfold dotF2
  have h : ∀ s : Finset (Fin m),
      s.fold xor false (fun i => c i && xor (e₁ i) (e₂ i)) =
      xor (s.fold xor false (fun i => c i && e₁ i)) (s.fold xor false (fun i => c i && e₂ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha, ih]
      cases c a <;> cases e₁ a <;> cases e₂ a <;>
        cases t.fold xor false (fun i => c i && e₁ i) <;>
        cases t.fold xor false (fun i => c i && e₂ i) <;> rfl
  exact h Finset.univ

/-- Linear matrix hash `F_A(x) = A x` over `𝔽₂`. -/
def linHash {n_in ℓ : ℕ} (A : Fin ℓ → Fin n_in → Bool) (x : Fin n_in → Bool) : Fin ℓ → Bool :=
  fun r => dotF2 (A r) x

/-- **Two-universality of `linHash`**:
    For any `x₁ ≠ x₂`, the collision probability under a uniform matrix `A : Fin ℓ → Fin n_in → Bool`
    is exactly `2^{-ℓ} = |{0,1}^ℓ|⁻¹`. -/
theorem linHash_two_universal {n_in ℓ : ℕ} {x₁ x₂ : Fin n_in → Bool} (hne : x₁ ≠ x₂) :
    (∑ A : Fin ℓ → Fin n_in → Bool,
      if linHash A x₁ = linHash A x₂
      then (ProbDist.uniform : ProbDist (Fin ℓ → Fin n_in → Bool)).pmf A else 0) =
    ((Fintype.card (Fin ℓ → Bool) : ℝ))⁻¹ := by
  set d : Fin n_in → Bool := fun i => xor (x₁ i) (x₂ i)
  have hd_ne : d ≠ fun _ => false := by
    intro h0; apply hne; funext i
    have hi := congrFun h0 i
    dsimp only [d] at hi
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
  have hiff : ∀ A : Fin ℓ → Fin n_in → Bool,
      (linHash A x₁ = linHash A x₂) ↔ ∀ r : Fin ℓ, dotF2 (A r) d = false := by
    intro A; constructor
    · intro h r
      have hr := congrFun h r
      dsimp only [linHash] at hr
      dsimp only [d]
      rw [dotF2_xor_right, hr]; simp
    · intro h; funext r
      have hr := h r
      dsimp only [d] at hr
      rw [dotF2_xor_right] at hr
      dsimp only [linHash]
      cases h1 : dotF2 (A r) x₁ <;> cases h2 : dotF2 (A r) x₂ <;> simp_all
  have hcard_row : (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)).card * 2 = 2 ^ n_in := by
    have ht := card_dotF2_true hd_ne
    have htot : (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = true)).card +
        (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)).card = 2 ^ n_in := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = true))
          (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)) := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = true)) ∪
          (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)) = Finset.univ := by
        ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases dotF2 c d <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hcard_mat : (Finset.univ.filter (fun A : Fin ℓ → Fin n_in → Bool => ∀ r, dotF2 (A r) d = false)).card =
      (Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)).card ^ ℓ := by
    have hpi : Finset.univ.filter (fun A : Fin ℓ → Fin n_in → Bool => ∀ r, dotF2 (A r) d = false) =
        Fintype.piFinset (fun _ : Fin ℓ => Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)) := by
      ext A; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ A : Fin ℓ → Fin n_in → Bool,
      if linHash A x₁ = linHash A x₂
      then (ProbDist.uniform : ProbDist (Fin ℓ → Fin n_in → Bool)).pmf A else 0) =
      ((Finset.univ.filter (fun A : Fin ℓ → Fin n_in → Bool => ∀ r, dotF2 (A r) d = false)).card : ℝ) /
      ((Fintype.card (Fin ℓ → Fin n_in → Bool) : ℝ)) := by
    simp_rw [hiff]
    unfold ProbDist.uniform; dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum, hcard_mat]
  have hcard_tot : (Fintype.card (Fin ℓ → Fin n_in → Bool) : ℝ) = ((2 : ℝ) ^ n_in) ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have hcard_out : (Fintype.card (Fin ℓ → Bool) : ℝ) = (2 : ℝ) ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hrow_r : ((Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)).card : ℝ) =
      (2 : ℝ) ^ n_in / 2 := by
    have : ((Finset.univ.filter (fun c : Fin n_in → Bool => dotF2 c d = false)).card : ℝ) * 2 =
        (2 : ℝ) ^ n_in := by exact_mod_cast hcard_row
    linarith
  rw [Nat.cast_pow, hcard_tot, hcard_out, hrow_r, div_pow, div_div, mul_comm ((2 : ℝ) ^ ℓ), ← div_div]
  rw [div_self (by positivity : ((2 : ℝ) ^ n_in) ^ ℓ ≠ 0), one_div]

/-! ### Part 3: Single-Block Ideal Tree Execution (`RBTree`, `TreeSignal`, `idealBlockExec`) -/

/-- Bob's finite private randomness for one block in the alternating-reserve tree of depth `K`. -/
abbrev RBTree {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) : (K : ℕ) → IdealTreeNode m d → Type
  | 0, _ => Unit
  | K + 1, v =>
      (Fin (halvingCheckList v.Pv).length → Bool) ×
      Option (Fin (halvingCheckList v.Pv).length) ×
      (∀ j : Fin (halvingCheckList v.Pv).length, RBTree hd K (childNode hd v j))

noncomputable instance instFintypeRBTree {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d), Fintype (RBTree hd K v)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | K + 1, v =>
    letI : ∀ j, Fintype (RBTree hd K (childNode hd v j)) := fun j => instFintypeRBTree hd K (childNode hd v j)
    inferInstanceAs (Fintype ((Fin (halvingCheckList v.Pv).length → Bool) ×
      Option (Fin (halvingCheckList v.Pv).length) ×
      (∀ j : Fin (halvingCheckList v.Pv).length, RBTree hd K (childNode hd v j))))

/-- Dummy-stop probability `q_j / (1 - q_j) ∈ [0, 1]` for check `j` at node `v`. -/
noncomputable def dummyStopProb {m : ℕ} {d : ℝ} (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) : ℝ :=
  let q := checkCondHitProb v.Pv (halvingCheckList v.Pv) j
  q / (1 - q)

lemma checkCondHitProb_bounds {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) :
    0 ≤ checkCondHitProb v.Pv (halvingCheckList v.Pv) j ∧
    checkCondHitProb v.Pv (halvingCheckList v.Pv) j ≤ 1 / 4 := by
  have hu4 : nonzeroMass v.Pv ≤ 1 / 4 := le_trans v.hPv hd
  constructor
  · unfold checkCondHitProb; split_ifs
    · exact le_rfl
    · exact div_nonneg
        (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
        (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
  · exact le_trans (checkCondHitProb_le_nonzeroMass v.Pv (halvingCheckList v.Pv) j hu4) hu4

lemma dummyStopProb_bounds {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) :
    0 ≤ dummyStopProb v j ∧ dummyStopProb v j ≤ 1 := by
  have hq := checkCondHitProb_bounds hd v j
  unfold dummyStopProb
  exact ⟨div_nonneg hq.1 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Independent product of `Fin L` Bernoulli distributions for dummy-stop coins. -/
noncomputable def dummyCoinsDist {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d) :
    ProbDist (Fin (halvingCheckList v.Pv).length → Bool) where
  pmf := fun coins => ∏ j : Fin (halvingCheckList v.Pv).length,
    (ProbDist.bernoulli (dummyStopProb v j) (dummyStopProb_bounds hd v j).1
      (dummyStopProb_bounds hd v j).2).pmf (coins j)
  nonneg := fun coins => Finset.prod_nonneg fun j _ =>
    (ProbDist.bernoulli _ _ _).nonneg (coins j)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ => (ProbDist.bernoulli _ _ _).sum_one

/-- Simulator stopping distribution on `Option (Fin L_v)` inside the reserve `R_v`:
    `some j` has mass `nodeStopProb v j / v.rv`, `none` has mass `1 - (∑ j, nodeStopProb v j) / v.rv`. -/
noncomputable def simStopDist {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d) :
    ProbDist (Option (Fin (halvingCheckList v.Pv).length)) where
  pmf := fun o => match o with
    | some j => nodeStopProb v j / v.rv
    | none => 1 - (∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j) / v.rv
  nonneg := fun o => by
    have hr_pos : 0 < v.rv := by linarith [v.hrv_ge]
    cases o with
    | some j => exact div_nonneg (nodeStopProb_nonneg hd v j) (le_of_lt hr_pos)
    | none =>
      have hsum := node_total_stop_prob_le hd v
      have hdiv : (∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j) / v.rv ≤ 1 :=
        (div_le_one hr_pos).mpr (by linarith [v.hrv_ge])
      linarith
  sum_one := by
    rw [Fintype.sum_option, ← Finset.sum_div]
    ring

/-- Independent product distribution over a `Fin L`-indexed family of `ProbDist`s. -/
noncomputable def piProbDist {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, ProbDist (α i)) : ProbDist (∀ i, α i) where
  pmf := fun f => ∏ i : ι, (P i).pmf (f i)
  nonneg := fun f => Finset.prod_nonneg fun i _ => (P i).nonneg (f i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (P i).sum_one

/-- Bob's finite single-block randomness distribution `rbTreeDist`. -/
noncomputable def rbTreeDist {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → (v : IdealTreeNode m d) → ProbDist (RBTree hd K v)
  | 0, _ => { pmf := fun _ => 1, nonneg := fun _ => zero_le_one, sum_one := by change ∑ _ : Unit, (1 : ℝ) = 1; simp }
  | K + 1, v =>
    letI : ∀ j, Fintype (RBTree hd K (childNode hd v j)) :=
      fun j => instFintypeRBTree hd K (childNode hd v j)
    (dummyCoinsDist hd v).prod ((simStopDist hd v).prod (piProbDist fun j => rbTreeDist hd K (childNode hd v j)))

/-- Public stopping path of one block in the alternating-reserve tree of depth `K`. -/
inductive TreeSignal {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) : (K : ℕ) → IdealTreeNode m d → Type
  | drop {v : IdealTreeNode m d} : TreeSignal hd 0 v
  | done {K : ℕ} {v : IdealTreeNode m d} : TreeSignal hd (K + 1) v
  | branch {K : ℕ} {v : IdealTreeNode m d} (j : Fin (halvingCheckList v.Pv).length)
      (sub : TreeSignal hd K (childNode hd v j)) : TreeSignal hd (K + 1) v

noncomputable instance instDecidableEqTreeSignal {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4}
    {K : ℕ} {v : IdealTreeNode m d} : DecidableEq (TreeSignal hd K v) :=
  Classical.decEq _

noncomputable def treeSignalEquiv {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (K : ℕ) (v : IdealTreeNode m d) :
    TreeSignal hd (K + 1) v ≃
      Unit ⊕ (Σ j : Fin (halvingCheckList v.Pv).length, TreeSignal hd K (childNode hd v j)) where
  toFun
    | .done => Sum.inl ()
    | .branch j sub => Sum.inr ⟨j, sub⟩
  invFun
    | Sum.inl () => .done
    | Sum.inr ⟨j, sub⟩ => .branch j sub
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨j, sub⟩ <;> rfl

noncomputable instance instFintypeTreeSignal {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d), Fintype (TreeSignal hd K v)
  | 0, v => Fintype.ofEquiv Unit
      { toFun := fun _ => TreeSignal.drop
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun s => by cases s; rfl }
  | K + 1, v =>
    letI : ∀ j, Fintype (TreeSignal hd K (childNode hd v j)) :=
      fun j => instFintypeTreeSignal hd K (childNode hd v j)
    Fintype.ofEquiv _ (treeSignalEquiv hd K v).symm

/-- Final public label of a `TreeSignal`: `some false` (`L_0`), `some true` (`L_1`), or `none` (`L_drop`). -/
noncomputable def treeSignalLabel {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeSignal hd K v → Option Bool
  | 0, _, .drop => none
  | _ + 1, v, .done => some v.av
  | _ + 1, _, .branch _ sub => treeSignalLabel sub

/-- First index `j : Fin L` where `pred j = true`, or `none`. -/
def firstTrue {L : ℕ} (pred : Fin L → Bool) : Option (Fin L) :=
  let rec go : (k : ℕ) → k ≤ L → Option (Fin L)
    | 0, _ => none
    | k + 1, hk =>
      match go k (Nat.le_of_succ_le hk) with
      | some j => some j
      | none => if pred ⟨k, hk⟩ = true then some ⟨k, hk⟩ else none
  go L le_rfl

lemma firstTrue_go_eq_some_iff {L : ℕ} (pred : Fin L → Bool) :
    ∀ (k : ℕ) (hk : k ≤ L) (j : Fin L),
      firstTrue.go pred k hk = some j ↔
        j.1 < k ∧ (∀ i : Fin j.1, pred ⟨i.1, lt_trans i.2 j.2⟩ = false) ∧ pred j = true
  | 0, _, j => by simp [firstTrue.go]
  | k + 1, hk, j => by
    unfold firstTrue.go
    cases hprev : firstTrue.go pred k (Nat.le_of_succ_le hk) with
    | some j₀ =>
      have hj₀ := (firstTrue_go_eq_some_iff pred k (Nat.le_of_succ_le hk) j₀).mp hprev
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.lt_succ_of_lt hj₀.1, hj₀.2.1, hj₀.2.2⟩
      · rintro ⟨hjk, hall, hj⟩
        ext
        by_contra hne
        rcases lt_trichotomy j₀.1 j.1 with hlt | heq | hgt
        · have := hall ⟨j₀.1, hlt⟩; rw [hj₀.2.2] at this; cases this
        · exact hne heq
        · have := hj₀.2.1 ⟨j.1, hgt⟩; rw [hj] at this; cases this
    | none =>
      have hnone : ∀ i : Fin L, i.1 < k → pred i = false := by
        intro i hi
        by_contra hne
        have htrue : pred i = true := by cases h : pred i <;> simp_all
        -- find least index < k with pred = true
        have hex : ∃ m < k, ∃ hm : m < L, pred ⟨m, hm⟩ = true := ⟨i.1, hi, i.2, htrue⟩
        classical
        let m₀ := Nat.find hex
        have hm₀ := Nat.find_spec hex
        have hm₀_lt : m₀ < k := hm₀.1
        obtain ⟨hm₀L, hm₀t⟩ := hm₀.2
        have hall0 : ∀ r : Fin m₀, pred ⟨r.1, lt_trans r.2 hm₀L⟩ = false := by
          intro r
          by_contra hr
          have hrt : pred ⟨r.1, lt_trans r.2 hm₀L⟩ = true := by cases h : pred _ <;> simp_all
          exact Nat.find_min hex r.2 ⟨lt_trans r.2 hm₀_lt, lt_trans r.2 hm₀L, hrt⟩
        have hsome := (firstTrue_go_eq_some_iff pred k (Nat.le_of_succ_le hk) ⟨m₀, hm₀L⟩).mpr
          ⟨hm₀_lt, hall0, hm₀t⟩
        rw [hprev] at hsome; cases hsome
      by_cases hpk : pred ⟨k, hk⟩ = true
      · simp only [hpk, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.lt_succ_self k, fun i => hnone ⟨i.1, lt_trans i.2 hk⟩ i.2, hpk⟩
        · rintro ⟨hjk, _, hj⟩
          ext
          by_contra hne
          have hne' : j.1 ≠ k := fun h => hne (by simpa using h.symm)
          have hlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) hne'
          have := hnone j hlt
          rw [hj] at this; cases this
      · simp only [hpk, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hjk, _, hj⟩
        by_cases heq : j.1 = k
        · have : j = ⟨k, hk⟩ := Fin.ext heq
          rw [this] at hj; exact hpk hj
        · have hlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) heq
          have := hnone j hlt
          rw [hj] at this; cases this

lemma firstTrue_eq_some_iff {L : ℕ} (pred : Fin L → Bool) (j : Fin L) :
    firstTrue pred = some j ↔
      (∀ i : Fin j.1, pred ⟨i.1, lt_trans i.2 j.2⟩ = false) ∧ pred j = true := by
  unfold firstTrue
  rw [firstTrue_go_eq_some_iff]
  exact ⟨fun h => h.2, fun h => ⟨j.2, h⟩⟩

lemma firstTrue_eq_none_iff {L : ℕ} (pred : Fin L → Bool) :
    firstTrue pred = none ↔ ∀ j : Fin L, pred j = false := by
  constructor
  · intro h j
    by_contra hne
    have htrue : pred j = true := by cases hp : pred j <;> simp_all
    have hex : ∃ m < L, ∃ hm : m < L, pred ⟨m, hm⟩ = true := ⟨j.1, j.2, j.2, htrue⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ := Nat.find_spec hex
    obtain ⟨hm₀L, hm₀t⟩ := hm₀.2
    have hall0 : ∀ r : Fin m₀, pred ⟨r.1, lt_trans r.2 hm₀L⟩ = false := by
      intro r; by_contra hr
      have hrt : pred ⟨r.1, lt_trans r.2 hm₀L⟩ = true := by cases hp : pred _ <;> simp_all
      exact Nat.find_min hex r.2 ⟨lt_trans r.2 hm₀.1, lt_trans r.2 hm₀L, hrt⟩
    have hsome := (firstTrue_eq_some_iff pred ⟨m₀, hm₀L⟩).mpr ⟨hall0, hm₀t⟩
    rw [h] at hsome; cases hsome
  · intro hall
    cases h : firstTrue pred with
    | none => rfl
    | some j =>
      have hj := (firstTrue_eq_some_iff pred j).mp h
      rw [hall j] at hj; cases hj.2

/-- Ideal single-block execution of the alternating-reserve tree of depth `K`. -/
noncomputable def idealBlockExec {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → (v : IdealTreeNode m d) →
    Bool → Bool → (Fin m → Bool) → RBTree hd K v → TreeSignal hd K v
  | 0, _, _, _, _, _ => TreeSignal.drop
  | K + 1, v, b, inReserve, e, rb =>
    if b = v.av then
      let cs := halvingCheckList v.Pv
      match firstTrue (fun j : Fin cs.length => dotF2 (cs.get j) e || rb.1 j) with
      | none => TreeSignal.done
      | some j =>
        let nextReserve := !(dotF2 (cs.get j) e)
        TreeSignal.branch j (idealBlockExec hd K (childNode hd v j) b nextReserve e (rb.2.2 j))
    else
      if inReserve then
        match rb.2.1 with
        | none => TreeSignal.done
        | some j =>
          TreeSignal.branch j (idealBlockExec hd K (childNode hd v j) b true e (rb.2.2 j))
      else
        TreeSignal.done

/-- **Zero-error property of `idealBlockExec`**:
    If `(b = v.av → 0 < v.Pv.pmf e)` and `(b ≠ v.av → inReserve = true → 0 < v.Qv.pmf e)`,
    then `treeSignalLabel (idealBlockExec hd K v b inReserve e rb) = some b → e = 0^m`. -/
theorem idealBlockExec_zero_error {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d) (b inReserve : Bool) (e : Fin m → Bool) (rb : RBTree hd K v),
      (b = v.av → 0 < v.Pv.pmf e) →
      (b ≠ v.av → inReserve = true → 0 < v.Qv.pmf e) →
      treeSignalLabel (idealBlockExec hd K v b inReserve e rb) = some b →
      e = fun _ => false
  | 0, _, _, _, _, _, _, _, hlab => by simp [idealBlockExec, treeSignalLabel] at hlab
  | K + 1, v, b, inReserve, e, rb, hPv, hQv, hlab => by
    unfold idealBlockExec at hlab
    split_ifs at hlab with hba hres
    · -- Tester (b = v.av)
      cases hft : firstTrue (fun j : Fin (halvingCheckList v.Pv).length =>
          dotF2 ((halvingCheckList v.Pv).get j) e || rb.1 j) with
      | none =>
        have hall := (firstTrue_eq_none_iff _).mp hft
        have hzero : ∀ j : Fin (halvingCheckList v.Pv).length,
            dotF2 ((halvingCheckList v.Pv).get j) e = false := by
          intro j; have := hall j; cases h : dotF2 ((halvingCheckList v.Pv).get j) e <;> simp_all
        by_contra hne
        have hmem : e ∈ nonzeroSupport v.Pv := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne, hPv hba⟩
        obtain ⟨j, hj⟩ := buildHalvingChecks_exhausts v.Pv (nonzeroSupport v.Pv)
          (fun e' he' => (Finset.mem_filter.mp he').2) e hmem
        have hj' : dotF2 ((halvingCheckList v.Pv).get j) e = true := hj
        rw [hzero j] at hj'; cases hj'
      | some j =>
        dsimp only at hlab
        rw [hft] at hlab
        dsimp only [treeSignalLabel] at hlab
        have hj := (firstTrue_eq_some_iff _ j).mp hft
        refine idealBlockExec_zero_error hd K (childNode hd v j) b (!(dotF2 ((halvingCheckList v.Pv).get j) e))
          e (rb.2.2 j) ?_ ?_ hlab
        · intro hchild
          dsimp only [childNode] at hchild
          rw [hba] at hchild
          cases ha : v.av <;> rw [ha] at hchild <;> cases hchild
        · intro _ hmiss
          dsimp only [childNode, childReserveDist]
          have hje : dotF2 ((halvingCheckList v.Pv).get j) e = false := by
            cases h : dotF2 ((halvingCheckList v.Pv).get j) e <;> simp_all
          have hall_le : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < (halvingCheckList v.Pv).length),
              dotF2 ((halvingCheckList v.Pv).get ⟨i, hil⟩) e = false := by
            intro i hij hil
            by_cases hi : i < j.1
            · have := hj.1 ⟨i, hi⟩
              cases h : dotF2 ((halvingCheckList v.Pv).get ⟨i, hil⟩) e <;> simp_all
            · have heq : (⟨i, hil⟩ : Fin (halvingCheckList v.Pv).length) = j := Fin.ext (show i = j.1 by omega)
              rw [heq]; exact hje
          rw [if_pos hall_le]
          have hsurv_pos : 0 < checkSurvProb v.Pv (halvingCheckList v.Pv) (j.1 + 1) := by
            have := checkSurvProb_ge_zero_mass v.Pv (halvingCheckList v.Pv) (j.1 + 1)
            linarith [v.hPv]
          exact div_pos (hPv hba) hsurv_pos
    · -- Simulator (b ≠ v.av) with inReserve = true
      cases hsim : rb.2.1 with
      | none =>
        rw [hsim] at hlab
        dsimp only [treeSignalLabel] at hlab
        exact absurd (Option.some.inj hlab).symm hba
      | some j =>
        rw [hsim] at hlab
        dsimp only [treeSignalLabel] at hlab
        refine idealBlockExec_zero_error hd K (childNode hd v j) b true e (rb.2.2 j) ?_ ?_ hlab
        · intro _
          dsimp only [childNode]
          exact hQv hba hres
        · intro hchild _
          change b ≠ !v.av at hchild
          cases hb : b <;> cases ha : v.av <;> simp_all
    · -- Simulator (b ≠ v.av) with inReserve = false
      unfold treeSignalLabel at hlab
      exact absurd (Option.some.inj hlab).symm hba

/-- Ideal public probability `treeSignalProb hd K v s` of a `TreeSignal`, independent of `B`. -/
noncomputable def treeSignalProb {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeSignal hd K v → ℝ
  | 0, _, .drop => 1
  | _ + 1, v, .done => 1 - ∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j
  | _ + 1, v, .branch j sub => nodeStopProb v j * treeSignalProb hd sub

lemma treeSignalProb_drop_eq {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d),
      (∑ s : TreeSignal hd K v, if treeSignalLabel s = none then treeSignalProb hd s else 0) =
        treeDropProb hd K v
  | 0, v => by
    have huniv : (Finset.univ : Finset (TreeSignal hd 0 v)) = {TreeSignal.drop} := by
      ext s; cases s; simp
    rw [huniv, Finset.sum_singleton]
    simp [treeSignalLabel, treeSignalProb, treeDropProb]
  | K + 1, v => by
    letI : ∀ j, Fintype (TreeSignal hd K (childNode hd v j)) :=
      fun j => instFintypeTreeSignal hd K (childNode hd v j)
    rw [← Equiv.sum_comp (treeSignalEquiv hd K v).symm]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
    simp only [treeSignalEquiv, Equiv.coe_fn_symm_mk, treeSignalLabel, reduceCtorEq, ↓reduceIte,
      zero_add, treeSignalProb, treeDropProb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← treeSignalProb_drop_eq hd K (childNode hd v j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

/-- Exact identity relating `nodeSigma`, `checkSurvProb`, and the product of `1 - dummyStopProb`. -/
lemma prod_one_sub_dummyStopProb {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d) :
    ∀ (k : ℕ) (hk : k ≤ (halvingCheckList v.Pv).length),
      checkSurvProb v.Pv (halvingCheckList v.Pv) k *
        (∏ i ∈ Finset.range k,
          if hi : i < (halvingCheckList v.Pv).length then (1 - dummyStopProb v ⟨i, hi⟩) else 1) =
        nodeSigma v.Pv (halvingCheckList v.Pv) k := by
  intro k hk
  let cs := halvingCheckList v.Pv
  have hu4 : nonzeroMass v.Pv ≤ 1 / 4 := le_trans v.hPv hd
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, nodeSigma, Nat.zero_min]
    unfold checkSurvProb; simp [v.Pv.sum_one]
  | succ n ih =>
    have hn_lt : n < cs.length := hk
    have hsurv_pos : 0 < checkSurvProb v.Pv cs n := by
      have := checkSurvProb_ge_zero_mass v.Pv cs n; linarith
    have hsurv_step : checkSurvProb v.Pv cs (n + 1) =
        checkSurvProb v.Pv cs n * (1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) := by
      unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
      have hsplit : checkSurvProb v.Pv cs (n + 1) + checkHitMass v.Pv cs ⟨n, hn_lt⟩ =
          checkSurvProb v.Pv cs n := by
        unfold checkSurvProb checkHitMass
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hall : ∀ i : Fin n, dotF2 (cs.get ⟨i.1, lt_trans i.2 hn_lt⟩) e = false
        · have hs0 : ∀ (i : ℕ) (_hij : i < n) (hil : i < cs.length),
              dotF2 (cs.get ⟨i, hil⟩) e = false := fun i hij _ => hall ⟨i, hij⟩
          by_cases hj : dotF2 (cs.get ⟨n, hn_lt⟩) e = true
          · have hnot : ¬ ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
                dotF2 (cs.get ⟨i, hil⟩) e = false := by
              intro h; have h' := h n (Nat.lt_succ_self n) hn_lt; rw [hj] at h'; cases h'
            rw [if_neg hnot, if_pos ⟨hall, hj⟩, if_pos hs0, zero_add]
          · have hjf : dotF2 (cs.get ⟨n, hn_lt⟩) e = false := by cases h : dotF2 (cs.get ⟨n, hn_lt⟩) e <;> simp_all
            have hs1 : ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
                dotF2 (cs.get ⟨i, hil⟩) e = false := by
              intro i hij hil
              by_cases hi : i < n
              · exact hall ⟨i, hi⟩
              · have heq : (⟨i, hil⟩ : Fin cs.length) = ⟨n, hn_lt⟩ := Fin.ext (show i = n by omega)
                rw [heq]; exact hjf
            rw [if_pos hs1, if_neg (fun h => hj h.2), if_pos hs0, add_zero]
        · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < n) (hil : i < cs.length),
              dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 i.2 (lt_trans i.2 hn_lt))
          have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
              dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 hn_lt))
          rw [if_neg hnot1, if_neg (fun h => hall h.1), if_neg hnot0, add_zero]
      field_simp [ne_of_gt hsurv_pos]; linarith
    rw [Finset.prod_range_succ, dif_pos hn_lt, hsurv_step]
    have hsig_succ : nodeSigma v.Pv cs (n + 1) =
        nodeSigma v.Pv cs n * (1 - 2 * checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) := by
      unfold nodeSigma
      rw [min_eq_left hk, min_eq_left (le_of_lt hn_lt), Finset.prod_range_succ, dif_pos hn_lt]
    rw [hsig_succ, ← ih (le_of_lt hn_lt)]
    have hq_le : checkCondHitProb v.Pv cs ⟨n, hn_lt⟩ ≤ 1 / 4 := (checkCondHitProb_bounds hd v ⟨n, hn_lt⟩).2
    have h1mq : 1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩ ≠ 0 := by linarith
    have halg : (1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) *
        (1 - dummyStopProb v ⟨n, hn_lt⟩) =
        1 - 2 * checkCondHitProb v.Pv cs ⟨n, hn_lt⟩ := by
      unfold dummyStopProb; dsimp only [cs] at h1mq ⊢; field_simp [h1mq]; ring
    calc checkSurvProb v.Pv cs n * (1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) *
          ((∏ i ∈ Finset.range n, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) *
            (1 - dummyStopProb v ⟨n, hn_lt⟩))
        = (checkSurvProb v.Pv cs n *
            ∏ i ∈ Finset.range n, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) *
          ((1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) *
            (1 - dummyStopProb v ⟨n, hn_lt⟩)) := by ring
      _ = _ := by rw [halg, ih (le_of_lt hn_lt)]

/-- Probability under `dummyCoinsDist hd v` that `coins i = false` for all `i < k`. -/
lemma dummyCoinsDist_prefix_false {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d)
    (k : ℕ) :
    (∑ coins : Fin (halvingCheckList v.Pv).length → Bool,
      if ∀ i : Fin (halvingCheckList v.Pv).length, i.1 < k → coins i = false
      then (dummyCoinsDist hd v).pmf coins else 0) =
    ∏ i ∈ Finset.range (min k (halvingCheckList v.Pv).length),
      if hi : i < (halvingCheckList v.Pv).length then (1 - dummyStopProb v ⟨i, hi⟩) else 1 := by
  let cs := halvingCheckList v.Pv
  have hterm : ∀ coins : Fin cs.length → Bool,
      (if ∀ i : Fin cs.length, i.1 < k → coins i = false then (dummyCoinsDist hd v).pmf coins else 0) =
      ∏ i : Fin cs.length,
        if i.1 < k then
          (if coins i = false then 1 - dummyStopProb v i else 0)
        else
          (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
            (dummyStopProb_bounds hd v i).2).pmf (coins i) := by
    intro coins
    by_cases hall : ∀ i : Fin cs.length, i.1 < k → coins i = false
    · rw [if_pos hall]; unfold dummyCoinsDist; dsimp only
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hik : i.1 < k
      · rw [if_pos hik, if_pos (hall i hik)]; simp [hall i hik, ProbDist.bernoulli]
      · rw [if_neg hik]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i₀, hi₀k, hi₀ne⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_pos hi₀k, if_neg hi₀ne])
  rw [Finset.sum_congr rfl fun coins _ => hterm coins]
  rw [← Fintype.prod_sum (fun (i : Fin cs.length) (b : Bool) =>
    if i.1 < k then (if b = false then 1 - dummyStopProb v i else 0)
    else (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
      (dummyStopProb_bounds hd v i).2).pmf b)]
  have hfac : ∀ i : Fin cs.length,
      (∑ b : Bool, if i.1 < k then (if b = false then 1 - dummyStopProb v i else 0)
        else (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
          (dummyStopProb_bounds hd v i).2).pmf b) =
      if i.1 < k then 1 - dummyStopProb v i else 1 := by
    intro i
    split_ifs with hik
    · simp [Fintype.sum_bool]
    · exact (ProbDist.bernoulli _ _ _).sum_one
  simp_rw [hfac]
  have hcongr : (∏ i : Fin cs.length, if i.1 < k then 1 - dummyStopProb v i else 1) =
      ∏ i : Fin cs.length,
        (fun n => if hi : n < cs.length then (if n < k then 1 - dummyStopProb v ⟨n, hi⟩ else 1) else 1) i.1 :=
    Finset.prod_congr rfl fun i _ => by simp [i.2]
  rw [hcongr, Fin.prod_univ_eq_prod_range (fun n => if hi : n < cs.length then (if n < k then 1 - dummyStopProb v ⟨n, hi⟩ else 1) else 1)]
  have hle : min k cs.length ≤ cs.length := min_le_right _ _
  rw [← Finset.prod_range_mul_prod_Ico _ hle]
  have hrest : (∏ i ∈ Finset.Ico (min k cs.length) cs.length,
      if hi : i < cs.length then (if i < k then 1 - dummyStopProb v ⟨i, hi⟩ else 1) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hge : min k cs.length ≤ i := (Finset.mem_Ico.mp hi).1
    have hlt : i < cs.length := (Finset.mem_Ico.mp hi).2
    have hnk : ¬ i < k := by omega
    simp [hlt, hnk]
  rw [hrest, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hlt : i < min k cs.length := Finset.mem_range.mp hi
  have h1 : i < k := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : i < cs.length := lt_of_lt_of_le hlt (min_le_right _ _)
  rw [dif_pos h2, dif_pos h2, if_pos h1]

/-- Probability under `dummyCoinsDist hd v` that `coins i = false` for `i < j` and `coins j = true`. -/
lemma dummyCoinsDist_first_true {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) :
    (∑ coins : Fin (halvingCheckList v.Pv).length → Bool,
      if (∀ i : Fin (halvingCheckList v.Pv).length, i.1 < j.1 → coins i = false) ∧ coins j = true
      then (dummyCoinsDist hd v).pmf coins else 0) =
    (∏ i ∈ Finset.range j.1,
      if hi : i < (halvingCheckList v.Pv).length then (1 - dummyStopProb v ⟨i, hi⟩) else 1) *
    dummyStopProb v j := by
  let cs := halvingCheckList v.Pv
  have hterm : ∀ coins : Fin cs.length → Bool,
      (if (∀ i : Fin cs.length, i.1 < j.1 → coins i = false) ∧ coins j = true
        then (dummyCoinsDist hd v).pmf coins else 0) =
      ∏ i : Fin cs.length,
        if i.1 < j.1 then
          (if coins i = false then 1 - dummyStopProb v i else 0)
        else if i = j then
          (if coins i = true then dummyStopProb v i else 0)
        else
          (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
            (dummyStopProb_bounds hd v i).2).pmf (coins i) := by
    intro coins
    by_cases hcond : (∀ i : Fin cs.length, i.1 < j.1 → coins i = false) ∧ coins j = true
    · rw [if_pos hcond]; unfold dummyCoinsDist; dsimp only
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hlt : i.1 < j.1
      · rw [if_pos hlt, if_pos (hcond.1 i hlt)]; simp [hcond.1 i hlt, ProbDist.bernoulli]
      · rw [if_neg hlt]
        by_cases heq : i = j
        · subst heq; rw [if_pos rfl, if_pos hcond.2]; simp [hcond.2, ProbDist.bernoulli]
        · rw [if_neg heq]
    · rw [if_neg hcond]
      symm
      by_cases h1 : ∀ i : Fin cs.length, i.1 < j.1 → coins i = false
      · have hjf : coins j ≠ true := fun ht => hcond ⟨h1, ht⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg (lt_irrefl _), if_pos rfl, if_neg hjf])
      · push_neg at h1
        obtain ⟨i₀, hi₀lt, hi₀ne⟩ := h1
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_pos hi₀lt, if_neg hi₀ne])
  rw [Finset.sum_congr rfl fun coins _ => hterm coins]
  rw [← Fintype.prod_sum (fun (i : Fin cs.length) (b : Bool) =>
    if i.1 < j.1 then (if b = false then 1 - dummyStopProb v i else 0)
    else if i = j then (if b = true then dummyStopProb v i else 0)
    else (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
      (dummyStopProb_bounds hd v i).2).pmf b)]
  have hfac : ∀ i : Fin cs.length,
      (∑ b : Bool,
        if i.1 < j.1 then (if b = false then 1 - dummyStopProb v i else 0)
        else if i = j then (if b = true then dummyStopProb v i else 0)
        else (ProbDist.bernoulli (dummyStopProb v i) (dummyStopProb_bounds hd v i).1
          (dummyStopProb_bounds hd v i).2).pmf b) =
      if i.1 < j.1 then 1 - dummyStopProb v i else if i = j then dummyStopProb v i else 1 := by
    intro i
    split_ifs
    · simp [Fintype.sum_bool]
    · simp [Fintype.sum_bool]
    · exact (ProbDist.bernoulli _ _ _).sum_one
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [lt_irrefl, ↓reduceIte]
  rw [mul_comm]
  congr 1
  have hrest : (∏ i ∈ Finset.univ.erase j,
      if i.1 < j.1 then 1 - dummyStopProb v i else if i = j then dummyStopProb v i else 1) =
      ∏ i : Fin cs.length, if i.1 < j.1 then 1 - dummyStopProb v i else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin cs.length => if i.1 < j.1 then 1 - dummyStopProb v i else 1) (Finset.mem_univ j)]
    simp only [lt_irrefl, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    split_ifs <;> simp [hne]
  rw [hrest]
  have hcongr : (∏ i : Fin cs.length, if i.1 < j.1 then 1 - dummyStopProb v i else 1) =
      ∏ i : Fin cs.length,
        (fun n => if hi : n < cs.length then (if n < j.1 then 1 - dummyStopProb v ⟨n, hi⟩ else 1) else 1) i.1 :=
    Finset.prod_congr rfl fun i _ => by simp [i.2]
  rw [hcongr, Fin.prod_univ_eq_prod_range (fun n => if hi : n < cs.length then (if n < j.1 then 1 - dummyStopProb v ⟨n, hi⟩ else 1) else 1)]
  rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt j.2)]
  have htail : (∏ i ∈ Finset.Ico j.1 cs.length,
      if hi : i < cs.length then (if i < j.1 then 1 - dummyStopProb v ⟨i, hi⟩ else 1) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hge : j.1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hlt : i < cs.length := (Finset.mem_Ico.mp hi).2
    have hnot : ¬ i < j.1 := by omega
    simp [hlt, hnot]
  rw [htail, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 : i < j.1 := Finset.mem_range.mp hi
  have h2 : i < cs.length := lt_trans h1 j.2
  rw [dif_pos h2, dif_pos h2, if_pos h1]

set_option maxHeartbeats 800000 in
/-- **Exact Public-Signal Matching (Mutual Induction for Tester and Simulator)**:
    For any `K` and `v : IdealTreeNode m d`:
    1. (Tester, `b = v.av`): Under `v.Pv × rbTreeDist hd K v`, `idealBlockExec` outputs `s` with
       probability `treeSignalProb hd s` (independent of `inReserve`).
    2. (Simulator, `b ≠ v.av`): Under any `(inReserve, e)`-distribution `M` with
       `M(true, e) = v.rv * v.Qv(e)` (so `Pr_M(inReserve = true) = v.rv`), `idealBlockExec`
       outputs `s` with the EXACT SAME probability `treeSignalProb hd s`! -/
theorem idealBlockExec_exact_matching {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d),
      (∀ (inReserve : Bool) (s : TreeSignal hd K v),
        (∑ er : (Fin m → Bool) × RBTree hd K v,
          if idealBlockExec hd K v v.av inReserve er.1 er.2 = s
          then (v.Pv.prod (rbTreeDist hd K v)).pmf er else 0) =
        treeSignalProb hd s) ∧
      (∀ (M : ProbDist (Bool × (Fin m → Bool))),
        (∀ e : Fin m → Bool, M.pmf (true, e) = v.rv * v.Qv.pmf e) →
        ∀ (s : TreeSignal hd K v),
          (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd K v,
            if idealBlockExec hd K v (!v.av) mer.1.1 mer.1.2 mer.2 = s
            then (M.prod (rbTreeDist hd K v)).pmf mer else 0) =
          treeSignalProb hd s)
  | 0, v => by
    constructor
    · intro inReserve s; cases s
      simp only [idealBlockExec, ↓reduceIte, treeSignalProb]
      exact (v.Pv.prod (rbTreeDist hd 0 v)).sum_one
    · intro M _ s; cases s
      simp only [idealBlockExec, ↓reduceIte, treeSignalProb]
      exact (M.prod (rbTreeDist hd 0 v)).sum_one
  | K + 1, v => by
    letI : ∀ j, Fintype (RBTree hd K (childNode hd v j)) :=
      fun j => instFintypeRBTree hd K (childNode hd v j)
    let cs := halvingCheckList v.Pv
    have hIH := fun j : Fin cs.length => idealBlockExec_exact_matching hd K (childNode hd v j)
    have hsig_eq : ∀ s : TreeSignal hd (K + 1) v,
        (∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
          if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = s
          then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) =
        treeSignalProb hd s := by
      -- Prove for branch j sub first, then done by sum = 1!
      have hbranch : ∀ (j : Fin cs.length) (sub : TreeSignal hd K (childNode hd v j)),
          (∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
            if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = TreeSignal.branch j sub
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) =
          nodeStopProb v j * treeSignalProb hd sub := by
        intro j sub
        -- Rewrite idealBlockExec at tester v.av
        have hcond : ∀ (e : Fin m → Bool) (rb : RBTree hd (K + 1) v),
            (idealBlockExec hd (K + 1) v v.av false e rb = TreeSignal.branch j sub) ↔
            (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
             idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j) = sub) := by
          intro e rb
          rw [idealBlockExec]
          simp only [↓reduceIte]
          cases hft : firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) with
          | none => simp
          | some j' =>
            simp only [TreeSignal.branch.injEq, Option.some.injEq]
            constructor
            · rintro ⟨rfl, hsub⟩
              exact ⟨rfl, eq_of_heq hsub⟩
            · rintro ⟨rfl, hsub⟩
              exact ⟨rfl, heq_of_eq hsub⟩
        -- Factor the sum over (e, (coins, sim, subRBs))
        simp_rw [hcond]
        rw [Fintype.sum_prod_type]
        -- For each e, factor rb = (coins, (sim, subRBs)); sum out sim (= 1) and subRBs ≠ j (= 1)
        have hinner : ∀ e : Fin m → Bool,
            (∑ rb : RBTree hd (K + 1) v,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
                 idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j) = sub
              then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf (e, rb) else 0) =
            (v.Pv.pmf e *
              ∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0) *
            (∑ rb_j : RBTree hd K (childNode hd v j),
              if idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j = sub
              then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
          intro e
          -- Unfold RBTree and rbTreeDist
          change (∑ rb : (Fin cs.length → Bool) × Option (Fin cs.length) ×
              (∀ i : Fin cs.length, RBTree hd K (childNode hd v i)),
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
                 idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j) = sub
              then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf rb.1 *
                ((simStopDist hd v).pmf rb.2.1 * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf rb.2.2))
              else 0) = _
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          -- Sum out simStopDist (gives 1) and piProbDist coordinates ≠ j
          have hsub_sum : ∀ (P : RBTree hd K (childNode hd v j) → Prop) [DecidablePred P],
              (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
              ∑ rb_j : RBTree hd K (childNode hd v j),
                if P rb_j then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0 := by
            intro P _
            have hterm : ∀ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                (if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
                ∏ i : Fin cs.length,
                  if h : i = j then
                    (if P (h ▸ f i) then (rbTreeDist hd K (childNode hd v i)).pmf (f i) else 0)
                  else (rbTreeDist hd K (childNode hd v i)).pmf (f i) := by
              intro f
              by_cases hp : P (f j)
              · rw [if_pos hp]; unfold piProbDist; dsimp only
                refine Finset.prod_congr rfl fun i _ => ?_
                by_cases h : i = j
                · subst h; rw [dif_pos rfl, if_pos hp]
                · rw [dif_neg h]
              · rw [if_neg hp]; symm
                exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dif_pos rfl, if_neg hp])
            simp_rw [hterm]
            rw [← Fintype.prod_sum (fun (i : Fin cs.length) (r : RBTree hd K (childNode hd v i)) =>
              if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
              else (rbTreeDist hd K (childNode hd v i)).pmf r),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hrest : (∏ i ∈ Finset.univ.erase j,
                ∑ r : RBTree hd K (childNode hd v i),
                  if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
                  else (rbTreeDist hd K (childNode hd v i)).pmf r) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hne : i ≠ j := Finset.ne_of_mem_erase hi
                simp only [dif_neg hne]; exact (rbTreeDist hd K (childNode hd v i)).sum_one
            rw [hrest, mul_one]; simp
          have h1 : ∀ coins : Fin cs.length → Bool,
              (∑ sim : Option (Fin cs.length),
                ∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j ∧
                     idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j) = sub
                  then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                    ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                  else 0) =
              (v.Pv.pmf e * (if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0)) *
              (∑ rb_j : RBTree hd K (childNode hd v j),
                if idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j = sub
                then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
            intro coins
            by_cases hc : firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
            · simp only [hc, true_and, ↓reduceIte]
              have hpull : ∀ sim : Option (Fin cs.length),
                  (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                    if idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j) = sub
                    then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                      ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                    else 0) =
                  (v.Pv.pmf e * (dummyCoinsDist hd v).pmf coins * (simStopDist hd v).pmf sim) *
                  (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                    if idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j) = sub
                    then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) := by
                intro sim; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
              rw [Finset.sum_congr rfl fun sim _ => by rw [hpull sim, hsub_sum (fun rb_j => idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j = sub)],
                  ← Finset.sum_mul, ← Finset.mul_sum, (simStopDist hd v).sum_one, mul_one]
            · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_mul]
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [hinner]
        -- Now compute the coin probability for each e!
        -- Define joint weight w(inRes, e) = v.Pv(e) * Pr_coins(firstTrue = some j) * 1{!dotF2(c_j, e) = inRes}
        -- If nodeStopProb v j = 0, both sides are 0!
        by_cases hstop0 : nodeStopProb v j = 0
        · rw [hstop0, zero_mul]
          -- Show every term in the sum is 0 because checkCondHitProb = 0 or nodeSigma = 0
          have hq0 : checkCondHitProb v.Pv cs j = 0 := by
            unfold nodeStopProb at hstop0
            have hu4 : nonzeroMass v.Pv ≤ 1 / 4 := le_trans v.hPv hd
            have hsig_pos : 0 < nodeSigma v.Pv cs j.1 := by
              unfold nodeSigma
              refine Finset.prod_pos fun i _ => ?_
              split_ifs with hlt
              · linarith [(checkCondHitProb_bounds hd v ⟨i, hlt⟩).2]
              · exact zero_lt_one
            nlinarith
          have hhit0 : checkHitMass v.Pv cs j = 0 := by
            have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by
              have := checkSurvProb_ge_zero_mass v.Pv cs j.1; linarith [v.hPv]
            unfold checkCondHitProb at hq0
            rw [if_neg (ne_of_gt hsurv_pos), div_eq_zero_iff] at hq0
            exact hq0.resolve_right (ne_of_gt hsurv_pos)
          have hdummy0 : dummyStopProb v j = 0 := by unfold dummyStopProb; rw [hq0]; ring
          refine Finset.sum_eq_zero fun e _ => ?_
          have hcoin0 : v.Pv.pmf e *
              (∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
            by_cases he : (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false)
            · by_cases hje : dotF2 (cs.get j) e = true
              · -- Then v.Pv.pmf e = 0 because checkHitMass = 0!
                have hle : v.Pv.pmf e ≤ checkHitMass v.Pv cs j := by
                  unfold checkHitMass
                  have := Finset.single_le_sum (f := fun e' : Fin m → Bool =>
                    if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e' = false) ∧ dotF2 (cs.get j) e' = true
                    then v.Pv.pmf e' else 0)
                    (fun e' _ => by split_ifs; exact v.Pv.nonneg e'; exact le_rfl) (Finset.mem_univ e)
                  rwa [if_pos ⟨he, hje⟩] at this
                have hpe0 : v.Pv.pmf e = 0 := le_antisymm (by linarith) (v.Pv.nonneg e)
                rw [hpe0, zero_mul]
              · -- Miss at j: need coins j = true, which has prob dummyStopProb v j = 0!
                have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                have hsum0 : (∑ coins : Fin cs.length → Bool,
                    if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                    then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
                  refine Finset.sum_eq_zero fun coins _ => ?_
                  split_ifs with hft
                  · have hj := (firstTrue_eq_some_iff _ j).mp hft
                    rw [hjf, Bool.false_or] at hj
                    unfold dummyCoinsDist; dsimp only
                    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.2, ProbDist.bernoulli, hdummy0])
                  · rfl
                rw [hsum0, mul_zero]
            · -- Fails an earlier check, so firstTrue cannot be some j!
              have hsum0 : (∑ coins : Fin cs.length → Bool,
                  if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                  then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
                refine Finset.sum_eq_zero fun coins _ => ?_
                split_ifs with hft
                · exfalso; apply he; intro i
                  have := ((firstTrue_eq_some_iff _ j).mp hft).1 i
                  cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
                · rfl
              rw [hsum0, mul_zero]
          rw [hcoin0, zero_mul]
        · -- nodeStopProb v j > 0: define normalized joint distribution M of (inReserve, e) given stop at j!
          have hstop_pos : 0 < nodeStopProb v j := lt_of_le_of_ne (nodeStopProb_nonneg hd v j) (Ne.symm hstop0)
          have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by
            have := checkSurvProb_ge_zero_mass v.Pv cs j.1; linarith [v.hPv]
          have hsurv1_pos : 0 < checkSurvProb v.Pv cs (j.1 + 1) := by
            have := checkSurvProb_ge_zero_mass v.Pv cs (j.1 + 1); linarith [v.hPv]
          have hcoin_val : ∀ e : Fin m → Bool,
              (∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0) =
              if ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false then
                (∏ i ∈ Finset.range j.1, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) *
                  (if dotF2 (cs.get j) e = true then 1 else dummyStopProb v j)
              else 0 := by
            intro e
            by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
            · rw [if_pos hall]
              by_cases hje : dotF2 (cs.get j) e = true
              · rw [if_pos hje, mul_one]
                have hiff : ∀ coins : Fin cs.length → Bool,
                    (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j) ↔
                    (∀ i : Fin cs.length, i.1 < j.1 → coins i = false) := by
                  intro coins; rw [firstTrue_eq_some_iff]
                  simp only [hje, Bool.true_or, and_true]
                  constructor
                  · intro h i hi; have := h ⟨i.1, hi⟩; rw [hall ⟨i.1, hi⟩, Bool.false_or] at this; exact this
                  · intro h i; rw [hall i, Bool.false_or]; exact h ⟨i.1, lt_trans i.2 j.2⟩ i.2
                simp_rw [hiff]
                rw [dummyCoinsDist_prefix_false hd v j.1, min_eq_left (le_of_lt j.2)]
              · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                rw [if_neg hje]
                have hiff : ∀ coins : Fin cs.length → Bool,
                    (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j) ↔
                    ((∀ i : Fin cs.length, i.1 < j.1 → coins i = false) ∧ coins j = true) := by
                  intro coins; rw [firstTrue_eq_some_iff]
                  simp only [hjf, Bool.false_or]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨fun i hi => by have := h1 ⟨i.1, hi⟩; rw [hall ⟨i.1, hi⟩, Bool.false_or] at this; exact this, h2⟩
                  · rintro ⟨h1, h2⟩; exact ⟨fun i => by rw [hall i, Bool.false_or]; exact h1 ⟨i.1, lt_trans i.2 j.2⟩ i.2, h2⟩
                simp_rw [hiff]
                exact dummyCoinsDist_first_true hd v j
            · rw [if_neg hall]
              refine Finset.sum_eq_zero fun coins _ => ?_
              split_ifs with hft
              · exfalso; apply hall; intro i
                have := ((firstTrue_eq_some_iff _ j).mp hft).1 i
                cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
              · rfl
          -- Key identity: prod_{i < j} (1 - dummyStopProb i) = nodeSigma j / checkSurvProb j
          have hprod_eq : (∏ i ∈ Finset.range j.1, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) =
              nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1 := by
            rw [eq_div_iff (ne_of_gt hsurv_pos), mul_comm]
            exact prod_one_sub_dummyStopProb hd v j.1 (le_of_lt j.2)
          -- Also checkSurvProb (j+1) = checkSurvProb j * (1 - q_j)
          have hsurv_step : checkSurvProb v.Pv cs (j.1 + 1) =
              checkSurvProb v.Pv cs j.1 * (1 - checkCondHitProb v.Pv cs j) := by
            unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
            have hsplit : checkSurvProb v.Pv cs (j.1 + 1) + checkHitMass v.Pv cs j = checkSurvProb v.Pv cs j.1 := by
              unfold checkSurvProb checkHitMass
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
              · have hs0 : ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := fun i hij _ => hall ⟨i, hij⟩
                by_cases hj : dotF2 (cs.get j) e = true
                · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                      dotF2 (cs.get ⟨i, hil⟩) e = false := by
                    intro h; have h' := h j.1 (Nat.lt_succ_self j.1) j.2; rw [hj] at h'; cases h'
                  rw [if_neg hnot, if_pos ⟨hall, hj⟩, if_pos hs0, zero_add]
                · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                  have hs1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                      dotF2 (cs.get ⟨i, hil⟩) e = false := by
                    intro i hij hil
                    by_cases hi : i < j.1
                    · exact hall ⟨i, hi⟩
                    · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                      rw [heq]; exact hjf
                  rw [if_pos hs1, if_neg (fun h => hj h.2), if_pos hs0, add_zero]
              · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 i.2 (lt_trans i.2 j.2))
                have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
                rw [if_neg hnot1, if_neg (fun h => hall h.1), if_neg hnot0, add_zero]
            field_simp [ne_of_gt hsurv_pos]; linarith
          -- Define M : ProbDist (Bool × (Fin m → Bool)) = conditional law of (!dotF2 c_j e, e) given stop at j
          let w : Bool × (Fin m → Bool) → ℝ := fun ie =>
            if ie.1 = !(dotF2 (cs.get j) ie.2) then
              v.Pv.pmf ie.2 * (∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) ie.2 || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0)
            else 0
          have hw_true : ∀ e : Fin m → Bool,
              w (true, e) = nodeStopProb v j * ((childNode hd v j).rv * (childNode hd v j).Qv.pmf e) := by
            intro e
            dsimp only [w, childNode, childReserveDist]
            rw [hcoin_val e, hprod_eq]
            by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
            · by_cases hje : dotF2 (cs.get j) e = true
              · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro h; have h' := h j.1 (Nat.lt_succ_self j.1) j.2; rw [hje] at h'; cases h'
                dsimp only [cs] at hje hnot ⊢
                simp only [hje, Bool.not_true, Bool.true_eq_false, ↓reduceIte, hnot, mul_zero]
              · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                have hs1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro i hij hil
                  by_cases hi : i < j.1
                  · exact hall ⟨i, hi⟩
                  · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                    rw [heq]; exact hjf
                dsimp only [cs] at hjf hall hs1 hsurv_pos hsurv_step ⊢
                rw [if_pos (by rw [hjf]; rfl), if_pos hall, if_neg (by rw [hjf]; decide), if_pos hs1]
                unfold nodeStopProb dummyStopProb
                rw [hsurv_step]
                have h1mq : 1 - checkCondHitProb v.Pv (halvingCheckList v.Pv) j ≠ 0 := by
                  linarith [(checkCondHitProb_bounds hd v j).2]
                field_simp [ne_of_gt hsurv_pos, h1mq]
            · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
              dsimp only [cs] at hall hnot ⊢
              rw [if_neg hall, if_neg hnot]; simp
          have hw_sum : ∑ ie : Bool × (Fin m → Bool), w ie = nodeStopProb v j := by
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            have hsum_true : ∑ e : Fin m → Bool, w (true, e) = (1 / 2 : ℝ) * nodeStopProb v j := by
              simp_rw [hw_true]
              dsimp only [childNode]
              rw [← Finset.mul_sum, ← Finset.mul_sum, (childReserveDist hd v j).sum_one]; ring
            have hsum_false : ∑ e : Fin m → Bool, w (false, e) = (1 / 2 : ℝ) * nodeStopProb v j := by
              have hterm : ∀ e : Fin m → Bool, w (false, e) =
                  (nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1) *
                  (if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = true
                    then v.Pv.pmf e else 0) := by
                intro e; dsimp only [w]; rw [hcoin_val e, hprod_eq]
                by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
                · by_cases hje : dotF2 (cs.get j) e = true
                  · dsimp only [cs] at hall hje ⊢
                    rw [if_pos (by rw [hje]; rfl), if_pos hall, if_pos hje, if_pos ⟨hall, hje⟩]; ring
                  · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                    simp only [hall, hjf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_false, mul_zero]
                · simp only [hall, false_and, ↓reduceIte, mul_zero]
                  split_ifs <;> ring
              simp_rw [hterm, ← Finset.mul_sum]
              change (nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1) * checkHitMass v.Pv cs j = _
              unfold nodeStopProb checkCondHitProb
              dsimp only [cs] at hsurv_pos ⊢
              rw [if_neg (ne_of_gt hsurv_pos)]
              field_simp [ne_of_gt hsurv_pos]
            linarith
          let M : ProbDist (Bool × (Fin m → Bool)) :=
            { pmf := fun ie => w ie / nodeStopProb v j
              nonneg := fun ie => by
                refine div_nonneg ?_ (le_of_lt hstop_pos)
                dsimp only [w]; split_ifs
                · exact mul_nonneg (v.Pv.nonneg ie.2)
                    (Finset.sum_nonneg fun c _ => by split_ifs; exact (dummyCoinsDist hd v).nonneg c; exact le_rfl)
                · exact le_rfl
              sum_one := by rw [← Finset.sum_div, hw_sum, div_self (ne_of_gt hstop_pos)] }
          have hM_true : ∀ e : Fin m → Bool, M.pmf (true, e) = (childNode hd v j).rv * (childNode hd v j).Qv.pmf e := by
            intro e; dsimp only [M]; rw [hw_true e, mul_div_cancel_left₀ _ (ne_of_gt hstop_pos)]
          -- Apply simulator IH to M!
          have hsim := (hIH j).2 M hM_true sub
          have ha_eq : (!(childNode hd v j).av) = v.av := by dsimp only [childNode]; simp
          rw [ha_eq] at hsim
          -- Connect our sum to nodeStopProb v j * hsim!
          have hrew : (∑ e : Fin m → Bool,
              (v.Pv.pmf e * ∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0) *
              (∑ rb_j : RBTree hd K (childNode hd v j),
                if idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j = sub
                then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0)) =
              nodeStopProb v j *
              (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd K (childNode hd v j),
                if idealBlockExec hd K (childNode hd v j) v.av mer.1.1 mer.1.2 mer.2 = sub
                then (M.prod (rbTreeDist hd K (childNode hd v j))).pmf mer else 0) := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool, mul_add]
            -- Only inRes = !(dotF2 (cs.get j) e) is nonzero in w (inRes, e)!
            have hite : ∀ b' : Bool,
                nodeStopProb v j *
                  (∑ rb_j : RBTree hd K (childNode hd v j),
                    if idealBlockExec hd K (childNode hd v j) v.av b' e rb_j = sub
                    then (M.prod (rbTreeDist hd K (childNode hd v j))).pmf ((b', e), rb_j) else 0) =
                w (b', e) *
                  (∑ rb_j : RBTree hd K (childNode hd v j),
                    if idealBlockExec hd K (childNode hd v j) v.av b' e rb_j = sub
                    then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
              intro b'
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun rb_j _ => ?_
              split_ifs
              · dsimp only [ProbDist.prod, M]; field_simp [ne_of_gt hstop_pos]
              · ring
            rw [hite true, hite false]
            dsimp only [w]
            cases hje : dotF2 (cs.get j) e <;> simp
          rw [hrew, hsim]
      intro s
      cases s with
      | branch j sub => exact hbranch j sub
      | done =>
        -- Since total sum over all TreeSignal = 1, done = 1 - ∑_{j, sub} branch j sub!
        have htot : (∑ s : TreeSignal hd (K + 1) v,
            ∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
              if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = s
              then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) = 1 := by
          rw [Finset.sum_comm]
          have h1 : ∀ er : (Fin m → Bool) × RBTree hd (K + 1) v,
              (∑ s : TreeSignal hd (K + 1) v,
                if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = s
                then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) =
              (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er := fun er => by
            rw [Finset.sum_eq_single (idealBlockExec hd (K + 1) v v.av false er.1 er.2)]
            · simp
            · intro s _ hne; rw [if_neg (Ne.symm hne)]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1]
          exact (v.Pv.prod (rbTreeDist hd (K + 1) v)).sum_one
        letI : ∀ j, Fintype (TreeSignal hd K (childNode hd v j)) :=
          fun j => instFintypeTreeSignal hd K (childNode hd v j)
        rw [← Equiv.sum_comp (treeSignalEquiv hd K v).symm] at htot
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma] at htot
        simp only [treeSignalEquiv, Equiv.coe_fn_symm_mk] at htot
        have hsub_sum : ∀ j : Fin cs.length,
            (∑ sub : TreeSignal hd K (childNode hd v j),
              ∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
                if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = TreeSignal.branch j sub
                then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) =
            nodeStopProb v j := by
          intro j
          simp_rw [hbranch j, ← Finset.mul_sum]
          have hts : ∑ sub : TreeSignal hd K (childNode hd v j), treeSignalProb hd sub = 1 := by
            have h1 := (hIH j).1 true
            simp_rw [← h1]
            rw [Finset.sum_comm]
            have h2 : ∀ er : (Fin m → Bool) × RBTree hd K (childNode hd v j),
                (∑ sub : TreeSignal hd K (childNode hd v j),
                  if idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2 = sub
                  then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er else 0) =
                ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er := fun er => by
              rw [Finset.sum_eq_single (idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2)]
              · simp
              · intro s _ hne; rw [if_neg (Ne.symm hne)]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl fun er _ => h2 er]
            exact ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).sum_one
          rw [hts, mul_one]
        have htot2 : (∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
            if idealBlockExec hd (K + 1) v v.av false er.1 er.2 = TreeSignal.done
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) +
            (∑ x : Fin (halvingCheckList v.Pv).length, nodeStopProb v x) = 1 := by
          rw [← htot]; congr 1
          exact (Finset.sum_congr rfl fun j _ => hsub_sum j).symm
        unfold treeSignalProb; exact eq_sub_of_add_eq htot2
    constructor
    · -- Tester (independent of inReserve!)
      intro inReserve s
      have heq : ∀ e rb, idealBlockExec hd (K + 1) v v.av inReserve e rb =
          idealBlockExec hd (K + 1) v v.av false e rb := fun e rb => by rw [idealBlockExec, idealBlockExec]; simp
      exact Eq.trans (Finset.sum_congr rfl fun er _ => by rw [heq er.1 er.2]) (hsig_eq s)
    · -- Simulator (b = !v.av)
      intro M hM s
      have hne_a : (!v.av) ≠ v.av := by cases v.av <;> decide
      have hbranch_sim : ∀ (j : Fin cs.length) (sub : TreeSignal hd K (childNode hd v j)),
          (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd (K + 1) v,
            if idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2 = TreeSignal.branch j sub
            then (M.prod (rbTreeDist hd (K + 1) v)).pmf mer else 0) =
          nodeStopProb v j * treeSignalProb hd sub := by
        intro j sub
        have hcond : ∀ (inRes : Bool) (e : Fin m → Bool) (rb : RBTree hd (K + 1) v),
            (idealBlockExec hd (K + 1) v (!v.av) inRes e rb = TreeSignal.branch j sub) ↔
            (inRes = true ∧ rb.2.1 = some j ∧
             idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j) = sub) := by
          intro inRes e rb
          rw [idealBlockExec]
          rw [if_neg hne_a]
          cases inRes with
          | false => simp
          | true =>
            simp only [↓reduceIte, true_and]
            cases hsim : rb.2.1 with
            | none => simp
            | some j' =>
              simp only [TreeSignal.branch.injEq, Option.some.injEq]
              constructor
              · rintro ⟨rfl, hsub⟩; exact ⟨rfl, eq_of_heq hsub⟩
              · rintro ⟨rfl, hsub⟩; exact ⟨rfl, heq_of_eq hsub⟩
        simp_rw [hcond]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
        have hfalse0 : (∑ e : Fin m → Bool, ∑ rb : RBTree hd (K + 1) v,
            if false = true ∧ rb.2.1 = some j ∧
               idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j) = sub
            then (M.prod (rbTreeDist hd (K + 1) v)).pmf ((false, e), rb) else 0) = 0 := by simp
        rw [hfalse0, add_zero]
        -- Factor out M(true, e) = v.rv * v.Qv(e), dummyCoins (= 1), simStopDist(some j) = nodeStopProb v j / v.rv, and subRBs ≠ j (= 1)!
        have hinner : ∀ e : Fin m → Bool,
            (∑ rb : RBTree hd (K + 1) v,
              if true = true ∧ rb.2.1 = some j ∧
                 idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j) = sub
              then (M.prod (rbTreeDist hd (K + 1) v)).pmf ((true, e), rb) else 0) =
            nodeStopProb v j *
            (∑ rb_j : RBTree hd K (childNode hd v j),
              if idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true e rb_j = sub
              then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf (e, rb_j) else 0) := by
          intro e
          simp only [true_and]
          change (∑ rb : (Fin cs.length → Bool) × Option (Fin cs.length) ×
              (∀ i : Fin cs.length, RBTree hd K (childNode hd v i)),
              if rb.2.1 = some j ∧
                 idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j) = sub
              then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf rb.1 *
                ((simStopDist hd v).pmf rb.2.1 * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf rb.2.2))
              else 0) = _
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hsub_sum : ∀ (P : RBTree hd K (childNode hd v j) → Prop) [DecidablePred P],
              (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
              ∑ rb_j : RBTree hd K (childNode hd v j),
                if P rb_j then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0 := by
            intro P _
            have hterm : ∀ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                (if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
                ∏ i : Fin cs.length,
                  if h : i = j then
                    (if P (h ▸ f i) then (rbTreeDist hd K (childNode hd v i)).pmf (f i) else 0)
                  else (rbTreeDist hd K (childNode hd v i)).pmf (f i) := by
              intro f
              by_cases hp : P (f j)
              · rw [if_pos hp]; unfold piProbDist; dsimp only
                refine Finset.prod_congr rfl fun i _ => ?_
                by_cases h : i = j
                · subst h; rw [dif_pos rfl, if_pos hp]
                · rw [dif_neg h]
              · rw [if_neg hp]; symm
                exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dif_pos rfl, if_neg hp])
            simp_rw [hterm]
            rw [← Fintype.prod_sum (fun (i : Fin cs.length) (r : RBTree hd K (childNode hd v i)) =>
              if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
              else (rbTreeDist hd K (childNode hd v i)).pmf r),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hrest : (∏ i ∈ Finset.univ.erase j,
                ∑ r : RBTree hd K (childNode hd v i),
                  if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
                  else (rbTreeDist hd K (childNode hd v i)).pmf r) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hne : i ≠ j := Finset.ne_of_mem_erase hi
                simp only [dif_neg hne]; exact (rbTreeDist hd K (childNode hd v i)).sum_one
            rw [hrest, mul_one]; simp
          have hsim_j : ∀ coins : Fin cs.length → Bool,
              (∑ sim : Option (Fin cs.length),
                ∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if sim = some j ∧
                     idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j) = sub
                  then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf coins *
                    ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                  else 0) =
              (dummyCoinsDist hd v).pmf coins * (M.pmf (true, e) * (simStopDist hd v).pmf (some j)) *
              (∑ rb_j : RBTree hd K (childNode hd v j),
                if idealBlockExec hd K (childNode hd v j) (!v.av) true e rb_j = sub
                then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
            intro coins
            rw [Finset.sum_eq_single (some j)]
            · simp only [true_and]
              have hpull : (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j) = sub
                  then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf coins *
                    ((simStopDist hd v).pmf (some j) * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                  else 0) =
                ((dummyCoinsDist hd v).pmf coins * (M.pmf (true, e) * (simStopDist hd v).pmf (some j))) *
                (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j) = sub
                  then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
              rw [hpull, hsub_sum (fun rb_j => idealBlockExec hd K (childNode hd v j) (!v.av) true e rb_j = sub)]
            · intro sim _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun coins _ => hsim_j coins]
          simp_rw [mul_assoc]
          rw [← Finset.sum_mul, (dummyCoinsDist hd v).sum_one, one_mul]
          have hcoef : M.pmf (true, e) * (simStopDist hd v).pmf (some j) =
              nodeStopProb v j * (childNode hd v j).Pv.pmf e := by
            rw [hM e]
            dsimp only [simStopDist, childNode]
            have hr_pos : 0 < v.rv := by linarith [v.hrv_ge]
            field_simp [ne_of_gt hr_pos]
          rw [← mul_assoc, hcoef, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun rb_j _ => ?_
          have hav : (childNode hd v j).av = !v.av := rfl
          rw [hav]; dsimp only [ProbDist.prod]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun e _ => hinner e, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type (f := fun er : (Fin m → Bool) × RBTree hd K (childNode hd v j) =>
          if idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2 = sub
          then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er else 0)]
        rw [(hIH j).1 true sub]
      cases s with
      | branch j sub => exact hbranch_sim j sub
      | done =>
        -- Total sum over all TreeSignal = 1!
        have htot : (∑ s : TreeSignal hd (K + 1) v,
            ∑ mer : (Bool × (Fin m → Bool)) × RBTree hd (K + 1) v,
              if idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2 = s
              then (M.prod (rbTreeDist hd (K + 1) v)).pmf mer else 0) = 1 := by
          rw [Finset.sum_comm]
          have h1 : ∀ mer : (Bool × (Fin m → Bool)) × RBTree hd (K + 1) v,
              (∑ s : TreeSignal hd (K + 1) v,
                if idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2 = s
                then (M.prod (rbTreeDist hd (K + 1) v)).pmf mer else 0) =
              (M.prod (rbTreeDist hd (K + 1) v)).pmf mer := fun mer => by
            rw [Finset.sum_eq_single (idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2)]
            · simp
            · intro s _ hne; rw [if_neg (Ne.symm hne)]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1]
          exact (M.prod (rbTreeDist hd (K + 1) v)).sum_one
        letI : ∀ j, Fintype (TreeSignal hd K (childNode hd v j)) :=
          fun j => instFintypeTreeSignal hd K (childNode hd v j)
        rw [← Equiv.sum_comp (treeSignalEquiv hd K v).symm] at htot
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma] at htot
        simp only [treeSignalEquiv, Equiv.coe_fn_symm_mk] at htot
        have hsub_sum : ∀ j : Fin cs.length,
            (∑ sub : TreeSignal hd K (childNode hd v j),
              ∑ mer : (Bool × (Fin m → Bool)) × RBTree hd (K + 1) v,
                if idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2 = TreeSignal.branch j sub
                then (M.prod (rbTreeDist hd (K + 1) v)).pmf mer else 0) =
            nodeStopProb v j := by
          intro j
          simp_rw [hbranch_sim j, ← Finset.mul_sum]
          have hts : ∑ sub : TreeSignal hd K (childNode hd v j), treeSignalProb hd sub = 1 := by
            have h1 := (hIH j).1 true
            simp_rw [← h1]
            rw [Finset.sum_comm]
            have h2 : ∀ er : (Fin m → Bool) × RBTree hd K (childNode hd v j),
                (∑ sub : TreeSignal hd K (childNode hd v j),
                  if idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2 = sub
                  then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er else 0) =
                ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er := fun er => by
              rw [Finset.sum_eq_single (idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2)]
              · simp
              · intro s _ hne; rw [if_neg (Ne.symm hne)]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl fun er _ => h2 er]
            exact ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).sum_one
          rw [hts, mul_one]
        have htot2 : (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd (K + 1) v,
            if idealBlockExec hd (K + 1) v (!v.av) mer.1.1 mer.1.2 mer.2 = TreeSignal.done
            then (M.prod (rbTreeDist hd (K + 1) v)).pmf mer else 0) +
            (∑ x : Fin (halvingCheckList v.Pv).length, nodeStopProb v x) = 1 := by
          rw [← htot]; congr 1
          exact (Finset.sum_congr rfl fun j _ => hsub_sum j).symm
        unfold treeSignalProb; exact eq_sub_of_add_eq htot2

/-- Root node of the alternating-reserve tree for `BSC(p)` with block length `m`. -/
noncomputable def rootNode (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 1 - (1 - p) ^ m ≤ 1 / 4) : IdealTreeNode m (1 - (1 - p) ^ m) where
  Pv := PassiveOTProtocol.iidBernoulli p hp0 hp1 m
  Qv := PassiveOTProtocol.iidBernoulli p hp0 hp1 m
  rv := 1
  av := false
  hPv := by
    unfold nonzeroMass
    have hsum := (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).sum_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m => false))] at hsum
    have h0 : (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf (fun _ => false) = (1 - p) ^ m := by
      unfold PassiveOTProtocol.iidBernoulli ProbDist.bernoulli
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    linarith
  hQv := by
    unfold nonzeroMass
    have hsum := (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).sum_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m => false))] at hsum
    have h0 : (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf (fun _ => false) = (1 - p) ^ m := by
      unfold PassiveOTProtocol.iidBernoulli ProbDist.bernoulli
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    linarith
  hrv_ge := by norm_num
  hrv_le := le_rfl

/-- **Root Public-Signal Matching**:
    At the root node, for BOTH `b = false` and `b = true`, `idealBlockExec` produces `s`
    with probability `treeSignalProb hd s` (completely independent of `b`!). -/
theorem idealBlockExec_root_matching (m K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 1 - (1 - p) ^ m ≤ 1 / 4) (b : Bool) (s : TreeSignal hd K (rootNode m hp0 hp1 hd)) :
    (∑ er : (Fin m → Bool) × RBTree hd K (rootNode m hp0 hp1 hd),
      if idealBlockExec hd K (rootNode m hp0 hp1 hd) b true er.1 er.2 = s
      then ((PassiveOTProtocol.iidBernoulli p hp0 hp1 m).prod (rbTreeDist hd K (rootNode m hp0 hp1 hd))).pmf er
      else 0) =
    treeSignalProb hd s := by
  cases b with
  | false =>
    exact (idealBlockExec_exact_matching hd K (rootNode m hp0 hp1 hd)).1 true s
  | true =>
    let M : ProbDist (Bool × (Fin m → Bool)) :=
      { pmf := fun ie => if ie.1 = true then (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf ie.2 else 0
        nonneg := fun ie => by split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg ie.2; exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          simp [(PassiveOTProtocol.iidBernoulli p hp0 hp1 m).sum_one] }
    have hM : ∀ e : Fin m → Bool, M.pmf (true, e) = (rootNode m hp0 hp1 hd).rv * (rootNode m hp0 hp1 hd).Qv.pmf e := by
      intro e; simp [M, rootNode]
    have hsim := (idealBlockExec_exact_matching hd K (rootNode m hp0 hp1 hd)).2 M hM s
    have hne : (!(rootNode m hp0 hp1 hd).av) = true := rfl
    rw [hne] at hsim
    rw [← hsim]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse0 : (∑ e : Fin m → Bool, ∑ rb : RBTree hd K (rootNode m hp0 hp1 hd),
        if idealBlockExec hd K (rootNode m hp0 hp1 hd) true false e rb = s
        then (M.prod (rbTreeDist hd K (rootNode m hp0 hp1 hd))).pmf ((false, e), rb) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun rb _ => ?_
      split_ifs <;> simp [ProbDist.prod, M]
    rw [hfalse0, add_zero]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun rb _ => ?_
    simp [ProbDist.prod, M]

/-- Index type of all parity checks `(v, j)` at depth `< K` in the alternating-reserve tree. -/
inductive TreeCheckIdx {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) : (K : ℕ) → IdealTreeNode m d → Type
  | here {K : ℕ} {v : IdealTreeNode m d} (j : Fin (halvingCheckList v.Pv).length) :
      TreeCheckIdx hd (K + 1) v
  | child {K : ℕ} {v : IdealTreeNode m d} (j : Fin (halvingCheckList v.Pv).length)
      (c : TreeCheckIdx hd K (childNode hd v j)) : TreeCheckIdx hd (K + 1) v

noncomputable def treeCheckIdxEquiv {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (K : ℕ) (v : IdealTreeNode m d) :
    TreeCheckIdx hd (K + 1) v ≃
      Fin (halvingCheckList v.Pv).length ⊕
      (Σ j : Fin (halvingCheckList v.Pv).length, TreeCheckIdx hd K (childNode hd v j)) where
  toFun
    | .here j => Sum.inl j
    | .child j c => Sum.inr ⟨j, c⟩
  invFun
    | Sum.inl j => .here j
    | Sum.inr ⟨j, c⟩ => .child j c
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with j | ⟨j, c⟩ <;> rfl

noncomputable instance instFintypeTreeCheckIdx {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d), Fintype (TreeCheckIdx hd K v)
  | 0, _ => Fintype.ofEquiv Empty
      { toFun := fun e => e.elim
        invFun := fun c => nomatch c
        left_inv := fun e => e.elim
        right_inv := fun c => nomatch c }
  | K + 1, v =>
    letI : ∀ j, Fintype (TreeCheckIdx hd K (childNode hd v j)) :=
      fun j => instFintypeTreeCheckIdx hd K (childNode hd v j)
    Fintype.ofEquiv _ (treeCheckIdxEquiv hd K v).symm

/-- Tester bit `a_v` at check `c`. -/
noncomputable def checkTester {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeCheckIdx hd K v → Bool
  | _ + 1, v, .here _ => v.av
  | _ + 1, _, .child _ sub => checkTester sub

/-- Parity check vector `c_{v, j} ∈ {0, 1}^m` at check `c`. -/
noncomputable def checkVec {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeCheckIdx hd K v → (Fin m → Bool)
  | _ + 1, v, .here j => (halvingCheckList v.Pv).get j
  | _ + 1, _, .child _ sub => checkVec sub

/-- Conditional hit probability `q_{v, j}` at check `c`. -/
noncomputable def checkQ {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeCheckIdx hd K v → ℝ
  | _ + 1, v, .here j => checkCondHitProb v.Pv (halvingCheckList v.Pv) j
  | _ + 1, _, .child _ sub => checkQ sub

/-- Public reach probability `w_{v, j} = W_v * σ_{v, j}` of check `c`. -/
noncomputable def checkW {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeCheckIdx hd K v → ℝ
  | _ + 1, v, .here j => nodeSigma v.Pv (halvingCheckList v.Pv) j.1
  | _ + 1, v, .child j sub => nodeStopProb v j * checkW sub

/-- Whether public signal `s` reaches check `c`. -/
noncomputable def signalReaches {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeCheckIdx hd K v → TreeSignal hd K v → Bool
  | _ + 1, _, .here _, .done => true
  | _ + 1, _, .here j, .branch j' _ => decide (j.1 ≤ j'.1)
  | _ + 1, _, .child _ _, .done => false
  | _ + 1, _, .child j sub, .branch j' sub' =>
    if h : j = j' then signalReaches sub (h ▸ sub') else false

lemma checkQ_bounds {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    ∀ {K : ℕ} {v : IdealTreeNode m d} (c : TreeCheckIdx hd K v),
      0 ≤ checkQ c ∧ checkQ c ≤ 1 / 4
  | _ + 1, v, .here j => checkCondHitProb_bounds hd v j
  | _ + 1, _, .child _ sub => checkQ_bounds sub

lemma checkW_nonneg {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    ∀ {K : ℕ} {v : IdealTreeNode m d} (c : TreeCheckIdx hd K v),
      0 ≤ checkW c
  | _ + 1, v, .here j => by
    unfold checkW nodeSigma
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs with hlt
    · linarith [(checkCondHitProb_bounds hd v ⟨i, hlt⟩).2]
    · exact zero_le_one
  | _ + 1, v, .child j sub => mul_nonneg (nodeStopProb_nonneg hd v j) (checkW_nonneg sub)

/-- Sum of `w_{v,j} h(q_{v,j})` over all checks equals `treeEntropyCost hd K v`. -/
theorem sum_checkW_entropy_eq {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d),
      (∑ c : TreeCheckIdx hd K v, checkW c * binaryEntropy (checkQ c)) =
        treeEntropyCost hd K v
  | 0, v => by
    have hempty : (Finset.univ : Finset (TreeCheckIdx hd 0 v)) = ∅ := by
      ext c; exact nomatch c
    rw [hempty, Finset.sum_empty]; rfl
  | K + 1, v => by
    letI : ∀ j, Fintype (TreeCheckIdx hd K (childNode hd v j)) :=
      fun j => instFintypeTreeCheckIdx hd K (childNode hd v j)
    rw [← Equiv.sum_comp (treeCheckIdxEquiv hd K v).symm]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [treeCheckIdxEquiv, Equiv.coe_fn_symm_mk, checkW, checkQ, treeEntropyCost]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_checkW_entropy_eq hd K (childNode hd v j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun sub _ => by ring

set_option maxHeartbeats 800000 in
/-- **Per-check reach and conditional `Bern(q_{v,j})` parity law (mutual induction)**:
    For every check `c : TreeCheckIdx hd K v` and `bit : Bool`, in world `b = checkTester c`,
    `Pr(signalReaches c s = true ∧ dotF2 (checkVec c) e = bit) = checkW c * (if bit then checkQ c else 1 - checkQ c)`. -/
theorem idealBlockExec_check_law {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d) (c : TreeCheckIdx hd K v) (bit : Bool),
      (checkTester c = v.av → ∀ inReserve : Bool,
        (∑ er : (Fin m → Bool) × RBTree hd K v,
          if signalReaches c (idealBlockExec hd K v v.av inReserve er.1 er.2) = true ∧
             dotF2 (checkVec c) er.1 = bit
          then (v.Pv.prod (rbTreeDist hd K v)).pmf er else 0) =
        checkW c * (if bit then checkQ c else 1 - checkQ c)) ∧
      (checkTester c = !v.av → ∀ (M : ProbDist (Bool × (Fin m → Bool))),
        (∀ e : Fin m → Bool, M.pmf (true, e) = v.rv * v.Qv.pmf e) →
        (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd K v,
          if signalReaches c (idealBlockExec hd K v (!v.av) mer.1.1 mer.1.2 mer.2) = true ∧
             dotF2 (checkVec c) mer.1.2 = bit
          then (M.prod (rbTreeDist hd K v)).pmf mer else 0) =
        checkW c * (if bit then checkQ c else 1 - checkQ c))
  | 0, _, c, _ => nomatch c
  | K + 1, v, .here j, bit => by
    letI : ∀ i, Fintype (RBTree hd K (childNode hd v i)) :=
      fun i => instFintypeRBTree hd K (childNode hd v i)
    let cs := halvingCheckList v.Pv
    constructor
    · intro _ inReserve
      have hreach_iff : ∀ (e : Fin m → Bool) (rb : RBTree hd (K + 1) v),
          signalReaches (TreeCheckIdx.here j) (idealBlockExec hd (K + 1) v v.av inReserve e rb) = true ↔
          (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
          (∀ i : Fin cs.length, i.1 < j.1 → rb.1 i = false) := by
        intro e rb
        unfold idealBlockExec; simp only [↓reduceIte]
        cases hft : firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) with
        | none =>
          have hall := (firstTrue_eq_none_iff _).mp hft
          simp only [signalReaches, true_iff]
          constructor
          · intro i; have := hall ⟨i.1, lt_trans i.2 j.2⟩; cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
          · intro i _; have := hall i; cases h : rb.1 i <;> simp_all
        | some j' =>
          have hj' := (firstTrue_eq_some_iff _ j').mp hft
          simp only [signalReaches, decide_eq_true_eq]
          constructor
          · intro hle
            constructor
            · intro i; have := hj'.1 ⟨i.1, lt_of_lt_of_le i.2 hle⟩; cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
            · intro i hi; have := hj'.1 ⟨i.1, lt_of_lt_of_le hi hle⟩; cases h : rb.1 i <;> simp_all
          · rintro ⟨he, hc⟩
            by_contra hlt; push_neg at hlt
            have h1 := he ⟨j'.1, hlt⟩
            have h2 := hc j' hlt
            have h3 := hj'.2
            rw [h1, h2] at h3; cases h3
      have hsum_congr : (∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
            if signalReaches (TreeCheckIdx.here j) (idealBlockExec hd (K + 1) v v.av inReserve er.1 er.2) = true ∧
               dotF2 (checkVec (TreeCheckIdx.here j)) er.1 = bit
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) =
          (∑ er : (Fin m → Bool) × RBTree hd (K + 1) v,
            if ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) er.1 = false) ∧
                (∀ i : Fin cs.length, i.1 < j.1 → er.2.1 i = false)) ∧
               dotF2 (cs.get j) er.1 = bit
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf er else 0) :=
        Finset.sum_congr rfl fun er _ => by
          by_cases h1 : signalReaches (TreeCheckIdx.here j) (idealBlockExec hd (K + 1) v v.av inReserve er.1 er.2) = true
          · have h2 := (hreach_iff er.1 er.2).mp h1
            by_cases hb : dotF2 (checkVec (hd := hd) (K := K + 1) (TreeCheckIdx.here j)) er.1 = bit
            · have hb' : dotF2 (cs.get j) er.1 = bit := hb
              rw [if_pos ⟨h1, hb⟩, if_pos ⟨h2, hb'⟩]
            · have hb' : dotF2 (cs.get j) er.1 ≠ bit := hb
              rw [if_neg (fun h => hb h.2), if_neg (fun h => hb' h.2)]
          · have h2 : ¬ ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) er.1 = false) ∧
                (∀ i : Fin cs.length, i.1 < j.1 → er.2.1 i = false)) := fun h => h1 ((hreach_iff er.1 er.2).mpr h)
            rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
      rw [hsum_congr, Fintype.sum_prod_type]
      -- Factor out rb.2.1 and rb.2.2 (sum to 1) and split e vs coins!
      have hfactor : ∀ e : Fin m → Bool,
          (∑ rb : RBTree hd (K + 1) v,
            if ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                (∀ i : Fin cs.length, i.1 < j.1 → rb.1 i = false)) ∧
               dotF2 (cs.get j) e = bit
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf (e, rb) else 0) =
          (if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = bit
            then v.Pv.pmf e else 0) *
          (∑ coins : Fin cs.length → Bool,
            if ∀ i : Fin cs.length, i.1 < j.1 → coins i = false then (dummyCoinsDist hd v).pmf coins else 0) := by
        intro e
        change (∑ rb : (Fin cs.length → Bool) × Option (Fin cs.length) ×
            (∀ i : Fin cs.length, RBTree hd K (childNode hd v i)),
            if ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                (∀ i : Fin cs.length, i.1 < j.1 → rb.1 i = false)) ∧
               dotF2 (cs.get j) e = bit
            then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf rb.1 *
              ((simStopDist hd v).pmf rb.2.1 * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf rb.2.2))
            else 0) = _
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        by_cases he : (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = bit
        · rw [if_pos he, Finset.mul_sum]
          refine Finset.sum_congr rfl fun coins _ => ?_
          by_cases hc : ∀ i : Fin cs.length, i.1 < j.1 → coins i = false
          · have hif : ∀ sim f, (if ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                (∀ i : Fin cs.length, i.1 < j.1 → coins i = false)) ∧ dotF2 (cs.get j) e = bit
              then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
              else 0) = v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f)) :=
              fun _ _ => if_pos ⟨⟨he.1, hc⟩, he.2⟩
            rw [Finset.sum_congr rfl fun sim _ => Finset.sum_congr rfl fun f _ => hif sim f]
            have h1 : ∀ sim : Option (Fin cs.length),
                (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                    ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))) =
                v.Pv.pmf e * (dummyCoinsDist hd v).pmf coins * (simStopDist hd v).pmf sim := by
              intro sim
              have hpull : ∀ f, v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                  ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f)) =
                (v.Pv.pmf e * (dummyCoinsDist hd v).pmf coins * (simStopDist hd v).pmf sim) *
                  (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f := fun f => by ring
              simp_rw [hpull, ← Finset.mul_sum, (piProbDist _).sum_one, mul_one]
            rw [Finset.sum_congr rfl fun sim _ => h1 sim, ← Finset.mul_sum, (simStopDist hd v).sum_one, mul_one, if_pos hc]
          · simp only [hc, and_false, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        · rw [if_neg he, zero_mul]
          refine Finset.sum_eq_zero fun coins _ => Finset.sum_eq_zero fun sim _ => Finset.sum_eq_zero fun f _ => ?_
          have hnot : ¬ (((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
              (∀ i : Fin cs.length, i.1 < j.1 → coins i = false)) ∧ dotF2 (cs.get j) e = bit) :=
            fun h => he ⟨h.1.1, h.2⟩
          rw [if_neg hnot]
      rw [Finset.sum_congr rfl fun e _ => hfactor e, ← Finset.sum_mul, dummyCoinsDist_prefix_false hd v j.1, min_eq_left (le_of_lt j.2)]
      have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by
        have := checkSurvProb_ge_zero_mass v.Pv cs j.1; linarith [v.hPv]
      have hprod_eq : (∏ i ∈ Finset.range j.1, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) =
          nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1 := by
        rw [eq_div_iff (ne_of_gt hsurv_pos), mul_comm]
        exact prod_one_sub_dummyStopProb hd v j.1 (le_of_lt j.2)
      rw [hprod_eq]
      cases bit with
      | true =>
        simp only [checkW, checkQ, ↓reduceIte]
        change checkHitMass v.Pv cs j * (nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1) = _
        unfold checkCondHitProb
        dsimp only [cs] at hsurv_pos ⊢
        rw [if_neg (ne_of_gt hsurv_pos)]
        field_simp [ne_of_gt hsurv_pos]
      | false =>
        simp only [checkW, checkQ, Bool.false_eq_true, ↓reduceIte]
        have he_sum : (∑ e : Fin m → Bool,
            if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = false
            then v.Pv.pmf e else 0) = checkSurvProb v.Pv cs (j.1 + 1) := by
          unfold checkSurvProb
          refine Finset.sum_congr rfl fun e _ => ?_
          have hiff : ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = false) ↔
              (∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length), dotF2 (cs.get ⟨i, hil⟩) e = false) := by
            constructor
            · rintro ⟨h1, h2⟩ i hij hil
              by_cases hi : i < j.1
              · exact h1 ⟨i, hi⟩
              · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                rw [heq]; exact h2
            · intro hall
              exact ⟨fun i => hall i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2),
                hall j.1 (Nat.lt_succ_self j.1) j.2⟩
          simp only [hiff]
        rw [he_sum]
        have hsurv_step : checkSurvProb v.Pv cs (j.1 + 1) =
            checkSurvProb v.Pv cs j.1 * (1 - checkCondHitProb v.Pv cs j) := by
          unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
          have hsplit : checkSurvProb v.Pv cs (j.1 + 1) + checkHitMass v.Pv cs j = checkSurvProb v.Pv cs j.1 := by
            unfold checkSurvProb checkHitMass
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
            · have hs0 : ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun i hij _ => hall ⟨i, hij⟩
              by_cases hj : dotF2 (cs.get j) e = true
              · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro h; have h' := h j.1 (Nat.lt_succ_self j.1) j.2; rw [hj] at h'; cases h'
                rw [if_neg hnot, if_pos ⟨hall, hj⟩, if_pos hs0, zero_add]
              · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                have hs1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro i hij hil
                  by_cases hi : i < j.1
                  · exact hall ⟨i, hi⟩
                  · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                    rw [heq]; exact hjf
                rw [if_pos hs1, if_neg (fun h => hj h.2), if_pos hs0, add_zero]
            · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 i.2 (lt_trans i.2 j.2))
              have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
              rw [if_neg hnot1, if_neg (fun h => hall h.1), if_neg hnot0, add_zero]
          field_simp [ne_of_gt hsurv_pos]; linarith
        rw [hsurv_step]
        dsimp only [cs] at hsurv_pos ⊢
        field_simp [ne_of_gt hsurv_pos]
    · intro hne
      have hfalse : v.av = !v.av := hne
      cases ha : v.av <;> rw [ha] at hfalse <;> cases hfalse
  | K + 1, v, .child j sub, bit => by
    letI : ∀ i, Fintype (RBTree hd K (childNode hd v i)) :=
      fun i => instFintypeRBTree hd K (childNode hd v i)
    let cs := halvingCheckList v.Pv
    have hIH := idealBlockExec_check_law hd K (childNode hd v j) sub bit
    constructor
    · -- checkTester (.child j sub) = v.av = !(childNode hd v j).av (Tester at v -> Simulator at child!)
      intro htest inReserve
      have hcond : ∀ (e : Fin m → Bool) (rb : RBTree hd (K + 1) v),
          (signalReaches (TreeCheckIdx.child j sub) (idealBlockExec hd (K + 1) v v.av inReserve e rb) = true ∧
           dotF2 (checkVec (TreeCheckIdx.child j sub)) e = bit) ↔
          (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
           signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j)) = true ∧
           dotF2 (checkVec sub) e = bit) := by
        intro e rb
        rw [idealBlockExec]; simp only [↓reduceIte, checkVec]
        cases hft : firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) with
        | none => simp [signalReaches]
        | some j' =>
          simp only [signalReaches, Option.some.injEq]
          by_cases hjj : j = j'
          · subst hjj; simp only [↓reduceDIte, true_and]; exact Iff.rfl
          · have hne : j' ≠ j := Ne.symm hjj
            simp [hjj, hne]
      simp_rw [hcond]
      rw [Fintype.sum_prod_type]
      -- Factor out sim and subRBs ≠ j
      have hinner : ∀ e : Fin m → Bool,
          (∑ rb : RBTree hd (K + 1) v,
            if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
               signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j)) = true ∧
               dotF2 (checkVec sub) e = bit
            then (v.Pv.prod (rbTreeDist hd (K + 1) v)).pmf (e, rb) else 0) =
          (v.Pv.pmf e *
            ∑ coins : Fin cs.length → Bool,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0) *
          (∑ rb_j : RBTree hd K (childNode hd v j),
            if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j) = true ∧
               dotF2 (checkVec sub) e = bit
            then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
        intro e
        change (∑ rb : (Fin cs.length → Bool) × Option (Fin cs.length) ×
            (∀ i : Fin cs.length, RBTree hd K (childNode hd v i)),
            if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || rb.1 i) = some j ∧
               signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (rb.2.2 j)) = true ∧
               dotF2 (checkVec sub) e = bit
            then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf rb.1 *
              ((simStopDist hd v).pmf rb.2.1 * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf rb.2.2))
            else 0) = _
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hsub_sum : ∀ (P : RBTree hd K (childNode hd v j) → Prop) [DecidablePred P],
            (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
              if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
            ∑ rb_j : RBTree hd K (childNode hd v j),
              if P rb_j then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0 := by
          intro P _
          have hterm : ∀ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
              (if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
              ∏ i : Fin cs.length,
                if h : i = j then
                  (if P (h ▸ f i) then (rbTreeDist hd K (childNode hd v i)).pmf (f i) else 0)
                else (rbTreeDist hd K (childNode hd v i)).pmf (f i) := by
            intro f
            by_cases hp : P (f j)
            · rw [if_pos hp]; unfold piProbDist; dsimp only
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases h : i = j
              · subst h; rw [dif_pos rfl, if_pos hp]
              · rw [dif_neg h]
            · rw [if_neg hp]; symm
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dif_pos rfl, if_neg hp])
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun (i : Fin cs.length) (r : RBTree hd K (childNode hd v i)) =>
            if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
            else (rbTreeDist hd K (childNode hd v i)).pmf r),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : (∏ i ∈ Finset.univ.erase j,
              ∑ r : RBTree hd K (childNode hd v i),
                if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
                else (rbTreeDist hd K (childNode hd v i)).pmf r) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hne : i ≠ j := Finset.ne_of_mem_erase hi
              simp only [dif_neg hne]; exact (rbTreeDist hd K (childNode hd v i)).sum_one
          rw [hrest, mul_one]; simp
        have h1 : ∀ coins : Fin cs.length → Bool,
            (∑ sim : Option (Fin cs.length),
              ∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j ∧
                   signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j)) = true ∧
                   dotF2 (checkVec sub) e = bit
                then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                  ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                else 0) =
            (v.Pv.pmf e * (if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0)) *
            (∑ rb_j : RBTree hd K (childNode hd v j),
              if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j) = true ∧
                 dotF2 (checkVec sub) e = bit
              then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
          intro coins
          by_cases hc : firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
          · simp only [hc, true_and, ↓reduceIte]
            have hpull : ∀ sim : Option (Fin cs.length),
                (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j)) = true ∧
                     dotF2 (checkVec sub) e = bit
                  then v.Pv.pmf e * ((dummyCoinsDist hd v).pmf coins *
                    ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                  else 0) =
                (v.Pv.pmf e * (dummyCoinsDist hd v).pmf coins * (simStopDist hd v).pmf sim) *
                (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                  if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e (f j)) = true ∧
                     dotF2 (checkVec sub) e = bit
                  then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) := by
              intro sim; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl fun sim _ => by rw [hpull sim, hsub_sum (fun rb_j => signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j) = true ∧ dotF2 (checkVec sub) e = bit)],
                ← Finset.sum_mul, ← Finset.mul_sum, (simStopDist hd v).sum_one, mul_one]
          · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_mul]
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hinner]
      simp only [checkW, checkQ]
      by_cases hstop0 : nodeStopProb v j = 0
      · rw [hstop0, zero_mul, zero_mul]
        -- Reuse the exact same zero-term proof
        have hq0 : checkCondHitProb v.Pv cs j = 0 := by
          unfold nodeStopProb at hstop0
          have hsig_pos : 0 < nodeSigma v.Pv cs j.1 := by
            unfold nodeSigma
            refine Finset.prod_pos fun i _ => ?_
            split_ifs with hlt
            · linarith [(checkCondHitProb_bounds hd v ⟨i, hlt⟩).2]
            · exact zero_lt_one
          nlinarith
        have hhit0 : checkHitMass v.Pv cs j = 0 := by
          have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by
            have := checkSurvProb_ge_zero_mass v.Pv cs j.1; linarith [v.hPv]
          unfold checkCondHitProb at hq0
          rw [if_neg (ne_of_gt hsurv_pos), div_eq_zero_iff] at hq0
          exact hq0.resolve_right (ne_of_gt hsurv_pos)
        have hdummy0 : dummyStopProb v j = 0 := by unfold dummyStopProb; rw [hq0]; ring
        refine Finset.sum_eq_zero fun e _ => ?_
        have hcoin0 : v.Pv.pmf e *
            (∑ coins : Fin cs.length → Bool,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
          by_cases he : (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false)
          · by_cases hje : dotF2 (cs.get j) e = true
            · have hle : v.Pv.pmf e ≤ checkHitMass v.Pv cs j := by
                unfold checkHitMass
                have := Finset.single_le_sum (f := fun e' : Fin m → Bool =>
                  if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e' = false) ∧ dotF2 (cs.get j) e' = true
                  then v.Pv.pmf e' else 0)
                  (fun e' _ => by split_ifs; exact v.Pv.nonneg e'; exact le_rfl) (Finset.mem_univ e)
                rwa [if_pos ⟨he, hje⟩] at this
              have hpe0 : v.Pv.pmf e = 0 := le_antisymm (by linarith) (v.Pv.nonneg e)
              rw [hpe0, zero_mul]
            · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
              have hsum0 : (∑ coins : Fin cs.length → Bool,
                  if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                  then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
                refine Finset.sum_eq_zero fun coins _ => ?_
                split_ifs with hft
                · have hj := (firstTrue_eq_some_iff _ j).mp hft
                  rw [hjf, Bool.false_or] at hj
                  unfold dummyCoinsDist; dsimp only
                  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.2, ProbDist.bernoulli, hdummy0])
                · rfl
              rw [hsum0, mul_zero]
          · have hsum0 : (∑ coins : Fin cs.length → Bool,
                if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
                then (dummyCoinsDist hd v).pmf coins else 0) = 0 := by
              refine Finset.sum_eq_zero fun coins _ => ?_
              split_ifs with hft
              · exfalso; apply he; intro i
                have := ((firstTrue_eq_some_iff _ j).mp hft).1 i
                cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
              · rfl
            rw [hsum0, mul_zero]
        rw [hcoin0, zero_mul]
      · have hstop_pos : 0 < nodeStopProb v j := lt_of_le_of_ne (nodeStopProb_nonneg hd v j) (Ne.symm hstop0)
        have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by
          have := checkSurvProb_ge_zero_mass v.Pv cs j.1; linarith [v.hPv]
        have hcoin_val : ∀ e : Fin m → Bool,
            (∑ coins : Fin cs.length → Bool,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0) =
            if ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false then
              (∏ i ∈ Finset.range j.1, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) *
                (if dotF2 (cs.get j) e = true then 1 else dummyStopProb v j)
            else 0 := by
          intro e
          by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
          · rw [if_pos hall]
            by_cases hje : dotF2 (cs.get j) e = true
            · rw [if_pos hje, mul_one]
              have hiff : ∀ coins : Fin cs.length → Bool,
                  (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j) ↔
                  (∀ i : Fin cs.length, i.1 < j.1 → coins i = false) := by
                intro coins; rw [firstTrue_eq_some_iff]
                simp only [hje, Bool.true_or, and_true]
                constructor
                · intro h i hi; have := h ⟨i.1, hi⟩; rw [hall ⟨i.1, hi⟩, Bool.false_or] at this; exact this
                · intro h i; rw [hall i, Bool.false_or]; exact h ⟨i.1, lt_trans i.2 j.2⟩ i.2
              simp_rw [hiff]
              rw [dummyCoinsDist_prefix_false hd v j.1, min_eq_left (le_of_lt j.2)]
            · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
              rw [if_neg hje]
              have hiff : ∀ coins : Fin cs.length → Bool,
                  (firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j) ↔
                  ((∀ i : Fin cs.length, i.1 < j.1 → coins i = false) ∧ coins j = true) := by
                intro coins; rw [firstTrue_eq_some_iff]
                simp only [hjf, Bool.false_or]
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨fun i hi => by have := h1 ⟨i.1, hi⟩; rw [hall ⟨i.1, hi⟩, Bool.false_or] at this; exact this, h2⟩
                · rintro ⟨h1, h2⟩; exact ⟨fun i => by rw [hall i, Bool.false_or]; exact h1 ⟨i.1, lt_trans i.2 j.2⟩ i.2, h2⟩
              simp_rw [hiff]
              exact dummyCoinsDist_first_true hd v j
          · rw [if_neg hall]
            refine Finset.sum_eq_zero fun coins _ => ?_
            split_ifs with hft
            · exfalso; apply hall; intro i
              have := ((firstTrue_eq_some_iff _ j).mp hft).1 i
              cases h : dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e <;> simp_all
            · rfl
        have hprod_eq : (∏ i ∈ Finset.range j.1, if hi : i < cs.length then 1 - dummyStopProb v ⟨i, hi⟩ else 1) =
            nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1 := by
          rw [eq_div_iff (ne_of_gt hsurv_pos), mul_comm]
          exact prod_one_sub_dummyStopProb hd v j.1 (le_of_lt j.2)
        have hsurv_step : checkSurvProb v.Pv cs (j.1 + 1) =
            checkSurvProb v.Pv cs j.1 * (1 - checkCondHitProb v.Pv cs j) := by
          unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
          have hsplit : checkSurvProb v.Pv cs (j.1 + 1) + checkHitMass v.Pv cs j = checkSurvProb v.Pv cs j.1 := by
            unfold checkSurvProb checkHitMass
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
            · have hs0 : ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun i hij _ => hall ⟨i, hij⟩
              by_cases hj : dotF2 (cs.get j) e = true
              · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro h; have h' := h j.1 (Nat.lt_succ_self j.1) j.2; rw [hj] at h'; cases h'
                rw [if_neg hnot, if_pos ⟨hall, hj⟩, if_pos hs0, zero_add]
              · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                have hs1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false := by
                  intro i hij hil
                  by_cases hi : i < j.1
                  · exact hall ⟨i, hi⟩
                  · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                    rw [heq]; exact hjf
                rw [if_pos hs1, if_neg (fun h => hj h.2), if_pos hs0, add_zero]
            · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 i.2 (lt_trans i.2 j.2))
              have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
              rw [if_neg hnot1, if_neg (fun h => hall h.1), if_neg hnot0, add_zero]
          field_simp [ne_of_gt hsurv_pos]; linarith
        let w : Bool × (Fin m → Bool) → ℝ := fun ie =>
          if ie.1 = !(dotF2 (cs.get j) ie.2) then
            v.Pv.pmf ie.2 * (∑ coins : Fin cs.length → Bool,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) ie.2 || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0)
          else 0
        have hw_true : ∀ e : Fin m → Bool,
            w (true, e) = nodeStopProb v j * ((childNode hd v j).rv * (childNode hd v j).Qv.pmf e) := by
          intro e
          dsimp only [w, childNode, childReserveDist]
          rw [hcoin_val e, hprod_eq]
          by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
          · by_cases hje : dotF2 (cs.get j) e = true
            · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := by
                intro h; have h' := h j.1 (Nat.lt_succ_self j.1) j.2; rw [hje] at h'; cases h'
              dsimp only [cs] at hje hnot ⊢
              simp only [hje, Bool.not_true, Bool.true_eq_false, ↓reduceIte, hnot, mul_zero]
            · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
              have hs1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                  dotF2 (cs.get ⟨i, hil⟩) e = false := by
                intro i hij hil
                by_cases hi : i < j.1
                · exact hall ⟨i, hi⟩
                · have heq : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext (show i = j.1 by omega)
                  rw [heq]; exact hjf
              dsimp only [cs] at hjf hall hs1 hsurv_pos hsurv_step ⊢
              rw [if_pos (by rw [hjf]; rfl), if_pos hall, if_neg (by rw [hjf]; decide), if_pos hs1]
              unfold nodeStopProb dummyStopProb
              rw [hsurv_step]
              have h1mq : 1 - checkCondHitProb v.Pv (halvingCheckList v.Pv) j ≠ 0 := by
                linarith [(checkCondHitProb_bounds hd v j).2]
              field_simp [ne_of_gt hsurv_pos, h1mq]
          · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
                dotF2 (cs.get ⟨i, hil⟩) e = false := fun h => hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
            dsimp only [cs] at hall hnot ⊢
            rw [if_neg hall, if_neg hnot]; simp
        have hw_sum : ∑ ie : Bool × (Fin m → Bool), w ie = nodeStopProb v j := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          have hsum_true : ∑ e : Fin m → Bool, w (true, e) = (1 / 2 : ℝ) * nodeStopProb v j := by
            simp_rw [hw_true]; dsimp only [childNode]
            rw [← Finset.mul_sum, ← Finset.mul_sum, (childReserveDist hd v j).sum_one]; ring
          have hsum_false : ∑ e : Fin m → Bool, w (false, e) = (1 / 2 : ℝ) * nodeStopProb v j := by
            have hterm : ∀ e : Fin m → Bool, w (false, e) =
                (nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1) *
                (if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = true
                  then v.Pv.pmf e else 0) := by
              intro e; dsimp only [w]; rw [hcoin_val e, hprod_eq]
              by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
              · by_cases hje : dotF2 (cs.get j) e = true
                · dsimp only [cs] at hall hje ⊢
                  rw [if_pos (by rw [hje]; rfl), if_pos hall, if_pos hje, if_pos ⟨hall, hje⟩]; ring
                · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
                  simp only [hall, hjf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_false, mul_zero]
              · simp only [hall, false_and, ↓reduceIte, mul_zero]
                split_ifs <;> ring
            simp_rw [hterm, ← Finset.mul_sum]
            change (nodeSigma v.Pv cs j.1 / checkSurvProb v.Pv cs j.1) * checkHitMass v.Pv cs j = _
            unfold nodeStopProb checkCondHitProb
            dsimp only [cs] at hsurv_pos ⊢
            rw [if_neg (ne_of_gt hsurv_pos)]
            field_simp [ne_of_gt hsurv_pos]
          linarith
        let M : ProbDist (Bool × (Fin m → Bool)) :=
          { pmf := fun ie => w ie / nodeStopProb v j
            nonneg := fun ie => by
              refine div_nonneg ?_ (le_of_lt hstop_pos)
              dsimp only [w]; split_ifs
              · exact mul_nonneg (v.Pv.nonneg ie.2)
                  (Finset.sum_nonneg fun c _ => by split_ifs; exact (dummyCoinsDist hd v).nonneg c; exact le_rfl)
              · exact le_rfl
            sum_one := by rw [← Finset.sum_div, hw_sum, div_self (ne_of_gt hstop_pos)] }
        have hM_true : ∀ e : Fin m → Bool, M.pmf (true, e) = (childNode hd v j).rv * (childNode hd v j).Qv.pmf e := by
          intro e; dsimp only [M]; rw [hw_true e, mul_div_cancel_left₀ _ (ne_of_gt hstop_pos)]
        have htest_sub : checkTester sub = !((childNode hd v j).av) := by
          dsimp only [childNode]; simp [checkTester] at htest ⊢; exact htest
        have hsim := hIH.2 htest_sub M hM_true
        have ha_eq : (!(childNode hd v j).av) = v.av := by dsimp only [childNode]; simp
        rw [ha_eq] at hsim
        have hrew : (∑ e : Fin m → Bool,
            (v.Pv.pmf e * ∑ coins : Fin cs.length → Bool,
              if firstTrue (fun i : Fin cs.length => dotF2 (cs.get i) e || coins i) = some j
              then (dummyCoinsDist hd v).pmf coins else 0) *
            (∑ rb_j : RBTree hd K (childNode hd v j),
              if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av (!(dotF2 (cs.get j) e)) e rb_j) = true ∧
                 dotF2 (checkVec sub) e = bit
              then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0)) =
            nodeStopProb v j *
            (∑ mer : (Bool × (Fin m → Bool)) × RBTree hd K (childNode hd v j),
              if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av mer.1.1 mer.1.2 mer.2) = true ∧
                 dotF2 (checkVec sub) mer.1.2 = bit
              then (M.prod (rbTreeDist hd K (childNode hd v j))).pmf mer else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Fintype.sum_bool, mul_add]
          have hite : ∀ b' : Bool,
              nodeStopProb v j *
                (∑ rb_j : RBTree hd K (childNode hd v j),
                  if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av b' e rb_j) = true ∧
                     dotF2 (checkVec sub) e = bit
                  then (M.prod (rbTreeDist hd K (childNode hd v j))).pmf ((b', e), rb_j) else 0) =
              w (b', e) *
                (∑ rb_j : RBTree hd K (childNode hd v j),
                  if signalReaches sub (idealBlockExec hd K (childNode hd v j) v.av b' e rb_j) = true ∧
                     dotF2 (checkVec sub) e = bit
                  then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
            intro b'
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun rb_j _ => ?_
            split_ifs
            · dsimp only [ProbDist.prod, M]; field_simp [ne_of_gt hstop_pos]
            · ring
          rw [hite true, hite false]
          dsimp only [w]
          cases hje : dotF2 (cs.get j) e <;> simp
        rw [hrew, hsim]; ring
    · -- checkTester (.child j sub) = !v.av = (childNode hd v j).av (Simulator at v -> Tester at child!)
      intro htest M hM
      have hne_a : (!v.av) ≠ v.av := by cases v.av <;> decide
      have hcond : ∀ (inRes : Bool) (e : Fin m → Bool) (rb : RBTree hd (K + 1) v),
          (signalReaches (TreeCheckIdx.child j sub) (idealBlockExec hd (K + 1) v (!v.av) inRes e rb) = true ∧
           dotF2 (checkVec (TreeCheckIdx.child j sub)) e = bit) ↔
          (inRes = true ∧ rb.2.1 = some j ∧
           signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j)) = true ∧
           dotF2 (checkVec sub) e = bit) := by
        intro inRes e rb
        rw [idealBlockExec]; rw [if_neg hne_a]
        cases inRes with
        | false => simp [signalReaches]
        | true =>
          simp only [↓reduceIte, true_and]
          cases hsim : rb.2.1 with
          | none => simp [signalReaches]
          | some j' =>
            simp only [signalReaches, Option.some.injEq]
            by_cases hjj : j = j'
            · subst hjj; simp only [↓reduceDIte, true_and]; exact Iff.rfl
            · have hne : j' ≠ j := Ne.symm hjj
              simp [hjj, hne]
      simp_rw [hcond]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse0 : (∑ e : Fin m → Bool, ∑ rb : RBTree hd (K + 1) v,
          if false = true ∧ rb.2.1 = some j ∧
             signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j)) = true ∧
             dotF2 (checkVec sub) e = bit
          then (M.prod (rbTreeDist hd (K + 1) v)).pmf ((false, e), rb) else 0) = 0 := by simp
      rw [hfalse0, add_zero]
      have hinner : ∀ e : Fin m → Bool,
          (∑ rb : RBTree hd (K + 1) v,
            if true = true ∧ rb.2.1 = some j ∧
               signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j)) = true ∧
               dotF2 (checkVec sub) e = bit
            then (M.prod (rbTreeDist hd (K + 1) v)).pmf ((true, e), rb) else 0) =
          nodeStopProb v j *
          (∑ rb_j : RBTree hd K (childNode hd v j),
            if signalReaches sub (idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true e rb_j) = true ∧
               dotF2 (checkVec sub) e = bit
            then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf (e, rb_j) else 0) := by
        intro e
        simp only [true_and]
        change (∑ rb : (Fin cs.length → Bool) × Option (Fin cs.length) ×
            (∀ i : Fin cs.length, RBTree hd K (childNode hd v i)),
            if rb.2.1 = some j ∧
               signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (rb.2.2 j)) = true ∧
               dotF2 (checkVec sub) e = bit
            then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf rb.1 *
              ((simStopDist hd v).pmf rb.2.1 * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf rb.2.2))
            else 0) = _
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hsub_sum : ∀ (P : RBTree hd K (childNode hd v j) → Prop) [DecidablePred P],
            (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
              if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
            ∑ rb_j : RBTree hd K (childNode hd v j),
              if P rb_j then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0 := by
          intro P _
          have hterm : ∀ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
              (if P (f j) then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) =
              ∏ i : Fin cs.length,
                if h : i = j then
                  (if P (h ▸ f i) then (rbTreeDist hd K (childNode hd v i)).pmf (f i) else 0)
                else (rbTreeDist hd K (childNode hd v i)).pmf (f i) := by
            intro f
            by_cases hp : P (f j)
            · rw [if_pos hp]; unfold piProbDist; dsimp only
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases h : i = j
              · subst h; rw [dif_pos rfl, if_pos hp]
              · rw [dif_neg h]
            · rw [if_neg hp]; symm
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dif_pos rfl, if_neg hp])
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun (i : Fin cs.length) (r : RBTree hd K (childNode hd v i)) =>
            if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
            else (rbTreeDist hd K (childNode hd v i)).pmf r),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : (∏ i ∈ Finset.univ.erase j,
              ∑ r : RBTree hd K (childNode hd v i),
                if h : i = j then (if P (h ▸ r) then (rbTreeDist hd K (childNode hd v i)).pmf r else 0)
                else (rbTreeDist hd K (childNode hd v i)).pmf r) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hne : i ≠ j := Finset.ne_of_mem_erase hi
              simp only [dif_neg hne]; exact (rbTreeDist hd K (childNode hd v i)).sum_one
          rw [hrest, mul_one]; simp
        have hsim_j : ∀ coins : Fin cs.length → Bool,
            (∑ sim : Option (Fin cs.length),
              ∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if sim = some j ∧
                   signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j)) = true ∧
                   dotF2 (checkVec sub) e = bit
                then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf coins *
                  ((simStopDist hd v).pmf sim * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                else 0) =
            (dummyCoinsDist hd v).pmf coins * (M.pmf (true, e) * (simStopDist hd v).pmf (some j)) *
            (∑ rb_j : RBTree hd K (childNode hd v j),
              if signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e rb_j) = true ∧
                 dotF2 (checkVec sub) e = bit
              then (rbTreeDist hd K (childNode hd v j)).pmf rb_j else 0) := by
          intro coins
          rw [Finset.sum_eq_single (some j)]
          · simp only [true_and]
            have hpull : (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j)) = true ∧
                   dotF2 (checkVec sub) e = bit
                then M.pmf (true, e) * ((dummyCoinsDist hd v).pmf coins *
                  ((simStopDist hd v).pmf (some j) * (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f))
                else 0) =
              ((dummyCoinsDist hd v).pmf coins * (M.pmf (true, e) * (simStopDist hd v).pmf (some j))) *
              (∑ f : ∀ i : Fin cs.length, RBTree hd K (childNode hd v i),
                if signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e (f j)) = true ∧
                   dotF2 (checkVec sub) e = bit
                then (piProbDist fun i => rbTreeDist hd K (childNode hd v i)).pmf f else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
            rw [hpull, hsub_sum (fun rb_j => signalReaches sub (idealBlockExec hd K (childNode hd v j) (!v.av) true e rb_j) = true ∧ dotF2 (checkVec sub) e = bit)]
          · intro sim _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun coins _ => hsim_j coins]
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, (dummyCoinsDist hd v).sum_one, one_mul]
        have hcoef : M.pmf (true, e) * (simStopDist hd v).pmf (some j) =
            nodeStopProb v j * (childNode hd v j).Pv.pmf e := by
          rw [hM e]; dsimp only [simStopDist, childNode]
          have hr_pos : 0 < v.rv := by linarith [v.hrv_ge]
          field_simp [ne_of_gt hr_pos]
        rw [← mul_assoc, hcoef, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rb_j _ => ?_
        have hav : (childNode hd v j).av = !v.av := rfl
        rw [hav]; dsimp only [ProbDist.prod]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun e _ => hinner e, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type (f := fun er : (Fin m → Bool) × RBTree hd K (childNode hd v j) =>
        if signalReaches sub (idealBlockExec hd K (childNode hd v j) (childNode hd v j).av true er.1 er.2) = true ∧
           dotF2 (checkVec sub) er.1 = bit
        then ((childNode hd v j).Pv.prod (rbTreeDist hd K (childNode hd v j))).pmf er else 0)]
      have htest_sub : checkTester sub = (childNode hd v j).av := by
        dsimp only [childNode]; exact htest
      rw [hIH.1 htest_sub true]
      simp only [checkW, checkQ]; ring

/-- **Root Per-Check Parity Law**:
    At the root node, for any check `c` and `bit : Bool`, in world `b = checkTester c`,
    `Pr(signalReaches c s = true ∧ dotF2 (checkVec c) e = bit) = checkW c * (if bit then checkQ c else 1 - checkQ c)`. -/
theorem idealBlockExec_root_check_law (m K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 1 - (1 - p) ^ m ≤ 1 / 4)
    (c : TreeCheckIdx hd K (rootNode m hp0 hp1 hd)) (bit : Bool) :
    (∑ er : (Fin m → Bool) × RBTree hd K (rootNode m hp0 hp1 hd),
      if signalReaches c (idealBlockExec hd K (rootNode m hp0 hp1 hd) (checkTester c) true er.1 er.2) = true ∧
         dotF2 (checkVec c) er.1 = bit
      then ((PassiveOTProtocol.iidBernoulli p hp0 hp1 m).prod (rbTreeDist hd K (rootNode m hp0 hp1 hd))).pmf er
      else 0) =
    checkW c * (if bit then checkQ c else 1 - checkQ c) := by
  cases ht : checkTester c with
  | false =>
    exact (idealBlockExec_check_law hd K (rootNode m hp0 hp1 hd) c bit).1 ht true
  | true =>
    let M : ProbDist (Bool × (Fin m → Bool)) :=
      { pmf := fun ie => if ie.1 = true then (PassiveOTProtocol.iidBernoulli p hp0 hp1 m).pmf ie.2 else 0
        nonneg := fun ie => by split_ifs; exact (PassiveOTProtocol.iidBernoulli _ _ _ _).nonneg ie.2; exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          simp [(PassiveOTProtocol.iidBernoulli p hp0 hp1 m).sum_one] }
    have hM : ∀ e : Fin m → Bool, M.pmf (true, e) = (rootNode m hp0 hp1 hd).rv * (rootNode m hp0 hp1 hd).Qv.pmf e := by
      intro e; simp [M, rootNode]
    have hsim := (idealBlockExec_check_law hd K (rootNode m hp0 hp1 hd) c bit).2 ht M hM
    have hne : (!(rootNode m hp0 hp1 hd).av) = true := rfl
    rw [hne] at hsim
    rw [← hsim]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse0 : (∑ e : Fin m → Bool, ∑ rb : RBTree hd K (rootNode m hp0 hp1 hd),
        if signalReaches c (idealBlockExec hd K (rootNode m hp0 hp1 hd) true false e rb) = true ∧
           dotF2 (checkVec c) e = bit
        then (M.prod (rbTreeDist hd K (rootNode m hp0 hp1 hd))).pmf ((false, e), rb) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun rb _ => ?_
      split_ifs <;> simp [ProbDist.prod, M]
    rw [hfalse0, add_zero]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun rb _ => ?_
    simp [ProbDist.prod, M]

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
