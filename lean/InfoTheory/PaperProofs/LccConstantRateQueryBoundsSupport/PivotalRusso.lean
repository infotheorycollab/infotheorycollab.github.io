import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Preliminaries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Single-View Pivotal-Survivor Erasure Bound via Russo's Formula (Proposition 1)

Formalizes Proposition 1 (`prop:pivotal-russo`) of `paper/lcc-constant-rate-query-bounds/main.tex`,
plus Hoeffding's inequality for Binomial tail probabilities (reused in Theorems 2 and 3):
- `hoeffding_binom_upper`: `Pr[Bin(m, θ) ≥ m θ + t] ≤ exp(-2 t² / m)`
- `retainExpectation_hasDerivAt_russo`: polynomial Russo's formula
  `P'(θ) = ∑ j ∈ T, E_θ[1_{S ∪ {j} ∈ A ∧ S \ {j} ∉ A}]`
- `pivotal_russo_gronwall` (Proposition 1, eq. (3)):
  `P(θ₀) ≤ Pr[Bin(m, θ₁) > 2d - K] + (θ₀ / θ₁)^K`
- `pivotal_russo_exp_bound` (Proposition 1, eq. (4)):
  if `η ∈ (0, 1)` and `θ₀ m ≤ 2(1 - η)d`, then `P(θ₀) ≤ exp(-η² θ₀ d / 4) + exp(-η² d / 4) + θ₀^{η d}`
- `pivotal_russo_asymptotic`: for fixed `θ₀ ∈ (0, 1)` and `ε > 0`, `θ₀ m ≥ (2 - η) d` for all
  sufficiently large `d`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### Hoeffding's Inequality for Binomial Distributions -/

/-- Hoeffding's lemma for Bernoulli(`θ`): for `θ ∈ [0, 1]` and `λ ≥ 0`,
`((1 - θ) + θ * exp λ) * exp (-λ * θ) ≤ exp (λ ^ 2 / 8)`. -/
lemma hoeffding_bernoulli_mgf {θ lam : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hlam : 0 ≤ lam) :
    ((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ) ≤ Real.exp (lam ^ 2 / 8) := by
  have hden_pos : ∀ t : ℝ, 0 < (1 - θ) + θ * Real.exp t := fun t => by
    rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
    · norm_num
    · have : 0 < θ * Real.exp t := mul_pos hθ0' (Real.exp_pos t)
      linarith
  -- Equivalently, ψ(lam) := log((1 - θ) + θ exp lam) - lam * θ - lam^2 / 8 ≤ 0
  let ψ : ℝ → ℝ := fun t => Real.log ((1 - θ) + θ * Real.exp t) - t * θ - t ^ 2 / 8
  let ψ' : ℝ → ℝ := fun t => θ * Real.exp t / ((1 - θ) + θ * Real.exp t) - θ - t / 4
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hd_exp : HasDerivAt (fun x => (1 - θ) + θ * Real.exp x) (θ * Real.exp t) t :=
      ((hasDerivAt_const t (1 - θ)).fun_add ((Real.hasDerivAt_exp t).const_mul θ)).congr_deriv (by ring)
    have hd_log := (Real.hasDerivAt_log (hden_pos t).ne').comp t hd_exp
    have hd_lin : HasDerivAt (fun x => x * θ) θ t :=
      ((hasDerivAt_id' t).mul_const θ).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun x => x ^ 2 / 8) (t / 4) t :=
      ((hasDerivAt_pow 2 t).div_const (8 : ℝ)).congr_deriv (by ring)
    exact ((hd_log.fun_sub hd_lin).fun_sub hd_sq).congr_deriv (by dsimp [ψ']; ring)
  have hψ'_nonpos : ∀ t : ℝ, 0 ≤ t → ψ' t ≤ 0 := by
    intro t ht
    let p : ℝ → ℝ := fun x => θ * Real.exp x / ((1 - θ) + θ * Real.exp x)
    have hψ'' : ∀ x : ℝ, HasDerivAt ψ' (p x * (1 - p x) - 1 / 4) x := by
      intro x
      have hd_num : HasDerivAt (fun y => θ * Real.exp y) (θ * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul θ
      have hd_den : HasDerivAt (fun y => (1 - θ) + θ * Real.exp y) (θ * Real.exp x) x :=
        ((hasDerivAt_const x (1 - θ)).fun_add hd_num).congr_deriv (by ring)
      have hd_p := hd_num.fun_div hd_den (hden_pos x).ne'
      have hd_tot := (hd_p.fun_sub (hasDerivAt_const x θ)).fun_sub ((hasDerivAt_id' x).div_const 4)
      refine hd_tot.congr_deriv ?_
      dsimp [p]
      field_simp [(hden_pos x).ne']
      ring
    have hanti : Antitone ψ' := by
      refine antitone_of_deriv_nonpos (fun x => (hψ'' x).differentiableAt) fun x => ?_
      rw [(hψ'' x).deriv]
      nlinarith [sq_nonneg (p x - 1 / 2)]
    have h0 : ψ' 0 = 0 := by dsimp [ψ']; simp
    rw [← h0]
    exact hanti ht
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hψ_deriv t).deriv]
        exact hψ'_nonpos t ht.le)
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; simp
  have hψ_le : ψ lam ≤ 0 := by rw [← hψ0]; exact hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlam) hlam
  dsimp [ψ] at hψ_le
  have hlog : Real.log (((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ)) ≤ lam ^ 2 / 8 := by
    rw [Real.log_mul (hden_pos lam).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hpos : 0 < ((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ) :=
    mul_pos (hden_pos lam) (Real.exp_pos _)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hlog

/-- **Hoeffding's upper tail inequality for `Bin(m, θ)`:**
For `m ≥ 1`, `θ ∈ [0, 1]`, and `t ≥ 0`:
`Pr_{S ~ Bern(θ)^T}[|S| ≥ θ |T| + t] ≤ exp(-2 t² / |T|)`. -/
theorem hoeffding_binom_upper {ι : Type*} [DecidableEq ι] (T : Finset ι) (hT : 1 ≤ T.card)
    {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) :
    retainExpectation T θ (fun S => if θ * (T.card : ℝ) + t ≤ (S.card : ℝ) then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / (T.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT
  set lam := 4 * t / (T.card : ℝ)
  have hlam_nn : 0 ≤ lam := by positivity
  -- Step 1: Markov's inequality on exp(lam * (|S| - θ m))
  have hmarkov :
      retainExpectation T θ (fun S => if θ * (T.card : ℝ) + t ≤ (S.card : ℝ) then 1 else 0) ≤
        Real.exp (-lam * t) *
          retainExpectation T θ (fun S => Real.exp (lam * ((S.card : ℝ) - θ * (T.card : ℝ)))) := by
    unfold retainExpectation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hw : 0 ≤ ∏ j ∈ T, if j ∈ S then θ else 1 - θ :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hw
    dsimp only
    split_ifs with hge
    · rw [← Real.exp_add]
      have harg : 0 ≤ -lam * t + lam * ((S.card : ℝ) - θ * (T.card : ℝ)) := by nlinarith
      exact le_trans (by rw [Real.exp_zero]) (Real.exp_le_exp.mpr harg)
    · positivity
  -- Step 2: MGF of Bin(|T|, θ) is ((1 - θ) + θ exp lam)^|T| * exp(-lam * θ * |T|)
  have hmgf : retainExpectation T θ (fun S => Real.exp (lam * ((S.card : ℝ) - θ * (T.card : ℝ)))) =
      (((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ)) ^ T.card := by
    have hgen : ∀ U : Finset ι,
        retainExpectation U θ (fun S => Real.exp (lam * (S.card : ℝ))) =
          ((1 - θ) + θ * Real.exp lam) ^ U.card := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp [retainExpectation]
      | @insert x U hx ih =>
        rw [Finset.card_insert_of_notMem hx, pow_succ', ← ih]
        unfold retainExpectation
        have hpi := Finset.sum_powerset_insert (s := U) (a := x)
          (f := fun S => (∏ j ∈ insert x U, if j ∈ S then θ else 1 - θ) * Real.exp (lam * (S.card : ℝ))) hx
        rw [hpi, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun hm => hx (Finset.mem_powerset.mp hS hm)
        have hprod : (∏ j ∈ U, if j ∈ insert x S then θ else 1 - θ) =
            ∏ j ∈ U, if j ∈ S then θ else 1 - θ :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ x := fun heq => hx (heq ▸ hj)
            simp [Finset.mem_insert, hne]
        rw [Finset.prod_insert hx, Finset.prod_insert hx, hprod, Finset.card_insert_of_notMem hxS]
        simp only [hxS, ite_false, Finset.mem_insert_self, ite_true, Nat.cast_add, Nat.cast_one]
        rw [mul_add, mul_one, Real.exp_add]
        ring
    have hshift : retainExpectation T θ (fun S => Real.exp (lam * ((S.card : ℝ) - θ * (T.card : ℝ)))) =
        Real.exp (-lam * θ * (T.card : ℝ)) *
          retainExpectation T θ (fun S => Real.exp (lam * (S.card : ℝ))) := by
      unfold retainExpectation
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have harg : -lam * θ * (T.card : ℝ) + lam * (S.card : ℝ) =
          lam * ((S.card : ℝ) - θ * (T.card : ℝ)) := by ring
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, harg]
    have hpow : Real.exp (-lam * θ * (T.card : ℝ)) = (Real.exp (-lam * θ)) ^ T.card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hshift, hgen T, hpow, ← mul_pow, mul_comm]
  -- Step 3: Apply Hoeffding's lemma
  have hle_mgf : (((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ)) ^ T.card ≤
      Real.exp ((T.card : ℝ) * (lam ^ 2 / 8)) := by
    have hnn : 0 ≤ ((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ) :=
      mul_nonneg (by have : 0 ≤ θ * Real.exp lam := mul_nonneg hθ0 (Real.exp_pos _).le; linarith) (Real.exp_pos _).le
    calc (((1 - θ) + θ * Real.exp lam) * Real.exp (-lam * θ)) ^ T.card
        ≤ (Real.exp (lam ^ 2 / 8)) ^ T.card :=
            pow_le_pow_left₀ hnn (hoeffding_bernoulli_mgf hθ0 hθ1 hlam_nn) T.card
      _ = Real.exp ((T.card : ℝ) * (lam ^ 2 / 8)) := (Real.exp_nat_mul _ _).symm
  calc retainExpectation T θ (fun S => if θ * (T.card : ℝ) + t ≤ (S.card : ℝ) then 1 else 0)
      ≤ Real.exp (-lam * t) * Real.exp ((T.card : ℝ) * (lam ^ 2 / 8)) := by
          rw [hmgf] at hmarkov
          exact le_trans hmarkov (mul_le_mul_of_nonneg_left hle_mgf (Real.exp_pos _).le)
    _ = Real.exp (-lam * t + (T.card : ℝ) * (lam ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ = Real.exp (-2 * t ^ 2 / (T.card : ℝ)) := by
          congr 1; dsimp [lam]; field_simp [hm_pos.ne']; ring

/-! ### Polynomial Russo's Formula -/

/-- Differentiating `retainExpectation T θ f` as a polynomial in `θ`:
`d/dθ E_θ[f(S)] = ∑ j ∈ T, E_θ[f(S ∪ {j}) - f(S \ {j})]` (here expressed via `T.erase j`). -/
lemma retainExpectation_hasDerivAt {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (f : Finset ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun p => retainExpectation T p f)
      (∑ j ∈ T, retainExpectation (T.erase j) θ (fun S => f (insert j S) - f S)) θ := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    simp only [retainExpectation, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
      one_mul, Finset.sum_empty]
    exact hasDerivAt_const θ (f ∅)
  | @insert x T hx ih =>
    -- P(insert x T, p) = (1 - p) * P(T, p) + p * P(T, p, f ∘ insert x)
    have hsplit : (fun p => retainExpectation (insert x T) p f) =
        fun p => (1 - p) * retainExpectation T p f +
          p * retainExpectation T p (fun S => f (insert x S)) := by
      funext p
      unfold retainExpectation
      have hpi := Finset.sum_powerset_insert (s := T) (a := x)
        (f := fun S => (∏ j ∈ insert x T, if j ∈ S then p else 1 - p) * f S) hx
      rw [hpi, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hxS : x ∉ S := fun hm => hx (Finset.mem_powerset.mp hS hm)
      have hprod : (∏ j ∈ T, if j ∈ insert x S then p else 1 - p) =
          ∏ j ∈ T, if j ∈ S then p else 1 - p :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ x := fun heq => hx (heq ▸ hj)
          simp [Finset.mem_insert, hne]
      rw [Finset.prod_insert hx, Finset.prod_insert hx, hprod]
      simp only [hxS, ite_false, Finset.mem_insert_self, ite_true]
      ring
    rw [hsplit]
    have hd1 := (hasDerivAt_one_sub θ).fun_mul (ih f)
    have hd2 := (hasDerivAt_id' θ).fun_mul (ih (fun S => f (insert x S)))
    refine (hd1.fun_add hd2).congr_deriv ?_
    rw [Finset.sum_insert hx, Finset.erase_insert hx]
    have hx_term : retainExpectation T θ (fun S => f (insert x S) - f S) =
        retainExpectation T θ (fun S => f (insert x S)) - retainExpectation T θ f := by
      unfold retainExpectation
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    have hrest : ∑ j ∈ T, retainExpectation ((insert x T).erase j) θ (fun S => f (insert j S) - f S) =
        (1 - θ) * (∑ j ∈ T, retainExpectation (T.erase j) θ (fun S => f (insert j S) - f S)) +
        θ * (∑ j ∈ T, retainExpectation (T.erase j) θ (fun S => f (insert x (insert j S)) - f (insert x S))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : x ≠ j := fun heq => hx (heq ▸ hj)
      rw [Finset.erase_insert_of_ne hne]
      have hx_not : x ∉ T.erase j := fun hm => hx (Finset.mem_of_mem_erase hm)
      unfold retainExpectation
      have hpi' := Finset.sum_powerset_insert (s := T.erase j) (a := x)
        (f := fun S => (∏ i ∈ insert x (T.erase j), if i ∈ S then θ else 1 - θ) * (f (insert j S) - f S)) hx_not
      rw [hpi', ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hxS : x ∉ S := fun hm => hx_not (Finset.mem_powerset.mp hS hm)
      have hprod : (∏ i ∈ T.erase j, if i ∈ insert x S then θ else 1 - θ) =
          ∏ i ∈ T.erase j, if i ∈ S then θ else 1 - θ :=
        Finset.prod_congr rfl fun i hi => by
          have hix : i ≠ x := fun heq => hx_not (heq ▸ hi)
          simp [Finset.mem_insert, hix]
      rw [Finset.prod_insert hx_not, Finset.prod_insert hx_not, hprod]
      simp only [hxS, ite_false, Finset.mem_insert_self, ite_true]
      rw [Finset.insert_comm j x S]
      ring
    rw [hx_term, hrest]; ring

/-- **Russo's formula for pivotal survivors:** for any increasing event `A`,
`θ * P'(θ) = E_θ[m₀(S)]` where `P(θ) = Pr_θ[S ∈ A]`. -/
lemma russo_pivotal_identity {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (A : Finset ι → Prop) [DecidablePred A] (hA : ∀ ⦃S U⦄, S ⊆ U → A S → A U) (θ : ℝ) :
    θ * (∑ j ∈ T, retainExpectation (T.erase j) θ
      (fun S => (if A (insert j S) then (1 : ℝ) else 0) - (if A S then 1 else 0))) =
      retainExpectation T θ (fun S => (pivotalSurvivorCount A S : ℝ)) := by
  rw [Finset.mul_sum]
  -- Each j-term θ * E_{T\j}[1_{A(S∪{j})} - 1_{A(S)}] equals E_T[1_{j ∈ S ∧ A S ∧ ¬ A (S.erase j)}]
  have hcoord : ∀ j ∈ T,
      θ * retainExpectation (T.erase j) θ
        (fun S => (if A (insert j S) then (1 : ℝ) else 0) - (if A S then 1 else 0)) =
      retainExpectation T θ (fun S => if j ∈ S ∧ A S ∧ ¬ A (S.erase j) then 1 else 0) := by
    intro j hj
    conv_rhs => rw [← Finset.insert_erase hj]
    unfold retainExpectation
    rw [Finset.sum_powerset_insert (Finset.notMem_erase j T), Finset.mul_sum]
    have h0 : ∑ S ∈ (T.erase j).powerset,
        (∏ i ∈ insert j (T.erase j), if i ∈ S then θ else 1 - θ) *
          (if j ∈ S ∧ A S ∧ ¬ A (S.erase j) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hjS : j ∉ S := fun hm => Finset.notMem_erase j T (Finset.mem_powerset.mp hS hm)
      simp [hjS]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hjS : j ∉ S := fun hm => Finset.notMem_erase j T (Finset.mem_powerset.mp hS hm)
    have hprod : (∏ i ∈ T.erase j, if i ∈ insert j S then θ else 1 - θ) =
        ∏ i ∈ T.erase j, if i ∈ S then θ else 1 - θ :=
      Finset.prod_congr rfl fun i hi => by
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [Finset.mem_insert, hij]
    rw [Finset.prod_insert (Finset.notMem_erase j T), hprod]
    simp only [Finset.mem_insert_self, ite_true, true_and, Finset.erase_insert hjS]
    by_cases hAS : A S
    · have hAins : A (insert j S) := hA (Finset.subset_insert j S) hAS
      simp [hAS, hAins]
    · by_cases hAins : A (insert j S)
      · simp [hAS, hAins]
      · simp [hAS, hAins]
  rw [Finset.sum_congr rfl hcoord]
  unfold retainExpectation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  have hfilt : T.filter (fun j => j ∈ S ∧ A S ∧ ¬ A (S.erase j)) =
      S.filter (fun j => A S ∧ ¬ A (S.erase j)) := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hS h.1, h⟩⟩
  simp [hfilt, pivotalSurvivorCount]

/-- Increasing events have nondecreasing probability in `θ ∈ [0, 1]`. -/
lemma retainExpectation_mono_theta {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (A : Finset ι → Prop) [DecidablePred A] (hA : ∀ ⦃S U⦄, S ⊆ U → A S → A U) :
    MonotoneOn (fun θ => retainExpectation T θ (fun S => if A S then 1 else 0)) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun θ _ => (retainExpectation_hasDerivAt T _ θ).continuousAt.continuousWithinAt)
    (fun θ _ => (retainExpectation_hasDerivAt T _ θ).differentiableAt.differentiableWithinAt)
    (fun θ hθ => ?_)
  rw [interior_Icc] at hθ
  rw [(retainExpectation_hasDerivAt T _ θ).deriv]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold retainExpectation
  refine Finset.sum_nonneg fun S _ => ?_
  refine mul_nonneg (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hθ.1, hθ.2]) ?_
  by_cases hAS : A S
  · simp [hAS, hA (Finset.subset_insert j S) hAS]
  · by_cases hAins : A (insert j S) <;> simp [hAS, hAins]

/-! ### Proposition 1: Single-View Pivotal-Survivor Erasure Bound -/

/-- **Proposition 1, eq. (3) (Russo–Grönwall single-view erasure bound):**
Let `g : Fin m → (Fin k → ZMod 2)` have minimum recovery length at least `d ≥ 1` for `target`.
Then for all `0 < θ₀ ≤ θ₁ ≤ 1` and every `K > 0`:
`P(θ₀) ≤ Pr[Bin(m, θ₁) > 2d - K] + (θ₀ / θ₁)^K`. -/
theorem pivotal_russo_gronwall {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {d : ℕ} (hd : 1 ≤ d)
    (hmin : ∀ R : Finset (Fin m), IsRecovery g target R → d ≤ R.card)
    {θ₀ θ₁ K : ℝ} (hθ₀ : 0 < θ₀) (hθ01 : θ₀ ≤ θ₁) (hθ₁ : θ₁ ≤ 1) (hK : 0 < K) :
    let P (θ : ℝ) := retainExpectation (Finset.univ : Finset (Fin m)) θ
      (fun S => if InColumnSpan g target S then 1 else 0)
    let B (θ : ℝ) := retainExpectation (Finset.univ : Finset (Fin m)) θ
      (fun S => if (2 * (d : ℝ) - K) < (S.card : ℝ) then 1 else 0)
    P θ₀ ≤ B θ₁ + (θ₀ / θ₁) ^ K := by
  intro P B
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le hθ₀ hθ01
  -- Define F(θ) = P(θ) - B(θ₁) and G(θ) = θ^(-K) * F(θ) on [θ₀, θ₁]
  let F : ℝ → ℝ := fun θ => P θ - B θ₁
  let G : ℝ → ℝ := fun θ => θ ^ (-K) * F θ
  have hP_deriv : ∀ θ, HasDerivAt P
      (∑ j ∈ (Finset.univ : Finset (Fin m)),
        retainExpectation ((Finset.univ : Finset (Fin m)).erase j) θ
          (fun S => (if InColumnSpan g target (insert j S) then (1 : ℝ) else 0) -
            (if InColumnSpan g target S then 1 else 0))) θ :=
    fun θ => retainExpectation_hasDerivAt Finset.univ _ θ
  -- Show G is monotone on [θ₀, θ₁] by showing G'(θ) ≥ 0 on (θ₀, θ₁)
  have hG_mono : MonotoneOn G (Set.Icc θ₀ θ₁) := by
    have hG_deriv : ∀ θ ∈ Set.Icc θ₀ θ₁, HasDerivAt G
        (θ ^ (-K - 1) * (θ * (∑ j ∈ (Finset.univ : Finset (Fin m)),
          retainExpectation ((Finset.univ : Finset (Fin m)).erase j) θ
            (fun S => (if InColumnSpan g target (insert j S) then (1 : ℝ) else 0) -
              (if InColumnSpan g target S then 1 else 0))) - K * F θ)) θ := by
      intro θ hθ
      have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀ hθ.1
      have hd1 : HasDerivAt (fun x : ℝ => x ^ (-K)) ((-K) * θ ^ (-K - 1)) θ :=
        Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne')
      have hd2 : HasDerivAt F _ θ := (hP_deriv θ).sub_const (B θ₁)
      convert hd1.mul hd2 using 1
      have hpow : θ ^ (-K) = θ ^ (-K - 1) * θ := by
        rw [← Real.rpow_add_one hθ_pos.ne']; ring_nf
      rw [hpow]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc θ₀ θ₁)
      (fun θ hθ => (hG_deriv θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => (hG_deriv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
      (fun θ hθ => ?_)
    have hθ_mem : θ ∈ Set.Icc θ₀ θ₁ := interior_subset hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀ hθ_mem.1
    rw [(hG_deriv θ hθ_mem).deriv]
    refine mul_nonneg (Real.rpow_nonneg hθ_pos.le _) ?_
    rw [russo_pivotal_identity Finset.univ (InColumnSpan g target)
      (fun _ _ hsub h => inColumnSpan_mono g target hsub h) θ]
    -- Show K * (P θ - B θ₁) ≤ E_θ[m₀(S)]
    have hB_mono : B θ ≤ B θ₁ :=
      retainExpectation_mono_theta Finset.univ (fun S => 2 * (d : ℝ) - K < (S.card : ℝ))
        (fun S U hSU hS => lt_of_lt_of_le hS (by exact_mod_cast Finset.card_le_card hSU))
        ⟨hθ_pos.le, le_trans hθ_mem.2 hθ₁⟩ ⟨hθ₁_pos.le, hθ₁⟩ hθ_mem.2
    have hmarkov : K * (P θ - B θ) ≤
        retainExpectation (Finset.univ : Finset (Fin m)) θ
          (fun S => (pivotalSurvivorCount (InColumnSpan g target) S : ℝ)) := by
      have hdiff : K * (P θ - B θ) =
          retainExpectation (Finset.univ : Finset (Fin m)) θ
            (fun S => K * ((if InColumnSpan g target S then (1 : ℝ) else 0) -
              (if 2 * (d : ℝ) - K < (S.card : ℝ) then 1 else 0))) := by
        dsimp [P, B]; unfold retainExpectation
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hdiff]
      unfold retainExpectation
      refine Finset.sum_le_sum fun S _ => ?_
      have hw : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)), if j ∈ S then θ else 1 - θ :=
        Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [hθ_pos, hθ_mem.2, hθ₁]
      refine mul_le_mul_of_nonneg_left ?_ hw
      by_cases hsp : InColumnSpan g target S
      · by_cases hbig : 2 * (d : ℝ) - K < (S.card : ℝ)
        · simp [hsp, hbig]
        · push_neg at hbig
          simp only [hsp, ite_true, show ¬ 2 * (d : ℝ) - K < (S.card : ℝ) from not_lt.mpr hbig,
            ite_false, sub_zero, mul_one]
          have hcoset := two_mul_minRecoveryLen_le g target S hsp
          obtain ⟨R, _, hRrec, hRcard⟩ := exists_recovery_of_inColumnSpan g target hsp
          have hd_le : d ≤ minRecoveryLen g target S := by rw [← hRcard]; exact hmin R hRrec
          have h2d : (2 * (d : ℝ)) ≤ (S.card : ℝ) + (pivotalSurvivorCount (InColumnSpan g target) S : ℝ) := by
            exact_mod_cast le_trans (Nat.mul_le_mul_left 2 hd_le) hcoset
          linarith
      · simp only [hsp, ite_false]
        split_ifs
        · have : 0 ≤ (pivotalSurvivorCount (InColumnSpan g target) S : ℝ) := Nat.cast_nonneg _
          linarith
        · simp
    linarith [mul_le_mul_of_nonneg_left hB_mono hK.le]
  -- Evaluate G(θ₀) ≤ G(θ₁) ≤ θ₁^(-K)
  have hG_le : G θ₀ ≤ G θ₁ := hG_mono ⟨le_rfl, hθ01⟩ ⟨hθ01, le_rfl⟩ hθ01
  have hF1_le : F θ₁ ≤ 1 := by
    have hP1 : P θ₁ ≤ 1 := by
      have hone : retainExpectation (Finset.univ : Finset (Fin m)) θ₁ (fun _ => 1) = 1 := by
        simpa using retainExpectation_disjoint_miss (Finset.univ : Finset (Fin m)) θ₁ ∅ (by simp) (by simp)
      rw [← hone]; dsimp [P]; unfold retainExpectation
      refine Finset.sum_le_sum fun S _ => ?_
      have hw : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)), if j ∈ S then θ₁ else 1 - θ₁ :=
        Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
      exact mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num) hw
    have hB1 : 0 ≤ B θ₁ := by
      dsimp [B]; unfold retainExpectation
      refine Finset.sum_nonneg fun S _ =>
        mul_nonneg (Finset.prod_nonneg fun j _ => by split_ifs <;> linarith) (by dsimp only; split_ifs <;> norm_num)
    dsimp [F]; linarith
  have hG1_le : G θ₁ ≤ θ₁ ^ (-K) := by
    dsimp [G]
    calc θ₁ ^ (-K) * F θ₁ ≤ θ₁ ^ (-K) * 1 := mul_le_mul_of_nonneg_left hF1_le (Real.rpow_nonneg hθ₁_pos.le _)
      _ = θ₁ ^ (-K) := mul_one _
  have hcomb : θ₀ ^ (-K) * F θ₀ ≤ θ₁ ^ (-K) := le_trans hG_le hG1_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_pos_of_pos hθ₀ K).le
  rw [← mul_assoc, ← Real.rpow_add hθ₀, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have hrhs : θ₀ ^ K * θ₁ ^ (-K) = (θ₀ / θ₁) ^ K := by
    rw [Real.div_rpow hθ₀.le hθ₁_pos.le, Real.rpow_neg hθ₁_pos.le, div_eq_mul_inv]
  rw [hrhs] at hmul
  dsimp [F] at hmul
  linarith

/-- **Proposition 1, eq. (4) (Exponential single-view erasure bound):**
If `η ∈ (0, 1)` and `θ₀ * m ≤ 2 * (1 - η) * d` with `d ≥ 1` and `θ₀ ∈ (0, 1]`, then
`P(θ₀) ≤ exp(-η² θ₀ d / 4) + exp(-η² d / 4) + θ₀^(η d)`. -/
theorem pivotal_russo_exp_bound {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {d : ℕ} (hd : 1 ≤ d)
    (hmin : ∀ R : Finset (Fin m), IsRecovery g target R → d ≤ R.card)
    {θ₀ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hm_le : θ₀ * (m : ℝ) ≤ 2 * (1 - η) * (d : ℝ)) :
    retainExpectation (Finset.univ : Finset (Fin m)) θ₀
        (fun S => if InColumnSpan g target S then 1 else 0) ≤
      Real.exp (-η ^ 2 * θ₀ * (d : ℝ) / 4) +
      Real.exp (-η ^ 2 * (d : ℝ) / 4) +
      θ₀ ^ (η * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · -- m = 0: every subset is ∅, which cannot be a recovery since d ≥ 1
    have hnot : ¬ InColumnSpan g target (∅ : Finset (Fin 0)) := by
      intro hsp
      obtain ⟨R, _, hRrec⟩ := (inColumnSpan_iff_exists_recovery g target ∅).1 hsp
      have := hmin R hRrec
      have h0 : R.card = 0 := by simp [Finset.eq_empty_of_isEmpty R]
      omega
    have hP0 : retainExpectation (Finset.univ : Finset (Fin 0)) θ₀
        (fun S => if InColumnSpan g target S then 1 else 0) = 0 := by
      unfold retainExpectation
      have hu : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by
        ext S; simp [Finset.eq_empty_of_isEmpty S]
      simp [hu, hnot]
    rw [hP0]
    positivity
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  by_cases hcase : θ₀ ≤ 1 - η / 2
  · -- Case 1: θ₀ ≤ 1 - η/2. Set θ₁ = θ₀ / (1 - η/2) ≤ 1 and K = η d / 2.
    set θ₁ := θ₀ / (1 - η / 2)
    set K := η * (d : ℝ) / 2
    have h1mh : 0 < 1 - η / 2 := by linarith
    have hθ01 : θ₀ ≤ θ₁ := by dsimp [θ₁]; rw [le_div_iff₀ h1mh]; nlinarith
    have hθ1_le : θ₁ ≤ 1 := by dsimp [θ₁]; rw [div_le_one h1mh]; exact hcase
    have hK_pos : 0 < K := by positivity
    have hgron := pivotal_russo_gronwall g target hd hmin hθ₀ hθ01 hθ1_le hK_pos
    -- Show m * θ₁ + K ≤ 2d - K
    have hmθ1 : θ₁ * (m : ℝ) + K ≤ 2 * (d : ℝ) - K := by
      have h1 : θ₁ * (m : ℝ) ≤ 2 * (1 - η) * (d : ℝ) / (1 - η / 2) := by
        dsimp [θ₁]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hm_le h1mh.le
      have h2 : 2 * (1 - η) * (d : ℝ) / (1 - η / 2) ≤ 2 * (1 - η / 2) * (d : ℝ) := by
        rw [div_le_iff₀ h1mh]
        have : (1 - η) ≤ (1 - η / 2) ^ 2 := by nlinarith
        nlinarith
      dsimp [K]; linarith
    have hB_le : retainExpectation (Finset.univ : Finset (Fin m)) θ₁
          (fun S => if 2 * (d : ℝ) - K < (S.card : ℝ) then 1 else 0) ≤
        Real.exp (-η ^ 2 * θ₀ * (d : ℝ) / 4) := by
      have hdom : retainExpectation (Finset.univ : Finset (Fin m)) θ₁
            (fun S => if 2 * (d : ℝ) - K < (S.card : ℝ) then 1 else 0) ≤
          retainExpectation (Finset.univ : Finset (Fin m)) θ₁
            (fun S => if θ₁ * ((Finset.univ : Finset (Fin m)).card : ℝ) + K ≤ (S.card : ℝ) then 1 else 0) := by
        unfold retainExpectation
        refine Finset.sum_le_sum fun S _ => ?_
        have hw : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)), if j ∈ S then θ₁ else 1 - θ₁ :=
          Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
        refine mul_le_mul_of_nonneg_left ?_ hw
        simp only [Finset.card_univ, Fintype.card_fin]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (by linarith)
        · norm_num
        · exact le_rfl
      have hhoeff := hoeffding_binom_upper (Finset.univ : Finset (Fin m)) (by simpa using Nat.succ_le_of_lt hm_pos)
        (le_trans hθ₀.le hθ01) hθ1_le hK_pos.le
      simp only [Finset.card_univ, Fintype.card_fin] at hdom hhoeff
      refine le_trans (le_trans hdom hhoeff) (Real.exp_le_exp.mpr ?_)
      -- -2 K^2 / m ≤ -η^2 θ₀ d / 4 since m ≤ 2d / θ₀
      have hm_ub : (m : ℝ) ≤ 2 * (d : ℝ) / θ₀ := by
        rw [le_div_iff₀ hθ₀]; nlinarith
      have h1 : η ^ 2 * θ₀ * (d : ℝ) / 4 ≤ 2 * K ^ 2 / (m : ℝ) := by
        rw [le_div_iff₀ hm_rpos]
        dsimp [K]
        have h2 : θ₀ * (m : ℝ) ≤ 2 * (d : ℝ) := by nlinarith
        nlinarith
      linarith [show -2 * K ^ 2 / (m : ℝ) = -(2 * K ^ 2 / (m : ℝ)) by ring,
        show -η ^ 2 * θ₀ * (d : ℝ) / 4 = -(η ^ 2 * θ₀ * (d : ℝ) / 4) by ring]
    have hpow_le : (θ₀ / θ₁) ^ K ≤ Real.exp (-η ^ 2 * (d : ℝ) / 4) := by
      have hratio : θ₀ / θ₁ = 1 - η / 2 := by
        dsimp [θ₁]; field_simp [hθ₀.ne', h1mh.ne']
      rw [hratio]
      have h1 : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
        have := Real.add_one_le_exp (-(η / 2)); linarith
      calc (1 - η / 2) ^ K ≤ (Real.exp (-(η / 2))) ^ K := Real.rpow_le_rpow h1mh.le h1 hK_pos.le
        _ = Real.exp (-(η / 2) * K) := (Real.exp_mul _ _).symm
        _ = Real.exp (-η ^ 2 * (d : ℝ) / 4) := by congr 1; dsimp [K]; ring
    have hpos3 : 0 ≤ θ₀ ^ (η * (d : ℝ)) := Real.rpow_nonneg hθ₀.le _
    linarith
  · -- Case 2: θ₀ > 1 - η/2. Then m < 2(1-η)d/(1-η/2) ≤ 2d - η d.
    -- Apply Grönwall with θ₁ = 1 and K' = 2d - m ≥ η d, so B(1) = 0 and P(θ₀) ≤ θ₀^(K') ≤ θ₀^(η d).
    push Not at hcase
    have h1mh : 0 < 1 - η / 2 := by linarith
    have hm_lt : (m : ℝ) < 2 * (d : ℝ) - η * (d : ℝ) := by
      have h1 : (m : ℝ) < 2 * (1 - η) * (d : ℝ) / (1 - η / 2) := by
        have hlt1 : (1 - η / 2) * (m : ℝ) < θ₀ * (m : ℝ) :=
          mul_lt_mul_of_pos_right hcase hm_rpos
        rw [lt_div_iff₀ h1mh]; linarith
      have h2 : 2 * (1 - η) * (d : ℝ) / (1 - η / 2) ≤ 2 * (d : ℝ) - η * (d : ℝ) := by
        rw [div_le_iff₀ h1mh]
        nlinarith [sq_nonneg η, hd_pos]
      linarith
    set K' := 2 * (d : ℝ) - (m : ℝ)
    have hK'_ge : η * (d : ℝ) ≤ K' := by dsimp [K']; linarith
    have hK'_pos : 0 < K' := lt_of_lt_of_le (by positivity) hK'_ge
    have hgron := pivotal_russo_gronwall g target hd hmin hθ₀ hθ₀1 le_rfl hK'_pos
    -- B(1) = 0 since 2d - K' = m and |S| ≤ m for all S ⊆ Fin m
    have hB1 : retainExpectation (Finset.univ : Finset (Fin m)) 1
        (fun S => if 2 * (d : ℝ) - K' < (S.card : ℝ) then 1 else 0) = 0 := by
      unfold retainExpectation
      refine Finset.sum_eq_zero fun S _ => ?_
      have hle : (S.card : ℝ) ≤ 2 * (d : ℝ) - K' := by
        dsimp [K']
        have : S.card ≤ m := by simpa using Finset.card_le_univ S
        have : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      simp [not_lt.mpr hle]
    dsimp only at hgron
    rw [hB1, zero_add, div_one] at hgron
    have hpow_le : θ₀ ^ K' ≤ θ₀ ^ (η * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hθ₀ hθ₀1 hK'_ge
    have hp1 : 0 ≤ Real.exp (-η ^ 2 * θ₀ * (d : ℝ) / 4) := (Real.exp_pos _).le
    have hp2 : 0 ≤ Real.exp (-η ^ 2 * (d : ℝ) / 4) := (Real.exp_pos _).le
    linarith

/-- **Proposition 1 (Asymptotic corollary):**
For any fixed `θ₀ ∈ (0, 1)`, `ε > 0`, and `η ∈ (0, 1)`, there exists `D₀` such that any binary
linear view of size `m` with minimum recovery length `d ≥ D₀` and `BEC(1 - θ₀)` spanning
probability `≥ ε` satisfies `θ₀ * m ≥ 2 * (1 - η) * d`. -/
theorem pivotal_russo_asymptotic {θ₀ ε η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ < 1)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ D₀ : ℕ, ∀ {m k d : ℕ} (g : Fin m → (Fin k → ZMod 2)) (target : Fin k → ZMod 2),
      D₀ ≤ d →
      (∀ R : Finset (Fin m), IsRecovery g target R → d ≤ R.card) →
      ε ≤ retainExpectation (Finset.univ : Finset (Fin m)) θ₀
        (fun S => if InColumnSpan g target S then 1 else 0) →
      2 * (1 - η) * (d : ℝ) ≤ θ₀ * (m : ℝ) := by
  -- Pick D₀ large enough that each of the 3 exponential terms is < ε / 3
  set c₁ := η ^ 2 * θ₀ / 4
  set c₂ := η ^ 2 / 4
  set c₃ := η * (-Real.log θ₀)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := mul_pos hη0 (neg_pos.mpr (Real.log_neg hθ₀ hθ₀1))
  set c := min c₁ (min c₂ c₃)
  have hc_pos : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  -- Choose D₀ so that 3 * exp(-c * D₀) < ε, i.e., c * D₀ > log(3 / ε)
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max 1 (Real.log (3 / ε) / c))
  refine ⟨D₀, fun {m k d} g target hd_ge hmin hP_ge => ?_⟩
  by_contra hlt
  push Not at hlt
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) < (D₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hD₀
    have : (1 : ℝ) < (d : ℝ) := lt_of_lt_of_le this (by exact_mod_cast hd_ge)
    exact_mod_cast this.le
  have hexp := pivotal_russo_exp_bound g target hd1 hmin hθ₀ hθ₀1.le hη0 hη1 hlt.le
  have hcd : Real.log (3 / ε) < c * (d : ℝ) := by
    have h1 : Real.log (3 / ε) / c < (d : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hD₀) (by exact_mod_cast hd_ge)
    rw [mul_comm]
    exact (div_lt_iff₀ hc_pos).mp h1
  have hbound : Real.exp (-c * (d : ℝ)) < ε / 3 := by
    have h1 : Real.exp (-c * (d : ℝ)) < Real.exp (-Real.log (3 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    exact h1
  have ht1 : Real.exp (-η ^ 2 * θ₀ * (d : ℝ) / 4) ≤ Real.exp (-c * (d : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : c ≤ c₁ := min_le_left _ _
    dsimp [c₁] at this
    have : c * (d : ℝ) ≤ η ^ 2 * θ₀ / 4 * (d : ℝ) := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
    linarith
  have ht2 : Real.exp (-η ^ 2 * (d : ℝ) / 4) ≤ Real.exp (-c * (d : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : c ≤ c₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [c₂] at this
    have : c * (d : ℝ) ≤ η ^ 2 / 4 * (d : ℝ) := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
    linarith
  have ht3 : θ₀ ^ (η * (d : ℝ)) ≤ Real.exp (-c * (d : ℝ)) := by
    rw [Real.rpow_def_of_pos hθ₀]
    apply Real.exp_le_exp.mpr
    have : c ≤ c₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [c₃] at this
    have : c * (d : ℝ) ≤ η * (-Real.log θ₀) * (d : ℝ) := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
    linarith
  linarith

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
