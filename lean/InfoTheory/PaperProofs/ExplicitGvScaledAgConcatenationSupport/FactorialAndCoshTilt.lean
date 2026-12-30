import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision

/-!
# Lemma 4 (Elementary Factorial Bound) and Lemma 3 (Even-Moment cosh-Tilting Reduction)

Formalizes:
- Lemma 4 (`lem:factorial`): `t! ≤ e √t (t/e)^t` for every integer `t ≥ 1`.
- Lemma 3 (`lem:cosh-tilt`): for any `t_max`-wise independent uniform distribution over `F^n`
  (with `t_max ≥ 2` even), both lower-tail and upper-tail probabilities of `W_f(α)` are bounded
  by `e^3 √t_max z^{-δN} Z(s)^w`.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

/-! ### Lemma 4: Elementary Factorial Bound -/

/-- For `u ∈ [0, 1)`, `2u ≤ ln((1 + u) / (1 - u))`. -/
lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have h1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      h1.div h2 h1m.ne'
    have hlog : HasDerivAt (fun t => Real.log ((1 + t) / (1 - t)))
        (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
      hdiv.log (div_pos h1p h1m).ne'
    have hlin : HasDerivAt (fun t => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hsub := hlog.sub hlin
    convert hsub using 1
    have hne1 : 1 - x ≠ 0 := h1m.ne'
    have hne2 : 1 + x ≠ 0 := h1p.ne'
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hne1, hne2, hne3]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx1 : x < 1 := lt_of_le_of_lt hx'.2 hu1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1]
      positivity
  have h0u : f 0 ≤ f u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, add_zero, sub_zero, div_one, Real.log_one, mul_zero] at h0u
  linarith

/-- Log form of Lemma 4: `ln(t!) ≤ (t + 1/2) ln t - t + 1` for `t ≥ 1`. -/
lemma log_factorial_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t.factorial : ℝ) ≤ ((t : ℝ) + 1 / 2) * Real.log (t : ℝ) - (t : ℝ) + 1 := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      set n : ℕ := m + 1
      have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ih' := ih hn
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [hfac, Real.log_mul hn1_pos.ne' hfac_pos.ne']
      -- Need `1 ≤ (n + 1/2) * log((n + 1) / n)`
      set u : ℝ := 1 / (2 * (n : ℝ) + 1)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hlog_step := two_mul_le_log_one_add_div_one_sub hu0 hu1
      have hratio : (1 + u) / (1 - u) = ((n : ℝ) + 1) / (n : ℝ) := by
        have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
        simp only [u]
        field_simp [h2n1, hn_pos.ne']
        ring
      rw [hratio, Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog_step
      have hmul : 1 ≤ ((n : ℝ) + 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
        have hcoef : ((n : ℝ) + 1 / 2) * (2 * u) = 1 := by
          have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
          simp only [u]; field_simp [h2n1]
        calc (1 : ℝ) = ((n : ℝ) + 1 / 2) * (2 * u) := hcoef.symm
          _ ≤ ((n : ℝ) + 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_step (by linarith)
      push_cast
      linarith

/-- **Lemma 4 (Elementary Factorial Bound — `lem:factorial`).**
    For every integer `t ≥ 1`, `t! ≤ e √t (t/e)^t`. -/
theorem lemma4_factorial {t : ℕ} (ht : 1 ≤ t) :
    (t.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by positivity
  have hrhs_pos : 0 < Real.exp 1 * Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t := by positivity
  rw [← Real.log_le_log_iff hfac_pos hrhs_pos]
  have hlog_rhs : Real.log (Real.exp 1 * Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t) =
      ((t : ℝ) + 1 / 2) * Real.log (t : ℝ) - (t : ℝ) + 1 := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt ht_pos.le, Real.log_pow,
      Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog_rhs]
  exact log_factorial_le t ht

/-! ### Even-power cosh inequality -/

/-- For all `k : ℕ` and `x : ℝ`, `x^(2k) / (2k)! ≤ cosh x`. -/
lemma even_pow_div_factorial_le_cosh (k : ℕ) (x : ℝ) :
    x ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.cosh x := by
  -- Reduce to `x ≥ 0` by evenness
  suffices hnn : ∀ y : ℝ, 0 ≤ y → y ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.cosh y by
    have h1 := hnn |x| (abs_nonneg x)
    rwa [Real.cosh_abs, pow_mul, sq_abs, ← pow_mul] at h1
  induction k with
  | zero =>
    intro y _
    simpa using Real.one_le_cosh y
  | succ k ih =>
    intro y hy
    -- Step 1: `y^(2k+1) / (2k+1)! ≤ sinh y` for `y ≥ 0`
    have hsinh : ∀ z : ℝ, 0 ≤ z → z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.sinh z := by
      intro z hz
      let g : ℝ → ℝ := fun t => Real.sinh t - t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
      have hdg : ∀ t, HasDerivAt g (Real.cosh t - t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
        intro t
        have h1 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
        have h2 : HasDerivAt (fun s : ℝ => s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
            (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) t :=
          (hasDerivAt_pow (2 * k + 1) t).div_const _
        have hcoef : ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k) / ((2 * k + 1).factorial : ℝ) =
            t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        rw [hcoef] at h2
        exact h1.sub h2
      have hmono : MonotoneOn g (Set.Icc 0 z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
        · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hdg t).deriv]
          linarith [ih t (interior_subset ht).1]
      have h0z := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
      simp only [g, Real.sinh_zero, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero] at h0z
      linarith
    -- Step 2: `y^(2k+2) / (2k+2)! ≤ cosh y` for `y ≥ 0`
    let f : ℝ → ℝ := fun t => Real.cosh t - t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)
    have hdf : ∀ t, HasDerivAt f (Real.sinh t - t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) t := by
      intro t
      have h1 : HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh t
      have h2 : HasDerivAt (fun s : ℝ => s ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
          (((2 * k + 2 : ℕ) : ℝ) * t ^ (2 * k + 1) / ((2 * k + 2).factorial : ℝ)) t :=
        (hasDerivAt_pow (2 * k + 2) t).div_const _
      have hcoef : ((2 * k + 2 : ℕ) : ℝ) * t ^ (2 * k + 1) / ((2 * k + 2).factorial : ℝ) =
          t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        have hne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
        ring
      rw [hcoef] at h2
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      · exact fun t _ => (hdf t).continuousAt.continuousWithinAt
      · exact fun t _ => (hdf t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hdf t).deriv]
        linarith [hsinh t (interior_subset ht).1]
    have h0y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    have hf0 : f 0 = 1 := by
      simp [f, Real.cosh_zero, zero_pow (Nat.succ_ne_zero _)]
    have h2eq : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2eq]
    simp only [f] at h0y
    linarith [hf0]

/-! ### Lemma 3: Even-Moment cosh-Tilting Reduction -/

/-- A `t`-wise independent uniform probability distribution on `F^n`. -/
structure TWiseIndepUnif (F : Type*) [Fintype F] [DecidableEq F] (n t_max : ℕ) where
  pmf : (Fin n → F) → ℝ
  nonneg : ∀ α, 0 ≤ pmf α
  sum_eq_one : ∑ α : Fin n → F, pmf α = 1
  t_wise : ∀ (S : Finset (Fin n)), S.card ≤ t_max → ∀ (y : S → F),
    ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => ∀ i : S, α i.1 = y i), pmf α =
      ((Fintype.card F : ℝ) ^ S.card)⁻¹

/-- Under a `t_max`-wise independent uniform distribution, any function depending only on a
    subset `S` of size `≤ t_max` has the same expectation as under the full uniform distribution. -/
lemma tWise_expect_eq_unif {F : Type*} [Fintype F] [DecidableEq F] {n t_max : ℕ}
    (μ : TWiseIndepUnif F n t_max) (S : Finset (Fin n)) (hS : S.card ≤ t_max)
    (g : (S → F) → ℝ) :
    ∑ α : Fin n → F, μ.pmf α * g (fun i => α i.1) =
      ((Fintype.card F : ℝ) ^ S.card)⁻¹ * ∑ y : S → F, g y := by
  classical
  -- Group `α` by its restriction `res α : S → F`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun (α : Fin n → F) (i : S) => α i.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (fun i : S => α i.1) = y),
        μ.pmf α * g (fun i => α i.1) =
      (∑ α ∈ Finset.univ.filter (fun α : Fin n → F => ∀ i : S, α i.1 = y i), μ.pmf α) * g y := by
    rw [Finset.sum_mul]
    have hfilt : Finset.univ.filter (fun α : Fin n → F => (fun i : S => α i.1) = y) =
        Finset.univ.filter (fun α : Fin n → F => ∀ i : S, α i.1 = y i) := by
      ext α; simp [funext_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hEq : (fun i : S => α i.1) = y := funext (Finset.mem_filter.mp hα).2
    rw [hEq]
  rw [h1, μ.t_wise S hS y]

/-- Expectation of a product of `t ≤ t_max` single-coordinate functions under `μ` equals
    the product of expectations under i.i.d. uniform inputs. -/
lemma tWise_expect_sum_pow {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F] {n t_max : ℕ}
    (μ : TWiseIndepUnif F n t_max) (S_f : Finset (Fin n))
    (V : Fin n → F → ℝ) {t : ℕ} (ht : t ≤ t_max) :
    ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ S_f, V i (α i)) ^ t =
      ((Fintype.card F : ℝ) ^ S_f.card)⁻¹ *
        ∑ a : S_f → F, (∑ i : S_f, V i.1 (a i)) ^ t := by
  classical
  -- Expand `(∑ i ∈ S_f, V i (α i))^t = ∑ tuple : Fin t → S_f, ∏ j : Fin t, V (tuple j).1 (α (tuple j).1)`
  have hexp : ∀ α : Fin n → F, (∑ i ∈ S_f, V i (α i)) ^ t =
      ∑ tuple : Fin t → S_f, ∏ j : Fin t, V (tuple j).1 (α (tuple j).1) := by
    intro α
    rw [← Finset.sum_coe_sort S_f, Fintype.sum_pow]
  have hexp2 : ∀ a : S_f → F, (∑ i : S_f, V i.1 (a i)) ^ t =
      ∑ tuple : Fin t → S_f, ∏ j : Fin t, V (tuple j).1 (a (tuple j)) := by
    intro a; exact Fintype.sum_pow _ t
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hexp2]
  conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun tuple _ => ?_
  -- Let `T ⊆ S_f` be the image of `tuple`; `T.card ≤ t ≤ t_max`.
  set T : Finset (Fin n) := Finset.univ.image (fun j : Fin t => (tuple j).1)
  have hTcard : T.card ≤ t_max := le_trans (Finset.card_image_le.trans (by simp)) ht
  have hTsub : T ⊆ S_f := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (tuple j).2
  let g : (T → F) → ℝ := fun y =>
    ∏ j : Fin t, V (tuple j).1 (y ⟨(tuple j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hL : ∑ α : Fin n → F, μ.pmf α * ∏ j : Fin t, V (tuple j).1 (α (tuple j).1) =
      ((Fintype.card F : ℝ) ^ T.card)⁻¹ * ∑ y : T → F, g y := by
    simpa [g] using tWise_expect_eq_unif μ T hTcard g
  rw [hL]
  -- Now evaluate the RHS over `a : S_f → F` by grouping by restriction to `T`
  -- Define `res : (S_f → F) → (T → F)`
  let res : (S_f → F) → (T → F) := fun a x => a ⟨x.1, hTsub x.2⟩
  have hR_group : ∑ a : S_f → F, ∏ j : Fin t, V (tuple j).1 (a (tuple j)) =
      ∑ y : T → F, ∑ a ∈ Finset.univ.filter (fun a : S_f → F => res a = y), g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a ha => ?_
    have hEq : res a = y := (Finset.mem_filter.mp ha).2
    simp only [g]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := congrFun hEq ⟨(tuple j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    simp only [res] at this
    rw [this]
  rw [hR_group]
  -- Every fiber `{a : S_f → F | res a = y}` has cardinality `Q^(S_f.card - T.card)`
  have hfiber_card : ∀ y : T → F,
      (Finset.univ.filter (fun a : S_f → F => res a = y)).card =
        (Fintype.card F) ^ (S_f.card - T.card) := by
    intro y
    -- Bijection with `(S_f \ T) → F`
    have hbij : (Finset.univ.filter (fun a : S_f → F => res a = y)).card =
        Fintype.card ((S_f \ T : Finset (Fin n)) → F) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun a _ x => a ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ h
        have h1 : res a₁ = y := (Finset.mem_filter.mp ha₁).2
        have h2 : res a₂ = y := (Finset.mem_filter.mp ha₂).2
        ext i
        by_cases hi : i.1 ∈ T
        · have e1 := congrFun h1 ⟨i.1, hi⟩
          have e2 := congrFun h2 ⟨i.1, hi⟩
          simp only [res] at e1 e2
          exact e1.trans e2.symm
        · exact congrFun h ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      · intro b _
        refine ⟨fun i => if hi : i.1 ∈ T then y ⟨i.1, hi⟩ else b ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩,
          ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext x
          simp [res, x.2]
        · ext x
          have hnot : x.1 ∉ T := (Finset.mem_sdiff.mp x.2).2
          simp [hnot]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hTsub]
  simp_rw [Finset.sum_const, hfiber_card, nsmul_eq_mul, ← Finset.mul_sum]
  have hQne : (Fintype.card F : ℝ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  have hcard_le : T.card ≤ S_f.card := Finset.card_le_card hTsub
  have hpow : (Fintype.card F : ℝ) ^ (S_f.card - T.card) * (Fintype.card F : ℝ) ^ T.card =
      (Fintype.card F : ℝ) ^ S_f.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard_le]
  push_cast
  field_simp [hQne]
  rw [← hpow]; ring

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (Even-Moment `cosh`-Tilting Reduction — `lem:cosh-tilt`).**
    Given an `𝔽₂`-linear isomorphism `iso : F ≃+ (Fin k → ZMod 2)`, a binary linear inner map
    `G : Matrix (Fin k) (Fin m) (ZMod 2)`, `s ∈ (0, 1)`, a nonzero outer codeword `f ∈ F^n`
    of Hamming weight `w`, and a `t_max`-wise independent uniform distribution `μ` on `F^n`
    (with `t_max ≥ 2` even):
    1. If `2 ≤ θ T_w ≤ t_max`, then `Pr_μ[W_f(α) ≤ δN] ≤ e^3 √t_max z^{-δN} Z(s)^w`.
    2. If `2 ≤ θ T̄_w ≤ t_max`, then `Pr_μ[W_f(α) ≥ (1 - δ)N] ≤ e^3 √t_max z^{-δN} Z(s)^w`. -/
theorem lemma3_cosh_tilt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n t_max : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (htmax_even : Even t_max) (htmax_ge : 2 ≤ t_max)
    (μ : TWiseIndepUnif F n t_max)
    (f : Fin n → F) (hf : f ≠ 0) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let w : ℕ := hammingWt f
    let N : ℝ := (n : ℝ) * (m : ℝ)
    let z : ℝ := zParam s
    let θ : ℝ := thetaParam s
    let Z : ℝ := ZVal G s
    let Tw : ℝ := (w : ℝ) * (m : ℝ) / 2 - δ * N
    let TwBar : ℝ := (1 - δ) * N - (w : ℝ) * (m : ℝ) / 2
    (2 ≤ θ * Tw → θ * Tw ≤ (t_max : ℝ) →
      ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N), μ.pmf α ≤
        Real.exp 3 * Real.sqrt (t_max : ℝ) * z ^ (-(δ * N)) * Z ^ w) ∧
    (2 ≤ θ * TwBar → θ * TwBar ≤ (t_max : ℝ) →
      ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)), μ.pmf α ≤
        Real.exp 3 * Real.sqrt (t_max : ℝ) * z ^ (-(δ * N)) * Z ^ w) := by
  intro FinMap w N z θ Z Tw TwBar
  have hQ : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hz0 : 0 < z := div_pos (by linarith) (by linarith)
  have hz1 : z < 1 := by
    change (1 - s) / (1 + s) < 1
    rw [div_lt_one (by linarith)]; linarith
  have hθ_pos : 0 < θ := by
    change 0 < Real.log (1 / z)
    exact Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hz0, hz1⟩)
  have hexp_neg_θ : Real.exp (-θ) = z := by
    change Real.exp (-Real.log (1 / z)) = z
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hexp_θ : Real.exp θ = z⁻¹ := by
    change Real.exp (Real.log (1 / z)) = z⁻¹
    rw [Real.exp_log (by positivity), one_div]
  have hZbar_le_Z : ZBarVal G s ≤ Z := (lemma1_walsh_ineqs G hs0).2.2
  have hZ_nn : 0 ≤ Z := by
    simp only [Z, ZVal]; apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _
  have hZbar_nn : 0 ≤ ZBarVal G s := by
    rw [ZBarVal]; apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _
  set Sf : Finset (Fin n) := Finset.univ.filter (fun i => f i ≠ 0)
  have hSf_card : Sf.card = w := rfl
  have hFinMap0 : FinMap 0 = 0 := by
    simp [FinMap, innerEncode, map_zero]
  have hW_eq : ∀ α : Fin n → F,
      (concatWt FinMap α f : ℝ) = ∑ i ∈ Sf, (hammingWt (FinMap (α i * f i)) : ℝ) := by
    intro α
    rw [concatWt, Nat.cast_sum]
    symm
    apply Finset.sum_subset (Finset.subset_univ Sf)
    intro i _ hi
    have hfi : f i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hfi, hFinMap0, hammingWt_zero]
  -- Helper: given any `sgn ∈ {1, -1}` and threshold `T` with `2 ≤ θ * T ≤ t_max`,
  -- `Pr_μ[sgn * X_S ≥ T] ≤ (e^3 √t_max / 2) * e^{-θ T} * (E[e^{θ sgn X_S^*}] + E[e^{-θ sgn X_S^*}])`
  have hstirling : ∀ (T : ℝ), 2 ≤ θ * T → θ * T ≤ (t_max : ℝ) →
      ∃ (tw : ℕ), Even tw ∧ 2 ≤ tw ∧ tw ≤ t_max ∧
        (tw.factorial : ℝ) / (θ * T) ^ tw ≤ Real.exp 3 * Real.sqrt (t_max : ℝ) * Real.exp (-(θ * T)) := by
    intro T hT2 hTmax
    set k0 : ℕ := Nat.floor (θ * T / 2)
    set tw : ℕ := 2 * k0
    have hk0_ge : 1 ≤ k0 := Nat.le_floor (by linarith)
    have htw_ge : 2 ≤ tw := by omega
    have htw_le_θT : (tw : ℝ) ≤ θ * T := by
      have := Nat.floor_le (show 0 ≤ θ * T / 2 by linarith)
      push_cast [tw]
      linarith
    have hθT_lt : θ * T < (tw : ℝ) + 2 := by
      have := Nat.lt_floor_add_one (θ * T / 2)
      push_cast [tw]
      linarith
    have htw_le_tmax : tw ≤ t_max := by
      have h1 : (tw : ℝ) ≤ (t_max : ℝ) := le_trans htw_le_θT hTmax
      exact_mod_cast h1
    refine ⟨tw, ⟨k0, by omega⟩, htw_ge, htw_le_tmax, ?_⟩
    have hfac := lemma4_factorial (show 1 ≤ tw by omega)
    have hθT_pos : 0 < θ * T := by linarith
    have htw_div : (tw : ℝ) / (Real.exp 1 * (θ * T)) ≤ (Real.exp 1)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : (Real.exp 1)⁻¹ * (Real.exp 1 * (θ * T)) = θ * T := by
        field_simp [(Real.exp_pos 1).ne']
      linarith
    have hpow_le : ((tw : ℝ) / (Real.exp 1 * (θ * T))) ^ tw ≤ Real.exp (-(tw : ℝ)) := by
      calc ((tw : ℝ) / (Real.exp 1 * (θ * T))) ^ tw
          ≤ ((Real.exp 1)⁻¹) ^ tw := pow_le_pow_left₀ (by positivity) htw_div tw
        _ = Real.exp (-(tw : ℝ)) := by
            rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    have hexp_shift : Real.exp 1 * Real.exp (-(tw : ℝ)) ≤ Real.exp 3 * Real.exp (-(θ * T)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt_le : Real.sqrt (tw : ℝ) ≤ Real.sqrt (t_max : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast htw_le_tmax)
    calc (tw.factorial : ℝ) / (θ * T) ^ tw
        ≤ (Real.exp 1 * Real.sqrt (tw : ℝ) * ((tw : ℝ) / Real.exp 1) ^ tw) / (θ * T) ^ tw :=
          div_le_div_of_nonneg_right hfac (by positivity)
      _ = Real.exp 1 * Real.sqrt (tw : ℝ) * ((tw : ℝ) / (Real.exp 1 * (θ * T))) ^ tw := by
          rw [mul_div_assoc, div_pow, div_pow, div_div, ← mul_pow]
      _ ≤ Real.exp 1 * Real.sqrt (t_max : ℝ) * Real.exp (-(tw : ℝ)) := by
          have h1 : Real.exp 1 * Real.sqrt (tw : ℝ) ≤ Real.exp 1 * Real.sqrt (t_max : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos 1).le
          calc Real.exp 1 * Real.sqrt (tw : ℝ) * ((tw : ℝ) / (Real.exp 1 * (θ * T))) ^ tw
              ≤ Real.exp 1 * Real.sqrt (tw : ℝ) * Real.exp (-(tw : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ ≤ Real.exp 1 * Real.sqrt (t_max : ℝ) * Real.exp (-(tw : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.sqrt (t_max : ℝ) * (Real.exp 1 * Real.exp (-(tw : ℝ))) := by ring
      _ ≤ Real.sqrt (t_max : ℝ) * (Real.exp 3 * Real.exp (-(θ * T))) :=
          mul_le_mul_of_nonneg_left hexp_shift (Real.sqrt_nonneg _)
      _ = Real.exp 3 * Real.sqrt (t_max : ℝ) * Real.exp (-(θ * T)) := by ring
  -- Helper: i.i.d. MGF identities
  have hMGF_pos : ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
      ∑ a : Sf → F, Real.exp (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
      Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w := by
    have hterm : ∀ a : Sf → F,
        Real.exp (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
          Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) *
            ∏ i : Sf, z ^ hammingWt (FinMap (a i)) := by
      intro a
      rw [Finset.mul_sum, Real.exp_sum]
      have hfactor : ∀ i : Sf,
          Real.exp (θ * ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
            Real.exp (θ * ((m : ℝ) / 2)) * z ^ hammingWt (FinMap (a i)) := by
        intro i
        rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul,
          mul_comm (-θ), Real.exp_nat_mul, hexp_neg_θ]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hSf_card, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(Fintype.prod_sum (fun (_ : Sf) (x : F) => z ^ hammingWt (FinMap x))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hSf_card]
    have hsum_Z : ∑ x : F, z ^ hammingWt (FinMap x) = (2 : ℝ) ^ k * Z := by
      simp only [Z, ZVal]
      rw [mul_inv_cancel_left₀ (by positivity)]
      exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
    rw [hsum_Z, hQ, mul_pow]
    push_cast
    have hne : ((2 : ℝ) ^ k) ^ w ≠ 0 := by positivity
    field_simp [hne]
  have hMGF_neg : ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
      ∑ a : Sf → F, Real.exp (-(θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) =
      Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w := by
    have hterm : ∀ a : Sf → F,
        Real.exp (-(θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) =
          Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ *
            ∏ i : Sf, z ^ (m - hammingWt (FinMap (a i))) := by
      intro a
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      have hfactor : ∀ i : Sf,
          Real.exp (-(θ * ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) =
            Real.exp (-(θ * ((m : ℝ) / 2))) * (z ^ m)⁻¹ * z ^ (m - hammingWt (FinMap (a i))) := by
        intro i
        have hle : hammingWt (FinMap (a i)) ≤ m := hammingWt_le _
        have hpow : z ^ (m - hammingWt (FinMap (a i))) * z ^ hammingWt (FinMap (a i)) = z ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h1 : Real.exp (-(θ * ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) =
            Real.exp (-(θ * ((m : ℝ) / 2))) * (z⁻¹) ^ hammingWt (FinMap (a i)) := by
          have harg : -(θ * ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
              -(θ * ((m : ℝ) / 2)) + (hammingWt (FinMap (a i)) : ℝ) * θ := by ring
          rw [harg, Real.exp_add, Real.exp_nat_mul, hexp_θ]
        rw [h1, inv_pow]
        have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0.ne'
        have hzw : z ^ hammingWt (FinMap (a i)) ≠ 0 := pow_ne_zero _ hz0.ne'
        field_simp [hzm, hzw]
        rw [← hpow]; ring
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hSf_card, ← Real.exp_nat_mul, inv_pow, ← pow_mul, mul_comm m w]
      congr 3; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(Fintype.prod_sum (fun (_ : Sf) (x : F) => z ^ (m - hammingWt (FinMap x)))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hSf_card]
    have hsum_Zbar : ∑ x : F, z ^ (m - hammingWt (FinMap x)) = (2 : ℝ) ^ k * ZBarVal G s := by
      rw [ZBarVal, mul_inv_cancel_left₀ (by positivity)]
      exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
    rw [hsum_Zbar, hQ, mul_pow]
    push_cast
    have hne : ((2 : ℝ) ^ k) ^ w ≠ 0 := by positivity
    field_simp [hne]
  -- Bijection on `Sf → F`: `a i ↦ a i * f i` (since `f i ≠ 0` for `i ∈ Sf`)
  have hbiject_sum : ∀ (t : ℕ),
      ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i * f i.1)) : ℝ))) ^ t =
        ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ t := by
    intro t
    let e : (Sf → F) ≃ (Sf → F) :=
      Equiv.piCongrRight fun i =>
        Equiv.mulRight₀ (f i.1) (Finset.mem_filter.mp i.2).2
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  -- Helper: `Real.exp (-θ * (-δ * N))` vs `z ^ (-(δ * N))`
  have hz_rpow : ∀ (r : ℝ), z ^ r = Real.exp (-(θ * r)) := by
    intro r
    rw [Real.rpow_def_of_pos hz0]
    have hlogz : Real.log z = -θ := by
      change Real.log z = -Real.log (1 / z)
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlogz]; ring_nf
  -- Now prove both parts using a unified Markov + cosh step!
  constructor
  · -- Part (1): Lower tail `W_f(α) ≤ δ * N`
    intro hT2 hTmax
    obtain ⟨tw, ⟨k0, htw_eq⟩, htw_ge, htw_le, hstir⟩ := hstirling Tw hT2 hTmax
    have hTw_pos : 0 < Tw := by nlinarith
    have hTw_pow_pos : 0 < Tw ^ tw := pow_pos hTw_pos tw
    -- Step A: Markov on `X_S(α) ^ tw` where `X_S(α) = ∑ i ∈ Sf, (m/2 - wt(F(α_i f_i)))`
    set V : Fin n → F → ℝ := fun i x => (m : ℝ) / 2 - (hammingWt (FinMap (x * f i)) : ℝ)
    have hXS_eq : ∀ α : Fin n → F, ∑ i ∈ Sf, V i (α i) = (w : ℝ) * (m : ℝ) / 2 - (concatWt FinMap α f : ℝ) := by
      intro α
      rw [hW_eq α]
      simp only [V, Finset.sum_sub_distrib, Finset.sum_const, hSf_card, nsmul_eq_mul]
      ring
    have hmarkov : ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N), μ.pmf α ≤
        (Tw ^ tw)⁻¹ * ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
      rw [inv_mul_eq_div, le_div_iff₀ hTw_pow_pos, Finset.sum_mul]
      calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N),
              μ.pmf α * Tw ^ tw
          ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N),
              μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
            apply Finset.sum_le_sum
            intro α hα
            have hle : (concatWt FinMap α f : ℝ) ≤ δ * N := (Finset.mem_filter.mp hα).2
            have hXS_ge : Tw ≤ ∑ i ∈ Sf, V i (α i) := by rw [hXS_eq]; simp only [Tw]; linarith
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTw_pos.le hXS_ge tw) (μ.nonneg α)
        _ ≤ ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro α _ _
            have hnn : 0 ≤ (∑ i ∈ Sf, V i (α i)) ^ tw := by
              rw [htw_eq, ← two_mul, pow_mul]; positivity
            exact mul_nonneg (μ.nonneg α) hnn
    -- Step B: Replace `μ` by i.i.d. uniform via `t_max`-wise independence and bijection `a_i ↦ a_i f_i`
    have hind : ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw =
        ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
          ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw := by
      rw [tWise_expect_sum_pow μ Sf V htw_le]
      congr 1
      exact hbiject_sum tw
    -- Step C: Bound `u ^ tw ≤ (tw! / θ^tw) * cosh(θ u)`
    have hcosh_step : ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw ≤
        ((tw.factorial : ℝ) / θ ^ tw) *
          ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      set u := ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))
      have hle := even_pow_div_factorial_le_cosh k0 (θ * u)
      have h2k : 2 * k0 = tw := by omega
      rw [h2k, mul_pow, div_le_iff₀ (by positivity)] at hle
      have hθpow : 0 < θ ^ tw := pow_pos hθ_pos tw
      rw [div_mul_eq_mul_div, le_div_iff₀ hθpow]
      linarith
    -- Step D: Combine with `hMGF_pos`, `hMGF_neg`, and `hstir`
    have hcosh_MGF : ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
        ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
        (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
         Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2 := by
      simp_rw [Real.cosh_eq]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← mul_div_assoc, mul_add, hMGF_pos, hMGF_neg]
    -- Check `e^{-θ Tw} * (term1 + term2) / 2 ≤ z^{-δN} Z^w`
    have hexp_t1 : Real.exp (-(θ * Tw)) * (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w) =
        z ^ (-(δ * N)) * Z ^ w := by
      rw [← mul_assoc, ← Real.exp_add, hz_rpow]
      congr 2; simp only [Tw]; ring
    have hexp_t2 : Real.exp (-(θ * Tw)) *
        (Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) =
        z ^ (-(δ * N)) * (ZBarVal G s) ^ w := by
      have hzwm : (z ^ (w * m))⁻¹ = Real.exp (θ * ((w : ℝ) * (m : ℝ))) := by
        rw [← Real.rpow_natCast z (w * m), hz_rpow, ← Real.exp_neg, neg_neg, Nat.cast_mul]
      rw [hzwm, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, hz_rpow]
      congr 2; simp only [Tw]; ring
    have hZbar_pow : (ZBarVal G s) ^ w ≤ Z ^ w := pow_le_pow_left₀ hZbar_nn hZbar_le_Z w
    have havg : Real.exp (-(θ * Tw)) *
        ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
          Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2) ≤
        z ^ (-(δ * N)) * Z ^ w := by
      have hmul_div : Real.exp (-(θ * Tw)) *
          ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
            Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2) =
          (Real.exp (-(θ * Tw)) * (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w) +
           Real.exp (-(θ * Tw)) * (Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w)) / 2 := by
        ring
      rw [hmul_div, hexp_t1, hexp_t2]
      have hz_nn : 0 ≤ z ^ (-(δ * N)) := (Real.rpow_pos_of_pos hz0 _).le
      nlinarith
    calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N), μ.pmf α
        ≤ (Tw ^ tw)⁻¹ * (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
            ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw) := by
          rw [← hind]; exact hmarkov
      _ ≤ (Tw ^ tw)⁻¹ * (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
            (((tw.factorial : ℝ) / θ ^ tw) *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))))) := by
          gcongr
      _ = ((tw.factorial : ℝ) / (θ * Tw) ^ tw) *
            (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) := by
          rw [mul_pow]; ring
      _ ≤ (Real.exp 3 * Real.sqrt (t_max : ℝ) * Real.exp (-(θ * Tw))) *
            (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) := by
          apply mul_le_mul_of_nonneg_right hstir
          apply mul_nonneg (by positivity)
          exact Finset.sum_nonneg fun _ _ => (Real.cosh_pos _).le
      _ = Real.exp 3 * Real.sqrt (t_max : ℝ) *
            (Real.exp (-(θ * Tw)) *
              ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
                Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2)) := by
          rw [hcosh_MGF]; ring
      _ ≤ Real.exp 3 * Real.sqrt (t_max : ℝ) * (z ^ (-(δ * N)) * Z ^ w) := by
          gcongr
      _ = Real.exp 3 * Real.sqrt (t_max : ℝ) * z ^ (-(δ * N)) * Z ^ w := by ring
  · -- Part (2): Upper tail `W_f(α) ≥ (1 - δ) * N`
    intro hT2 hTmax
    obtain ⟨tw, ⟨k0, htw_eq⟩, htw_ge, htw_le, hstir⟩ := hstirling TwBar hT2 hTmax
    have hTw_pos : 0 < TwBar := by nlinarith
    have hTw_pow_pos : 0 < TwBar ^ tw := pow_pos hTw_pos tw
    set V : Fin n → F → ℝ := fun i x => (m : ℝ) / 2 - (hammingWt (FinMap (x * f i)) : ℝ)
    have hXS_eq : ∀ α : Fin n → F, ∑ i ∈ Sf, V i (α i) = (w : ℝ) * (m : ℝ) / 2 - (concatWt FinMap α f : ℝ) := by
      intro α
      rw [hW_eq α]
      simp only [V, Finset.sum_sub_distrib, Finset.sum_const, hSf_card, nsmul_eq_mul]
      ring
    -- Since `tw` is even, `(-X_S)^tw = X_S^tw`!
    have hmarkov : ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)), μ.pmf α ≤
        (TwBar ^ tw)⁻¹ * ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
      rw [inv_mul_eq_div, le_div_iff₀ hTw_pow_pos, Finset.sum_mul]
      calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)),
              μ.pmf α * TwBar ^ tw
          ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)),
              μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
            apply Finset.sum_le_sum
            intro α hα
            have hge : (1 - δ) * N ≤ (concatWt FinMap α f : ℝ) := (Finset.mem_filter.mp hα).2
            have hYS_ge : TwBar ≤ -(∑ i ∈ Sf, V i (α i)) := by rw [hXS_eq]; simp only [TwBar]; linarith
            have heven_pow : (-(∑ i ∈ Sf, V i (α i))) ^ tw = (∑ i ∈ Sf, V i (α i)) ^ tw :=
              Even.neg_pow ⟨k0, htw_eq⟩ _
            rw [← heven_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTw_pos.le hYS_ge tw) (μ.nonneg α)
        _ ≤ ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro α _ _
            have hnn : 0 ≤ (∑ i ∈ Sf, V i (α i)) ^ tw := by
              rw [htw_eq, ← two_mul, pow_mul]; positivity
            exact mul_nonneg (μ.nonneg α) hnn
    have hind : ∑ α : Fin n → F, μ.pmf α * (∑ i ∈ Sf, V i (α i)) ^ tw =
        ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
          ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw := by
      rw [tWise_expect_sum_pow μ Sf V htw_le]
      congr 1
      exact hbiject_sum tw
    have hcosh_step : ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw ≤
        ((tw.factorial : ℝ) / θ ^ tw) *
          ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      set u := ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))
      have hle := even_pow_div_factorial_le_cosh k0 (θ * u)
      have h2k : 2 * k0 = tw := by omega
      rw [h2k, mul_pow, div_le_iff₀ (by positivity)] at hle
      have hθpow : 0 < θ ^ tw := pow_pos hθ_pos tw
      rw [div_mul_eq_mul_div, le_div_iff₀ hθpow]
      linarith
    have hcosh_MGF : ((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
        ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) =
        (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
         Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2 := by
      simp_rw [Real.cosh_eq]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← mul_div_assoc, mul_add, hMGF_pos, hMGF_neg]
    -- Here `w ≤ n`, so `z ^ ((n - w) * m) ≤ 1`!
    have hwn : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWt_le f
    have hznw_le : Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ ((n : ℝ) - (w : ℝ)) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg m)
      nlinarith
    have hexp_t1 : Real.exp (-(θ * TwBar)) * (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w) =
        z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * Z ^ w := by
      rw [← mul_assoc, ← Real.exp_add, hz_rpow, ← Real.exp_add]
      congr 2; simp only [TwBar, N]; ring
    have hexp_t2 : Real.exp (-(θ * TwBar)) *
        (Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) =
        z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * (ZBarVal G s) ^ w := by
      have hzwm : (z ^ (w * m))⁻¹ = Real.exp (θ * ((w : ℝ) * (m : ℝ))) := by
        rw [← Real.rpow_natCast z (w * m), hz_rpow, ← Real.exp_neg, neg_neg, Nat.cast_mul]
      rw [hzwm, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, hz_rpow, ← Real.exp_add]
      congr 2; simp only [TwBar, N]; ring
    have hZbar_pow : (ZBarVal G s) ^ w ≤ Z ^ w := pow_le_pow_left₀ hZbar_nn hZbar_le_Z w
    have havg : Real.exp (-(θ * TwBar)) *
        ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
          Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2) ≤
        z ^ (-(δ * N)) * Z ^ w := by
      have hmul_div : Real.exp (-(θ * TwBar)) *
          ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
            Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2) =
          (Real.exp (-(θ * TwBar)) * (Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w) +
           Real.exp (-(θ * TwBar)) * (Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w)) / 2 := by
        ring
      rw [hmul_div, hexp_t1, hexp_t2]
      have hz_nn : 0 ≤ z ^ (-(δ * N)) := (Real.rpow_pos_of_pos hz0 _).le
      have hexp_nn : 0 ≤ Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) := (Real.exp_pos _).le
      have h1 : z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * Z ^ w ≤
          z ^ (-(δ * N)) * Z ^ w := by
        have := mul_le_mul_of_nonneg_left hznw_le hz_nn
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hZ_nn w)
      have h2 : z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * (ZBarVal G s) ^ w ≤
          z ^ (-(δ * N)) * Z ^ w := by
        calc z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * (ZBarVal G s) ^ w
            ≤ z ^ (-(δ * N)) * Real.exp (-(θ * (((n : ℝ) - (w : ℝ)) * (m : ℝ)))) * Z ^ w :=
              mul_le_mul_of_nonneg_left hZbar_pow (mul_nonneg hz_nn hexp_nn)
          _ ≤ z ^ (-(δ * N)) * Z ^ w := h1
      linarith
    calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)), μ.pmf α
        ≤ (TwBar ^ tw)⁻¹ * (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
            ∑ a : Sf → F, (∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))) ^ tw) := by
          rw [← hind]; exact hmarkov
      _ ≤ (TwBar ^ tw)⁻¹ * (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
            (((tw.factorial : ℝ) / θ ^ tw) *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ))))) := by
          gcongr
      _ = ((tw.factorial : ℝ) / (θ * TwBar) ^ tw) *
            (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) := by
          rw [mul_pow]; ring
      _ ≤ (Real.exp 3 * Real.sqrt (t_max : ℝ) * Real.exp (-(θ * TwBar))) *
            (((Fintype.card F : ℝ) ^ Sf.card)⁻¹ *
              ∑ a : Sf → F, Real.cosh (θ * ∑ i : Sf, ((m : ℝ) / 2 - (hammingWt (FinMap (a i)) : ℝ)))) := by
          apply mul_le_mul_of_nonneg_right hstir
          apply mul_nonneg (by positivity)
          exact Finset.sum_nonneg fun _ _ => (Real.cosh_pos _).le
      _ = Real.exp 3 * Real.sqrt (t_max : ℝ) *
            (Real.exp (-(θ * TwBar)) *
              ((Real.exp (θ * ((w : ℝ) * (m : ℝ) / 2)) * Z ^ w +
                Real.exp (-(θ * ((w : ℝ) * (m : ℝ) / 2))) * (z ^ (w * m))⁻¹ * (ZBarVal G s) ^ w) / 2)) := by
          rw [hcosh_MGF]; ring
      _ ≤ Real.exp 3 * Real.sqrt (t_max : ℝ) * (z ^ (-(δ * N)) * Z ^ w) := by
          gcongr
      _ = Real.exp 3 * Real.sqrt (t_max : ℝ) * z ^ (-(δ * N)) * Z ^ w := by ring

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
