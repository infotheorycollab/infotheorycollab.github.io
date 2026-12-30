import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.EqProj
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Collision

/-!
# Binary-input channels: moments `f_x(s)`, Proposition 1(a), pair and triple bounds

Binary input alphabet `Bool`; `x̄ = !x`.

* `mom W x s = Tr(ρ_x^{1-s} ρ_{x̄}^s)` (with `ρ^0 = Π` support projection), its coordinate form.
* Proposition 1(a): `N_u² ≤ M_u`, `M_u, N_u ≥ z`, `κ_u ≥ 1/2`.
* Pair lower bound (equal-weight words): `z^{d_H} ≤ (n+1)^{d²} A_{ij}`.
* Triple upper bound: `∑_λ λ |Tr(P_{iλ}P_{jλ}P_{kλ})| ≤ M_u^{n_i} N_u^{n_j+n_k}`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-! ## The power `pw` -/

lemma pw_zero_left (s : ℝ) : pw 0 s = 0 := by simp [pw]

lemma pw_nonneg {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : 0 ≤ pw t s := by
  unfold pw; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg ht s

lemma pw_mul_pw {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : pw t a * pw t b = pw t (a + b) := by
  unfold pw; split_ifs with h
  · simp
  · rw [Real.rpow_add (lt_of_le_of_ne ht (Ne.symm h))]

lemma pw_one {t : ℝ} : pw t 1 = t := by
  unfold pw; split_ifs with h
  · exact h.symm
  · exact Real.rpow_one t

lemma pw_half {t : ℝ} (ht : 0 ≤ t) : pw t (1 / 2) = √t := by
  unfold pw; split_ifs with h
  · rw [h, Real.sqrt_zero]
  · rw [Real.sqrt_eq_rpow]

lemma pw_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) : pw (x * y) r = pw x r * pw y r := by
  by_cases h0 : x = 0
  · simp [h0, pw_zero_left]
  by_cases h1 : y = 0
  · simp [h1, pw_zero_left]
  unfold pw
  rw [if_neg (mul_ne_zero h0 h1), if_neg h0, if_neg h1, Real.mul_rpow hx hy]

lemma pw_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    pw (∏ i ∈ s, f i) r = ∏ i ∈ s, pw (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pw]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      pw_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `pw(λ,1-2u) pw(λ,u) pw(λ,u) = λ`. -/
lemma pw_three {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : pw t (1 - 2 * u) * pw t u * pw t u = t := by
  rw [pw_mul_pw ht, pw_mul_pw ht]
  rw [show 1 - 2 * u + u + u = 1 by ring, pw_one]

variable {d : ℕ} (W : CQChannel Bool d)

/-! ## Moments -/

/-- Coordinate moment `∑_{r,s} λ_x(r)^a λ_y(s)^b |⟨e_{xr}|e_{ys}⟩|²`. -/
noncomputable def momC (x y : Bool) (a b : ℝ) : ℝ :=
  ∑ r, ∑ s, pw (eLam W x r) a * pw (eLam W y s) b * ‖ov W x y r s‖ ^ 2

/-- Petz–Chernoff moment `f_x(s) = Tr(ρ_x^{1-s} ρ_{x̄}^s)`. -/
noncomputable def mom (x : Bool) (s : ℝ) : ℝ :=
  (mpow (W.ρ x) (1 - s) * mpow (W.ρ (!x)) s).trace.re

lemma mom_eq (x : Bool) (s : ℝ) : mom W x s = momC W x (!x) (1 - s) s := by
  unfold mom momC; rw [trace_mpow_mpow]

/-- Binary affinity `z = Tr √ρ₀ √ρ₁`. -/
noncomputable def zB : ℝ := affinity W false true

/-- `M_u = max_x f_x(2u)`. -/
noncomputable def Mu (u : ℝ) : ℝ := max (mom W false (2 * u)) (mom W true (2 * u))

/-- `N_u = max_x f_x(u)`. -/
noncomputable def Nu (u : ℝ) : ℝ := max (mom W false u) (mom W true u)

/-- `d₀ = -ln z`. -/
noncomputable def d0B : ℝ := -Real.log (zB W)

/-- `κ_u`. -/
noncomputable def kappaU (u : ℝ) : ℝ :=
  max (1 + Real.log (Mu W u) / d0B W) (2 + (Real.log (Mu W u) / 2 + Real.log (Nu W u)) / d0B W)

lemma momC_nonneg (x y : Bool) (a b : ℝ) : 0 ≤ momC W x y a b :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _) (pw_nonneg (eLam_nonneg W _ _) _))
      (sq_nonneg _)

lemma mom_nonneg (x : Bool) (s : ℝ) : 0 ≤ mom W x s := by
  rw [mom_eq]; exact momC_nonneg W _ _ _ _

lemma norm_ov_swap (x y : Bool) (r s : Fin d) : ‖ov W y x s r‖ = ‖ov W x y r s‖ := by
  rw [ov_swap, Matrix.conjTranspose_apply, norm_star]

lemma momC_swap (x y : Bool) (a b : ℝ) : momC W y x b a = momC W x y a b := by
  unfold momC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [norm_ov_swap]; ring

/-- Rows of the overlap unitary have unit norm. -/
lemma sum_norm_ov_sq (x y : Bool) (r : Fin d) : ∑ s, ‖ov W x y r s‖ ^ 2 = 1 := by
  have h : ov W x y * (ov W x y)ᴴ = 1 := by
    unfold ov
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (eU W x)ᴴ * eU W y * ((eU W y)ᴴ * eU W x)
        = (eU W x)ᴴ * (eU W y * (eU W y)ᴴ) * eU W x := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [eU_mul_star, Matrix.mul_one, eU_star_mul]
  have h2 := congrFun (congrFun h r) r
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : ∑ s, ((‖ov W x y r s‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_apply]
    have hz := Complex.mul_conj (ov W x y r s)
    rw [Complex.normSq_eq_norm_sq] at hz
    rw [← hz]; rfl
  exact_mod_cast h3

lemma momC_self (x : Bool) (a b : ℝ) (hab : a + b = 1) : momC W x x a b = 1 := by
  unfold momC
  have : ∀ r, ∑ s, pw (eLam W x r) a * pw (eLam W x s) b * ‖ov W x x r s‖ ^ 2 =
      eLam W x r := by
    intro r
    rw [Finset.sum_eq_single r]
    · rw [ov_self, Matrix.one_apply_eq, norm_one, one_pow, mul_one,
        pw_mul_pw (eLam_nonneg W x r), hab, pw_one]
    · intro s _ hs; rw [ov_self, Matrix.one_apply_ne (Ne.symm hs)]; simp
    · simp
  rw [Finset.sum_congr rfl fun r _ => this r, sum_eLam]

/-- `f(1/2) = z`. -/
lemma momC_half (x y : Bool) : momC W x y (1 / 2) (1 / 2) = affinity W x y := by
  rw [affinity_eq]; unfold momC
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pw_half (eLam_nonneg W _ _), pw_half (eLam_nonneg W _ _)]

/-- Weighted Cauchy–Schwarz for coordinate moments. -/
lemma momC_cs (x y : Bool) (F G H : ℝ → ℝ → ℝ)
    (hF : ∀ p q, 0 ≤ p → 0 ≤ q → 0 ≤ F p q) (hG : ∀ p q, 0 ≤ p → 0 ≤ q → 0 ≤ G p q)
    (hH : ∀ p q, 0 ≤ p → 0 ≤ q → H p q = √(F p q) * √(G p q)) :
    (∑ r, ∑ s, H (eLam W x r) (eLam W y s) * ‖ov W x y r s‖ ^ 2) ^ 2 ≤
      (∑ r, ∑ s, F (eLam W x r) (eLam W y s) * ‖ov W x y r s‖ ^ 2) *
        (∑ r, ∑ s, G (eLam W x r) (eLam W y s) * ‖ov W x y r s‖ ^ 2) := by
  simp only [← Finset.sum_product']
  set S := (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d))
  have key := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => √(F (eLam W x p.1) (eLam W y p.2)) * ‖ov W x y p.1 p.2‖)
    (fun p => √(G (eLam W x p.1) (eLam W y p.2)) * ‖ov W x y p.1 p.2‖)
  have e1 : ∀ p : Fin d × Fin d, (√(F (eLam W x p.1) (eLam W y p.2)) * ‖ov W x y p.1 p.2‖) *
      (√(G (eLam W x p.1) (eLam W y p.2)) * ‖ov W x y p.1 p.2‖) =
      H (eLam W x p.1) (eLam W y p.2) * ‖ov W x y p.1 p.2‖ ^ 2 := by
    intro p
    rw [hH _ _ (eLam_nonneg W _ _) (eLam_nonneg W _ _)]; ring
  have e2 : ∀ (K : ℝ → ℝ → ℝ), (∀ p q, 0 ≤ p → 0 ≤ q → 0 ≤ K p q) →
      ∀ p : Fin d × Fin d, (√(K (eLam W x p.1) (eLam W y p.2)) * ‖ov W x y p.1 p.2‖) ^ 2 =
      K (eLam W x p.1) (eLam W y p.2) * ‖ov W x y p.1 p.2‖ ^ 2 := by
    intro K hK p
    rw [mul_pow, Real.sq_sqrt (hK _ _ (eLam_nonneg W _ _) (eLam_nonneg W _ _))]
  simp only [e1, e2 F hF, e2 G hG] at key
  exact key

/-- Log-convexity consequence: `f_0(s) f_1(s) ≥ z²`. -/
lemma mom_mul_ge (s : ℝ) : zB W ^ 2 ≤ mom W false s * mom W true s := by
  rw [mom_eq, mom_eq]
  simp only [Bool.not_false, Bool.not_true]
  rw [momC_swap W false true s (1 - s)]
  have h := momC_cs W false true (fun p q => pw p (1 - s) * pw q s) (fun p q => pw p s * pw q (1 - s))
    (fun p q => √p * √q)
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => by
      rw [← Real.sqrt_mul (mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))]
      have : pw p (1 - s) * pw q s * (pw p s * pw q (1 - s)) = p * q := by
        calc _ = (pw p (1 - s) * pw p s) * (pw q s * pw q (1 - s)) := by ring
          _ = p * q := by rw [pw_mul_pw hp, pw_mul_pw hq, show 1 - s + s = 1 by ring,
                show s + (1 - s) = 1 by ring, pw_one, pw_one]
      rw [this, Real.sqrt_mul hp])
  have hz : zB W = ∑ r, ∑ q, √(eLam W false r) * √(eLam W true q) * ‖ov W false true r q‖ ^ 2 :=
    affinity_eq W false true
  rw [hz]
  unfold momC
  exact h

lemma zB_pos_of (hz : 0 < zB W) : 0 < zB W := hz

/-- Proposition 1(a), first half: `max_x f_x(s) ≥ z`. -/
lemma max_mom_ge (s : ℝ) (hz : 0 ≤ zB W) : zB W ≤ max (mom W false s) (mom W true s) := by
  by_contra h
  push Not at h
  have h1 : mom W false s < zB W := lt_of_le_of_lt (le_max_left _ _) h
  have h2 : mom W true s < zB W := lt_of_le_of_lt (le_max_right _ _) h
  have := mom_mul_ge W s
  have := mul_lt_mul'' h1 h2 (mom_nonneg W _ _) (mom_nonneg W _ _)
  nlinarith

/-- `f_x(0⁺) ≤ 1`. -/
lemma momC_one_zero_le (x y : Bool) : momC W x y 1 0 ≤ 1 := by
  unfold momC
  calc ∑ r, ∑ s, pw (eLam W x r) 1 * pw (eLam W y s) 0 * ‖ov W x y r s‖ ^ 2
      ≤ ∑ r, ∑ s, eLam W x r * ‖ov W x y r s‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
        rw [pw_one]
        have h1 : pw (eLam W y s) 0 ≤ 1 := by unfold pw; split_ifs <;> simp
        have h3 := eLam_nonneg W x r
        have h2 := sq_nonneg ‖ov W x y r s‖
        calc eLam W x r * pw (eLam W y s) 0 * ‖ov W x y r s‖ ^ 2
            = (eLam W x r * ‖ov W x y r s‖ ^ 2) * pw (eLam W y s) 0 := by ring
          _ ≤ (eLam W x r * ‖ov W x y r s‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)
          _ = _ := by ring
    _ = ∑ r, eLam W x r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, sum_norm_ov_sq, mul_one]
    _ = 1 := sum_eLam W x

/-- Log-convexity on `[0, 2u]`: `f_x(u)² ≤ f_x(2u)`. -/
lemma mom_sq_le (x : Bool) {u : ℝ} (hu : u ≤ 1 / 2) (hu0 : 0 ≤ u) :
    mom W x u ^ 2 ≤ mom W x (2 * u) := by
  rw [mom_eq, mom_eq]
  have h := momC_cs W x (!x) (fun p q => pw p 1 * pw q 0)
    (fun p q => pw p (1 - 2 * u) * pw q (2 * u)) (fun p q => pw p (1 - u) * pw q u)
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))
    (fun p q hp hq => by
      rw [← Real.sqrt_mul (mul_nonneg (pw_nonneg hp _) (pw_nonneg hq _))]
      have hp' : pw p (1 - u) = √(pw p 1 * pw p (1 - 2 * u)) := by
        rw [pw_mul_pw hp, ← pw_half (pw_nonneg hp _)]
        by_cases h0 : p = 0
        · simp [h0, pw_zero_left]
        · unfold pw
          rw [if_neg h0, if_neg h0, if_neg (Real.rpow_pos_of_pos
            (lt_of_le_of_ne hp (Ne.symm h0)) _).ne', ← Real.rpow_mul hp]
          congr 1; ring
      have hq' : pw q u = √(pw q 0 * pw q (2 * u)) := by
        rw [pw_mul_pw hq, ← pw_half (pw_nonneg hq _)]
        by_cases h0 : q = 0
        · simp [h0, pw_zero_left]
        · unfold pw
          rw [if_neg h0, if_neg h0, if_neg (Real.rpow_pos_of_pos
            (lt_of_le_of_ne hq (Ne.symm h0)) _).ne', ← Real.rpow_mul hq]
          congr 1; ring
      rw [hp', hq', ← Real.sqrt_mul (mul_nonneg (pw_nonneg hp _) (pw_nonneg hp _))]
      congr 1; ring)
  have h0 := momC_one_zero_le W x (!x)
  unfold momC at h0 ⊢
  calc _ ≤ _ := h
    _ ≤ 1 * ∑ r, ∑ s, pw (eLam W x r) (1 - 2 * u) * pw (eLam W (!x) s) (2 * u) *
        ‖ov W x (!x) r s‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right h0
        exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
          mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _)
            (pw_nonneg (eLam_nonneg W _ _) _)) (sq_nonneg _)
    _ = _ := by rw [one_mul]

/-- Proposition 1(a): `N_u² ≤ M_u`. -/
theorem Nu_sq_le_Mu {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) : Nu W u ^ 2 ≤ Mu W u := by
  unfold Nu Mu
  rcases le_total (mom W false u) (mom W true u) with h | h
  · rw [max_eq_right h]
    exact (mom_sq_le W true hu hu0).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (mom_sq_le W false hu hu0).trans (le_max_left _ _)

lemma Mu_ge (u : ℝ) (hz : 0 ≤ zB W) : zB W ≤ Mu W u := max_mom_ge W _ hz
lemma Nu_ge (u : ℝ) (hz : 0 ≤ zB W) : zB W ≤ Nu W u := max_mom_ge W _ hz

/-- Proposition 1(a): `κ_u ≥ 1/2`. -/
theorem kappaU_ge_half (u : ℝ) (hz0 : 0 < zB W) (hz1 : zB W < 1) : 1 / 2 ≤ kappaU W u := by
  have hd : 0 < d0B W := by
    unfold d0B; have := Real.log_neg hz0 hz1; linarith
  have hM : Real.log (zB W) ≤ Real.log (Mu W u) := Real.log_le_log hz0 (Mu_ge W u hz0.le)
  have hN : Real.log (zB W) ≤ Real.log (Nu W u) := Real.log_le_log hz0 (Nu_ge W u hz0.le)
  unfold kappaU
  refine le_trans ?_ (le_max_right _ _)
  have : -(3 / 2) * d0B W ≤ Real.log (Mu W u) / 2 + Real.log (Nu W u) := by
    unfold d0B; linarith
  have : -(3 / 2) ≤ (Real.log (Mu W u) / 2 + Real.log (Nu W u)) / d0B W := by
    rw [le_div_iff₀ hd]; linarith
  linarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability
